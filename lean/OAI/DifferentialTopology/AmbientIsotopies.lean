module

public import OAI.DifferentialTopology.Diffeomorphisms

/-! Ambient isotopies and their action on germs of maps. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y]

/-- A diffeomorphism realized by a smooth isotopy with a common compact support. -/
def IsAmbientIsotopyEnd (e:X≃ₜX)(U:Set X):Prop:=
 ∃ p : ℝ×X → X, IsDiffeomorphism (track p) ∧
           (∀ x, p (0, x) = x) ∧ (∀ x, p (1, x) = e x) ∧
           ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ t : ℝ,∀ x ∉ K, p (t, x) = x

variable {e d:X≃ₜX}{U V:Set X}

lemma IsAmbientIsotopyEnd.diffeo (a : IsAmbientIsotopyEnd e U) : IsDiffeomorphism ⇑e := by
 obtain ⟨p, h, _, r, _⟩ := a
 rw[show ⇑e = (fun x => p (1, x)) from (funext r).symm]
 exact h.of_track _

lemma IsAmbientIsotopyEnd.localDiffeoAt (a : IsAmbientIsotopyEnd e U) (x : X) :
    LocalDiffeoAt ⇑e x := a.diffeo.localDiffeoAt _

lemma IsAmbientIsotopyEnd.smoothAt (a : IsAmbientIsotopyEnd e U) (x : X) : SmoothAt ⇑e x :=
    a.diffeo.smoothAt _

lemma IsAmbientIsotopyEnd.symm (a : IsAmbientIsotopyEnd e U) : IsAmbientIsotopyEnd e.symm U := by
 obtain ⟨p, h, b, r, K, k, i, j⟩ := a
 let q := fun v : ℝ×X => h.toHomeomorph.symm v|>.2
 have m (v : ℝ×X) : (h.toHomeomorph.symm v).1 = v.1 :=
   by have := congrArg Prod.fst (h.toHomeomorph.apply_symm_apply v); exact this
 have l :⇑h.toHomeomorph.symm = track q := funext fun v => Prod.ext (m v) rfl
 have d (t : ℝ) (x : X) : q (t, p (t, x)) = x :=
    congrArg Prod.snd (h.toHomeomorph.symm_apply_apply (t, x))
 exact ⟨q, l ▸ IsDiffeomorphism.symm (g := h.toHomeomorph) h,
        fun x => by simpa only[b] using d 0 x, fun x => by simpa[r] using d 1 (e.symm x),
        K, k, i, fun t x y => by simpa[j t x y] using d t x⟩

lemma IsAmbientIsotopyEnd.trans (a : IsAmbientIsotopyEnd e U) (b : IsAmbientIsotopyEnd d U) :
    IsAmbientIsotopyEnd (e.trans d) U := by
 obtain ⟨p, c, l, m, K, k, s, v⟩ := a; obtain ⟨q, n, i, j, L, u, t, w⟩ := b
 let r (a) := q (track p a)
 refine ⟨r, c.join n,?_,?_, _, k.union u, union_subset s t,?_⟩
 · intro; simp [r, track, l, i]
 · intro; simp [r, track, m, j]
 intro y x a
 rw [mem_union, not_or] at a
 simp [r, track, v _ x a.1, w _ x a.2]

lemma IsAmbientIsotopyEnd.refl (U : Set X) : IsAmbientIsotopyEnd (.refl X) U :=
 ⟨Prod.snd, IsDiffeomorphism.identity _, fun _ => rfl, fun _ => rfl,∅, isCompact_empty, empty_subset _, fun _ _ _ => rfl⟩

lemma IsAmbientIsotopyEnd.weaken (a : IsAmbientIsotopyEnd e U) (s : U ⊆ V) :
    IsAmbientIsotopyEnd e V :=
 let ⟨p, c, l, m, K, k, h, v⟩ := a; ⟨p, c, l, m, K, k, h.trans s, v⟩

lemma IsAmbientIsotopyEnd.trim (a : IsAmbientIsotopyEnd e U) :∃ K, IsCompact K ∧ K ⊆ U ∧ EqOn
    (⇑e) id Kᶜ :=
 let ⟨_, _, _, h, K, u, v, w⟩ := a; ⟨K, u, v, fun _ m => (h _).symm.trans (w _ _ m)⟩

lemma IsAmbientIsotopyEnd.fixed_outside (a : IsAmbientIsotopyEnd e U) :∀ x ∉ U, e x = x :=
 let ⟨_, _, u, w⟩ := a.trim; fun _ m => w (fun b => m (u b))

lemma IsAmbientIsotopyEnd.mapsTo_support (a : IsAmbientIsotopyEnd e U) : MapsTo (⇑e) U U :=
 fun _ h => by_contra fun m => m (e.injective (a.fixed_outside _ m).symm ▸ h)

lemma IsAmbientIsotopyEnd.germ (a:IsAmbientIsotopyEnd e U): (⇑e)=ᶠ[𝓝ˢ Uᶜ]id:=by
 obtain ⟨K, k, i, w⟩ := a.trim

 exact mem_of_superset (k.isClosed.isOpen_compl.mem_nhdsSet.mpr (compl_subset_compl.mpr i)) w
/-- An ambient isotopy whose final diffeomorphism carries the prescribed germs and fixes P. -/
def AmbientIsotopicOn (f g : Y → X) (K : Set Y) (U P : Set X) : Prop :=
 ∃e:X≃ₜX, IsAmbientIsotopyEnd e U ∧ EqOn ⇑e id P ∧ (⇑e)∘f=ᶠ[𝓝ˢ K] g

variable {f g h : Y → X} {K : Set Y} {P : Set X}

lemma AmbientIsotopicOn.swap (a : AmbientIsotopicOn f g K U P) : AmbientIsotopicOn g f K U P := by
 obtain ⟨e, b, c, d⟩ := a
 refine ⟨e.symm, b.symm, fun x m =>?_,?_⟩
 · exact e.symm_apply_eq.mpr (c m).symm
 exact d.mono fun _ t => e.symm_apply_eq.mpr t.symm

lemma AmbientIsotopicOn.trans (a : AmbientIsotopicOn f g K U P)
    (b : AmbientIsotopicOn g h K U P) : AmbientIsotopicOn f h K U P := by
 obtain ⟨e, u, v, w⟩ := a; obtain ⟨d, i, j, k⟩ := b
 exact ⟨_, u.trans i, fun _ m => (congrArg d (v m)).trans (j m),
    ((w.fun_comp ⇑d).trans k)⟩

lemma AmbientIsotopicOn.congrNear
    (e:f=ᶠ[𝓝ˢ K]g):AmbientIsotopicOn f g K U P:=⟨_,IsAmbientIsotopyEnd.refl U,fun _ _=>rfl,e⟩

lemma AmbientIsotopicOn.weaken {L : Set Y} {P': Set X} (a : AmbientIsotopicOn f g K U P)
    (k : L ⊆ K) (i : U ⊆ V) (p : P' ⊆ P) : AmbientIsotopicOn f g L V P' :=
 let ⟨e, b, t, v⟩ := a; ⟨e, b.weaken i, t.mono p,
   v.filter_mono (nhdsSet_mono k)⟩

end DifferentialTopology

end

end

end OAI
