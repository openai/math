module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Ledge.Bounce

/-!
# A cone inside the double cone
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig

open Plate Cord Function
open scoped TensorProduct

open Common TruncPath Mesh Dia
open scoped Common.Analytic

open Ledge

variable {R : Type} [CommRing R] {F D A Q Z : Dia (QP R)}
    {f : F ⟶ᵈ D} {l : F ⟶ᵈ Q}
    (c : ConeView f A) (e : ConeView (plusLift l f) Z)

def entrance : Z ⟶ᵈ A :=
  e.square c F.id (Q.plusSnd D) (by rw [lift_snd,Hom.id_post])

section
variable (v : R →+* ℂ) (n : ℤ)

abbrev ramp := (entrance c e).height v n

lemma pr_ramp (z) : pr e v n (ramp c e v n z) = right c v n z := by
  unfold ramp entrance pr
  rw [← Hom.height_post,Hom.post_assoc,e.ι_square,
    ← Hom.post_assoc,inr_snd,Hom.id_post]

lemma roof_ramp (z) : roof e v n (ramp c e v n z) = 0 := by
  unfold ramp entrance roof
  rw [← Hom.height_post,Hom.post_assoc,e.ι_square,
    ← Hom.post_assoc,inl_snd,Hom.height_post,Hom.height_zero]

lemma ramp_left (z) : ramp c e v (n+1) (left c v n z) = left e v n z := by
  have p : c.π.pre (entrance c e) = e.π := by rw [entrance,e.square_π,Hom.post_id]
  have t := congrArg (fun x => (x.pt v).B ℚ) p
  unfold Hom.pt Hom.B at t
  rw [Hom.map_pre, Hom.ev_pre] at t
  exact Subtype.ext (DFunLike.congr_fun t z.val)

end

variable {X : Type} [TopologicalSpace X] {τ : Param R X} {t : X}
    {g : ((Q.pt (τ t)).B ℚ).Hom ((F.total τ).B ℚ)} (h : Ledge τ t f l g)

include h

lemma ramp_inj (n) (van : Subsingleton (D.height (τ t) n)) :
    Injective (ramp c e (τ t) (n+1)) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  obtain ⟨w,rfl⟩ := (ex c n (τ t) z).mp (by rw [← pr_ramp c e,hz,map_zero])
  rw [ramp_left] at hz
  have : w = 0 := h.inj e n van (by rw [hz,map_zero])
  rw [this,map_zero]

lemma ramp_lift (n z) (hz : roof e (τ t) (n+1) z = 0) :
    z ∈ Set.range (ramp c e (τ t) (n+1)) := by
  have p := (h.joint e (n+1) _ _).mpr ⟨z,rfl,rfl⟩
  rw [hz,map_zero,map_zero,zero_add] at p
  obtain ⟨w,hw⟩ := (exR c (τ t) (n+1) _).mp p
  change right c _ _ w = _ at hw
  obtain ⟨s,hs⟩ := (joint_ker e (τ t) n (z - ramp c e _ _ w)).mp (by
    rw [map_sub,hz,roof_ramp,map_sub,pr_ramp,hw,sub_self,sub_self]; exact ⟨rfl,rfl⟩)
  exact ⟨left c _ n s + w, by rw [map_add,ramp_left,hs,sub_add_cancel]⟩

abbrev cover (g : ((Q.pt (τ t)).B ℚ).Hom ((F.total τ).B ℚ)) (n) :=
  g.sliceQ n ∘ₗ roof e (τ t) n

lemma cover_lift (n z x)
    (p : (F.toFiber τ ℚ t).sliceQ n z + f.height (τ t) n x = 0) :
    ∃ w, cover e g n w = z ∧ pr e (τ t) n w = x := by
  obtain ⟨y,rfl⟩ := (h.image n z).mp ⟨-x,by rw [map_neg, (eq_neg_of_add_eq_zero_left p)]⟩
  obtain ⟨w,hw,hx⟩ := (h.joint e n y x).mp p
  exact ⟨w,congrArg (g.sliceQ n) hw,hx⟩

lemma cover_trim (j z) (α : (Sing.Betti X ℚ).slice 1)
    (d : ((F.total τ).B ℚ).slice j)
    (tf : F.Threaded τ) (tz : Z.Threaded τ)
    (eq : (cover e g (j+1) z).val = F.baseCup τ α d)
    (sur : Surjective ((F.toFiber τ ℚ t).sliceQ j))
    {m : ℕ} (k : tz.IndexN (j+1) t (m+1)) (hm : 1 ≤ m) :
    ∃ w, z - w ∈ Set.range (ramp c e (τ t) (j+1)) ∧ pr e (τ t) (j+1) w = 0 ∧
      ∀ p, tz.actionN (j+1) m t t w p - aug p • w =
        Sing.head t hm p α • ramp c e (τ t) (j+1)
          (left c (τ t) j ((F.toFiber τ ℚ t).sliceQ j d)) := by
  have h₀ : (F.toFiber τ ℚ t).sliceQ (j+1) (cover e g (j+1) z) = 0 :=
    Subtype.ext ((congrArg (F.toFiber τ ℚ t) eq).trans (F.ptIncl_baseCup_zero _ _ α.property _))
  obtain ⟨w,hw,hp⟩ := (h.joint e (j+1) (roof e (τ t) (j+1) z) 0).mp
    (by rw [map_zero,add_zero]; exact h₀)
  refine ⟨w,ramp_lift c e h j _ (by rw [map_sub,hw,sub_self]),hp,fun p => ?_⟩
  rw [ramp_left]
  exact h.bounce e j tf tz k hm sur α d w (by rw [hw]; exact eq) hp p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig
