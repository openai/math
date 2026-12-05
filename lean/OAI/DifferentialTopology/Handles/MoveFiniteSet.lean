module

public import OAI.DifferentialTopology.Handles.ReplaceDisks

namespace OAI

@[expose] public section

/-! Point moving for finite sets in dimension ≥2. Finite families of ports. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

theorem ambientIsotopy_finite {X : Type}[TopologicalSpace X][SmoothRetract X]
  {n : ℕ} (k : HasDimension X n) (d : 2 ≤ n)
  {U : Set X} (o : IsOpen U) (p : IsPreconnected U)
  {I : Type} {s : Set I} (l : s.Finite) {f g : I → X}
  (a : MapsTo f s U) (b : MapsTo g s U)
  (c:InjOn f s)(m:InjOn g s):∃e:X≃ₜX,IsAmbientIsotopyEnd e U ∧ ∀i∈s,e (f i)=g i:=by
 induction s, l using Set.Finite.induction_on with
 | empty => exact ⟨_, IsAmbientIsotopyEnd.refl _, by simp⟩
 | @insert i r j h ih =>
   have u := subset_insert i r
   have t := mem_insert i r
   obtain ⟨e, w, q⟩ := ih (a.mono_left u) (b.mono_left u) (c.mono u) (m.mono u)
   have L := h.image g
   have hxp : e (f i) ∈ U\(g '' r) := ⟨w.mapsTo_support (a t), fun ⟨_, z, v⟩ =>
        j (c t (u z) (e.injective (v.symm.trans (q _ z).symm)) ▸ z)⟩
   have hyp : g i ∈ U\(g '' r) := ⟨b t, fun ⟨_, z, v⟩ => j (m (u z) t v ▸ z)⟩
   obtain ⟨v, r1, h⟩ := isAmbientIsotopyEnd_point (L.countable.countablyParametrized.isPathConnected_complement (t := 0) k (by omega) o
       ⟨⟨_, a t⟩, p⟩).isConnected.isPreconnected
       ((o.sdiff L.isClosed).mem_nhdsSet.mpr Subset.rfl) hxp hyp

   refine ⟨_, w.trans (r1.weaken sdiff_subset),?_⟩
   rintro _ (rfl|s)
   · exact h
   rw [Homeomorph.trans_apply, q _ s]
   exact r1.fixed_outside _ (fun m => m.2 (mem_image_of_mem _ s))

lemma ScaledDisk.exists_radius_doubleDisk_subset {z : ℂ} {U} (h : U ∈ 𝓝 z) :
   ∀ᶠr in 𝓝 (0:ℝ),∀q:ScaledDisk,q.center=z → q.radius≤r → q.doubleDisk⊆U:=by
 obtain ⟨e, i, t⟩ := Metric.mem_nhds_iff.mp h
 filter_upwards [eventually_lt_nhds (half_pos i)] with r m
 rintro q rfl s _ ⟨x, g, rfl⟩
 refine t (mem_ball.mpr ?_)
 simp[parametrize, dist_eq_norm]
 rw[abs_of_pos q.radius_pos]
 nlinarith [q.radius_pos, closedDisk_mem.mp g]

variable {I : Type}

lemma exists_pairwiseDisjoint_point_neighborhoods {X : Type}
   [MetricSpace X]
   {s : Set I} (k : s.Finite) {z : I → X} (i : InjOn z s) :
   ∃ U : I → Set X, (∀ j ∈ s, U j ∈ 𝓝 (z j)) ∧ s.PairwiseDisjoint U := by
 refine ⟨fun j => {x|∀ l ∈ s, l ≠ j → dist x (z j)<dist x (z l)}, fun j m => (eventually_all_finite k).mpr ?_,
   fun _ _ _ _ n =>?_⟩
 · intro l p
   by_cases w : l ≠ j
   · have h : z j ≠ z l := Ne.symm fun e => w (i p m e)
     exact ((isOpen_lt (continuous_id.dist continuous_const)
       (continuous_id.dist continuous_const)).eventually_mem
        (by simpa using dist_pos.mpr h : id (z j) |> fun x => dist x (z j)<dist x (z l))).mono
        fun _ b _ => b
   filter_upwards; tauto

 refine disjoint_left.mpr fun _ a b => lt_asymm (a _ ?_ (Ne.symm n)) (b _ ?_ n)
 all_goals assumption

lemma exists_handleSites_with_small_radii {s : Set I} (k : s.Finite) {z : I → ℂ} (i : InjOn z s)
    (m : MapsTo z s (ball 0 1)) :
  ∀ᶠr in 𝓝 (0:ℝ),∀b:I→ScaledDisk,(∀j∈s,(b j).center=z j∧(b j).radius≤r)→∃C:HandleSites,C.sites=b '' s:=by
 obtain ⟨U, o, v⟩ := exists_pairwiseDisjoint_point_neighborhoods k i
 have h:∀ᶠr in 𝓝 (0:ℝ),∀j∈s,∀p:ScaledDisk,p.center=z j→p.radius≤r→p.doubleDisk⊆U j∩ball 0 1:=
    (eventually_all_finite k).mpr fun j a => ScaledDisk.exists_radius_doubleDisk_subset (inter_mem (o _ a) (isOpen_ball.mem_nhds (m a)))
 filter_upwards [h] with r a b y
 have q (l) (t : l ∈ s) := a l t _ (y l t).1 (y l t).2
 refine ⟨⟨_, k.image _,?_,?_⟩, rfl⟩
 · rintro _ ⟨l, t, rfl⟩ _ ⟨n, u, rfl⟩ w
   exact (v t u (fun e => w (congrArg b e))).mono
       (fun _ h1 => (q l t h1).1)
       (fun _ h1 => (q n u h1).1)
 rintro _ ⟨l, t, rfl⟩ _ x; exact (q l t x).2

lemma exists_handleSites_indexed_by {s : Set I} (k : s.Finite) [Nonempty I] :
   ∃ C : HandleSites,∃ p : ScaledDisk → I, BijOn p C.sites s := by
 have T : (ball (0 : ℂ) 1).Infinite := by
   intro d
   obtain ⟨_, a, b⟩ := CountablyParametrized.point d.countable.countablyParametrized (m := 2) (t := 0)
      (fun _ => by simp[localDim_eq_finrank, Complex.finrank_real_complex]) (by decide)
      (isOpen_ball (x := (0 : ℂ)) (ε := 1)) ⟨_, mem_ball_self one_pos⟩
   exact b a
 have : Finite ↥s := k.to_subtype
 let g : s → ℕ := fun x => (Finite.equivFin _ x).val
 have inj : Injective g := Fin.val_injective.comp (Finite.equivFin _).injective
 classical
 let y := Set.Infinite.natEmbedding _ T
 let z : I → ℂ := fun x => if h : x ∈ s then y (g ⟨x, h⟩)|>.val else 0
 have m (x) (h : x ∈ s) : z x = (y (g ⟨x, h⟩)).val := dite_eq_left h
 have n : InjOn z s := fun _ u _ v e => by
    rw[m _ u, m _ v] at e
    exact congrArg Subtype.val (inj (y.injective (Subtype.ext e)))

 obtain ⟨r,a,t⟩:=((show ∀ᶠr in 𝓝[>] (0:ℝ),0<r from self_mem_nhdsWithin).and
    (nhdsWithin_le_nhds (exists_handleSites_with_small_radii k n (fun _ u => m _ u ▸ (y _).property)))).exists
 let f (x : I) : ScaledDisk := ⟨z x, r, a⟩
 obtain ⟨C, b⟩ := t f (fun _ _ => ⟨rfl, le_rfl⟩)
 have g : BijOn f s C.sites := by
   rw[b]
   exact (show InjOn f s from fun _ p _ q e => n p q (congrArg ScaledDisk.center e)).bijOn_image
 exact ⟨_, _, g.symm g.invOn_invFunOn.symm⟩

end DifferentialTopology.Handles

end

end

end OAI
