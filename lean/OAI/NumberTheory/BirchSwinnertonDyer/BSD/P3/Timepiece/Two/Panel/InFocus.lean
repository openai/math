module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two.Signal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Early

/-!
# Sharpness on a focus

An additive map between boxes is called protected if it has
width lifts, respects agreed seam costs and commutes with the
clopen place operators. Take a sequence of protected maps with
slope intervals tending to θ; take two foci, with limiting dials
a and b. We prove the sharp rule for their block: eventually,
it intertwines tape scalars (on x) when those scalars satisfy the
condition dictated by θ and the limiting times.

We use seam squeeze and sharp-blocks theorem in hypothesis
form; this proof doesn't involve any of their internals.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2
open Common.Hodge _root_.MeasureTheory MeasureTheory Filter
open scoped Topology NNReal Cut


open Log Current Patch Patch.Space TopologicalSpace

namespace Panel

variable {p : Nat.Primes} {σ : Bench p} (P P' : Panel σ)

/-- Properties of a map between two boxes. -/
structure Protected (J : Slope) {m m'} (g : P.Box m →+ P'.Box m') : Prop where
  lifts {α : ℝ≥0} : 0 < α → (α : ℝ) ≤ J.lo → P.Lifts P' J α g
  across (E E' : Cut Seam) (le : ∀ t ∈ J, E'.val ≤ t • E.val) (z) :
    ∃ u, P'.seam m' E' u = g (P.seam m E z)
  place (i s z) : g ((P.tape m i).place s z) = (P'.tape m' i).place s (g z)

/-- The tape scalar identity on a block. -/
def Good {m m'} (g : P.Box m →+ P'.Box m') (u v : Set (Pair p)) (x y : AInf p) : Prop :=
  ∀ z, P.block P' g u v ((P.tape m .fst).t x z) =
    (P'.tape m' .fst).t y (P.block P' g u v z)


lemma good_zero {m m'} (g : P.Box m →+ P'.Box m') {u v x y}
    (h : ∀ z, P.block P' g u v z = 0) : P.Good P' g u v x y := by
  intro z
  rw [h,h,_root_.map_zero]

variable {m m' : ℝ≥0}

private lemma place_zero {J} {g : P.Box m →+ P'.Box m'}
    (hg : P.Protected P' J g) {u v x y} (i : Side) (s : Clopens (PhasePlace p))
    (hu : u ⊆ i.proj ⁻¹' Phase.place ⁻¹' s)
    (hv : v ⊆ (i.proj ⁻¹' Phase.place ⁻¹' s)ᶜ) :
    P.Good P' g u v x y := by
  have E (z) := hg.place i s z
  simp only [tape_place] at E
  apply good_zero
  intro z
  have md := (s.isOpen.measurableSet.preimage Phase.measurable_place).preimage i.measurable
  rw [block_apply, ← (P.proj m).mul_of_subset' hu md, Map.mul_apply, E,
    ← Map.mul_apply, Events.mul_of_disjoint _ (disjoint_compl_left.mono_left hv)]
  rfl

private lemma seam_zero {J} {g : P.Box m →+ P'.Box m'}
    (hg : P.Protected P' J g) {u v x y} (E E' : Cut Seam)
    (le : ∀ t ∈ J, E'.val ≤ t • E.val)
    (hu : ∀ z, ∃ w, P.seam m E w = P.proj m u z)
    (hv : ∀ z, P'.seam m' E' (P'.proj m' v z) = 0) :
    P.Good P' g u v x y := by
  apply good_zero
  intro z
  obtain ⟨w,hw⟩ := hu z
  obtain ⟨t,ht⟩ := hg.across E E' le w
  rw [block_apply, ← hw, ← ht]
  exact (Map.map_shift ..).trans (hv t)

private lemma change_scalar {g : P.Box m →+ P'.Box m'}
    {u v} {x y x' y' : AInf p} (hu : MeasurableSet u)
    (ha : P.scalar m .fst x' * P.proj m u =
      (P.tape m .fst).t x * P.proj m u)
    (hb : P'.scalar m' .fst y' * P'.proj m' v =
      (P'.tape m' .fst).t y * P'.proj m' v)
    (mid : ∀ z, P.block P' g u v (P.scalar m .fst x' z) =
      P'.scalar m' .fst y' (P.block P' g u v z)) :
    P.Good P' g u v x y := by
  intro z
  rw [block_apply, ← Map.mul_apply, (P.proj_t _ _ _ hu).eq, ← ha,
    ← (P.proj_scalar ..).eq, Map.mul_apply, ← block_apply, mid, block_apply,
    ← Map.mul_apply, hb, Map.mul_apply]

private lemma loc_diff {a b} (e : port p a = port p b) :
    a.g * (ratPlace p).loc ((orientation p a)⁻¹ * orientation p b) = b.g := by
  rw [map_mul, map_inv, loc_orientation, loc_orientation, e]
  group

private lemma coincide {a b : Dial}
    (hx : port p a.1 = port p b.1) (hy : port p a.2 = port p b.2)
    (j : WeilGroup p) (e : label a j = label b (1 : WeilGroup p)) :
    Coincides a b ((orientation p a.1)⁻¹ * orientation p b.1)
      ((orientation p a.2)⁻¹ * orientation p b.2) j.deg := by
  have h := congrArg TimeType.g e
  simp [label] at h
  refine ⟨loc_diff hx, loc_diff hy, j, rfl, ?_, e⟩
  apply (ratPlace p).loc_injective
  rw [map_div]
  apply mul_left_cancel (a := a.1.g)
  rw [div_eq_iff_eq_mul] at h
  rw [h, ← loc_diff hx, ← loc_diff hy, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
  group

private lemma port_bins (i : Side) {U V : ℕ → Set (Pair p)} {a b}
    (hu : Focus U a) (hv : Focus V b)
    (f : Dial → TimeAxis) (cf : Continuous f)
    (e : ∀ z : Pair p, f (reps z) = (i.proj z).rep)
    (ne : port p (f a) ≠ port p (f b)) :
    ∃ s : Clopens (PhasePlace p), ∀ᶠ n in atTop,
      U n ⊆ i.proj ⁻¹' Phase.place ⁻¹' s ∧ V n ⊆ (i.proj ⁻¹' Phase.place ⁻¹' s)ᶜ := by
  obtain ⟨s,hs,ha,hb⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp
    (compl_singleton_mem_nhds ne)
  change IsClopen s at hs
  have c := (continuous_port p).comp cf
  refine ⟨⟨s,hs⟩,?_⟩
  filter_upwards [hu.near (c.continuousAt (hs.isOpen.mem_nhds ha)),
    hv.near (c.continuousAt (hs.compl.isOpen.mem_nhds (show port p (f b) ∈ sᶜ from
      fun h => hb h rfl)))] with n h₁ h₂
  simp only [Set.mem_preimage, Function.comp_apply,e,port_rep] at h₁ h₂
  exact ⟨fun z => h₁ z, fun z => h₂ z⟩

/-- Sharp tape rule on foci. -/
lemma good_focus (sq : P.Squeeze P') (sb : P.SharpBlocks P')
    {U V : ℕ → Set (Pair p)} {a b} (hu : Focus U a) (hv : Focus V b)
    {θ : ℝ} {α : ℝ≥0} (J : ℕ → Slope)
    (hθ : 0 < θ) (hα : 0 < α) (lo : ∀ i, (α : ℝ) ≤ (J i).lo)
    (hi : ∀ i, (J i).hi ≤ 1)
    (ll : Tendsto (fun i => (J i).lo) atTop (𝓝 θ))
    (lh : Tendsto (fun i => (J i).hi) atTop (𝓝 θ))
    (g : ℕ → P.Box m →+ P'.Box m') (hg : ∀ i, P.Protected P' (J i) (g i))
    (x y : AInf p)
    (cond : ∀ k : ℤ, θ * qx a / qx b = (p : ℝ)^k → y = (AInf.phi ^ k) x) :
    ∀ᶠ i in atTop, P.Good P' (g i) (U i) (V i) x y := by
  by_cases hx : port p a.1 = port p b.1
  swap
  · obtain ⟨s,hs⟩ := port_bins .fst hu hv _ continuous_fst (fun _ => rfl) hx
    exact hs.mono fun i h => P.place_zero P' (hg i) _ s h.1 h.2
  by_cases hy : port p a.2 = port p b.2
  swap
  · obtain ⟨s,hs⟩ := port_bins .snd hu hv _ continuous_snd (fun _ => rfl) hy
    exact hs.mono fun i h => P.place_zero P' (hg i) _ s h.1 h.2
  by_cases apart : ∀ j : WeilGroup p, label a j ≠ label b (1 : WeilGroup p)
  · obtain ⟨E,E',e,h⟩ := sq.apart m m' hu hv apart (show (0 : ℝ) < α by exact_mod_cast hα)
    filter_upwards [h] with i h
    apply P.seam_zero P' (hg i) E E' _ h.1 h.2
    intro t ht
    rw [e]
    exact smul_le_smul_of_nonneg_right ((lo i).trans ht.1) E.2
  obtain ⟨j,e⟩ := not_forall_not.mp apart
  have cc (k : ℤ) (h : θ * qx a / qx b = (p : ℝ)^k) :
      (orientation p b.1)⁻¹ • y = (AInf.phi ^ k) ((orientation p b.1)⁻¹ • x) := by
    rw [cond k h, AInf.phi_zpow_smul]
  have h := sb hu hv (coincide hx hy j e) J hθ hα lo hi ll lh
    g (fun i => (hg i).lifts hα (lo i)) _ _ cc
  simp only [mul_smul, smul_inv_smul] at h
  filter_upwards [h, P.focused_t m hu x, P'.focused_t m' hv y] with i ok l r
  exact change_scalar P P' (hu.meas i) l r ok

end Panel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two
