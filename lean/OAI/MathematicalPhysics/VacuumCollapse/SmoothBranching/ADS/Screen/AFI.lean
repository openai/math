module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ExteriorEllAFTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.SafeJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender

/-!
# Through-order bounds in stationary AF regions

The price geometry of the neighborhoods, and through-order
price estimates with decay. This is `AFTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.AFI

set_option autoImplicit false

section

open ZoomCalc AxK

variable [Zoom] {w w' q s : ℝ}

/-! ### Discs -/

lemma ext_mono (h : w ≤ w') : extAF w' ⊆ extAF w :=
  fun _ hx => Or.imp_right (fun g => g.mono h) hx

lemma disc_mono (h : w ≤ w') (x) : discAF w' x ⊆ discAF w x :=
  fun _ g => High.mono g h

variable {x y : KV 4}

lemma two_lt (w0 : 0 ≤ w) (hx : x ∈ extAF w) : 2 < srad x := by
  rcases hx with h|h
  · exact lt_of_lt_of_le (by norm_num) h
  · have t := (h.mono w0).abs_lt ExactPrice.one.low
    rw [abs_one] at t
    linarith only [(abs_lt.mp t).1]

lemma pos (w0 : 0 ≤ w) (hx : x ∈ extAF w) : 0 < srad x :=
  lt_trans (by norm_num) (two_lt w0 hx)

lemma low (w0 : 0 ≤ w) (hx : x ∈ extAF w) : Low 0 (srad x) := by
  intro g
  have t := g.abs_lt ExactPrice.one.low
  rw [abs_one] at t
  linarith only [(abs_lt.mp t).2, two_lt w0 hx]

lemma nonneg (w0 : 0 ≤ w) (hx : x ∈ extAF w) (h : ExactPrice (-s) (srad x)) :
    0 ≤ s :=
  neg_nonpos.mp (h.price.le (low w0 hx))

lemma cost (w0 : 0 ≤ w) (hx : x ∈ extAF w) : ∃ s, 0 ≤ s ∧ ExactPrice (-s) (srad x) := by
  obtain ⟨s, h⟩ := exists_exact (pos w0 hx).ne'
  rw [← neg_neg s] at h
  exact ⟨_, nonneg w0 hx h, h⟩

lemma disc_eq (h : ExactPrice (-s) (srad x)) (w) :
    discAF w x = disc (w-s) x := by
  ext y
  rw [mem_disc]
  constructor
  · intro hy
    have b := h.price.smul_high (show High w ((srad x)⁻¹ • (y - x)) from hy)
    rwa [smul_inv_smul₀ h.ne_zero, add_comm, ← sub_eq_add_neg] at b
  · intro hy
    have b := h.low.inv.smul_high hy
    rw [neg_neg, add_sub_cancel] at b
    exact b

lemma disc_mem (x : KV 4) (w : ℝ) : discAF w x ∈ nhdsZ x := by
  by_cases hx : srad x = 0
  · have : discAF w x = Set.univ := Set.eq_univ_iff_forall.mpr fun _ => by simp [discAF, hx]
    rw [this]
    exact Filter.univ_mem
  obtain ⟨s, h⟩ := exists_exact hx
  rw [← neg_neg s] at h
  rw [disc_eq h]
  exact disc_mem_nhdsZ _

section
variable [Theory]

lemma radial (h : ExactPrice (-s) (srad x)) (hy : y ∈ discAF w x) :
    High (w-s) (srad y - srad x) := by
  rw [disc_eq h] at hy
  obtain ⟨r, hr, g⟩ := mem_disc.mp hy
  exact (price_srad_sub g).high hr

lemma cost_disc (h : ExactPrice (-s) (srad x)) (w0 : 0 ≤ w) (hy : y ∈ discAF w x) :
    ExactPrice (-s) (srad y) := by
  simpa using h.add ((radial h hy).mono (by linarith only [w0]))

lemma subset (w0 : 0 ≤ w) (hx : x ∈ extAF w) : discAF w x ⊆ extAF w := by
  intro y hy
  rcases le_total 3 (srad y) with h|h
  · exact .inl h
  right
  obtain ⟨s, s0, c⟩ := cost w0 hx
  have g := ((Price.ofNat 3).of_le (srad_nonneg _) h).le (cost_disc c w0 hy).low
  have d := (radial c hy).mono (show w ≤ w-s by linarith only [g])
  rcases hx with h'|h'
  · apply d.of_abs_le
    rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr (h.trans h'))]
    gcongr
  · exact d.sub_trans h'

lemma ext_mem (w0 : 0 ≤ w) (hx : x ∈ extAF w) : extAF w ∈ nhdsZ x :=
  Filter.mem_of_superset (disc_mem x w) (subset w0 hx)

end

/-! ### From annular bounds to jets -/

variable {k : ℕ} {d : ℝ} {E : Type}

lemma holAt [Arcs E] {R : Type} [Reps E R] {f : KV 4 → E}
    (h : RegAF w f) (hx : x ∈ extAF w) : HolAt f x :=
  (h.hol x hx).atZ (mem_nhdsZ.mp (disc_mem x w))

section

variable [AddCommGroup E] [Module K E] [Prices E] [Arcs E]
variable {R : Type} [Reps E R] {f : KV 4 → E}

omit [Arcs E] [Reps E R] in
lemma jet (h : BoundAF w k d q f) (hx : x ∈ extAF w) (hs : ExactPrice (-s) (srad x)) :
    AFJet k s (q+d*s) f x := by
  intro n hn v hv
  rw [add_assoc, ← add_mul]
  exact h x hx s hs n hn v hv

lemma via (h : BoundAF w k d q f) (f' : RegAF w f)
    (hx : x ∈ extAF w) (hs : ExactPrice (-s) (srad x)) :
    SafeJet k s (q+d*s) f x :=
  ⟨holAt f' hx, jet h hx hs⟩

omit [Reps E R] in
lemma of_jet (h : ∀ x ∈ extAF w, ∀ s, ExactPrice (-s) (srad x) →
    SafeJet k s (q+d*s) f x) :
    BoundAF w k d q f := by
  intro x hx s hs n hn v hv
  rw [add_mul, ← add_assoc]
  exact (h x hx s hs).bound n hn v hv

variable [Cart E] [Theory] [ArcTheory]

lemma more (h : BoundAF w k d q f) (f' : RegAF w f) (w0 : 0 ≤ w) (n : ℕ) :
    BoundAF w (k+n) d (q - n*w) f := by
  refine of_jet fun x hx s hs => ?_
  have a := f'.hol x hx
  have b (y) (hy : y ∈ discAF w x) :=
    via h f' (subset w0 hx hy) (cost_disc hs w0 hy)
  rw [disc_eq hs] at a b
  have g := SafeJet.more a b (by linarith only [w0]) n
  rwa [add_sub_cancel, add_sub_right_comm] at g

lemma reg_dif [FilterTheory] [TransferTheory] [AddCommGroup R] [Module ℝ R] [RepsCart E R]
    (h : RegAF w f) (w0 : 0 ≤ w) (v : KV 4) :
    RegAF w (fun x => difZ f x v) where
  lifts := by
    refine (h.lifts.difZ_local (r := w) ?_).comp
      (f := fun x => (x, v)) (.pair .id (.const _)) (fun _ hx => ⟨hx, trivial⟩)
    intro x hx
    obtain ⟨s, s0, hs⟩ := cost w0 hx
    have sub : disc w x ⊆ discAF w x := by
      rw [disc_eq hs]
      exact disc_anti (sub_le_self _ s0)
    exact ⟨sub.trans (subset w0 hx), (h.hol x hx).mono sub⟩
  hol x hx := by
    obtain ⟨s, _, hs⟩ := cost w0 hx
    exact (h.hol x hx).hol_difZ_const (by rw [disc_eq hs]; exact .disc ..) v

end

end

open ZoomCalc AxK

public theorem makeAFTheory [Theory] [ArcTheory] [FilterTheory] [TransferTheory] :
    AFTheory where
  extAF_mono := ext_mono
  discAF_mono := disc_mono
  srad_pos := pos
  srad_low := low
  exists_cost := cost
  discAF_eq := disc_eq
  discAF_subset := subset
  discAF_mem := disc_mem
  extAF_mem := ext_mem
  cost_discAF := cost_disc

  reg_mono h hw := ⟨h.lifts.mono (ext_mono hw),
    fun x hx => (h.hol x (ext_mono hw hx)).mono (disc_mono hw x)⟩
  reg_congr h w0 e := ⟨h.lifts.congr e,
    fun x hx => (h.hol x hx).congr (e.mono (subset w0 hx))⟩
  reg_holAt := holAt
  reg_zero := ⟨.const _, fun _ _ => .const _⟩
  reg_neg h := ⟨h.lifts.neg, fun _ hx => (h.hol _ hx).neg⟩
  reg_add h g := ⟨h.lifts.add g.lifts, fun _ hx => (h.hol _ hx).add (g.hol _ hx)⟩
  reg_sub h g := ⟨h.lifts.sub g.lifts, fun _ hx => (h.hol _ hx).sub (g.hol _ hx)⟩
  reg_const_smul h c := ⟨(LiftsOn.const c).smul h.lifts, fun _ hx =>
    (Hol.const c).smul (h.hol _ hx)⟩
  reg_smul h g := ⟨h.lifts.smul g.lifts, fun _ hx => (h.hol _ hx).smul (g.hol _ hx)⟩
  reg_dif := reg_dif

  bound_width h hw x hx := h x (ext_mono hw hx)
  bound_order h g x hx s hs n hn := h x hx s hs n (hn.trans g)
  bound_mono h g x hx s hs n hn v hv := (h x hx s hs n hn v hv).mono (add_le_add_left g _)
  bound_decay h w0 g x hx s hs n hn v hv :=
    (h x hx s hs n hn v hv).mono (add_le_add_right
      (mul_le_mul_of_nonneg_right (add_le_add_left g _) (nonneg w0 hx hs)) _)
  bound_congr h r w0 e := of_jet fun _ hx _ hs =>
    (via h r hx hs).congr (Filter.eventually_of_mem (ext_mem w0 hx) (fun _ hy => e hy))
  bound_jet := jet
  bound_val h hx hs := by
    simpa using jet h hx hs 0 (Nat.zero_le _) 0 .zero
  bound_of_val h x hx s hs n hn v _ := by
    obtain rfl := Nat.eq_zero_of_le_zero hn
    simpa using h x hx s hs
  bound_zero := of_jet fun _ _ _ _ => .zero
  bound_neg h r := of_jet fun _ hx _ hs => (via h r hx hs).neg
  bound_add h g a b := of_jet fun _ hx _ hs => (via h a hx hs).add (via g b hx hs)
  bound_sub h g a b := of_jet fun _ hx _ hs => (via h a hx hs).sub (via g b hx hs)
  bound_const_smul h q a := of_jet fun _ hx _ hs => by
    rw [add_assoc]
    exact (SafeJet.const q).smul (via h a hx hs)
  bound_smul h g a b := of_jet fun _ hx _ hs => by
    rw [add_mul, add_add_add_comm]
    exact (via h a hx hs).smul (via g b hx hs)
  bound_dif h r v := of_jet fun _ hx _ hs => by
    rw [add_mul, one_mul, ← add_assoc]
    exact (via h r hx hs).dif0 v
  bound_more := more

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.AFI.makeAFTheory

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.AFI
