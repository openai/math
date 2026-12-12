module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Bank
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Construct.Spec
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.EndpointStable
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.RigidSupport
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Wall
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Tactic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.SpectralAlgebra
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.CircuitMap
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Width

/-!
# Packet structure of a high seed

Extraction from the last fork. See "Geometry of the last multiplication".
-/

noncomputable section

/-! ## Numerical clock geometry -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ} (p : Params q)

/-- Scale for the seed slope bounds. -/
def seedM := p.B ^ 210

theorem seedM_lower : 1000 * (q : ℝ) ≤ p.seedM := by
  pulse_bound p unfold [seedM]

theorem seedM_le : p.seedM ≤ p.B ^ 2000 := by
  pulse_bound p unfold [seedM]

theorem seedM_pow_le : p.seedM ^ 10 ≤ p.W := by
  pulse_bound p unfold [seedM]

theorem ratio {u v a : ℝ} (hg : p.g ≤ v - u)
    (h : |(v - a) / (v - u) - 1 / q| ≤ 2 * p.chi) :
    (a - u) / (v - u) ∈ Set.Icc (1 - 2 / (q : ℝ)) (1 - 1 / (2 * q)) := by
  have hsum : (a - u) / (v - u) = 1 - (v - a) / (v - u) := by
    field_simp [(p.g_pos.trans_le hg).ne']
    ring
  rw [hsum]
  rw [abs_le] at h
  rw [Set.mem_Icc]
  pulse_bound p [h]

variable {p}

namespace Bin

/-- Clock slope interval of a regular bin. -/
def reg.clockSector {i : p.Bin} (hi : i.reg) : ClockSector where
  lo := i.lo
  hi := i.hi
  sep := hi.lo_lt_hi

theorem reg.clockSector_iff {i : p.Bin} (hi : i.reg) {P : Plane} :
    hi.clockSector.interior P ↔ P ∈ i.sector :=
  hi.sector_iff.symm

theorem reg.seedBound {i : p.Bin} (hi : i.reg) :
    hi.clockSector.MBound p.seedM := by
  have hU : p.U ≤ p.seedM := by pulse_bound p unfold [seedM]
  exact ⟨(neg_le_neg hU).trans hi.neg_U_le_lo, hi.hi_le_U.trans hU⟩

/-- A retained triple gives a clock triple. -/
theorem Retain.toClock {x y w : p.Bin} (h : x.Retain y w p.k) (hk : p.k = q) :
    ClockTriple q p.seedM h.regX.clockSector h.regY.clockSector h.regW.clockSector := by
  have hx : x.hi ∈ x.I := ⟨h.regX.lo_lt_hi.le, le_rfl⟩
  have hy : y.lo ∈ y.I := ⟨le_rfl, h.regY.lo_lt_hi.le⟩
  have hg : p.g ≤ y.lo - x.hi := gap h.1 h.2.1 hx hy
  have hlen : p.mesh ≤ (y.lo - x.hi) / (q : ℝ) ^ 2 := by
    pulse_bound p [hg, p.mesh_le]
  refine ⟨h.regX.seedBound, h.regY.seedBound, h.regW.seedBound, ?_,
    h.regX.length.le.trans hlen, h.regY.length.le.trans hlen, fun a ha ↦ ?_⟩
  · apply le_trans _ hg
    pulse_bound p unfold [seedM]
  · have hr := h.stable hx hy ha
    rw [hk] at hr
    exact ratio p hg hr

end Bin

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

/-! ## Packet certificates -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K] {q m n C : ℕ} {p : Params q}
variable {E : Type} {V : View Plane E}

namespace Extract

/-- First factors: at most two per sector (one per branch). -/
abbrev Keys (p : Params q) := Bool × {i : p.Bin // i.reg}

/-- Slope sector for a key. -/
noncomputable def sector (a : Keys p) : ClockSector :=
  a.2.2.clockSector

theorem overlap (P : Plane) :
    Nat.card {a : Keys p // (sector a).interior P} ≤ 2 := by
  let f (a : {a : Keys p // (sector a).interior P}) := a.val.1
  have inj : Function.Injective f := by
    rintro ⟨⟨b, i, hi⟩, hiP⟩ ⟨⟨c, j, hj⟩, hjP⟩ h
    refine Subtype.ext (Prod.ext h (Subtype.ext ?_))
    exact Params.Bin.eq_of_sector (hi.clockSector_iff.mp hiP) (hj.clockSector_iff.mp hjP)
  simpa using Nat.card_le_card_of_injective f inj

/-- Output packets: one per retained triple, per branch. -/
abbrev Triples (p : Params q) :=
  {t : p.Bin × p.Bin × p.Bin // t.1.Retain t.2.1 t.2.2 p.k}

open scoped Classical in
theorem card_le (hsize : p.B ^ 2000 ≤ (m : ℝ) ^ C) :
    Fintype.card (Keys p) ≤ m ^ C ∧ Fintype.card (Bool × Triples p) ≤ m ^ C := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool]
  constructor
  · apply le_trans (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _))
    pulse_bound p [hsize, p.card_bin_le]
  · apply le_trans (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _))
    rw [Fintype.card_prod, Fintype.card_prod]
    pulse_bound p [hsize, p.card_bin_le]

variable {walls : Walls p}

/-- Seed wall bound from the pulse wall bound. -/
theorem wall (walls : Walls p) {i : p.Bin} (hi : i.reg)
    (P : Plane) (hp : ¬ hi.clockSector.interior P) :
    p.seedM ^ 10 * ‖P‖ ≤ (walls.poly i).support P :=
  (mul_le_mul_of_nonneg_right p.seedM_pow_le (norm_nonneg _)).trans
    (walls.wall i P (hp <| hi.clockSector_iff.mpr ·))

section Projection

open Filter

variable {k : Type} [Field k] {A : SpectralAlgebra k m} {t : CoreTest K A E} {P : Momentum}

/-- In the horizontal strip, a packet passes if rigidly outside its sector. -/
theorem pass (ht : t.Available V)
    {i : p.Bin} {z : E → 𝓞 K} (hz : V.center.HoldsOn (walls.poly i) z)
    (hh : P.ClockHoriz)
    (hout : ∀ᶠ r in P.rigid, r ∉ i.sector) :
    A.Pass m (t.eval z) P := by
  intro hp
  obtain ⟨r, hsup, hr, hr'⟩ :=
    ((ht.eventually_support_le hz hp).and
      ((Momentum.stable_clockHoriz.eventually hh).and hout)).exists
  have heta : p.eta ≤ 0.9 := by pulse_bound p
  exact hr' <| (walls.wall i).sector
    (heta.trans (Momentum.clockHoriz_of.mp hr).1)
    (hsup.trans (by pulse_bound p))

/-- In particular, packet localization. -/
theorem localize (ht : t.Available V)
    {i : p.Bin} {z : E → 𝓞 K} (hz : V.center.HoldsOn (walls.poly i) z)
    (hi : i.reg) (hh : P.ClockHoriz)
    (hp : ¬ hi.clockSector.Endpoint P) :
    A.Pass m (t.eval z) P := by
  apply pass ht hz hh
  filter_upwards [Momentum.stable_clockHoriz.eventually hh,
    hi.clockSector.stable_endpoint.not.eventually hp] with r hr hr' hr''
  exact hr' (ClockSector.endpoint_of.mpr
    ⟨Momentum.clockHoriz_of.mp hr, hi.clockSector_iff.mpr hr''⟩)

/-- Projected product rule, for any such splitting. -/
theorem agree (ht : t.Available V)
    {z : p.Bin → Sig n E (𝓞 K)} {x y : Sig n E (𝓞 K)}
    (hs : ∑ i, z i = x * y) (hz : ∀ i, Held V (walls.poly i) (z i))
    {i : p.Bin} (hi : i.reg)
    (j : Fin n) (hp : hi.clockSector.Endpoint P) :
    A.Pass m (t.eval (z i j - x j * y j)) P := by
  classical
  have he : z i j - x j * y j = -(∑ l ∈ Finset.univ.erase i, z l j) := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), neg_sub, ← Finset.sum_apply, hs]
    rfl
  rw [he, map_neg, map_sum]
  refine SpectralAlgebra.Pass.neg (A.pass_sum (fun l hl ↦ pass ht (hz l j) hp.1 ?_))
  filter_upwards [hi.clockSector.stable_endpoint.eventually hp] with r hr hr'
  exact (Finset.mem_erase.mp hl).1 (Params.Bin.eq_of_sector hr'
    (hi.clockSector_iff.mp (ClockSector.endpoint_of.mp hr).2))

end Projection

open scoped Classical in
/-- Write the output as a sum over triples. -/
theorem out_eq {R : Type} [CommRing R] (g : Branch p n E R) :
    g.out p.k = ∑ a : Triples p, g.w a.val.1 a.val.2.1 a.val.2.2 := by
  let s : Finset (p.Bin × p.Bin × p.Bin) := {a | a.1.Retain a.2.1 a.2.2 p.k}
  refine Eq.trans ?_ (Finset.sum_subtype s (by simp [s]) (fun a ↦ g.w a.1 a.2.1 a.2.2))
  simp only [s, Branch.out, retained, Finset.sum_filter, Fintype.sum_prod_type]

/-- Extraction given packets meeting the splitting conditions.
Here `b : Bool` is the branch. We suppose any minus signs have already
been absorbed into `y` and `w`. -/
theorem of_packets
    (hk : p.k = q) (hsize : p.B ^ 2000 ≤ (m : ℝ) ^ C)
    (walls : Walls p)
    (g : Bool → Branch p n E (𝓞 K))
    (π : Bool → E → Equiv.Perm (Fin n))
    (hx : ∀ b i, Held V (walls.poly i) ((g b).x i))
    (hy : ∀ b i, Held V (walls.poly i) ((g b).y i))
    (hw : ∀ b i i' i'', Held V (walls.poly i'') ((g b).w i i' i''))
    (hπ : ∀ b, V.center.HoldsOn p.S (π b))
    (hs : ∀ b i i', ∑ i'', (g b).w i i' i'' = (g b).x i * (g b).y i')
    (width_x : ∀ b i j e, WidthLE ((g b).x i j e) (Real.log m ^ C))
    (width_y : ∀ b i j e, WidthLE ((g b).y i j e) (Real.log m ^ C))
    {o : Sig n E (𝓞 K)}
    (heq : o = ∑ b, scramble (π b) ((g b).out p.k)) :
    ∃ bank : SeedBank K n E, bank.Raw q m C V o := by
  classical
  let bank : SeedBank K n E := {
    M := p.seedM
    X := Keys p
    W := Bool × Triples p
    key a := (a.1, ⟨a.2.val.1, a.2.prop.regX⟩)
    Ix := sector
    Iy a := a.2.prop.regY.clockSector
    Iw a := a.2.prop.regW.clockSector
    Ux a := walls.poly a.2.val
    Uy a := walls.poly a.2.val.2.1
    x a := (g a.1).x a.2.val
    y a := (g a.1).y a.2.val.2.1
    w a := (g a.1).w a.2.val.1 a.2.val.2.1 a.2.val.2.2
    perm a := π a.1 }
  refine ⟨bank, {
    M_lower := p.seedM_lower
    M_upper := p.seedM_le.trans hsize
    card_X := (card_le hsize).1
    card_W := (card_le hsize).2
    sectors a := a.2.prop.toClock hk
    ix_bound a := a.2.prop.seedBound
    overlap := overlap
    width_x a := width_x _ _
    width_y a := width_y _ _
    holds_x a := hx _ _
    holds_y a := hy _ _
    x_wall a := wall walls a.2.prop
    y_wall a := wall walls a.2.prop.regY
    perm_pos a := hπ _ _ p.smul_axis_mem_S
    perm_neg a := hπ _ _ p.neg_smul_axis_mem_S
    eq := ?_
    agree t ht a j P hp :=
      agree ht (hs _ _ _) (hw _ _ _) a.2.prop.regW j hp
    localize t ht a j P hh hp :=
      localize ht (hw _ _ _ _ j) a.2.prop.regW hh hp }⟩
  rw [heq]
  dsimp only [bank]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b _ ↦ ?_)
  rw [out_eq]
  funext j e
  simp only [scramble_apply, Finset.sum_apply]

variable {R : Type} [CommRing R]

/-- Fold a minus sign into a branch. -/
def flipY (g : Branch p n E R) : Branch p n E R where
  x := g.x
  y i := -g.y i
  w i j l := -g.w i j l

theorem flipY_out (g : Branch p n E R) :
    (flipY g).out p.k = -g.out p.k := by
  simp [flipY, Branch.out, Finset.sum_neg_distrib]

end Extract

open Extract

/-- There is a raw seed bank for the leading output of the last multiplication. -/
public theorem Fork.Final.seed
    {s : Setup p V n (𝓞 K × 𝓞 K)} {f : Fork p n E (𝓞 K × 𝓞 K)} (hf : f.Final s)
    {H : ℝ} (hfst : BranchNarrow f.fst H) (hsnd : BranchNarrow f.snd H)
    (hwidth : H ≤ Real.log m ^ C) (hk : p.k = q) (hsize : p.B ^ 2000 ≤ (m : ℝ) ^ C) :
    ∃ bank : SeedBank K n E, bank.Raw q m C V (lead (f.raw s.ctrl p.k)) := by
  let φ := RingHom.fst (𝓞 K) (𝓞 K)
  let F := f.map φ
  rw [show lead = sigMap φ from rfl, ← Fork.map_raw]
  obtain ⟨_, _, _, _, hv⟩ := hf.map φ (V' := V) le_rfl
  -- True = permuted branch, false = subtracted branch.
  let g : Bool → Branch p n E (𝓞 K) := fun b ↦ cond b F.fst (flipY F.snd)
  refine of_packets hk hsize s.walls g (fun b ↦ cond b s.ctrl 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (_|_) i
    · exact (hv.snd.held_x i).mono le_sup_right
    · exact (hv.fst.held_x i).mono le_sup_right
  · rintro (_|_) i
    · exact ((hv.snd.held_y i).mono le_sup_right).postcomp (-·)
    · exact (hv.fst.held_y i).mono le_sup_right
  · rintro (_|_) i j l
    · exact ((hv.snd.held_w i j l).mono le_sup_right).postcomp (-·)
    · exact (hv.fst.held_w i j l).mono le_sup_right
  · rintro (_|_)
    · exact fun z _ ↦ V.center.holds_const z 1
    · exact s.hctrl
  · rintro (_|_) i j
    · change ∑ l, -(f.map φ).snd.w i j l = _ * -_
      rw [Finset.sum_neg_distrib, hv.snd.sum_w, mul_neg]
      rfl
    · exact hv.fst.sum_w _ _
  · rintro (_|_) i j e
    · exact (hsnd.1 i j e).1.mono hwidth
    · exact (hfst.1 i j e).1.mono hwidth
  · rintro (_|_) i j e
    · exact (hsnd.2 i j e).1.neg.mono hwidth
    · exact (hfst.2 i j e).1.mono hwidth
  · rw [Fintype.sum_bool, Fork.raw, sub_eq_add_neg]
    exact congrArg (_ + ·) (flipY_out F.snd).symm

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
