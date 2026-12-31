module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.API
-- begin internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.API
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum

-- end internal

/-!
# Radiation density

Aggregates the density over patches. For a small low-frequency
variation of the inputs cell, transports its actual-frequency lift
up to quadratic error.

- Density: firm hard-frequency band after aggregation;
  local finiteness; symbol estimates; periodicity; families.
- Transport: each patch transports with the same punctured dynamics
  after restoring scales and damping weights, with subpower losses.
  The result `Pert.actual_error` is for radial integration in the gas identity.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll

open scoped Dominance

open Set Filter
open scoped Topology Accelerate FastAdditive

set_option autoImplicit false

attribute [local instance] Run.curr

-- begin internal

open Gauge

/-! ## Finiteness for aggregate density -/

section
open scoped Price
variable [Trial]

def span := 2*bank^8*spread 1
def Band (ξ : X 3) := len ξ ∈ Icc span⁻¹ span

lemma span_one : 1 ≤ span := by
  unfold span
  price +logs only [one_le_bank, one_le_spread 1]

lemma band_closed : IsClosed {ξ | Band ξ} := isClosed_Icc.preimage continuous_len

/-- Ratio of event radius to the chosen patch's physical length scale. -/
def R (i : ℤ) (x : X 4) := u (atPatch i x)

/-- Evaluate a cylinder symbol in normalized-frequency variables.
`focus` and `pull` unpack `term` from Fields. -/
def focus (i : ℤ) (p : P) : P := (atPatch i p.1, (R i p.1)⁻¹ • p.2)

def pull (i : ℤ) (a : P → ℝ) (p : P) : ℝ :=
  a (focus i p) / R i p.1

def entry (b j : Cell) (i : ℤ) (p : P) :=
  pull i (patchAmp b j i) p ^ 2

lemma density_sum (b j : Cell) (x : X 4) (ξ : X 3) :
    density b j x ξ = ∑' i, entry b j i (x, ξ) := rfl

def dy (i : ℤ) := (2:ℝ)^i

omit [Trial] in
lemma dy_pos (i : ℤ) : 0 < dy i := by unfold dy; positivity

lemma patch_pt (i : ℤ) (x : X 4) :
    atPatch i x = back ((dy i)⁻¹ • x) := by rw [atPatch, DSS.patch, zpow_neg, dy]

lemma patch_pun (i : ℤ) (x : X 4) : pun (atPatch i x) = (dy i)⁻¹ • x := by
  rw [patch_pt, pun_back]

def zoomS (i : ℤ) (x : X 4) := dy i * S (atPatch i x 0)

lemma zoomS_pos (i : ℤ) (x : X 4) : 0 < zoomS i x := mul_pos (dy_pos _) (S_pos _)

lemma R_eq (i : ℤ) (x : X 4) : R i x = len x / zoomS i x := by
  rw [R, u, patch_pun, len_smul, abs_of_pos (inv_pos.mpr (dy_pos i)), zoomS,
    div_mul_eq_div_div, inv_mul_eq_div]

lemma R_pos (i : ℤ) {x : X 4} (hx : x ≠ 0) : 0 < R i x := by
  rw [R_eq]
  exact div_pos (len_pos.mpr hx) (zoomS_pos ..)

variable {k : ℕ∞} {p : P}

lemma patch_smooth (i : ℤ) : ContDiff ℝ (↑k) (atPatch i) :=
  back_smooth.comp (f := fun x => (2:ℝ)^(-i) • x) (by fun_prop)

lemma Ready.range {g : Met} (hg : Ready g) {i : ℤ} (hp : focus i p ∈ Plan.core.track g) :
    Large (atPatch i p.1) ∧ Band p.2 := by
  have h : Region (atPatch i p.1) := hg.region hp
  refine ⟨h.large, ?_⟩
  have s : len ((u (atPatch i p.1))⁻¹ • p.2) ∈ Icc (spread 1)⁻¹ (spread 1) := hg.spread_track hp
  rw [len_smul, abs_of_pos (inv_pos.mpr h.large.u_pos)] at s
  unfold Band span
  constructor <;> price +logs only [h.safe, h.ub, s.1, s.2, one_le_spread 1, one_le_bank]

/-- Uniformly finite sum on each annulus, with frequency control. -/
structure Focused (b j : Cell) : Prop where
  cover : ∀ x y : X 4, len y ∈ Icc (len x/10) (len x*10) →
    ∀ i, Large (atPatch i y) → i ∈ patches x
  reach : ∀ i p, entry b j i p ≠ 0 → Large (atPatch i p.1) ∧ Band p.2

omit [Trial] in
lemma len_eventually {x : X 4} (hx : x ≠ 0) :
    ∀ᶠ y in 𝓝 x, len y ∈ Icc (len x/10) (len x*10) :=
  continuous_len.continuousAt.eventually
    (Icc_mem_nhds (by linarith [len_pos.mpr hx]) (by linarith [len_pos.mpr hx]))

namespace Focused

variable {b j : Cell} (h : Focused b j)
include h

lemma eq {x y : X 4} (hy : len y ∈ Icc (len x/10) (len x*10)) (ξ : X 3) :
    density b j y ξ = ∑ i ∈ patches x, entry b j i (y, ξ) := by
  rw [density_sum]
  exact tsum_eq_sum fun i hi =>
    not_ne_iff.mp fun ne => hi (h.cover x y hy i (h.reach i (y, ξ) ne).1)

lemma locally (hp : p.1 ≠ 0) :
    Function.uncurry (density b j) =ᶠ[𝓝 p] fun q => ∑ i ∈ patches p.1, entry b j i q :=
  (continuousAt_fst.eventually (len_eventually hp)).mono fun q hq => h.eq hq q.2

lemma off (x : X 4) {ξ : X 3} (hξ : ¬Band ξ) : density b j x ξ = 0 := by
  rw [density_sum]
  exact (tsum_congr (fun i => not_ne_iff.mp fun ne => hξ (h.reach i (x, ξ) ne).2)).trans tsum_zero

lemma support (hp : p ∈ tsupport (Function.uncurry (density b j))) : Band p.2 :=
  closure_minimal (s := Function.support (Function.uncurry (density b j)))
    (fun _ hq => not_not.mp fun hi => hq (h.off _ hi))
    (band_closed.preimage continuous_snd) hp

lemma away {i : ℤ}
    (hp : ¬(Large (atPatch i p.1) ∧ Band p.2)) :
    entry b j i =ᶠ[𝓝 p] 0 := by
  have c : IsClosed {p : P | Large (atPatch i p.1) ∧ Band p.2} :=
    (compact_large.isClosed.preimage
      ((patch_smooth (k := 0) i).continuous.comp continuous_fst)).inter
      (band_closed.preimage continuous_snd)
  filter_upwards [c.isOpen_compl.eventually_mem hp] with q hq
  exact not_ne_iff.mp fun ne => hq (h.reach i q ne)

end Focused

lemma entry_sub (b j : Cell) (i : ℤ) (p : P) :
    entry b j i p - entry b 0 i p =
      let b' := patch i b
      let j' := patch i j
      pull i (echo b' j') p * (pull i (total b' j') p + pull i (wave b') p) := by
  simp only [entry, patchAmp_eq, show patch i 0 = 0 from rfl, total_zero]
  simp only [total, pull, Pi.add_apply, add_div]
  ring

lemma periodic_density {b j : Cell}
    (hb : DSS.Per per b.g) (hl : DSS.Per per b.β)
    (hj : DSS.Per per j.g) (hn : DSS.Per per j.β) :
    DSS.Per per (density b j) := by
  have r (i : ℤ) : patchAmp b j (i+per) = patchAmp b j i := by
    simp only [patchAmp, hb.patch_periodic i, hl.patch_periodic i,
      hj.patch_periodic i, hn.patch_periodic i]
  intro x
  funext ξ
  have eq (i : ℤ) : atPatch (i+per) ((2:ℝ)^per • x) = atPatch i x := by
    rw [atPatch, DSS.patch, smul_smul, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
      show -(i+(per:ℤ))+(per:ℤ) = -i by omega]
    rfl
  rw [density, density, ← (Equiv.addRight (per:ℤ)).tsum_eq]
  simp only [Equiv.coe_addRight, term, r, eq]

end

lemma reg1.patch {j : Cell} (hj : reg1 j.g) (i : ℤ) : reg1 (patch i j).g :=
  fun x hx => (hj _ (patch_ne i hx)).comp x (f := fun y => (2:ℝ)^i • y) (by fun_prop)

-- end internal

public theorem density_nonneg [Trial] (b j : Cell) (x : X 4) (ξ : X 3) :
    0 ≤ density b j x ξ := /-impl-/
  tsum_nonneg (fun _ => sq_nonneg _)

public theorem density_zero [Trial] (b j : Cell) (ξ : X 3) : density b j 0 ξ = 0 := /-impl-/ by
  simp [density_sum, entry, pull, R_eq]

/-! ## Density estimates -/

section
open scoped Est
variable [Run] {b j : ℋ Cell} {r : ℋ ℝ}

-- begin internal

lemma Background.focused (hb : Background b) (hj : Ev (reg1 j.g)) : Ev (Focused b j) := by
  have hs : Ev (∀ i, Stage (Roll.patch i b).g (Roll.patch i b).β) :=
    Ev.forall_iff.mpr fun i => (hb.patch i).stage
  evt [mem_patches, hj, hs] with cover hj hs
  refine ⟨cover, fun i p hp => (hs i).ready.range ((hs i).total_support (hj.patch i) ?_)⟩
  refine subset_closure (fun off => hp ?_)
  simp [entry, pull, patchAmp_eq, off]

lemma Low.focused (h : Low b j r) : Ev (Focused b j) := h.bg.focused h.var.reg

lemma span_mag : N.Mag 0 span := by
  have pos : Ev (1 ≤ spread 1) := Ev.all (one_le_spread 1)
  have bd := spread_bd (N.const_bd (1 : ℝ))
  unfold span
  dominance [N_bank]

lemma band_mag {ξ : ℋ (X 3)} (h : Ev (Band ξ)) : N.Mag 0 ξ := by
  obtain ⟨_, _⟩ := Ev.and_iff.mp h
  apply Scale.Mag.of_len
  have pos : Ev (0 ≤ len ξ) := Ev.all (len_nonneg _)
  dominance [span_mag]

omit [Run] in
def shellCost (x : X 4) : Fin 4 ⊕ Fin 3 → ℝ :=
  Sum.elim (fun _ => (len x)⁻¹) (fun _ => 1)

open scoped EstAuto in
lemma Mild.pull_sym {p : ℋ P} {i : ℋ ℤ} {a : ℋ (P → ℝ)}
    (ha : Mild a r) (hp : Ev (Large (atPatch i p.1))) (hξ : N.Mag 0 p.2) :
    N.g.Sym ⊤ (pull i a) p (shellCost p.1) r := by
  have pa : N.g.Sym ⊤ (fun p => atPatch i p.1) p (shellCost p.1) 1 :=
    (atPatch_sym hp).comp (x := p) (f := Prod.fst) Fits.fst_proj
  have fr : N.g.Sym ⊤ Prod.snd p (shellCost p.1) 1 :=
    (unit_id (x := p.2) (by dominance)).comp (x := p) (f := Prod.snd) Fits.snd_proj
  unfold Mild at ha
  unfold pull focus R
  have ne : Ev (u (atPatch i p.1) ≠ 0) := hp.mono fun h => h.u_pos.ne'
  est [u_sym hp, u_mag hp]

lemma Low.zero_var (h : Low b j r) : Low b 0 r :=
  ⟨h.bg, variation_zero _ _, h.bd⟩

lemma Low.entry_sym (h : Low b j r) (i : ℋ ℤ) (p : ℋ P) :
    N.g.Sym ⊤ (entry b j i) p (shellCost p.1) 1 ∧
    N.g.Sym ⊤ (fun p => entry b j i p - entry b 0 i p) p (shellCost p.1) r := by
  by_cases hp : Ev (Large (atPatch i p.1) ∧ Band p.2)
  · obtain ⟨hx, hξb⟩ := Ev.and_iff.mp hp
    have hξ := band_mag hξb
    have s := h.shift i
    have t := s.tot.pull_sym hx hξ
    constructor
    · simpa only [one_pow] using! t.pow 2
    · simp only [entry_sub]
      simpa only [mul_one] using
        (s.ech.pull_sym hx hξ).mul (t.add (s.bg.wav.pull_sym hx hξ))
  have ne := Ev.not_iff.mpr hp
  refine ⟨Sym.zero.congr ?_, Sym.zero.congr ?_⟩
  · evt [h.focused, ne] with f ne
    exact f.away ne
  · evt [h.focused, h.zero_var.focused, ne] with f f₀ ne
    simpa only [sub_self] using! (f.away ne).sub (f₀.away ne)

lemma Low.density_sym (h : Low b j r) {x : ℋ (X 4)} (hx : Ev (x ≠ 0)) (ξ : ℋ (X 3)) :
    N.g.Sym ⊤ (Function.uncurry (density b j)) (x, ξ) (shellCost x) 1 := by
  refine (Sym.hsum_one (Scale.Bd.zero_iff.mp (patches_card x))
    (fun i _ => (h.entry_sym i (x, ξ)).1)).congr ?_
  evt [h.focused, hx] with f hx
  exact f.locally hx

-- end internal

variable (hb : Background b) (hj : Variation j 1 r) (hr : N.Bd 0 r)
include hb hj hr

/-- Aggregate density, unit size at natural spacetime scale. -/
public theorem Background.density_sym {x : ℋ (X 4)} (hx : Ev (x ≠ 0)) (ξ : ℋ (X 3)) :
    N.g.Sym ⊤ (Function.uncurry (density b j)) (x, ξ)
      (Sum.elim (fun _ => (len x)⁻¹) (fun _ => 1)) 1 := /-impl-/
  Low.density_sym ⟨hb, hj, hr⟩ hx ξ

/-- Lipschitz-size difference from the background. -/
public theorem Background.density_sub {x : ℋ (X 4)} (hx : Ev (x ≠ 0)) (ξ : ℋ (X 3)) :
    N.g.Sym ⊤ (Function.uncurry (density b j - density b 0)) (x, ξ)
      (Sum.elim (fun _ => (len x)⁻¹) (fun _ => 1)) r := /-impl-/ by
  have h : Low b j r := ⟨hb, hj, hr⟩
  refine (Sym.hsum_one (f := fun i p => entry b j i p - entry b 0 i p)
    (Scale.Bd.zero_iff.mp (patches_card x)) (fun i _ => (h.entry_sym i (x, ξ)).2)).congr ?_
  evt [h.focused, h.zero_var.focused, hx] with f f₀ hx
  simp only [Finset.sum_sub_distrib]
  exact (f.locally (p := (x, ξ)) hx).sub (f₀.locally hx)

public theorem Background.density_hard :
    Hard (tsupport (Function.uncurry (density b j))) := /-impl-/ by
  have h : Low b j r := ⟨hb, hj, hr⟩
  intro p hp
  apply band_mag
  evt [h.focused, hp] with f hp
  exact f.support hp

/-- Finite-sum formula. The same patch set works on a whole annulus;
see `Focused.locally`. -/
public theorem Background.density_eq :
    Ev (∀ x ξ, density b j x ξ =
      ∑ i ∈ patches x, term (patchAmp b j i) i x ξ) := /-impl-/ by
  have h : Low b j r := ⟨hb, hj, hr⟩
  evt [h.focused] with f
  exact fun x ξ => f.eq (x := x) (by constructor <;> linarith only [len_nonneg x]) ξ

public theorem Background.density_per : Ev (DSS.Per per (density b j)) := /-impl-/ by
  have h : Low b j r := ⟨hb, hj, hr⟩
  evt [h.bg.inputs.per_g, h.bg.inputs.per_β, Inputs.per_g h.var, Inputs.per_β h.var] with b l j n
  exact periodic_density b l j n

end

section
variable [Run] {A : ℋ Type} [∀ [Cur], TopologicalSpace A] [∀ [Cur], Nonempty A]

/-- Family continuity. -/
public theorem JCell.density_family {B J : ℋ (A → Cell)} (h : JCell B)
    (hb : ∀ a : ℋ A, Background (B a)) (hj : JCell J) :
    Family (fun _ => {p | p.1 ≠ 0}) (fun a => Function.uncurry (density (B a) (J a))) := /-impl-/ by
  intro k
  have hf : Ev (∀ a, Focused (B a) (J a)) :=
    Ev.forall_dep.mpr fun a => (hb a).focused (hj.reg.mono fun h => h a)
  have hu : Ev (∀ i a q, Joint k (fun a => patchAmp (B a) (J a) i) a q) := by
    refine Ev.forall_iff.mpr fun i => ?_
    have hp := h.patch i
    have bp := fun a => (hb a).patch i
    evt [hp.amp_family bp k, hp.damp_family bp (hj.patch i) k] with ha hd
    exact fun a q => (ha a q trivial).add (hd a q trivial)
  evt [hf, hu]
  -- On the fixed annulus there is one finite patch set for the whole family.
  intro a p hp
  refine (joint_sum (s := patches p.1) (f := fun i a => entry (B a) (J a) i) ?_).congr ?_
  · intro i _
    unfold entry pull
    simp only [div_eq_mul_inv, sq]
    have px : CAt k (fun q => atPatch i q.1) p :=
      (patch_smooth i).contDiffAt.comp p contDiffAt_fst
    have pun_ne : pun (atPatch i p.1) ≠ 0 := by
      rw [patch_pun]; exact smul_ne_zero (inv_ne_zero (dy_pos i).ne') hp
    have ri := ((u_reg pun_ne).comp p px).inv (R_pos i hp).ne'
    have f : CAt k (focus i) p := px.prodMk (ri.smul contDiffAt_snd)
    have step := ((hu i a _).comp (x := p) (joint_const_param f)).mul (joint_const_param ri)
    exact step.mul step
  filter_upwards [continuousAt_snd.fst.eventually (len_eventually hp)] with x hx
  exact (hf x.1).eq hx _

end

-- begin internal

/-! ## Initial partition -/

lemma entry_initial [Trial] {b j : Cell} {x : X 3} (hx : x ≠ 0) (ξ : X 3) (i : ℤ)
    (h : ∀ p, time p = 0 → patchAmp b j i p =
      launch (DSS.patch i b.β) p + launch (DSS.patch i j.β) p) :
    entry b j i (X.cons 0 x, ξ) =
      DSS.patch (-i) DSS.χ x ^ 2 * ((b.β x ξ + j.β x ξ)*Red.window (len ξ))^2 := by
  let p := focus i (X.cons 0 x, ξ)
  have rn := (R_pos i (show X.cons 0 x ≠ 0 from fun e => hx (by simpa using congrArg X.tail e))).ne'
  have e := patch_pun i (X.cons 0 x)
  have t : time p = 0 := by
    apply q_strictMono.injective
    simpa [time, p, focus, pun, q_zero] using congrFun e 0
  have s : pos p = (dy i)⁻¹ • x := by
    simpa [pos, p, focus, pun] using congrArg X.tail e
  have f : beam p = ξ := smul_inv_smul₀ rn ξ
  have l (β : GasDir) : launch (DSS.patch i β) p =
      R i (X.cons 0 x) * DSS.patch (-i) DSS.χ x * β x ξ * Red.window (len ξ) := by
    rw [launch_eq, s, f, DSS.patch, DSS.patch, zpow_neg, dy, smul_inv_smul₀ (by positivity)]
    rfl
  rw [entry, pull, h p t, l, l, ← mul_pow]
  congr 1
  apply (div_eq_iff rn).mpr
  ring

/-- Summing over patches on the central slice recovers the squared
gas profile, with radial window in normalized variables. -/
lemma Low.initial [Run] {b j : ℋ Cell} {r : ℋ ℝ} (h : Low b j r) :
    Ev (∀ x, x ≠ 0 → ∀ ξ, density b j (X.cons 0 x) ξ =
      ((b.β x ξ + j.β x ξ)*Red.window (len ξ))^2) := by
  have hp : Ev (∀ i p, time p = 0 → patchAmp b j i p =
      launch (DSS.patch i b.β) p + launch (DSS.patch i j.β) p) := by
    refine Ev.forall_iff.mpr fun i => ?_
    have s := h.shift i
    evt [s.bg.initial s.var] with h0
    exact fun p e => congrArg₂ (· + ·) (h0 p e).1 (h0 p e).2
  evt [hp]
  intro x hx ξ
  have eq := fun i => entry_initial hx ξ i (hp i)
  have one : (∑' i : ℤ, DSS.patch (-i) DSS.χ x ^ 2) = 1 :=
    ((Equiv.neg ℤ).tsum_eq (fun i => DSS.patch i DSS.χ x ^ 2)).trans (DSS.sum_patch_χ_sq hx)
  rw [density_sum, tsum_congr eq, tsum_mul_right, one, one_mul]

/-! ## Transporting aggregate density

Actual-frequency lift: on punctured rays with radius `a` and actual
frequency `ξ`, transport the density at frequency `a • ξ`, times
`a²`. Per patch this yields a weight cancelling cylinder damping.
-/

/-- Actual-frequency lift. -/
def actual (D : Br) (p : P) : ℝ :=
  len p.1 ^ 2 * D p.1 (len p.1 • p.2)

/-- Transport without weights, punctured. -/
def windD (g : Met) (f : P → ℝ) (p : P) :=
  fderiv ℝ f p (Red.wind g p.1 p.2)

section
variable [Trial]

/-- Physical scale, on the cylinder side. -/
def boost (i : ℤ) (p : P) := dy i * S (time p)

/-- Actual-frequency density from one patch. -/
def carry (i : ℤ) (a : P → ℝ) (p : P) :=
  let q := into (dy i) p
  (boost i q * a q)^2

lemma into_fst (i : ℤ) (p : P) : (into (dy i) p).1 = atPatch i p.1 :=
  (patch_pt i p.1).symm

lemma boost_into (i : ℤ) (p : P) : boost i (into (dy i) p) = zoomS i p.1 := by
  rw [boost, time, into_fst, zoomS]

variable {p : P}

lemma into_focus (hx : p.1 ≠ 0) (i : ℤ) :
    into (dy i) p = focus i (p.1, len p.1 • p.2) := by
  refine Prod.ext (into_fst ..) ?_
  change boost i (into (dy i) p) • p.2 = (R i p.1)⁻¹ • (len p.1 • p.2)
  rw [boost_into, R_eq, inv_div, smul_smul, div_mul_cancel₀ _ (len_pos.mpr hx).ne']

lemma Focused.carry_eq {b j : Cell} (h : Focused b j) (hx : p.1 ≠ 0) :
    actual (density b j) =ᶠ[𝓝 p]
      fun q => ∑ i ∈ patches p.1, carry i (patchAmp b j i) q := by
  filter_upwards [continuousAt_fst.eventually (len_eventually hx),
    continuousAt_fst.eventually (eventually_ne_nhds hx)] with q hq ne
  rw [actual, h.eq hq, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [carry, boost_into, entry, pull, ← into_focus ne]
  rw [R_eq, div_div_eq_mul_div, ← mul_pow, mul_div_cancel₀ _ (len_pos.mpr ne).ne', mul_comm]

lemma boost_ham (i : ℤ) (g : Met) (p : P) :
    Moves (boost i) p (ham g p) (boost i p) (boost i p * C (time p)) := by
  have t : Moves time p (ham g p) (time p) 1 := (Moves.clm timeL).change rfl (time_ham g p)
  refine (t.deriv ((S_deriv _).const_mul (dy i))).change rfl ?_
  rw [one_smul, boost]; ring

variable {a : P → ℝ} {i : ℤ}

/-- Differentiate actual-frequency term along punctured flow;
the damping term in cylinder transport is exactly compensated by the boost. -/
lemma carry_transport {g : Met} (ht : Temporal (g p.1)) (hg : CAt 1 g p.1) (hp : p.2 ≠ 0)
    (ha : DifferentiableAt ℝ a (into (dy i) p)) :
    let q := into (dy i) p
    Moves (carry i a) p (Red.wind g p.1 p.2) (carry i a p)
      (2 * zoomS i p.1 / c * a q * transport (DSS.patch i g) a q) := by
  intro q
  have m : Moves (into (dy i)) p ((c*boost i q) • Red.wind g p.1 p.2)
      q (ham (DSS.patch i g) q) :=
    ⟨into_diff .., rfl, (map_smul ..).trans (conjugacy_into (dy_pos i) ht hg hp)⟩
  have h := m.trans (((boost_ham i _ q).mul (.of_diff ha)).pow 2)
  refine ⟨h.diff, rfl, mul_left_cancel₀ (mul_pos c_pos (zoomS_pos i p.1)).ne' ?_⟩
  rw [show zoomS i p.1 = boost i q from (boost_into i p).symm, ← smul_eq_mul, ← map_smul]
  refine h.velocity.trans ?_
  field_simp [c_pos.ne']
  unfold transport time
  ring

def defect (b j : Cell) (p : P) (i : ℤ) :=
  let q := into (dy i) p
  2 * zoomS i p.1 / c * patchAmp b j i q *
    transport (DSS.patch i (b.g+j.g)) (patchAmp b j i) q

lemma Focused.error {b j : Cell} (h : Focused b j)
    (hx : p.1 ≠ 0) (hp : p.2 ≠ 0)
    (ht : Temporal ((b.g+j.g) p.1)) (hg : CAt 1 (b.g+j.g) p.1)
    (ha : ∀ i, DifferentiableAt ℝ (patchAmp b j i) (into (dy i) p)) :
    windD (b.g+j.g) (actual (density b j)) p = ∑ i ∈ patches p.1, defect b j p i :=
  ((Moves.sum fun i _ => carry_transport ht hg hp (ha i)).congr (h.carry_eq hx)).velocity

end

section
variable [Run] {b j : ℋ Cell} {r : ℋ ℝ} {e : ℝ} {p : ℋ P}

lemma zoom_cost {x : ℋ (X 4)} {i : ℋ ℤ} (hx : Ev (Large (atPatch i x))) :
    N.g.Dom (zoomS i x) (len x) := by
  have u0 : N.Mag 0 (R i x) := u_mag hx
  have eq : Ev (R i x * zoomS i x = len x) := by
    evt []
    rw [R_eq, div_mul_cancel₀ _ (zoomS_pos ..).ne']
  dominance

lemma Pert.defect_bd (pt : Pert b j r e) (p : ℋ P) (i : ℋ ℤ) :
    N.g.Dom (defect b j p i) (len p.1 * r^2) := by
  let q : ℋ P := into (dy i) p
  let b' : ℋ Cell := patch i b
  let j' : ℋ Cell := patch i j
  have s : Pert b' j' r e := pt.shift i
  change N.g.Dom (2*zoomS i p.1/c*total b' j' q*
    transport (b'.g+j'.g) (total b' j') q) (len p.1*r^2)
  by_cases hq : Ev (total b' j' q = 0)
  · dominance
  have h : Ev (q ∈ Plan.core.track b'.g) := by
    evt [Ev.not_iff.mpr hq, s.toLow.support] with ne sup
    exact sup (subset_closure ne)
  have pl := s.bg.climate.core
  have large := pl.large h
  have hz := zoom_cost (i := i) (x := p.1) (by evt [large]; rwa [← into_fst i p])
  have err : N.g.Dom (transport (b'.g + j'.g) (total b' j') q) (r^2) :=
    (s.bg.perturb_transport s.var s.mag s.neg large (pl.hard q h)).val
  dominance only [err, (s.toLow.tot q).val, hz, c_mag]

/-- Gain the event radius in transport (compare `actual`, quadratic in radius). -/
lemma Pert.actual_error (pt : Pert b j r e) (hx : Ev (p.1 ≠ 0)) (hp : Ev (p.2 ≠ 0)) :
    N.g.Dom (windD (b.g+j.g) (actual (density b j)) p) (len p.1 * r^2) := by
  refine ((Dom.hsum_card (s := patches p.1) (f := defect b j p)
    (fun i _ => pt.defect_bd p i)).trans (by dominance [patches_card p.1])).congr ?_
  have ha : Ev (∀ i, ∀ q, DifferentiableAt ℝ (patchAmp b j i) q) :=
    Ev.forall_iff.mpr fun i => (pt.shift i).toLow.tot.reg
  evt [hx, hp, pt.toLow.focused, pt.temporal, pt.regular, ha] with hx hp h ht hg ha
  exact (h.error hx hp (ht _ hx) (hg _ hx) (fun i => ha i _)).symm

end

-- end internal

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll
