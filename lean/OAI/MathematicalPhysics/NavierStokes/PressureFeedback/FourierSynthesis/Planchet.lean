module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FourierSynthesis.Basis
public import OAI.Analysis.AsymptoticField.MultiPCF
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.View
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FourierSynthesis.Machine
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Root
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Lens

/-!
# Mint's real-linear launch machine (Paper III)

Including its palette, packet cubes, carrier alignment and readout.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Planchet

The raw target cube map. Spectrum uses only the angle indices.
Each room and full multi-frequency uses two real slots; coefficients
scale down on the probe. To respect conjugation for every real input,
we symmetrize the target directly.
-/

namespace PressureFeedback.FourierSynthesis

open Analysis.AsymptoticField VortexLayer LayerGeneration StableCascade
open scoped FastNormed FastVector FastCol

/-!
### Slot allocation

Two consecutive real slots per complex number; addresses will be
restricted to fit. Room flag (`true`: B) plus a single integer, which
will enumerate the entire spectral box.
-/

namespace Memory

abbrev Box (l : ℕ) := Fin l → ℝ
abbrev Addr := ℤ × Bool

def loc (q : Addr) (b : Bool) : ℤ := 4 * q.1 + (if q.2 then 2 else 0) + (if b then 1 else 0)

def send (l : ℕ) (q : Addr) : ℂ →ₗ[ℝ] Box l where
  toFun c j :=
    if j.val = loc q false then c.re
    else if j.val = loc q true then c.im else 0
  map_add' := by
    intro c d
    funext j
    dsimp
    split_ifs <;> simp
  map_smul' := by
    intro c d
    funext j
    simp only [RingHom.id_apply, Pi.smul_apply]
    split_ifs <;> simp

def get (l : ℕ) (k : ℤ) : Box l →ₗ[ℝ] ℝ :=
  if h : k.toNat < l then LinearMap.proj ⟨k.toNat, h⟩ else 0

def grab (l : ℕ) (q : Addr) : Box l →ₗ[ℝ] ℂ where
  toFun z := ⟨get l (loc q false) z, get l (loc q true) z⟩
  map_add' := by intros; apply Complex.ext <;> simp
  map_smul' := by intros; apply Complex.ext <;> simp

lemma loc_inj (q r : Addr) (a b : Bool) :
    loc q a = loc r b ↔ q = r ∧ a = b := by
  rcases q with ⟨m, x⟩
  rcases r with ⟨n, y⟩
  cases a <;> cases b <;> cases x <;> cases y <;> simp [loc] <;> omega

lemma norm_send (l : ℕ) (q : Addr) (c : ℂ) : ‖send l q c‖ ≤ ‖c‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  simp only [send, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs
  · exact Complex.abs_re_le_norm _
  · exact Complex.abs_im_le_norm _
  · simp

lemma norm_get {l : ℕ} (k : ℤ) (z : Box l) : |get l k z| ≤ ‖z‖ := by
  unfold get
  split
  · exact norm_le_pi_norm z _
  · simp

lemma norm_grab {l : ℕ} (q : Addr) (z : Box l) : ‖grab l q z‖ ≤ 2 * ‖z‖ := by
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (norm_get _ _) (norm_get _ _))

lemma grab_send {l : ℕ} {q : Addr} (lo : 0 ≤ q.1) (hi : 4 * q.1 + 4 ≤ l)
    (r : Addr) (c : ℂ) :
    grab l q (send l r c) = if q = r then c else 0 := by
  have h (a : Bool) : get l (loc q a) (send l r c) =
      if q = r then if a then c.im else c.re else 0 := by
    have loc_range : 0 ≤ loc q a ∧ loc q a < l := by unfold loc; split_ifs <;> omega
    rw [get, dite_eq_left (by omega)]
    simp only [LinearMap.proj_apply, send, LinearMap.coe_mk, AddHom.coe_mk,
      Int.toNat_of_nonneg loc_range.1, loc_inj]
    cases a <;> simp
  simp only [grab, LinearMap.coe_mk, AddHom.coe_mk, h]
  split <;> rfl

end Memory

open Memory

/-- Space for mint dials. For IV's layout (`Solo`) this follows
from its dyadic sizing. For III alone (`Exact`), it is the only
dimension constraint needed here, so the width table can instead
be chosen without restricting the scale. -/
class Seats [p : Params] [Scale] [Width] : Prop where
  slots : Ev i, scalePower (p.B 905) i ≤ (Width.table i).z

theorem seatsStep : WStep (Width.Sized) (: Seats) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  constructor
  filter_upwards [Width.Sized.pins, Scale.huge 1] with i hi hi'
  exact (Real.rpow_le_rpow_of_exponent_le hi'
    (show p.B 905 ≤ p.B 906 by separate)).trans_eq hi.z.symm

theorem independentWidth : WStep () (Width Seats : Width.Poly) := by
  filter_upwards with p
  intro _
  let w : Width := ⟨fun i => {
    d := 0
    j := 1
    u := 1
    y := 1
    z := ⌈scalePower (p.B 905) i⌉₊ + 1
    K := 1
    R := 1
    bitsRaw := fun _ => 0
    bitsGR := 0
    masks := 1
  }⟩
  exact ⟨w, ⟨Filter.Eventually.of_forall fun _ =>
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right ..))⟩,
    PolyGrowth.const (Nat.cast (R := ℝ) 1), PolyGrowth.const (Nat.cast (R := ℝ) 1)⟩

section
variable [p : Params] [Scale]

/-!
### Target cube

Enumerate all space-angle modes jointly by one integer address.
Space indices also arbitrary integers; the spatial frequency `v` is
normalized by period. The angle indices `t` give the split carrier.
Only some modes will be active in the cube: `Use` below.
-/

def radius : 𝓡 := cceil (cpowN (p.B 855.9))
abbrev digit (k : 𝓡) : Ax → 𝓡 := MultiPCF.encode radius k

lemma radius_mem : radius ∈ cInt := cceil_mem _
lemma radius_nonneg : 0 ≤ radius := (cpowN_pos _).le.trans (le_cceil _)

lemma ni_digit : NearlyInternalOn digit (cInt : Set 𝓡) :=
  MultiPCF.ni_encode radius_mem radius_nonneg

def tag (i : ℕ) (k : ℤ) (j : Ax) : ℤ := ⌊ni_digit.choose i k j + 1 / 2⌋

section
variable [Cache] [Width] [Premiere] [Ticket] (i : ℕ)

def top : ℤ := ⌊fee 856.1 i⌋

abbrev run := (Premiere.program i).T.per

abbrev weight (i : ℕ) := fee 900 i ^ (0.5 : ℝ)

def places : Finset Addr := (Finset.Icc 0 (top i)) ×ˢ Finset.univ

def t (q : Addr) (j : Plane) := tag i q.1 (.inr j)

abbrev length (j : Fin 3) : ℝ :=
  if j = 2 then run i else scalePower (0.50001 * p.B 800) i

def v (q : Addr) (j : Fin 3) : ℝ := tag i q.1 (.inl j) / length i j

structure Use (q : Addr) : Prop where
  admit : Admit i (t i q)
  quiet : q.2 = true → t i q = 0
  rate (j) : |v i q j| ≤ FourierSynthesis.rate i j

def carrier (q : Addr) := freq i (t i q)

def scale (q : Addr) : ℝ :=
  if t i q 18 = 0 then fee 857 i else fee 857 i / weight i

/-- Sending the actual coefficient to slots includes the reverse scaling. -/
def load (q : Addr) : ℂ →ₗ[ℝ] Box (zlen i) := (scale i q)⁻¹ • send (zlen i) q

open Classical in
def atom (q : Addr) : ℂ →ₗ[ℝ] Target where
  toFun c a x := if Use i q ∧ a = carrier i q then c * basis (Ticket.raw i) q.2 (v i q) x else 0
  map_add' := by
    intro c d
    funext a x
    simp only [Pi.add_apply, add_mul]
    split <;> simp
  map_smul' := by
    intro r c
    funext a x
    simp only [Pi.smul_apply, RingHom.id_apply, smul_mul_assoc]
    split <;> simp

def sym : Target →ₗ[ℝ] Target where
  toFun T a x := 2⁻¹ * (T a x + star (T (-a) x))
  map_add' := by
    intro T U
    funext a x
    simp only [Pi.add_apply, star_add]
    ring
  map_smul' := by
    intro r T
    funext a x
    simp only [Pi.smul_apply, RingHom.id_apply, star_smul, star_trivial]
    simp only [Complex.real_smul]
    ring

/-- The launch machine. Each active address prints its basis wave,
scaled to fit the launch bounds; with a discount on probe-dependent
carriers (a higher price to load). Sum and impose real symmetry. -/
def panel : Box (zlen i) →ₗ[ℝ] Target :=
  sym.comp (∑ q ∈ places i, (atom i q).comp (scale i q • grab (zlen i) q))

/-- Value of the resulting potential (including carrier oscillations). -/
def read (x : R3) : Box (zlen i) →ₗ[ℝ] ℝ where
  toFun z := profile (spectrum i) (panel i z) x
  map_add' := by intros; simp [profile_add]
  map_smul' := by intros; simp [profile_smul]

/-! ### Estimates and verification on representatives -/

structure OK : Prop extends Clear i where
  κ : (Cache.p i).κ = fee 800 i
  Λ : (Cache.p i).Λ = fee 900 i
  reserve : (Cache.p i).tierBudget 150000 = fee 795 i
  P : (Cache.p i).P = fee 860 i
  mixed : (Cache.p i).mixed = fee 902 i
  cycles : run i ≠ 0
  wide : 100000 ≤ Ticket.raw i
  rooms (y : R3) : |y 1| ≤ Ticket.raw i →
    (|y 0| ≤ Ticket.raw i → y ∈ (Premiere.program i).A) ∧
    (|y 0 - 4 * Ticket.raw i| ≤ Ticket.raw i → y ∈ (Premiere.program i).B)
  slots : fee 905 i ≤ zlen i

def denom (a : ℝ) : ℝ := weight i ^ ((spectrum i).probe a).natAbs

structure Candidate (T : Target) (C : ℝ) : Prop where
  pair {a} : a ∈ (spectrum i).base → PairJet i (T a) (C / denom i a)
  per {a} : a ∈ (spectrum i).base → Function.Periodic (T a) (run i • ez)
  support {a} : a ∈ (spectrum i).base → ∀ x, T a x ≠ 0 →
    x ∈ (Premiere.program i).A ∨ (a = 0 ∧ x ∈ (Premiere.program i).B)

end

variable {i : ℕ}

section
variable [Premiere]

lemma Candidate.zero : Candidate i 0 0 where
  pair _ := by rw [zero_div]; exact PairJet.zero
  per _ _ := rfl
  support _ _ hx := (hx rfl).elim

lemma Candidate.add {T U : Target} {C D : ℝ} (h : Candidate i T C) (g : Candidate i U D) :
    Candidate i (T + U) (C + D) where
  pair ha := by rw [add_div]; exact (h.pair ha).add (g.pair ha)
  per ha := (h.per ha).add (g.per ha)
  support {a} ha x hx := by
    by_cases e : T a x = 0
    · exact g.support ha x (by simpa only [Pi.add_apply, e, zero_add] using hx)
    · exact h.support ha x e

lemma Candidate.sum {t : Addr → Target} {C : ℝ} (ht : ∀ q, Candidate i (t q) C)
    (s : Finset Addr) :
    Candidate i (∑ q ∈ s, t q) (s.card * C) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact .zero
  | insert q s h ih =>
    rw [Finset.sum_insert h, Finset.card_insert_of_notMem h, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm _ C]
    exact (ht q).add ih

end

lemma scale_pos (i : ℕ) (q : Addr) : 0 < scale i q := by
  unfold scale
  split
  · exact scalePower_pos ..
  · exact div_pos (scalePower_pos ..) (Real.rpow_pos_of_pos (scalePower_pos ..) _)

lemma one_le_denom [Separated p] (i : ℕ) [Funded i] (a : ℝ) : 1 ≤ denom i a :=
  one_le_pow₀ (by bank [])

lemma norm_load [Width] (i : ℕ) (q : Addr) (c : ℂ) :
    ‖load i q c‖ ≤ (scale i q)⁻¹ * ‖c‖ := by
  rw [load, LinearMap.smul_apply, norm_smul, norm_inv, Real.norm_of_nonneg (scale_pos i q).le]
  exact mul_le_mul_of_nonneg_left (norm_send ..) (inv_nonneg.mpr (scale_pos i q).le)

lemma OK.count [Separated p] [Funded i] : ((places i).card : ℝ) ≤ fee 857 i := by
  simp only [places, Finset.card_product, Finset.card_univ, Fintype.card_bool, Nat.cast_mul,
    Nat.cast_ofNat]
  have he : ((Finset.Icc 0 (top i)).card : ℝ) = (top i) + 1 - 0 := by
    have hp : 0 ≤ top i := Int.floor_nonneg.mpr (by bank [])
    exact_mod_cast Int.card_Icc_of_le 0 (top i) (by omega)
  rw [he, sub_zero]
  bank [show (top i : ℝ) ≤ _ from Int.floor_le _]

namespace OK
variable [Cache] [Width] [Premiere] [Ticket]
variable (h : OK i)
include h

lemma rows : ((Cache.p i).rows : ℝ) ≤ fee 795 i + 1 := by
  rw [TierBudgets.rows, h.reserve]
  exact (Nat.ceil_lt_add_one (scalePower_pos _ _).le).le

lemma rows_one : 1 ≤ (Cache.p i).rows := by
  rw [TierBudgets.rows, h.reserve]
  exact Nat.ceil_pos.mpr (scalePower_pos ..)

variable [sep : Separated p] [fund : Funded i]
include sep fund

lemma palette : LayerGeneration.Palette (Cache.p i) (spectrum i) := by
  rw [LayerGeneration.Palette, h.κ, h.P]
  exact h.toClear.carrierOK h.rows

lemma grab {q : Addr} (hq : q ∈ places i) (r : Addr) (c : ℂ) :
    Memory.grab (zlen i) q (send (zlen i) r c) = if q = r then c else 0 := by
  rw [places, Finset.mem_product, Finset.mem_Icc] at hq
  apply grab_send hq.1.1
  have hi : (q.1 : ℝ) ≤ (top i) := by exact_mod_cast hq.1.2
  exact_mod_cast show 4 * (q.1 : ℝ) + 4 ≤ zlen i by bank [hi.trans (Int.floor_le _), h.slots]

lemma atom_candidate {z : Box (zlen i)} (hz : ‖z‖ ≤ fee 857 i) (q : Addr) :
    Candidate i (atom i q (scale i q • Memory.grab (zlen i) q z)) (fee 858 i) where
  pair {a} ha := by
    simp only [atom, LinearMap.coe_mk, AddHom.coe_mk]
    classical
    by_cases ok : Use i q ∧ a = carrier i q
    · simp only [ite_eq_left ok]
      apply ((basis_pair h.wide q.2 ok.1.rate).scale _).weaken
      rw [norm_smul, Real.norm_of_nonneg (scale_pos i q).le]
      have probe : (spectrum i).probe a = t i q 18 :=
        ok.2 ▸ h.toClear.probe_freq ok.1.admit.robust
      rw [denom, scale, ← probe]
      split
      · next e =>
          rw [e, Int.natAbs_zero, pow_zero]
          bank [norm_grab q z, hz]
      · have hu := h.palette.probe_base ha
        have : ((spectrum i).probe a).natAbs = 1 := by rw [abs_le] at hu; omega
        rw [this, pow_one]
        bank [norm_grab q z, hz]
    · simp only [ite_eq_right ok]
      exact PairJet.zero.weaken (by bank [one_le_denom i a])
  per {a} _ x := by
    have pk : v i q 2 * run i = tag i q.1 (.inl 2) := by
      rw [v, length, ite_eq_left rfl, div_mul_cancel₀ _ h.cycles]
    simp only [atom, LinearMap.coe_mk, AddHom.coe_mk, basis_periodic (Ticket.raw i) q.2 _ pk x]
  support {a} ha x hx := by
    simp only [atom, LinearMap.coe_mk, AddHom.coe_mk] at hx
    split at hx
    swap; · exact (hx rfl).elim
    rename_i ok
    have hm : mask (Ticket.raw i) q.2 x ≠ 0 := fun he => hx (by simp [basis, he])
    obtain ⟨h₀, h₁⟩ := mask_room (lt_of_lt_of_le (by norm_num) h.wide) hm
    by_cases quiet : q.2 = true
    · right
      constructor
      · rw [ok.2, carrier, ok.1.quiet quiet]
        simp [freq]
      · exact (h.rooms x h₁).2 (by simpa [center, quiet] using h₀)
    · exact .inl ((h.rooms x h₁).1 (by simpa [center, quiet] using h₀))

lemma sym_candidate {T : Target} {C : ℝ} (ht : Candidate i T C) :
    Candidate i (sym T) C where
  pair {a} ha := by
    have hd : denom i (-a) = denom i a := by
      rw [denom, denom, h.palette.probe_neg (h.palette.base_sub h.rows_one ha),
        Int.natAbs_neg]
    apply (((ht.pair ha).add (ht.pair (h.palette.neg_mem ha)).conj).scale 2⁻¹).weaken
    rw [hd, norm_inv, Complex.norm_ofNat]
    exact le_of_eq (by ring)
  per ha x := by
    simp only [sym, LinearMap.coe_mk, AddHom.coe_mk, ht.per ha x, ht.per (h.palette.neg_mem ha) x]
  support {a} ha x hx := by
    by_cases e : T a x = 0
    · have hn : T (-a) x ≠ 0 := fun he => hx (by simp [sym, e, he])
      simpa using ht.support (h.palette.neg_mem ha) x hn
    · exact ht.support ha x e

lemma panel_candidate {z : Box (zlen i)} (hz : ‖z‖ ≤ fee 857 i) :
    Candidate i (panel i z) (fee 860 i) := by
  rw [panel, LinearMap.comp_apply, LinearMap.sum_apply]
  apply h.sym_candidate
  have hc := Candidate.sum (h.atom_candidate hz) (places i)
  exact ⟨fun {a} ha => (hc.pair ha).weaken (by bank [count (i := i), one_le_denom i a]),
    hc.per, hc.support⟩

lemma panel_ok {k : ℕ} (hk : k ≤ 10 ^ 8) (z : Box (zlen i)) (hz : ‖z‖ ≤ fee 857 i) :
    LayerGeneration.TargetOK (Cache.p i) (Premiere.program i) (spectrum i) k (panel i z) := by
  have hc := h.panel_candidate hz
  exact {
    horiz := by
      rw [h.κ, h.P, h.Λ]
      intro a ha z j x _
      exact (hc.pair ha).hor z x j
    mixed := by
      rw [h.mixed]
      intro a ha
      exact (hc.pair ha).mixed (by bank [one_le_denom i a]) (by unfold LayerGeneration.high; omega)
    conj := by
      intro a _ x
      rw [panel, LinearMap.comp_apply]
      exact (show ∀ T, sym T (-a) x = star (sym T a x) by simp [sym, add_comm]) _
    per := fun _ ha => hc.per ha
    smooth := fun _ ha => (hc.pair ha).smooth
    support := fun _ ha => hc.support ha }

lemma read_small (x : R3) (z : Box (zlen i)) (hz : ‖z‖ ≤ 1) : |read i x z| ≤ fee 861 i := by
  have hc := h.panel_candidate (hz.trans (by bank []))
  have hd : ((spectrum i).base.card : ℝ) ≤ fee 860 i := by
    rw [← h.P]
    exact (Nat.cast_le.mpr (Finset.card_le_card (h.palette.base_sub h.rows_one))).trans
      h.palette.card
  change |profile _ _ _| ≤ _
  rw [profile]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ (fee 860 i)
    (fun a ha => ?_)).trans ?_)
  · apply (Complex.abs_re_le_norm _).trans
    have hw : ‖VortexLayer.wave a x‖ = 1 := by simp [VortexLayer.wave, Complex.norm_exp]
    rw [norm_mul, hw, mul_one]
    exact ((hc.pair ha).full x 0).norm_le.trans (by bank [one_le_denom i a])
  · rw [nsmul_eq_mul]
    bank [hd]

lemma norm_read (x : R3) (z : Box (zlen i)) : ‖read i x z‖ ≤ fee 861 i * ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | ne
  · simp
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr ne
  have hm := h.read_small x (‖z‖⁻¹ • z) (by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hp.le, inv_mul_cancel₀ hp.ne'])
  rw [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hp, ← div_eq_inv_mul] at hm
  exact (div_le_iff₀ hp).mp hm

/-! ### Transmission of a single wave -/

lemma profile_sym (x : R3) (T : Target) :
    profile (spectrum i) (sym T) x = profile (spectrum i) T x := by
  let r (a : ℝ) := (T a x * VortexLayer.wave a x).re
  have e : ∑ a ∈ (spectrum i).base, r (-a) = ∑ a ∈ (spectrum i).base, r a :=
    Finset.sum_nbij' (fun a => -a) (fun a => -a)
      (fun _ ha => h.palette.neg_mem ha) (fun _ ha => h.palette.neg_mem ha)
      (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (fun _ _ => rfl)
  change _ = ∑ a ∈ (spectrum i).base, r a
  rw [profile]
  calc
    _ = ∑ a ∈ (spectrum i).base, 2⁻¹ * (r a + r (-a)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hw : VortexLayer.wave (-a) x = star (VortexLayer.wave a x) := by
        simp [VortexLayer.wave, ← Complex.exp_conj]
      simp [sym, r, hw]
      ring
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib, e]; ring

lemma panel_load {q : Addr} (hq : q ∈ places i) (c : ℂ) :
    panel i (load i q c) = sym (atom i q c) := by
  rw [panel, load, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.sum_eq_single_of_mem q hq]
  · rw [LinearMap.comp_apply, LinearMap.smul_apply, map_smul (Memory.grab _ _),
      h.grab hq, ite_eq_left rfl,
      smul_smul, mul_inv_cancel₀ (scale_pos i q).ne', one_smul]
  · intro r hr ne
    rw [LinearMap.comp_apply, LinearMap.smul_apply, map_smul (Memory.grab _ _),
      h.grab hr, ite_eq_right ne,
      smul_zero, smul_zero, map_zero]

lemma read_load {q : Addr} (hq : q ∈ places i) (use : Use i q) (x : R3) (c : ℂ) :
    read i x (load i q c) =
      (c * basis (Ticket.raw i) q.2 (v i q) x * VortexLayer.wave (carrier i q) x).re := by
  have hm : carrier i q ∈ (spectrum i).base := use.admit.mem
  change profile _ _ _ = _
  rw [h.panel_load hq, h.profile_sym, profile, Finset.sum_eq_single_of_mem _ hm]
  · simp [atom, use]
  · intro a _ ha
    simp [atom, ha]

end OK
end

section
variable [p : Params]
wvariable Cache.Pins Ticket.Seat Seats
variable [Separated p] [FinalInsertion.Master.Law]

theorem ok_ev : Ev i, OK i := by
  have hw : fixed 100000 < Ticket.w :=
    col_lt Ticket.Seat.w_pos.le (by trop [Ticket.Seat.w_norm])
  filter_upwards [clear_ev, Cache.Pins.has, Ticket.Seat.A, Ticket.Seat.B,
    (represents_fixed _).lt Ticket.Seat.w_represents hw,
      Represents.zero.lt Ticket.Seat.per_represents Ticket.Seat.per_pos,
    Seats.slots] with i key pin a b wide per size
  exact ⟨key, pin.at_160000, pin.at_200000, pin.at_150000, pin.at_170000, pin.at_210000,
    per.ne', wide.le, by rw [a, b]; exact fun _ hy => ⟨fun h => ⟨h, hy⟩, fun h => ⟨h, hy⟩⟩,
    size⟩

end

/-- This identity accompanies the early cube instance through wiring.
Its particular construction will matter again downstream (alignment
and reading). -/
class Built [Params] [Scale] [Width] [Premiere] [Ticket] [Machine] : Prop where
  spectrum_eq : Machine.spectrum = spectrum
  target_eq : Machine.target = panel

theorem produce :
    WStep (Ticket.Seat Seats Cache.Pins FinalInsertion.Master.Law) (Machine Machine.OK : Built) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  let m : Machine := ⟨spectrum, panel⟩
  refine ⟨m, ⟨?_, ?_⟩, rfl, rfl⟩
  · filter_upwards [ok_ev, eventually_funded] with i hi _
    exact hi.palette
  · filter_upwards [ok_ev, eventually_funded] with i hi _
    exact hi.panel_ok (by decide)

end PressureFeedback.FourierSynthesis

/-! ## Carrier alignment into the entry packet -/

namespace PressureFeedback.FourierSynthesis

open Analysis.AsymptoticField StableCascade LayerGeneration ChamberPackets ChamberPackets.Entry
open scoped FastNormed FastVector FastCol

section
variable [Params] [Scale] [Ticket]

/-- Geometric alignment, stated on the quotient.

At any flat label in the core, we ask for one of:
* the unperturbed horizontal sampling center is well in room B;
* the label is in the wide lane, and the first row of the sampling matrix
  reads exactly the camera axis on horizontal directions. -/
structure AimView (c : Work bills) (l : RepresentativeSequence Lens) : Prop where
  freq (j) : Represents (fun i => (c i).K j) (FinalInsertion.Master.freq j)
  index : Ev i, (l i).modes = FourierSynthesis.index i
  lane (x : RepresentativeSequence R3) (hx : Ev i, x i ∈ (c i).C 200) :
    (∃ y : AsymptoticVector2, VRep (fun i => (l i).origin (x i)) y ∧
      |y 0 - 4 * Ticket.w| ≤ 0.9 * Ticket.w ∧ |y 1| ≤ 0.9 * Ticket.w) ∨
    ((Ev i, x i ∈ (c i).W 100) ∧
      ∀ j : Fin 2, ∃ a : 𝓡,
        Represents (fun i => (l i).L (x i 2) (unitVec j) 0) a ∧
        Represents (fun i => (c i).axis ((c i).lane (x i 2)) (unitVec j.castSucc)) a)

end

section
variable [p : Params] [Scale]

private theorem register {t : RepresentativeSequence Wave} (h : Ev i, Robust i (t i))
    {M : RepresentativeSequence (AngIdx → ℝ)}
      (hM : ∀ j, Represents (fun i => M i j) (FinalInsertion.Master.freq j))
    {u v : RepresentativeSequence ℝ} {a : 𝓡} (hu : Represents u a) (hv : Represents v a) :
    Ev i, |freq i (t i) * u i - 2 * Real.pi * ∑ j, (t i j : ℝ) * (M i j * v i)| ≤
      (bills i).κ ^ (0.992 : ℝ) := by
  obtain ⟨m, hm, _⟩ := lift_wave h
  let r := ((freq_represents hm).mul hu).sub (represents_turn.mul (Represents.sum (fun j =>
    Represents.mul (hm j) ((hM j).mul hv)) Finset.univ))
  have e : (2 * cpi * (m ⬝ᵥ FinalInsertion.Master.freq)) * a -
      2 * cpi * ∑ j, m j * (FinalInsertion.Master.freq j * a) = 0 := by
    rw [dotProduct, mul_assoc _ _ a, Finset.sum_mul]
    simp_rw [mul_assoc]
    exact sub_self _
  rw [e] at r
  filter_upwards [r.eventually_lt (r := p.B 800 * 0.992) (by simp [Real.exp_pos])] with i hi
  exact hi.le.trans_eq (Real.rpow_mul (Scale.pos i).le _ _)

private theorem earlier [Separated p] {i} [Funded i] {j} (hj : j ≠ probe)
    {t} (h : Robust i t) :
    |(t j : ℝ)| * (bills i).ra j ≤ ((bills i).a 795)⁻¹ := by
  rw [CostBounds.ra, ite_eq_right hj]
  have le := h j
  change _ ≤ scalePower (if j = finalPlane ∨ j = probe then _ else _) i at le
  simp only [or_iff_left hj] at le
  by_cases e : j = finalPlane
  · rw [ite_eq_left e]; rw [ite_eq_left e] at le
    change _ * (fee 796 i)⁻¹ ≤ (fee 795 i)⁻¹
    bank [le]
  · rw [ite_eq_right e]; rw [ite_eq_right e] at le
    change _ * (fee 800 i ^ (0.994 : ℝ))⁻¹ ≤ (fee 795 i)⁻¹
    bank [le]

end

section
variable [p : Params] [Separated p]
wvariable Ticket.Seat

private theorem quiet {Y : RepresentativeSequence R2} {y : AsymptoticVector2} (r : VRep Y y)
    (h : |y 0 - 4 * Ticket.w| ≤ 0.9 * Ticket.w)
    (h' : |y 1| ≤ 0.9 * Ticket.w) :
    Ev i, {x | dist (VortexLayer.hor x) (Y i) ≤ 3} ⊆ (Premiere.program i).B := by
  have large : 30 < Ticket.w :=
    col_lt Ticket.Seat.w_pos.le (by rw [norm_ofNat_col]; trop [Ticket.Seat.w_norm])
  have big : 0.9 * Ticket.w < Ticket.w - 3 := by linarith only [large]
  have r3 : Represents (fun _ => (3 : ℝ)) (3 : 𝓡) := Represents.ofNat _
  have r4 : Represents (fun _ => (4 : ℝ)) (4 : 𝓡) := Represents.ofNat _
  have w := Ticket.Seat.w_represents
  filter_upwards [((r 0).sub (r4.mul w)).abs.lt (w.sub r3) (h.trans_lt big),
    (r 1).abs.lt (w.sub r3) (h'.trans_lt big), Ticket.Seat.B] with i hi hi' e
  rw [e]
  intro x hx
  change |Y i 0 - 4 * Ticket.raw i| < Ticket.raw i - 3 at hi
  change |Y i 1| < Ticket.raw i - 3 at hi'
  have near (j : Fin 2) : |x j.castSucc - Y i j| ≤ 3 := by
    have hz := (PiLp.norm_apply_le (VortexLayer.hor x - Y i) j).trans
      (show ‖_‖ ≤ 3 by rw [← dist_eq_norm]; exact hx)
    fin_cases j <;> exact hz
  refine ⟨(abs_sub_le _ (Y i 0) _).trans ?_, ?_⟩
  · exact (add_le_add (near 0) hi.le).trans_eq (add_sub_cancel ..)
  · have : |x 1| ≤ |x 1 - Y i 1| + |Y i 1| := by simpa using abs_sub_le (x 1) (Y i 1) 0
    exact this.trans ((add_le_add (near 1) hi'.le).trans_eq (add_sub_cancel ..))

wvariable Seats Cache.Pins Built FinalInsertion.Master.Law

/-- Carriers are aligned on the lane, even after taking sums. -/
theorem aim {c l} (g : AimView c l) : Ev i,
    (l i).Aimed (c i) (Cache.p i) (Premiere.program i) (Machine.spectrum i) := by
  rw [Built.spectrum_eq]
  have map : Ev i, ∀ r ∈ (spectrum i).sums (Cache.p i).rows,
      Robust i ((l i).modes r) ∧ r = freq i ((l i).modes r) := by
    filter_upwards [ok_ev, g.index, eventually_funded] with i hi e _
    intro r hr
    obtain ⟨t, ht, rfl⟩ := exists_robust hi.rows hr
    rw [e, hi.toClear.index_freq ht]
    exact ⟨ht, rfl⟩
  refine holds_mp ?_ (holds_mp ?_ (holds_mp ?_ (holds_mp ?_ (holds_mp ?_
    (holds_of_all fun _ => Lens.Aimed.mk)))))
  · refine holds_all.mpr fun x => holds_imp.mpr fun hx => holds_or.mpr ?_
    rcases g.lane x hx with ⟨y, hy, h, h'⟩ | ⟨hw, k⟩
    · exact .inl (quiet hy h h')
    · refine .inr (holds_and.mpr ⟨hw, holds_all.mpr fun r => holds_imp.mpr fun hr =>
        holds_all_fin.mpr fun j => ?_⟩)
      obtain ⟨a, u, v⟩ := k j
      let t (i) := (l i).modes (r i)
      have ht : Ev i, Robust i (t i) := by
        filter_upwards [map, hr] with i h p
        exact (h _ p).1
      filter_upwards [map, hr, register ht g.freq u v] with i h p ok
      rw [← (h _ p).2] at ok
      exact ok
  · filter_upwards [map, eventually_funded] with i h _
    exact fun _ hr _ hj => earlier hj (h _ hr).1
  · filter_upwards [g.index] with i e
    intro r hr; rw [e]; rfl
  · filter_upwards [ok_ev, g.index, eventually_funded] with i hi e _
    rw [e, hi.toClear.index_zero]
  · filter_upwards [ok_ev, map, eventually_funded] with i hi h _
    intro r hr
    rw [(h _ hr).2]
    exact (hi.toClear.freq_le (h _ hr).1).trans
      (show fee 860 i ≤ fee 861 i by bank [])

end
end PressureFeedback.FourierSynthesis

end

end OAI.MathematicalPhysics.NavierStokes
