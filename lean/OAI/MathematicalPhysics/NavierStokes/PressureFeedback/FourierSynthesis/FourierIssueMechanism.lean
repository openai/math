module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FourierSynthesis.Planchet

/-!
# Fourier issue mechanism (Paper III)

From torus reliefs to launch slots, by a near-internal linear program.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Sizing a tray

One hyperinteger enumerates the entire space-and-angle harmonic box.
The real planchet has already been sized and tagged. Each hyperinteger
now accesses a pair of real slots through a near-internal map on the
coefficient. This map and the readback functional come directly by
lifting the planchet's linear maps.
-/

namespace PressureFeedback.FourierSynthesis

open Analysis.AsymptoticField Set Filter
open scoped FastCol

open LayerGeneration StableCascade
open Ticket (w per raw)
variable [p : Params] [Scale]

def size : 𝓡 := (2 * radius + 1) ^ Fintype.card Ax

lemma digit_mem {k : 𝓡} (hk : k ∈ cInt) (j : Ax) : digit k j ∈ cInt :=
  MultiPCF.encode_mem radius_mem hk j

lemma size_nonneg : 0 ≤ size :=
  pow_nonneg (add_nonneg (mul_nonneg zero_le_two radius_nonneg) zero_le_one) _

lemma size_mem : size ∈ cInt :=
  cInt.pow_mem (cInt.add_mem (by rw [two_mul]; exact cInt.add_mem radius_mem radius_mem)
    cInt.one_mem) _

lemma size_norm [Separated p] : ‖size‖ ≤ Real.exp (p.B 856) := by
  have hr := norm_mono radius_nonneg (cceil_lt_add_one (cpowN (p.B 855.9))).le
  have hn : ‖2 * radius + 1‖ ≤ Real.exp (p.B 855.9) := by trop [hr]
  rw [size, norm_pow]
  apply (pow_le_pow_left₀ (norm_nonneg _) hn _).trans
  rw [show Fintype.card Ax = 22 by simp [Ax, Plane]]
  trop []

lemma tag_rep {k : 𝓡} {L : RepresentativeSequence ℤ} (h : RepInt L k) (j) :
    RepInt (fun i => tag i (L i) j) (digit k j) :=
  repInt_round (ni_digit.choose_spec h.mem h j) (digit_mem h.mem j)

/-- Extra price into the real slots (log-sharp), for a probe harmonic. -/
def debit (m : Ax → 𝓡) : ℝ :=
  if m (.inr 18) = 0 then 0 else p.B 900 / 2

/-- Spectral cutoff on the quotient. We must fit strictly between the
spectral needs of the coil scripts and the space available in the real
planchet. On probe harmonics there's an additional sharp cutoff at 1. -/
def capLog : Ax → ℝ
  | .inl j => if j = 2 then p.B 855.5 else 1.4801 * p.B 800
  | .inr j =>
      if j = 17 then p.B 768
      else if j = 18 then p.B 855 else 0.980 * p.B 800

lemma within_radius [Separated p] {a : Ax} {k : 𝓡} (h : ‖k‖ ≤ Real.exp (capLog a)) :
    |k| ≤ radius := by
  apply le_trans _ (le_cceil _)
  apply (col_abs_lt (cpowN_pos _).le _).le
  rw [norm_cpowN]
  apply h.trans_lt
  cases a <;> rw [capLog] <;> split_ifs <;> trop []

section
variable [Width] [sep : Separated p]
include sep

structure Receives (k : 𝓡) (b : Bool) (F : 𝓒 →L[𝓡] Slots zlen) : Prop where
  norm : ‖F‖ ≤ Real.exp (debit (digit k) - p.B 857)
  rep {L} : RepInt L k → ∀ {z Z}, Represents Z z →
    Represents (fun i => load i (L i, b) (Z i)) (F z)

def receive (b : Bool) (k : 𝓡) :=
  Classical.epsilon (Receives k b)

lemma receives {k : 𝓡} (hk : k ∈ cInt) (b : Bool) :
    Receives k b (receive b k) := by
  obtain ⟨L, hL⟩ := mem_cInt_iff.mp hk
  let J (i) : ℂ →L[ℝ] Memory.Box (zlen i) :=
    (load i (L i, b)).toContinuousLinearMap
  have hj : J ≼ scalePower (debit (digit k) - p.B 857) := by
    apply Growth.of_le_scalePower
    have hz := (tag_rep hL (.inr 18)).eq_iff RepInt.zero
    have cheap : digit k (.inr 18) = 0 →
        Ev i, t i (L i, b) 18 = 0 := hz.mp
    filter_upwards [eventually_funded, eventually_all.mpr cheap] with i _ low
    apply (J i).opNorm_le_bound (by bank [])
    intro c
    apply (norm_load i (L i, b) c).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold debit
    split
    · next e =>
        rw [scale, ite_eq_left (low e)]
        bank []
    · rw [scale]
      split <;> bank []
  obtain ⟨F, hF⟩ := exists_CLM_repOn (X := 𝓒) (Y := Slots zlen) hj.polyGrowth
  refine Classical.epsilon_spec (p := Receives k b) ⟨F, (norm_CLM_repOn hF).mpr hj, ?_⟩
  intro L' hL' z Z hZ
  apply (hF trivial hZ).congr
  filter_upwards [(hL.eq_iff hL').mp rfl] with i e
  rw [← e]
  rfl

lemma ni_receive (b : Bool) :
    NearlyInternalOn (fun z : 𝓡 × 𝓒 => receive b z.1 z.2) ((cInt : Set 𝓡) ×ˢ univ) := by
  refine ⟨fun i z => load i (⌊z.1 + 1 / 2⌋, b) z.2, ?_⟩
  intro Z z hz hZ
  exact (receives hz.1 b).rep (repInt_round hZ.fst hz.1) hZ.snd

end

omit p in
private lemma rep_int_abs {L : RepresentativeSequence ℤ} {k : 𝓡} (hL : RepInt L k) (hk : |k| ≤ 1) :
    Ev i, |(L i : ℝ)| ≤ 1 := by
  filter_upwards [(RepInt.one.neg.le_iff hL).mp (abs_le.mp hk).1,
    (hL.le_iff RepInt.one).mp (abs_le.mp hk).2] with i lo hi
  exact_mod_cast show |L i| ≤ 1 from abs_le.mpr ⟨lo, hi⟩

lemma placed [Separated p] {k L} (hk : k ∈ irange 0 (size - 1)) (hL : RepInt L k) (b : Bool) :
    Ev i, (L i, b) ∈ places i := by
  have hs : size - 1 < cpowN (p.B 856.1) :=
    col_lt (cpowN_pos _).le (by trop [size_norm])
  filter_upwards [(RepInt.zero.le_iff hL).mp hk.2.1,
    Represents.lt hL (represents_cpowN _) (hk.2.2.trans_lt hs)] with i lo hi
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨lo, Int.le_floor.mpr hi.le⟩,
    Finset.mem_univ _⟩

/-- For an enumerated mode that's admissible on the quotient, a
representing slot in the real planchet is enabled (`usable`, `placed`). -/
structure Admissible (b : Bool) (m : Ax → 𝓡) : Prop where
  cap (j) : ‖m j‖ ≤ Real.exp (capLog j)
  probe : |m (.inr 18)| ≤ 1
  quiet : b = true → ∀ j, m (.inr j) = 0

section
wvariable Ticket.Seat

/-- Horizontal period a little longer than the entire coil locations,
not just the rooms. -/
def period (j : Fin 3) : 𝓡 :=
  if j = 2 then Ticket.per else cpowN (0.50001 * p.B 800)

lemma period_pos (j : Fin 3) : 0 < period j := by
  unfold period
  split
  · exact Ticket.Seat.per_pos
  · exact cpowN_pos _

lemma period_represents (j : Fin 3) :
    Represents (fun i => length i j) (period j) := by
  unfold length period
  by_cases e : j = 2
  · simp only [ite_eq_left e]
    exact Ticket.Seat.per_represents
  · simp only [ite_eq_right e]
    exact represents_cpowN _

lemma v_represents {b k L} (hL : RepInt L k) (j : Fin 3) :
    Represents (fun i => v i (L i, b) j) (digit k (.inl j) / period j) :=
  (tag_rep hL _).div (period_represents j) (period_pos j).ne'

lemma usable [Separated p] {b k L} (hL : RepInt L k) (hm : Admissible b (digit k)) :
    Ev i, Use i (L i, b) := by
  have adm : Ev i, Admit i (t i (L i, b)) := by
    refine eventually_all.mpr fun j => ?_
    have m := hm.cap (.inr j)
    have tag := tag_rep hL (.inr j)
    by_cases e : j = 18
    · subst j
      simp only [span, ↓reduceIte]
      exact rep_int_abs tag hm.probe
    by_cases g : j = 17
    · rw [capLog, ite_eq_left g] at m
      simp only [span, ite_eq_right e, ite_eq_left g]
      exact (tag.eventually_lt (r := p.B 769) (by trop [m])).mono fun _ => le_of_lt
    · rw [capLog, ite_eq_right g, ite_eq_right e] at m
      simp only [span, ite_eq_right e, ite_eq_right g]
      exact (tag.eventually_lt (r := 0.9802 * p.B 800) (by trop [m])).mono fun _ => le_of_lt
  have q : Ev i, b = true → ∀ j, t i (L i, b) j = 0 := by
    simp only [eventually_all]
    exact fun e j => ((tag_rep hL _).eq_iff RepInt.zero).mp (hm.quiet e j)
  have rv : Ev i, ∀ j, |v i (L i, b) j| ≤ rate i j := by
    refine eventually_all.mpr fun j => ?_
    have m := hm.cap (.inl j)
    by_cases e : j = 2
    · rw [capLog, ite_eq_left e] at m
      simp only [rate, ite_eq_left e]
      refine ((v_represents (b := b) hL j).eventually_lt (r := p.B 856) ?_).mono fun _ => le_of_lt
      rw [period, ite_eq_left e]
      trop [m, Ticket.Seat.per_norm]
    · rw [capLog, ite_eq_right e] at m
      simp only [rate, ite_eq_right e]
      refine ((v_represents (b := b) hL j).eventually_lt (r := 0.9802 * p.B 800)
        ?_).mono fun _ => le_of_lt
      rw [period, ite_eq_right e]
      trop [m]
  filter_upwards [adm, q, rv] with i hi hq hr
  exact ⟨hi, fun e => funext (hq e), hr⟩

/-!
## Reading one mode

Read at normalized space coordinate and at angle linear in the
distinguished horizontal coordinate (`label`). The window is just
the room cutoff.
-/

abbrev Tor := Ax → 𝓡

def label (y : AsymptoticVector3) : Tor
  | .inl j => y j / period j
  | .inr j => y 0 * FinalInsertion.Master.freq j

variable {Y : RepresentativeSequence R3} {y : AsymptoticVector3}

lemma phase_represents (hy : VRep Y y) {b : Bool} {μ : 𝓡}
    (hμ : Represents (fun i => mask (Ticket.raw i) b (Y i)) μ) {k L} (hL : RepInt L k) :
    Represents (fun i => basis (Ticket.raw i) b (v i (L i, b)) (Y i) *
      VortexLayer.wave (carrier i (L i, b)) (Y i))
    (μ * cchar 1 1 (digit k ⬝ᵥ label y)) := by
  have phase_eq (m : Tor) (y : AsymptoticVector3) :
      let v j := m (.inl j) / period j
      let s := ∑ j, m (.inr j) * FinalInsertion.Master.freq j
      cchar 1 1 (m ⬝ᵥ label y) =
        wave (2 * cpi * v 0 * y 0) * wave (2 * cpi * v 1 * y 1) * wave (2 * cpi * v 2 * y 2) *
        wave (2 * cpi * s * y 0) := by
    have e : ∑ j, m (.inr j) * label y (.inr j) =
        (∑ j, m (.inr j) * FinalInsertion.Master.freq j) * y 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [label]
      ring
    dsimp only
    rw [cchar, dotProduct, Fintype.sum_sum_type, e, Fin.sum_univ_three,
      label, label, label, ← wave_add, ← wave_add, ← wave_add]
    congr 1
    ring
  have tones (j : Fin 3) : Represents (fun i => tone (v i (L i, b) j) (Y i j))
      (wave (2 * cpi * (digit k (.inl j) / period j) * y j)) := by
    apply (((represents_turn.mul (v_represents (b := b) hL j)).mul (hy j)).wave).congr
    exact Eventually.of_forall fun _ => congrArg _ (mul_comm _ _)
  have sums : Represents (fun i => carrier i (L i, b))
      (2 * cpi * ∑ j, digit k (.inr j) * FinalInsertion.Master.freq j) :=
    freq_represents (fun j => tag_rep hL (.inr j))
  rw [phase_eq, ← mul_assoc]
  refine (hμ.ofReal.mul (((tones 0).mul (tones 1)).mul (tones 2))).mul ?_
  apply ((sums.mul (hy 0)).wave).congr
  exact Eventually.of_forall fun _ => congrArg _ (mul_comm _ _)

structure Window (y : AsymptoticVector3) (b : Bool) (μ : 𝓡) : Prop where
  room : μ ≠ 0 → |y 0 - center Ticket.w b| ≤ Ticket.w ∧ |y 1| ≤ Ticket.w
  plateau : |y 0 - center Ticket.w b| ≤ 0.8 * Ticket.w → |y 1| ≤ 0.8 * Ticket.w → μ = 1

lemma window (hy : VRep Y y) (b : Bool) :
    ∃ μ, Represents (fun i => mask (Ticket.raw i) b (Y i)) μ ∧ Window y b μ := by
  have hp : PolyGrowth (fun i => mask (Ticket.raw i) b (Y i)) :=
    (PolyGrowth.const (1 : ℝ)).mono (Eventually.of_forall fun i => by
      rw [norm_one]; exact mask_unit ..)
  obtain ⟨μ, hμ⟩ := (poly_iff_represents (X := 𝓡)).mp hp
  have hc : Represents (fun i => center (Ticket.raw i) b) (center Ticket.w b) := by
    cases b
    · exact Represents.zero
    · simpa [center] using (Represents.natCast 4).mul Ticket.Seat.w_represents
  have hw := Represents.zero.lt Ticket.Seat.w_represents Ticket.Seat.w_pos
  refine ⟨μ, hμ, ?_, ?_⟩
  · intro ne
    have hm : Ev i,
        |Y i 0 - center (Ticket.raw i) b| ≤ Ticket.raw i ∧ |Y i 1| ≤ Ticket.raw i := by
      filter_upwards [hw, Represents.zero.lt hμ.abs (abs_pos.mpr ne)] with i hi hm
      exact mask_room hi (abs_pos.mp hm)
    exact ⟨((hy 0).sub hc).abs.le Ticket.Seat.w_represents (hm.mono fun _ => And.left),
      (hy 1).abs.le Ticket.Seat.w_represents (hm.mono fun _ => And.right)⟩
  · intro h₀ h₁
    have hr : Represents (fun _ => 0.9) (0.9 : 𝓡) := Represents.ofScientific ..
    have he : 0.8 * Ticket.w < 0.9 * w :=
      mul_lt_mul_of_pos_right (by norm_num) Ticket.Seat.w_pos
    refine Represents.eq (hμ.congr ?_) Represents.one
    filter_upwards [hw, ((hy 0).sub hc).abs.lt (hr.mul Ticket.Seat.w_represents) (h₀.trans_lt he),
      (hy 1).abs.lt (hr.mul Ticket.Seat.w_represents) (h₁.trans_lt he)] with i hi lo li
    exact mask_on hi lo.le li.le

end

/-!
## Minting Fourier coefficients

Work on the joint torus in angles and scaled split coordinates.
As in RM.p we take a spectral box large enough to make every projection
loss zero in Col. We encode by a single sum over the rectangular grid,
using hyperinteger digits. No truth value tests on Col coefficients are
needed by this encoding; this enables nearly internal families and
realization over all representatives.
-/

/-- Spectral input, one room. -/
structure Relief (b : Bool) (F : Tor → 𝓒) : Prop where
  ni : NearlyInternal F
  bound (x) : ‖F x‖ ≤ Real.exp (p.B 855)
  periodic (j) : Function.Periodic F (Pi.single j 1)
  cutoff (x j) {k} : k ∈ cInt → Real.exp (capLog j) < ‖k‖ →
    pcf 1 (fun t => F (x + (Pi.single j t : Tor))) k = 0
  tail (x) {k} : k ∈ cInt → 1 < |k| →
    pcf 1 (fun t => F (x + (Pi.single (.inr 18) t : Tor))) k = 0
  probe (x) {k} : k ∈ cInt → k ≠ 0 →
    ‖pcf 1 (fun t => F (x + (Pi.single (.inr 18) t : Tor))) k‖ ≤
      Real.exp (p.B 855 - p.B 900 / 2)
  quiet : b = true → ∀ x j t, F (x + (Pi.single (.inr j) t : Tor)) = F x

variable {F : Tor → 𝓒} {b : Bool}

namespace Relief

lemma admissible (g : Relief b F) {m : Tor} (hm : ∀ j, m j ∈ cInt) (ne : mpcf F m ≠ 0) :
    Admissible b m where
  cap j := le_of_not_gt fun hi => ne (mpcf_eq_zero g.ni _ j fun x => g.cutoff x j (hm j) hi)
  probe := le_of_not_gt fun hi => ne (mpcf_eq_zero g.ni _ _ fun x => g.tail x (hm _) hi)
  quiet e j := by
    by_contra hn
    refine ne (mpcf_eq_zero g.ni _ (.inr j) fun x => ?_)
    rw [funext (g.quiet e x j), pcf_const one_ne_zero _ (hm _), ite_eq_right hn]

lemma price_bound (g : Relief b F) {m : Tor} (hm : ∀ j, m j ∈ cInt) :
    ‖mpcf F m‖ ≤ Real.exp (p.B 855 - debit m) := by
  unfold debit
  split
  · rw [sub_zero]
    exact norm_mpcf_le g.ni g.bound m
  · next ne =>
      exact norm_mpcf_via g.ni _ _ fun x => g.probe x (hm _) ne

lemma inversion [Separated p] (g : Relief b F) (x : Tor) :
    isum 0 (size - 1) (fun k =>
      cchar 1 1 (digit k ⬝ᵥ x) * mpcf F (digit k)) = F x := by
  apply mpcf_inversion g.ni g.periodic radius_mem radius_nonneg
  intro j z k hk ne
  exact g.cutoff z j hk (lt_of_not_ge fun lo => ne ⟨hk, abs_le.mp (within_radius lo)⟩)

end Relief

private lemma ni_coeff (hf : NearlyInternal F) :
    NearlyInternalOn (fun k => mpcf F (digit k)) (irange 0 (size - 1)) :=
  NearlyInternalOn.mpcf hf.liftRight (ni_digit.mono fun _ h => h.1)

variable [Width] [sep : Separated p]
include sep

def item (b : Bool) (F : Tor → 𝓒) (k : 𝓡) : Slots zlen :=
  receive b k (mpcf F (digit k))

/-- Slots for one entire torus function. -/
def block (b : Bool) (F : Tor → 𝓒) : Slots zlen :=
  isum 0 (size - 1) (item b F)

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X}

lemma family_block (b : Bool) {E : X → Tor → 𝓒}
    (he : NearlyInternalOn (Function.uncurry E) (S ×ˢ univ)) :
    NearlyInternalOn (fun x => block b (E x)) S := by
  have hd : NearlyInternalOn digit (irange 0 (size - 1)) := ni_digit.mono fun _ h => h.1
  have hm : NearlyInternalOn (fun p : X × 𝓡 => mpcf (E p.1) (digit p.2))
      (S ×ˢ irange 0 (size - 1)) :=
    NearlyInternalOn.mpcf (f := fun p => E p.1)
      (he.compLeft NearlyInternalOn.id.fst (fun _ h => h.1)) hd.liftRight
  exact NearlyInternalOn.isum
    ((ni_receive b).comp (NearlyInternalOn.id.snd.prod hm) fun _ h => ⟨h.2.1, trivial⟩)

private lemma ni_item (b : Bool) (hf : NearlyInternal F) :
    NearlyInternalOn (item b F) (irange 0 (size - 1)) :=
  (ni_receive b).comp (NearlyInternalOn.id.prod (ni_coeff hf)) fun _ h => ⟨h.1, trivial⟩

lemma block_add (b : Bool) (hf : NearlyInternal F) {G} (hg : NearlyInternal G) :
    block b (F + G) = block b F + block b G := by
  unfold block
  rw [← isum_add (ni_item b hf) (ni_item b hg)]
  refine isum_congr fun k _ => ?_
  dsimp only [item]
  rw [← map_add, ← mpcf_add hf hg]; rfl

lemma block_smul (b : Bool) (hf : NearlyInternal F) (c : 𝓡) :
    block b (c • F) = c • block b F := by
  unfold block
  rw [← isum_smul (ni_item b hf)]
  refine isum_congr fun k _ => ?_
  dsimp only [item]
  rw [← map_smul, ← mpcf_smul c hf]; rfl

lemma block_linear (b : Bool) {F G} (hf : NearlyInternal F) (hg : NearlyInternal G) (c d : 𝓡) :
    block b (c • F + d • G) = c • block b F + d • block b G := by
  rw [← block_smul b hf, ← block_smul b hg]
  exact block_add b ((NearlyInternalOn.const _).smul hf) ((NearlyInternalOn.const _).smul hg)

lemma norm_block (g : Relief b F) : ‖block b F‖ ≤ Real.exp (-p.B 856) := by
  have hm (k) (hk : k ∈ irange 0 (size - 1)) :
      ‖item b F k‖ ≤ Real.exp (p.B 855 - p.B 857) := by
    apply ((receive b k).le_opNorm _).trans
    apply (mul_le_mul (receives hk.1 b).norm (g.price_bound (digit_mem hk.1))
      (norm_nonneg _) (Real.exp_pos _).le).trans
    rw [← Real.exp_add, Real.exp_le_exp]
    exact le_of_eq (by ring)
  apply (norm_isum_bound (ni_item _ g.ni) hm).trans
  rw [isize, cfloor_eq_self (cInt.sub_mem size_mem cInt.one_mem),
    cceil_eq_self cInt.zero_mem, sub_add_cancel, sub_zero, max_eq_left size_nonneg]
  trop [size_norm]

wvariable Seats Cache.Pins Ticket.Seat
variable [FinalInsertion.Master.Law]

lemma lift_read (Y : RepresentativeSequence R3) :
    ∃ F : Slots zlen →L[𝓡] 𝓡, RepOn (fun i => read i (Y i)) F univ := by
  let J (i) : Memory.Box (zlen i) →L[ℝ] ℝ :=
    (read i (Y i)).toContinuousLinearMap
  apply exists_CLM_repOn (L := J)
  apply (Growth.of_le_scalePower (a := p.B 861) _).polyGrowth
  filter_upwards [eventually_funded, ok_ev] with i _ hi
  exact (J i).opNorm_le_bound (by bank []) (hi.norm_read _)

variable {Y : RepresentativeSequence R3} {y : AsymptoticVector3} {R : Slots zlen →L[𝓡] 𝓡} {μ : 𝓡}

private lemma read_item (g : Relief b F) (hy : VRep Y y)
    (hR : RepOn (fun i => read i (Y i)) R univ)
    (hμ : Represents (fun i => mask (Ticket.raw i) b (Y i)) μ)
    (k) (hk : k ∈ irange 0 (size - 1)) :
    R (item b F k) = μ *
      cre (cchar 1 1 (digit k ⬝ᵥ label y) * mpcf F (digit k)) := by
  unfold item
  by_cases e : mpcf F (digit k) = 0
  · rw [e, map_zero, map_zero, mul_zero, map_zero, mul_zero]
  obtain ⟨L, hL⟩ := mem_cInt_iff.mp hk.1
  obtain ⟨Z, hZ⟩ := exists_represents (mpcf F (digit k))
  have adm := g.admissible (digit_mem hk.1) e
  rw [← smul_eq_mul, ← map_smul, Algebra.smul_def, ← mul_assoc]
  have lh := hR trivial ((receives hk.1 b).rep hL hZ)
  refine Represents.eq (lh.congr ?_) (((phase_represents hy hμ hL).mul hZ).cre)
  filter_upwards [eventually_funded, ok_ev, placed hk hL b, usable hL adm] with i _ hi hq use
  rw [hi.read_load hq use]
  rw [mul_assoc, mul_comm (Z i)]

/-- Readback intertwines the issued block with Fourier inversion.
Commute the lifted map with the hyperfinite sum. -/
lemma read_block (g : Relief b F) (hy : VRep Y y)
    (hR : RepOn (fun i => read i (Y i)) R univ)
    (hμ : Represents (fun i => mask (Ticket.raw i) b (Y i)) μ) :
    R (block b F) = μ * cre (F (label y)) := by
  let x := label y
  let M : 𝓒 →ₗ[𝓡] 𝓡 := μ • cre.toLinearMap
  have hn : NearlyInternalOn (fun k => cchar 1 1 (digit k ⬝ᵥ x) * mpcf F (digit k))
      (irange 0 (size - 1)) := by
    have hd : NearlyInternalOn digit (irange 0 (size - 1)) := ni_digit.mono fun _ h => h.1
    exact (NearlyInternalOn.cchar _ (.const _)
      (NearlyInternalOn.sum fun j _ => (hd.apply j).mul (.const (x j)))).mul
      (ni_coeff g.ni)
  change _ = M (F x)
  have nR : NearlyInternal R := ⟨_, hR⟩
  rw [block, ← isum_map (ni_item _ g.ni) nR (map_sub R),
    ← g.inversion x, ← isum_linear hn]
  exact isum_congr fun k hk => read_item g hy hR hμ k hk

end PressureFeedback.FourierSynthesis

end

end OAI.MathematicalPhysics.NavierStokes
