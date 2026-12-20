module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.JetMat
import all OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Jet
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.ShiftSat
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Transfer

/-!
# Generic jet packets

Epimorphic jet matrix realizations. Kernel independence, naturality,
single-packet ranks, negative-degree bound by matrix-level fee.
-/

set_option maxHeartbeats 80000

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.JetProof

open Filter Sheet OAI.NumberTheory.HeckeWeil.AR

variable (W : Coh) [W.Coords] {E : Curve} (t : ℝ)
  {w b : ℝ} {F : NF} (S : Finset Nat.Primes) {P : E.Point KB}

/-- The untagged literal register. -/
abbrev plane (w : ℝ) : W.C.Ob := W.lit.obj (.unary w)

theorem plane_neutral (w : ℝ) : W.Neutral (plane W w) :=
  W.lit.neutral (Mold.good_unary ..)

theorem plane_bundle (w : ℝ) : W.Bundle (plane W w) :=
  (plane_neutral W w).bundle

/-! ## Independence of row choices -/

theorem jet_min (w : ℝ) (P : E.Point KB) (b : ℝ) :
    W.jet E t w P (min w b) = W.jet E t w P b := by
  rw [Coh.jet, Coh.jet, min_eq_right (min_le_left ..)]

section
variable [JetRowThm]

private theorem mat_spec (hP : P ∈ E.rational F) (w b : ℝ) :
    E.JetSpec w P b (E.jetMat F S w P b) := by
  refine ⟨global_mat hP S w b, fun D x => ?_⟩
  split
  · exact E.jetRows_van S _ hP ‹_› x
  · exact cutRowsLarge (E.jetRows_unit ..) x (not_lt.mp ‹_›)

private theorem choice_spec (w : ℝ) (P : E.Point KB) (b : ℝ) :
    E.JetSpec w P b (E.jetChoice w P b) :=
  Classical.epsilon_spec ⟨_, mat_spec ∅ (E.rational_pointField P) w b⟩

omit [JetRowThm] in
private theorem ker_le_of_spec {A B : (Mold.unary w).Mat (.unary b)}
    (a : E.JetSpec w P b A) (k : E.JetSpec w P b B) :
    (W.lit.map A).ker ≤ (W.lit.map B).ker :=
  W.lit.ker_le a.1 k.1 (Eventually.of_forall fun D x => (k.2 D x).mpr ∘ (a.2 D x).mp)

theorem jet_eq (hP : P ∈ E.rational F) (hb : b ≤ w) :
    W.jet E t w P b =
      (W.η.arr (W.unaryIn t w)).map (W.lit.map (E.jetMat F S w P b)).ker := by
  rw [Coh.jet, min_eq_right hb]
  have h₁ := choice_spec w P b
  have h₂ := mat_spec S hP w b
  rw [(ker_le_of_spec W h₁ h₂).antisymm (ker_le_of_spec W h₂ h₁)]
  rfl

theorem jet_anti (w : ℝ) (P : E.Point KB) : Antitone (W.jet E t w P) := by
  intro b c h
  have hP := E.rational_pointField P
  rw [← jet_min W t w P c, ← jet_min W t w P b, jet_eq W t ∅ hP (min_le_left w c),
    jet_eq W t ∅ hP (min_le_left w b)]
  refine Arr.map_mono _ (W.lit.ker_le (global_mat hP ∅ _ _) (global_mat hP ∅ _ _) ?_)
  filter_upwards with D x
  rw [Curve.jetMat, Curve.jetMat, cutRows_mulVec_zero_iff, cutRows_mulVec_zero_iff]
  exact fun hx i hi => hx i (hi.trans_le (size_le (min_le_min le_rfl h) D))

end

private theorem by_choice (w : ℝ) (P : E.Point KB) (b : ℝ) :
    W.jet E t w P b =
      (W.η.arr (W.unaryIn t w)).map (W.lit.map (E.jetChoice w P (min w b))).ker :=
  rfl

theorem tag (t' w : ℝ) (P : E.Point KB) (b : ℝ) :
    (W.η.arr (W.unaryTag t t' w)).map (W.jet E t w P b) = W.jet E t' w P b := by
  rwₒ [by_choice, by_choice, ← Arr.map_comp, ← W.η.arr_compT, W.unaryTag_unaryIn]

theorem map_jet [JetRowThm] {W V : Coh} [W.Coords] [V.Coords] (L : W.Map V) [L.Coords]
    (E : Curve) (t w : ℝ) (P : E.Point KB) (b : ℝ) :
    L.g.cut (W.jet E t w P b) = V.jet E t w P b := by
  rwₒ [by_choice, by_choice, L.g.cut_mapT, L.g.cut_kerT, ← L.eta_arr,
    L.unaryIn, L.lit_map (choice_spec ..).1]

/-! ## Map out of the unary register -/

@[expose] def untag (w : ℝ) : W.C.Arr := (W.unaryIn t w).inv

@[wt] theorem src_untag (w : ℝ) : (untag W t w).src = W.unary t w := by unfold untag; wt
@[wt] theorem tgt_untag (w : ℝ) : (untag W t w).tgt = plane W w := by unfold untag plane; wt
@[wt] theorem iso_untag (w : ℝ) : (untag W t w).Iso := (W.iso_unaryIn ..).inv

/-- The generic map with packet kernel. -/
@[expose] def sprout (F : NF) (S : Finset Nat.Primes) (w : ℝ) (P : E.Point KB) (b : ℝ) : W.G.Arr :=
  W.lit.map (E.jetMat F S w P b) ⊚ W.η.arr (untag W t w)

variable {S}

local notation "φ" => sprout W t F S w P b
local notation "J" => E.jetMat F S w P b

@[wt] theorem src_sprout : (φ).src = W.η.ob (W.unary t w) := by unfold sprout; wt
@[wt] theorem tgt_sprout : (φ).tgt = W.η.ob (plane W b) := by unfold sprout plane; wt

theorem epi_matrix [JetRowThm] (hP : P ∈ E.rational F) (hb : b ≤ w) :
    (W.lit.map J).Epi := by
  rw [Arr.epi_iff_len, Coh.Reading.map_tgt, W.rk_eta, W.r_literal_unary]
  exact tendsto_nhds_unique (W.lit.rank (global_mat hP S w b))
    ((rate F S P hb).mono_left W.lit.ultra_le)

variable (S)

theorem epi_sprout [JetRowThm] (hP : P ∈ E.rational F) (hb : b ≤ w) :
    (φ).Epi := by
  unfold sprout
  apply (epi_matrix W hP hb).comp <;> wt

theorem ker_sprout [JetRowThm] (hP : P ∈ E.rational F) (hb : b ≤ w) :
    (φ).ker = W.jet E t w P b := by
  rwₒ [sprout, Arr.ker_comp, untag, W.η.arr_invT, Arr.Iso.comap_inv, jet_eq W t S hP hb]

/-! ## Integral lift after archimedean fee -/

theorem semi_shift (r : RP) (c : ℝ) {A : W.C.Ob} (a : W.Neutral A) :
    W.Semi ((W.place r).shift c A) c where
  bundle := a.bundle.shift _ _
  eq := by rw [Coh.Place.d_shift, W.place_weight, one_mul, Coh.Place.r_shift, a.eq, zero_add]
  le x := by
    have x' := (Coh.Place.reg_shift ..).mp x
    rw [Coh.Place.deg_shift _ _ x', W.place_weight, one_mul]
    exact add_le_of_nonpos_left (a.le x')

local notation "v" => W.place none
local notation "c" => E.jetCost w P b
local notation "Y" => Coh.Place.shift v c (plane W b)

variable [JetRowThm]

theorem integral_matrix (hP : P ∈ E.rational F) (hb : b ≤ w) :
    W.Integral (plane W w) Y (W.lit.map J) := by
  rw [Coh.Place.shift, ← W.lit_line]
  exact W.lit.integral (global_mat hP S w b).toGood (by simp) (pays_mat hP hb)

theorem arrow (w : ℝ) (P : E.Point KB) (b : ℝ) (hb : b ≤ w) :
    let a := E.jetCost w P b
    let B := (W.place none).shift a (W.unary t b)
    W.Semi B a ∧ ∃ f : W.C.Arr, (f :ₒ W.unary t w ⟶ B) ∧
      (W.η.arr f).Epi ∧ (W.η.arr f).ker = W.jet E t w P b := by
  let F := E.pointField P
  have hP : P ∈ E.rational F := E.rational_pointField _
  intro a B
  refine ⟨semi_shift W _ _ (W.neutral_unary ..), ?_⟩
  obtain ⟨f, hf, ef⟩ := (integral_matrix W ∅ hP hb).lift
  let i := (v).shiftArr a (W.unaryIn t b)
  have ii : i.Iso := (Coh.Place.iso_shiftArr ..).mpr (W.iso_unaryIn ..)
  have hi : i :ₒ (v).shift a (plane W b) ⟶ B := (v).shiftArr_on a (W.unaryIn_on ..)
  refine ⟨i ⊚ (f ⊚ untag W t w), by wt, ?_⟩
  rwₒ [W.η.arr_compT, W.η.arr_compT, ef, ← sprout]
  have he := epi_sprout W t ∅ hP hb
  exact ⟨by wt, by rwₒ [Arr.Mono.ker_comp, ker_sprout W t ∅ hP hb]⟩

theorem reg_jet (w : ℝ) (P : E.Point KB) (b : ℝ) :
    W.Reg (W.unary t w) (W.jet E t w P b) := by
  obtain ⟨_, f, hf, _, h⟩ := arrow W t w P _ (min_le_left w b)
  rw [← jet_min, ← h]
  exact (W.bundle_unary ..).reg_ker hf.src

theorem cost (P : E.Point KB) (hb : 0 < b) (hw : b ≤ w) :
    -W.deg (W.unary t w) (W.jet E t w P b) ≤ b * E.jetCost w P b := by
  obtain ⟨s, f, hf, e, h⟩ := arrow W t w P b hw
  have k := W.deg_ker_im hf s.bundle
  rw [h, e.im, W.η.tgt_arr, hf.tgt, W.deg_full, W.d_unary, s.eq, Coh.Place.r_shift,
    W.r_unary, max_eq_left hb.le] at k
  rwa [mul_comm, neg_le_iff_add_nonneg']

/-! ## Generic lengths -/

theorem length_simple (P : E.Point KB) (hb : b ≤ w) :
    len (W.jet E t w P b) = max w 0 - max b 0 := by
  obtain ⟨_, f, hf, e, h⟩ := arrow W t w P b hb
  have k := (W.η.arr f).len_add_ker
  rw [h, e.len_eq, W.η.src_arr, W.η.tgt_arr, hf.src, hf.tgt, W.rk_eta, W.rk_eta,
    Coh.Place.r_shift, W.r_unary, W.r_unary] at k
  exact eq_sub_of_add_eq' k

theorem length_jet (w : ℝ) (P : E.Point KB) (b : ℝ) :
    len (W.jet E t w P b) = max (w - max b 0) 0 := by
  rw [← jet_min, length_simple W t P (min_le_left w b)]
  rcases le_total w 0 with h|h
  · rw [max_eq_right h, max_eq_right ((min_le_left w b).trans h), sub_zero,
      max_eq_right (sub_nonpos.mpr (h.trans (le_max_right ..)))]
  rw [max_eq_left h]
  rcases le_total w b with k|k
  · rw [min_eq_left k, max_eq_left h, sub_self,
      max_eq_right (sub_nonpos.mpr (k.trans (le_max_left ..)))]
  rw [min_eq_right k, max_eq_left (sub_nonneg.mpr (max_le k h))]

theorem jet_bot (P : E.Point KB) (hb : w ≤ b) :
    W.jet E t w P b = ⊥ := by
  rw [← Cut.len_eq_zero, length_jet]
  exact max_eq_right (sub_nonpos.mpr (hb.trans (le_max_left ..)))

theorem jet_full (w : ℝ) (P : E.Point KB) (hb : b ≤ 0) :
    W.jet E t w P b = (W.η.ob (W.unary t w)).full := by
  refine eq_of_len_eq (reg_jet W t w P b).le ?_
  rw [length_jet, max_eq_right hb, sub_zero]
  exact (W.r_unary t w).symm

end OAI.NumberTheory.BSD.RADCOM.JetProof
