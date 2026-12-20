module

public import OAI.NumberTheory.BSD.C07.Horiz.Unary
public import OAI.NumberTheory.BSD.C14.Dual.Basic
public import OAI.NumberTheory.BSD.Dyad

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Horiz
open ShaFiniteness Stage Obj HeckeWeil.AR
open scoped HeckeWeil.AR.DualLen
open RankCircuits RankCircuits.EC

theorem _root_.OAI.NumberTheory.BSD.Dyad.horiz_algebraic (E : Geo) (P : Dyad) : (P : Pt) ∈ Algebraic E := by
  obtain ⟨n, hn⟩ := Dyad.exists_mem_grid P
  exact grid_algebraic E (2 ^ n) hn

theorem _root_.OAI.NumberTheory.BSD.Dyad.horiz_height (E : Geo) (P : Dyad) : height E P = 0 := by
  obtain ⟨n, hn⟩ := Dyad.exists_mem_grid P
  exact height_grid E hn

class PktAPI : Prop where
  jetCost_nn (E : Geo) : 0 ≤ AG.jetCost E
  unarySpace_rank {A : AC} [A.Tensor] {Ω : Amb} (C : A.Coord Ω) (w : ℝ) :
    (C.obj (unarySpace w)).rank = max w 0
  jet_cost {E : Geo} {w : ℚ} (hw : 0 < w) {F : Amb} [NumberField F] {P : Pt}
      (hP : P ∈ Defined E F) (p : Nat.Primes) (r : ℝ) :
    (jet E w F P p r).Cost (jetBudget E w P r)
  pkt_eq {A : AC} [A.Tensor] (C : A.Coord ⊤) {E : Geo} {w : ℚ}
      (hw : 0 < w) {F : Amb} [NumberField F] {P : Pt}
      (hP : P ∈ Defined E F) (p : Nat.Primes) (r : ℝ) :
    pkt C E w P r = (C.map (jet E w F P p r)).drange
  pkt_mono {A : AC} [A.Tensor] (C : A.Coord ⊤) {E : Geo} {w : ℚ}
      (hw : 0 < w) {P : Pt} (hP : P ∈ Algebraic E) :
    Monotone (pkt C E w P)
  pkt_len {A : AC} [A.Tensor] (C : A.Coord ⊤) {E : Geo} {w : ℚ}
      (hw : 0 < w) {P : Pt} (hP : P ∈ Algebraic E) (r : ℝ) :
    len (pkt C E w P r) = max (min r w) 0
  pkt_dgood {A : AC} [A.Tensor] (C : A.Coord ⊤) {E : Geo} {w : ℚ}
      (hw : 0 < w) {P : Pt} (hP : P ∈ Algebraic E) (r : ℝ) :
    (Z C w).DGood (pkt C E w P r)
  pkt_fee {A : AC} [A.Tensor] (C : A.Coord ⊤) {E : Geo} {w : ℚ}
      (hw : 0 < w) {P : Pt} (hP : P ∈ Algebraic E) (r : ℝ) :
    (Z C w).fee (pkt C E w P r) ≤ max (min r w) 0 * jetAllowance E w P (max (min r w) 0)

export PktAPI (jetCost_nn unarySpace_rank jet_cost pkt_eq pkt_mono pkt_len pkt_dgood pkt_fee)

variable {A : AC} [A.Tensor] {E : Geo} {w : ℚ} {F : Amb} [NumberField F] {P : Pt} {r : ℝ}

theorem neutral_Z {Ω : Amb} (C : A.Coord Ω) (w : ℚ) : (Z C w).Neutral := C.neutral _

variable [PktAPI]

theorem rank_Z {Ω : Amb} (C : A.Coord Ω) (hw : 0 < w) : (Z C w).rank = w :=
  (unarySpace_rank C _).trans (max_eq_left (Rat.cast_nonneg.mpr hw.le))

variable (C : A.Coord ⊤)

theorem jet_good (hw : 0 < w) (hP : P ∈ Defined E F) (p : Nat.Primes) (r : ℝ) :
    (jet E w F P p r).Good ⊤ := ⟨rfl, _, jet_cost hw hP p r⟩

theorem pkt_bot (hw : 0 < w) (hP : P ∈ Algebraic E) (hr : r ≤ 0) :
    pkt C E w P r = ⊥ :=
  (eq_of_len_eq bot_le (by
    rw [DCut.len_bot, pkt_len C hw hP, max_eq_right (min_le_of_left_le hr)])).symm

theorem pkt_top (hw : 0 < w) (hP : P ∈ Algebraic E) (hr : (w : ℝ) ≤ r) :
    pkt C E w P r = ⊤ :=
  eq_of_len_eq le_top (by
    rw [DCut.len_top, pkt_len C hw hP, min_eq_right hr,
      max_eq_left (Rat.cast_nonneg.mpr hw.le)]
    exact (rank_Z C hw).symm)

theorem pkt_fee_le (hw : 0 < w) (hP : P ∈ Algebraic E) (hr : 0 ≤ r) (hrw : r ≤ w) :
    (Z C w).fee (pkt C E w P r) ≤
      r * (w * height E P + AG.jetCost E * logBall w r) := by
  simpa only [jetAllowance, max_eq_left hr, min_eq_left hrw] using pkt_fee C hw hP r

/-- Jet arrow is generically onto, since its dual range fills the target length. -/
theorem jet_surjective (hw : 0 < w) (hP : P ∈ Defined E F) (p : Nat.Primes) (r : ℝ) :
    Function.Surjective (C.map (jet E w F P p r)) := by
  have ha : P ∈ Algebraic E := Defined.algebraic F hP
  have h := pkt_len C hw ha r
  rw [pkt_eq C hw hP p, DCut.len_def, Hom.ofDual_drange] at h
  refine Hom.range_eq_top.mp (eq_of_len_eq le_top ?_)
  rw [← Hom.map_top, Hom.len_map, gap, top_inf_eq]
  exact h.trans (unarySpace_rank C _).symm

theorem pkt_dyad_fee (E : Geo) (hw : 0 < w) (P : Dyad) (hr : 0 ≤ r) (hrw : r ≤ w) :
    (Z C w).fee (pkt C E w P r) ≤ r * (AG.jetCost E * logBall w r) := by
  simpa only [Dyad.horiz_height, mul_zero, zero_add] using
    pkt_fee_le C hw (Dyad.horiz_algebraic E P) hr hrw

end OAI.NumberTheory.BSD.Horiz
