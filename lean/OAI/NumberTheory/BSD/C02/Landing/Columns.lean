module

public import OAI.NumberTheory.BSD.C02.Transpose
public import OAI.NumberTheory.BSD.C02.Compare.Canvas
public import OAI.NumberTheory.BSD.C02.Compare.Arrow
public import OAI.NumberTheory.BSD.C02.Transfer.Coda
public import OAI.NumberTheory.BSD.C02.Landing.Show
public import OAI.NumberTheory.BSD.C02.Landing.Airplay
public import OAI.NumberTheory.BSD.C02.MatMore
import OAI.NumberTheory.RankCircuits.Place.Basic

/-!
# Reading columns on a trial

An arithmetic matrix enters twice:

* as an internal matrix over the local field, so it can furnish a
  `showcase` point,
* as an actual paired tape of the arithmetic comparison.

We prove these agree at the point-space level.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C02

open Landing Filter NumberField HeckeWeil.AR
open scoped RankCircuits Classical

section
variable {I : Type 1} {K : Type} [Field K] [CharZero K]
variable {cv : Canvas I K} [cv.toAtmos.Air] {D : Catalog Arena2} {A B : Row I}

theorem Coda.point_flute (c : Coda cv D) (g : Change cv.toAtmos A B) (p : Pitch A) :
    c.point 1 (flute g p) = c.W.showcase 1 g p := by
  let z := p.spin cv.toAtmos
  rw [c.point_def, emit, rep, emit_flute _ g z, c.recov.rep_act _ (c.stable.o _ _),
    c.recov.rep_o, c.W.showcase_eq _ _ z]

end

variable {B : Bench} {R : Run B} {v : B.V} {l : Gear} {I : Type 1}
variable {A E : Row Time}

theorem Bench.norm_intEmb_le_one (B : Bench) (v : B.V) (x : 𝓞 B.F) :
    ‖B.intEmb v x‖ ≤ 1 :=
  RankCircuits.finEmb_norm_le_one v.val.2 x

namespace Trial
variable (T : Trial R v l I)

theorem abv_eq (i : I) (x : B.K v) : (T.cv.tariff i).abv x = ‖x‖ := rfl

theorem scalar_nonpos (i : I) (x : B.K v) (hx : ‖x‖ ≤ 1) :
    (T.cv.tariff i).scalar x ≤ 0 := by
  by_cases h : x = 0
  · simp [h]
  · rw [HeckeWeil.T.Tariff.scalar_of_ne _ h]
    rw [Trial.abv_eq]
    exact WithBot.coe_le_coe.mpr (mul_nonpos_of_nonneg_of_nonpos
      (T.cv.tariff i).pos.le (Real.log_nonpos (norm_nonneg x) hx))

theorem weighM_small {A E : Row I} {m : (i : I) → Matrix (A i) (E i) (B.K v)}
    (h : ∀ i j k, ‖m i j k‖ ≤ 1) :
    T.cv.WeighM m 0 := by
  intro d hd
  exact Eventually.of_forall fun i j k =>
    (T.scalar_nonpos i _ (h i j k)).trans (WithBot.coe_le_coe.mpr hd.le)

variable (M : (t : Time) → Matrix (A t) (E t) (𝓞 B.F))

theorem integral_emb_aux :
    T.cv.WeighM (fun i => (M (T.time i)).map (B.intEmb v)) 0 :=
  T.weighM_small fun _ _ _ => B.norm_intEmb_le_one v _

/-- Integral time-matrix at the trial. -/
def embed : Mat T.cv.toAtmos (A ∘ T.time) (E ∘ T.time) :=
  ⟨_, 0, T.integral_emb_aux M⟩

theorem embed_apply (i : I) :
    T.embed M i = (M (T.time i)).map (B.intEmb v) := rfl

theorem integral_embed : (T.embed M).Integral := T.integral_emb_aux M

end Trial

/-- Family of integral unimodular bases and scores. -/
abbrev Gamut (B : Bench) (A : Row Time) :=
  (t : Time) → Comb (𝓞 B.F) (A t)

abbrev Gamut.cols (b : Gamut B A) : Row Time := fun t => (b t).col

def Gamut.Tame (b : Gamut B A) : Prop := ∃ M, ∀ t i, |(b t).score i| ≤ M

def Gamut.pitch (b : Gamut B A) (h : b.Tame) : Pitch b.cols := ⟨fun t => (b t).score, h⟩

namespace Trial
variable (T : Trial R v l I) (b : Gamut B A)

def columns : Change T.cv.toAtmos (b.cols ∘ T.time) (A ∘ T.time) where
  hom := T.embed (fun t => (b t).mat)
  inv := T.embed (fun t => (b t).inv)
  hom_inv := Mat.ext fun i => ((b (T.time i)).map (B.intEmb v)).right
  inv_hom := Mat.ext fun i => ((b (T.time i)).map (B.intEmb v)).left

theorem integral_columns : (T.columns b).Integral :=
  ⟨T.integral_embed _, T.integral_embed _⟩

theorem columns_hom (i : I) :
    (T.columns b).hom i = (b (T.time i)).mat.map (B.intEmb v) := rfl

theorem columns_inv (i : I) :
    (T.columns b).inv i = (b (T.time i)).inv.map (B.intEmb v) := rfl

abbrev notes (h : b.Tame) : Pitch (b.cols ∘ T.time) :=
  (b.pitch h).retime T.time

theorem right_columns (h : b.Tame) (s : ℝ) :
    T.right (Duo.columns B b) s = flute (T.columns b) (s • T.notes b h) := by
  funext i
  unfold Trial.right Duo.getRight Duo.columns
  dsimp only [Comb.spit]
  rw [dilate_core]; rfl

theorem left_columns (h : b.Tame) (s : ℝ) :
    T.left (Duo.columns B b) s =
      flute (T.columns b).symm.transpose (s • (-T.notes b h)) := by
  funext i
  unfold Trial.left Duo.getLeft Duo.columns
  dsimp only [Comb.spit]
  rw [dilate_core]; rfl

end Trial

/-! ## Tests -/

abbrev Reed.gamut (m : Reed A) (B : Bench) : Gamut B A :=
  fun t => (m t).map (Int.castRingHom _)

theorem Reed.Neat.tame {m : Reed A} (h : m.Neat) (B : Bench) :
    (m.gamut B).Tame := h.scores

namespace Trial
variable (T : Trial R v l I)

abbrev basis (m : Reed A) :
    Change T.cv.toAtmos (m.col ∘ T.time) (A ∘ T.time) :=
  T.columns (m.gamut B)

theorem integral_basis (m : Reed A) : (T.basis m).Integral :=
  T.integral_columns _

theorem basis_hom (m : Reed A) (i : I) (j : A (T.time i)) (k : m.col (T.time i)) :
    (T.basis m).hom i j k = ↑((m (T.time i)).mat j k) :=
  map_intCast (B.intEmb v) _

theorem basis_inv (m : Reed A) (i : I) (j : m.col (T.time i)) (k : A (T.time i)) :
    (T.basis m).inv i j k = ↑((m (T.time i)).inv j k) :=
  map_intCast (B.intEmb v) _

theorem basis_diag (f : (t : Time) → A t → ℝ) :
    T.basis (Reed.diag A f) = .refl _ _ := by
  ext i j k
  rw [basis_hom]
  change (↑((Comb.diag ℤ _ (f _)).mat j k) : B.K v) = _
  rw [Comb.mat_diag]
  change A (T.time i) at j k
  change (↑((1 : Matrix _ _ ℤ) j k) : B.K v) = (1 : Matrix _ _ (B.K v)) j k
  rw [Matrix.one_apply, Matrix.one_apply]
  split <;> norm_cast

theorem basis_dilate (m : Reed A) (s : ℝ) :
    T.basis (m.dilate s) = T.basis m := rfl

set_option backward.isDefEq.respectTransparency false in
theorem basis_reix (m : Reed A) (e : Row.Iso A E) :
    T.basis (m.reix e) = (T.basis m).trans (.perm _ (fun i => e (T.time i))) := by
  ext i j k
  rw [basis_hom, Change.trans_hom, Change.perm_hom, Mat.perm_mul_apply, basis_hom]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem basis_prod (m : Reed A) (n : Reed E) :
    T.basis (m.prod n) = (T.basis m).prod (T.basis n) := by
  ext i ⟨j,j'⟩ ⟨k,k'⟩
  rw [basis_hom, Change.prod_hom, Mat.kron_apply, Matrix.kroneckerMap_apply, basis_hom,
    basis_hom]
  exact Int.cast_mul _ _

theorem basis_sum (m : Reed A) (n : Reed E) :
    T.basis (m.sum n) = (T.basis m).sum (T.basis n) := by
  ext i j k
  rw [basis_hom, Change.sum_hom]
  rcases j with j|j <;> rcases k with k|k
  · exact (T.basis_hom m ..).symm
  · exact Int.cast_zero
  · exact Int.cast_zero
  · exact (T.basis_hom n ..).symm

end Trial

/-! ## Graphs -/

abbrev Gamut.graph {A E : Row Time} (B : Bench)
    (M : (t : Time) → Matrix (E t) (A t) (𝓞 B.F)) : Gamut B (A+E) :=
  fun t => Comb.graph (A t) (E t) (M t)

theorem Gamut.graph_tame {A E : Row Time} (B : Bench)
    (M : (t : Time) → Matrix (E t) (A t) (𝓞 B.F)) :
    (Gamut.graph B M).Tame := by
  refine ⟨1, ?_⟩
  rintro t (i|i)
  · exact (abs_one (α := ℝ)).le
  · exact (abs_zero (α := ℝ)).trans_le zero_le_one

theorem Trial.columns_graph (T : Trial R v l I)
    (M : (t : Time) → Matrix (E t) (A t) (𝓞 B.F)) :
    T.columns (Gamut.graph B M) = .lower (T.embed M) := by
  ext i j k
  rw [Trial.columns_hom, Matrix.map_apply, Change.lower_hom]
  unfold Gamut.graph
  rw [Comb.mat_graph]
  rcases j with j|j <;> rcases k with k|k
  · simp [Matrix.one_apply, Mat.fst, Mat.pair_apply, Mat.copair_apply]
  · exact map_zero _
  · rfl
  · simp [Matrix.one_apply, Mat.pair_apply, Mat.copair_apply]

end OAI.NumberTheory.BSD.C02
