module

public import OAI.NumberTheory.BSD.MRP.Recording
public import OAI.NumberTheory.BSD.C10.Local.Readout
import OAI.NumberTheory.BSD.Cat.NVol

/-!
# Recording experiments at Sites

Use the matched pair record grading with a variable bank, over the full
cube of noise parameters. The local three-step filtration distinguishes
success (outcome 1).

`Freeze` is the interface for interpreting cut families in this grading
as admissible families. This gives continuity of metrics on the full cube;
also, restricting to active variables and freezing all the others,
admissibility on a Letter.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.Startup

open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj MRP C10

variable {C : Stage}

/-- The full position set here indexes all sites on each side;
e.g., slots × positions. -/
abbrev Log (ι : Type) := Record ι (Fin 3)

abbrev Cube (ι : Type) := ι × Bool → Θ

variable [C.Full] [C.Tensor]

structure Lab (C : Stage) [C.Full] [C.Tensor] where
  s : Sites C
  good : s.Good

namespace Lab

variable (L : Lab C)

def above (x y : Θ) (o : Fin 3) : (L.s.H x ⊗ₒ L.s.H y).Cut :=
  if o = 0 then L.s.k x y else if o = 1 then L.s.t x y else ⊤

def below (x y : Θ) (o : Fin 3) : (L.s.H x ⊗ₒ L.s.H y).Cut :=
  if o = 0 then ⊥ else if o = 1 then L.s.k x y else L.s.t x y

section
variable (x y : Θ)

@[simp] lemma above_zero : L.above x y 0 = L.s.k x y := rfl
@[simp] lemma above_one : L.above x y 1 = L.s.t x y := rfl
@[simp] lemma above_two : L.above x y 2 = ⊤ := rfl
@[simp] lemma below_zero : L.below x y 0 = ⊥ := rfl
@[simp] lemma below_one : L.below x y 1 = L.s.k x y := rfl
@[simp] lemma below_two : L.below x y 2 = L.s.t x y := rfl

lemma below_le (o) : L.below x y o ≤ L.above x y o := by
  fin_cases o
  · exact bot_le
  · exact L.good.k_le_t ..
  · exact le_top

@[implicit_reducible]
def localSpan : SpanFil (L.s.H x ⊗ₒ L.s.H y) (Fin 3) where
  pre o := (L.above x y o).sub
  layer o := (L.below x y o).interval (L.above x y o)
  incl o := (L.above x y o).incl
  proj o := (L.below x y o).cls (L.above x y o)

lemma range_incl (o) : ((L.localSpan x y).incl o).range = L.above x y o :=
  Cut.range_incl _

@[no_expose] def weight (o : Fin 3) := ((L.localSpan x y).layer o).vol

lemma weight_nonneg (o) : 0 ≤ L.weight x y o := Obj.vol_nonneg _

lemma weight_eq (o) : L.weight x y o = len (L.above x y o) - len (L.below x y o) :=
  (Cut.vol_interval ..).trans (gap_of_ge (L.below_le ..))

lemma weight_one : L.weight x y 1 = L.s.success x y := L.weight_eq x y 1

private lemma raw_mass :
    ∑ o, L.weight x y o = (L.s.H x ⊗ₒ L.s.H y).vol := by
  simp only [Fin.sum_univ_three, weight_eq, above_zero, above_one, above_two,
    below_zero, below_one, below_two, len_top, Cut.len_bot]
  abel

lemma sum_weight [C.TensorVol] : ∑ o, L.weight x y o = 1 := by
  rw [raw_mass, TensorVol.vol_tens, L.good.vol_H, L.good.vol_H, mul_one]

lemma local_valid : (L.localSpan x y).Valid where
  surj _ := Cut.cls_surjective _ _
  cover := top_unique <| le_iSup_of_le 2 (by rw [range_incl, above_two])
  kernel o := by
    refine le_trans (b := L.below x y o) ?_ ?_
    · rintro _ ⟨z,hz,rfl⟩
      exact (Cut.cls_eq_zero ..).mp hz
    · fin_cases o
      · exact bot_le
      · refine le_trans ?_ ((L.localSpan x y).range_le_prior (i := 0) (by decide))
        rw [range_incl]; exact le_rfl
      · refine le_trans ?_ ((L.localSpan x y).range_le_prior (i := 1) (by decide))
        rw [range_incl]; exact le_rfl
  mass := by rw [finsum_eq_sum_of_fintype]; exact L.raw_mass ..

lemma local_chain : (L.localSpan x y).Chain := by
  simp only [SpanFil.Chain, range_incl]
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  fin_cases i
  · exact L.good.k_le_t ..
  · exact le_top

end

lemma continuous_weight [C.TensorVol] (o : Fin 3) :
    Continuous (fun z : Θ × Θ => L.weight z.1 z.2 o) := by
  simp only [weight_eq]
  fin_cases o
  · simpa using L.good.continuous_k
  · exact L.good.continuous_t.sub L.good.continuous_k
  · simp only [Fin.reduceFinMk, above_two, below_two, len_top,
      TensorVol.vol_tens, L.good.vol_H]
    exact continuous_const.sub L.good.continuous_t

variable {ι S : Type}

@[implicit_reducible]
def bank (θ : Cube ι) : Bank C ι where
  left i := L.s.H (θ (i, false))
  right i := L.s.H (θ (i, true))
  left_pos _ := by rw [L.good.vol_H]; exact one_pos
  right_pos _ := by rw [L.good.vol_H]; exact one_pos

lemma bank_vol [C.TensorVol] [Fintype ι] (θ : Cube ι) : (L.bank θ).obj.vol = 1 := by
  simp [Bank.obj, bank, L.good.vol_H, vol_tensor, TensorVol.vol_tens]

@[implicit_reducible]
def spans (θ : Cube ι) : (L.bank θ).Spans (Fin 3) :=
  fun i j => L.localSpan (θ (i, false)) (θ (j, true))

lemma valid (θ : Cube ι) : (L.spans θ).Valid :=
  ⟨fun _ _ => L.local_valid .., fun _ _ => L.local_chain ..⟩

lemma approx_above (o) : Approximable L.s.H L.s.H (fun x y => L.above x y o) := by
  fin_cases o
  · exact L.good.approx_k
  · exact L.good.approx_t
  · exact Approximable.top

lemma prefixCut (θ : Cube ι) (o) (i j) :
    (L.spans θ).prefixCut o i j = L.above (θ (i, false)) (θ (j, true)) o :=
  L.range_incl ..

/-- Common approximation size across all pair placements and noises. -/
lemma approx (ε : ℝ) (hε : 0 < ε) :
    ∃ m, ∀ {ι : Type} (θ : Cube ι) (o),
      Approximates (L.bank θ).left (L.bank θ).right ((L.spans θ).prefixCut o) m ε := by
  obtain ⟨m,hm⟩ := Approximable.exists_forall L.approx_above hε
  refine ⟨m, fun θ o => ?_⟩
  rw [show (L.spans θ).prefixCut o = _ from funext fun i => funext fun j => L.prefixCut θ o i j]
  exact (hm o).reindex (fun i => θ (i, false)) (fun j => θ (j, true))

section

variable [Finite ι] (π : S → Equiv.Perm ι)

abbrev stencil (θ : Cube ι) := (L.spans θ).stencil π

variable (X : S → C.Obj) (r : Log ι)

abbrev lanes (θ : Cube ι) : r.Compatible π → C.Obj :=
  (L.stencil π θ).lanes X r

variable [Finite S] {X}

abbrev gradeCut (θ : Cube ι) (U : (C.pi X).Cut) : (C.pi (L.lanes π X r θ)).Cut :=
  (L.stencil π θ).gradeCut U r

abbrev grade (θ : Cube ι) (F : (C.pi X).Flt) : (C.pi (L.lanes π X r θ)).Flt :=
  (L.stencil π θ).grade F r

end

variable [C.TensorVol] [Fintype ι] (π : S → Equiv.Perm ι) (X : S → C.Obj)

lemma vol_lane (r : Log ι) (θ : Cube ι) (a : r.Compatible π) :
    (L.lanes π X r θ a).vol =
      (X a).vol *
        ∏ i, L.weight (θ (i, false)) (θ (π a i, true)) (r.left i) := by
  rw [lanes, stencil, Bank.Spans.lanes_eq, TensorVol.vol_tens, vol_tensor]
  rfl

omit [Fintype ι] in
private lemma weight_comp {W : Θ → Θ → ℝ} {a b : ι × Bool}
    (h : Continuous (fun z : Θ × Θ => W z.1 z.2)) :
    Continuous (fun θ : Cube ι => W (θ a) (θ b)) :=
  h.comp (f := fun θ : Cube ι => (θ a, θ b)) ((continuous_apply a).prodMk (continuous_apply b))

lemma continuous_vol (r : Log ι) (a : r.Compatible π) :
    Continuous (fun θ => (L.lanes π X r θ a).vol) := by
  simp only [L.vol_lane]
  apply continuous_const.mul
  apply continuous_finsetProd
  intro i _
  exact weight_comp (W := fun x y => L.weight x y (r.left i)) (L.continuous_weight _)

variable [C.TensorFlat] [Fintype S] [Recording] [Stencil.Grading]

lemma laws (θ : Cube ι) : (L.stencil π θ).Laws X :=
  Stencil.Grading.laws (Recording.valid (L.valid θ) π) X

lemma cut_grade (r : Log ι) (θ : Cube ι) (F : (C.pi X).Flt) (t : ℝ) :
    cut (L.grade π r θ F) t = L.gradeCut π r θ (cut F t) :=
  (L.laws π X θ).cut_grade F r t

end Lab

variable {ι S : Type}

/-- Retained sites, matched to each other in each compatible sector,
all having successful recorded outcome. -/
structure Keep (π : S → Equiv.Perm ι) (r : Log ι) (A : Type) where
  left : A ↪ ι
  right : A ↪ ι
  mate : r.Compatible π → Equiv.Perm A
  mate_eq (a : r.Compatible π) (i) : π a (left i) = right (mate a i)
  success (i) : r.left (left i) = 1

namespace Keep

variable {A : Type} {π : S → Equiv.Perm ι} {r : Log ι} (k : Keep π r A)

def emb : A × Bool ↪ ι × Bool where
  toFun p := ((if p.2 then k.right else k.left) p.1, p.2)
  inj' := by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    obtain ⟨h,rfl⟩ := Prod.mk.inj h
    exact Prod.ext ((if b then k.right else k.left).injective h) rfl

@[simp] lemma emb_left (i) : k.emb (i,false) = (k.left i,false) := rfl
@[simp] lemma emb_right (i) : k.emb (i,true) = (k.right i,true) := rfl

/-- Restriction of parameters. -/
structure Frozen (η : Cube A → Cube ι) : Prop where
  kept (θ i) : η θ (k.emb i) = θ i
  outside {j} (hj : j ∉ Set.range k.emb) (θ θ') : η θ j = η θ' j

def letter (coeff : r.Compatible π → C.Obj) (w : StrongArtin.Marked.Law (r.Compatible π)) :
    Letter C A (r.Compatible π) :=
  ⟨⟨k.mate, w⟩, coeff⟩

end Keep

/-- Laws for the cuts where a record is fixed. Continuity on the full cube.
For freezing, `coeff` absorbs all the fixed layer objects. -/
structure FreezeLaws [Fintype ι] [Fintype S] (L : Lab C) (π : S → Equiv.Perm ι)
    (X : S → C.Obj) (r : Log ι) : Prop where
  mask (U : (C.pi X).Cut) (s : Set (r.Compatible π)) :
    Continuous (fun θ =>
      len (L.gradeCut π r θ U ⊓ (sectors (L.lanes π X r θ)).mask s))
  perm (U V : (C.pi X).Cut)
      {col : Type} [Finite col] (σ : r.Compatible π → Equiv.Perm col) :
    Continuous (fun θ => permLen σ (L.gradeCut π r θ U) (L.gradeCut π r θ V))
  freeze {A : Type} [Fintype A] {k : Keep π r A} {η : Cube A → Cube ι} (h : k.Frozen η) :
    ∃ coeff : r.Compatible π → C.Obj, ∀ w,
      let ℓ := k.letter coeff w
      ∃ e : ∀ θ a, L.lanes π X r (η θ) a ≅ₒ ℓ.rowObj L.s θ a,
        ∀ U : (C.pi X).Cut,
          ℓ.Adm L.s (fun θ => (Iso.pi (e θ)).hom.map (L.gradeCut π r (η θ) U))

class Freeze : Prop where
  laws {C : Stage} [C.Full] [C.Tensor] [C.TensorFlat] [C.TensorVol] [C.Rational]
      {ι S : Type} [Fintype ι] [Fintype S]
      (L : Lab C) (π : S → Equiv.Perm ι) (X : S → C.Obj) (r : Log ι) :
    FreezeLaws L π X r

end OAI.NumberTheory.BSD.C11.Startup
