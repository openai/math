module

public import OAI.NumberTheory.Langlands.MGL.Frame

/-! # Growing compact-open columns -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS
open _root_.MeasureTheory Filter MGL
open scoped Topology NNReal ENNReal

variable {n m : ℕ}

def padLast {α : Type} (x : Fin n → α) (a : α) : Fin (n+1) → α := Fin.snoc x a

@[simp] lemma padLast_cast {α : Type} (x : Fin n → α) (a) (i : Fin n) :
    padLast x a i.castSucc = x i := Fin.snoc_castSucc ..

@[simp] lemma padLast_last {α : Type} (x : Fin n → α) (a) :
    padLast x a (Fin.last n) = a := Fin.snoc_last ..

def spread : (n : ℕ) → Filter (Fin n → ℕ)
  | 0 => ⊤
  | n+1 => ((spread n).curry atTop).map (fun p => padLast p.1 p.2)

lemma spread_succ {P : (Fin (n+1) → ℕ) → Prop} :
    (∀ᶠ r in spread (n+1), P r) ↔ ∀ᶠ r in spread n, ∀ᶠ k in atTop, P (padLast r k) := by
  rw [spread]
  rfl

lemma spread_high (j : Fin n) : Tendsto (fun r => r j) (spread n) atTop := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine tendsto_def.mpr fun s hs => spread_succ.mpr ?_
    cases j using Fin.lastCases with
    | last =>
      exact Eventually.of_forall fun r => (eventually_mem_set.mpr hs).mono fun i hi => by
        simpa using hi
    | cast j =>
      filter_upwards [(ih j).eventually (eventually_mem_set.mpr hs)] with r hr
      exact Eventually.of_forall fun i => by simpa using hr

instance : (spread n).NeBot := by
  induction n with
  | zero => unfold spread; infer_instance
  | succ n ih =>
    constructor
    intro h
    have : ∀ᶠ _ in spread (n+1), False := by rw [h]; simp
    obtain ⟨_,e⟩ := (spread_succ.mp this).exists
    exact e.exists.choose_spec

lemma spread_pair (P : ℕ → ℕ → Prop) (hp : ∀ i, ∀ᶠ j in atTop, P i j) {i j : Fin n}
    (h : i < j) : ∀ᶠ r in spread n, P (r i) (r j) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    apply spread_succ.mpr
    cases i using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last j) h).elim
    | cast i =>
      cases j using Fin.lastCases with
      | last => exact Eventually.of_forall fun r => by simpa using hp (r i)
      | cast j =>
        filter_upwards [ih (show i < j from h)] with r hr
        exact Eventually.of_forall fun k => by simpa using hr

lemma spread_tail {d : ℕ} (h : d+m=n) :
    Tendsto (fun r => r ∘ catR h) (spread n) (spread m) := by
  subst n
  induction m with
  | zero =>
    rw [show spread 0 = ⊤ by rfl]
    exact tendsto_top
  | succ m ih =>
    have eq (r : Fin (d+m) → ℕ) (k) :
        padLast r k ∘ catR (a:=d) (b:=m+1) rfl = padLast (r ∘ catR rfl) k := by
      funext i
      cases i using Fin.lastCases with
      | last => exact (padLast_last r k).trans (padLast_last ..).symm
      | cast i =>
        rw [padLast_cast]
        exact padLast_cast r k (catR (a:=d) rfl i)
    refine tendsto_def.mpr fun s hs => (spread_succ (n:=d+m)).mpr ?_
    simpa only [eq] using ih.eventually (spread_succ.mp (eventually_mem_set.mpr hs))

variable {K : Type} [NontriviallyNormedField K]

structure Boxes (K : Type) [NontriviallyNormedField K] (m : ℕ) where
  col : ℕ → AddSubgroup (Fin m → K)
  compact (i) : IsCompact (col i : Set (Fin m → K))
  open_col (i) : IsOpen (col i : Set (Fin m → K))
  big : ∀ ⦃s : Set (Fin m → K)⦄, IsCompact s → ∀ᶠ i in atTop, s ⊆ (col i : Set (Fin m → K))

namespace Boxes
variable (B : Boxes K m)

def cut (r : Fin n → ℕ) : Set (Matrix (Fin m) (Fin n) K) :=
  {X | ∀ j, X.col j ∈ B.col (r j)}

lemma open_cut (r : Fin n → ℕ) : IsOpen (B.cut r) := by
  rw [cut, Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun j => (B.open_col _).preimage ?_
  exact continuous_pi fun _ => (continuous_apply_apply _ _)

lemma compact_cut (r : Fin n → ℕ) : IsCompact (B.cut r) := by
  have c := isCompact_univ_pi fun i => B.compact (r i)
  let f : Matrix (Fin m) (Fin n) K ≃ₜ (Fin n → Fin m → K) := matTransposeHomeo
  convert f.isCompact_preimage.mpr c using 1
  ext
  simp [cut, Set.mem_pi]
  rfl

lemma big_cut {s : Set (Matrix (Fin m) (Fin n) K)} (h : IsCompact s) :
    ∀ᶠ r in spread n, s ⊆ B.cut r := by
  have c j : Continuous (fun X : Matrix (Fin m) (Fin n) K => X.col j) :=
    continuous_pi fun _ => continuous_apply_apply _ _
  filter_upwards [eventually_all.mpr fun j => (spread_high j).eventually
    (B.big (h.image (c j)))] with r hr X hx j
  exact hr j ⟨X,hx,rfl⟩


def ucut (r : Fin m → ℕ) : Set (unip m K) :=
  {v | v.val.val ∈ B.cut r}

lemma compact_ucut (r : Fin m → ℕ) : IsCompact (B.ucut r) := by
  let proj (X : Matrix (Fin m) (Fin m) K) (p : (Blocks.ones m).Upper) := X p.val.1 p.val.2
  let back := ((Blocks.ones m).unipotentEquiv (R := K)).symm
  have c : Continuous proj := continuous_pi fun _ => continuous_apply_apply _ _
  have cb : Continuous back := (Blocks.ones m).continuous_unipotentEquiv_symm
  have cl : IsClosed (B.ucut r) :=
    (B.compact_cut r).isClosed.preimage (Units.continuous_val.comp continuous_subtype_val)
  refine ((B.compact_cut r).image (cb.comp c)).of_isClosed_subset cl ?_
  intro v hv
  exact ⟨v.val.val,hv,(Blocks.ones m).unipotentEquiv.symm_apply_apply _⟩

def snocZero (K : Type) [AddCommGroup K] (n : ℕ) :
    (Fin n → K) →+ (Fin (n+1) → K) where
  toFun x := padLast x 0
  map_add' _ _ := by funext i; cases i using Fin.lastCases <;> simp
  map_zero' := by funext i; cases i using Fin.lastCases <;> simp

lemma cont_zero : Continuous (snocZero K n) := by
  change Continuous (fun x : Fin n → K => padLast x 0)
  refine continuous_pi fun i => ?_
  cases i using Fin.lastCases
  · simp only [padLast_last]; exact continuous_const
  · simp only [padLast_cast]; exact continuous_apply _

variable (B : Boxes K (n+1))

def pred : Boxes K n where
  col i := (B.col i).comap (snocZero K n)
  open_col i := (B.open_col i).preimage cont_zero
  compact i := by
    have c : Continuous (fun x : Fin (n+1) → K => x ∘ Fin.castSucc) :=
      continuous_pi fun _ => continuous_apply _
    refine ((B.compact i).image c).of_isClosed_subset
      ((B.compact i).isClosed.preimage cont_zero) ?_
    intro x hx
    exact ⟨snocZero K n x,hx,funext (padLast_cast x 0)⟩
  big {s} h := by
    filter_upwards [B.big (h.image cont_zero)] with i hi x hx
    exact hi ⟨x,hx,rfl⟩


lemma ucut_succ (r : Fin n → ℕ) :
    ∀ᶠ i in atTop, ∀ u x, uframe u x ∈ B.ucut (padLast r i) ↔
      u ∈ B.pred.ucut r ∧ x ∈ B.pred.col i := by
  let t := padLast (0 : Fin n → K) 1
  filter_upwards [B.big (isCompact_singleton (x:=t))] with i hi u x
  have ht : t ∈ B.col i := hi rfl
  have left (j : Fin n) : (frame u.val x).val.col j.castSucc =
      snocZero K n (u.val.val.col j) := by
    change _ = padLast _ _
    funext k
    cases k using Fin.lastCases with
    | last =>
      rw [padLast_last, Matrix.col_apply, apply_last_of_mem_mirab (frame_mirab ..),
        Matrix.one_apply, ite_eq_right (Fin.castSucc_ne_last j).symm]
    | cast => rw [padLast_cast]; exact frame_apply ..
  have right : (frame u.val x).val.col (Fin.last n) ∈ B.col i ↔ x ∈ B.pred.col i := by
    have eq : (frame u.val x).val.col (Fin.last n) = padLast x 0 + t := by
      funext k
      cases k using Fin.lastCases with
      | last =>
        rw [Matrix.col_apply, apply_last_of_mem_mirab (frame_mirab ..)]
        simp [t]
      | cast =>
        rw [Matrix.col_apply, frame_last]
        simp [t]
    rw [eq, (B.col i).add_mem_cancel_right ht]
    rfl
  change (∀ j, (frame u.val x).val.col j ∈ B.col (padLast r i j)) ↔ _
  constructor
  · intro h
    refine ⟨fun j => ?_, right.mp (by simpa using h (Fin.last n))⟩
    specialize h j.castSucc
    rw [left, padLast_cast] at h
    exact h
  · rintro ⟨h,hx⟩ j
    cases j using Fin.lastCases with
    | last => rw [padLast_last, right]; exact hx
    | cast j => rw [left, padLast_cast]; exact h j

end Boxes
end OAI.NumberTheory.Langlands.FiniteRS
