module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Panel.Fraction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Recognition

/-!
# The evaluation and principal-part matrix entries
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Panel

open Study Polynomial

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Cp p
variable {P : Panel p}

namespace Parts

open Pin

variable {b : Pin p} {x t : Pt P} {n : ℕ}

/-- Evaluation block. Taylor-expand `f` at x, retain n coefficients; return
coefficient k of the resulting polynomial in coordinate `Z=α z`.
Requires positive disk of analyticity. -/
def EvalEntry (α : K) (f : Pt P → K) (n k : ℕ) (x : Pt P) (v : K) : Prop :=
  ∃ b : Pin p, b.On x f ∧ v = b.jet x 0 n f k * α⁻¹^k

/-- Pole block (transposed). Input k for principal fraction of length n at x.
Read Taylor coefficient i at terminal t in coordinate `Z=α z`.
Requires positive disk of analyticity even if `t.z=x.z`. -/
def PoleEntry (α : K) (t : Pt P) (i n k : ℕ) (x : Pt P) (v : K) : Prop :=
  ∃ f, PoleNumerator α x n k f ∧
    ∃ (b : Pin p) (g : Pt P → K), b.On t g ∧
      (∀ w, dist w t ≤ ‖b.a‖ → g w * (w.z-x.z)^n = f w) ∧
      v = b.coef t g i * α⁻¹^i

/-- Entry of a jet matrix: length n; row k; column selected by gauge or
terminal with orders i,j.
For pole, this matrix is the transpose of `M_P`. -/
def Entry (α β : K) (l : Letter P) (i j n k : ℕ) (x : Pt P) (v : K) : Prop :=
  match l with
  | .outer g =>
    EvalEntry α (fun w => ((w.z-g.a)/g.d)^i * (β*w.u)^j) n k x v
  | .hole g =>
    EvalEntry α (fun w => (g.d/(w.z-g.a))^i * (β*w.u)^j) n k x v
  | .pole t .. =>
    PoleEntry α t i n k x v

def weight (α β : K) (l : Letter P) (i j : ℕ) : K :=
  match l with
  | .outer _ | .hole _ => β^j
  | .pole .. => α⁻¹^(i+1)

variable {α β v v' : Cp p} {i j k : ℕ} {l : Letter P}

lemma EvalEntry.unique {f : Pt P → K} (h : EvalEntry α f n k x v)
    (h' : EvalEntry α f n k x v') : v = v' := by
  obtain ⟨b,hb,rfl⟩ := h
  obtain ⟨c,hc,rfl⟩ := h'
  rw [jet,jet,coef_intrinsic hb hc]

lemma PoleEntry.unique (h : PoleEntry α t i n k x v) (h' : PoleEntry α t i n k x v')
    (ha : α ≠ 0) (hx : FullFiber x) : v = v' := by
  obtain ⟨f,hf,b,g,hg,he,rfl⟩ := h
  obtain ⟨f',hf',b',g',hg',he',rfl⟩ := h'
  have := hf.unique hf' ha hx
  subst f'
  rw [coef_cancel hg hg' x.z n]
  funext r
  rw [coef_congr he,coef_congr he',
    coef_intrinsic (hf.pureNum.on_disk b t) (hf.pureNum.on_disk b' t)]

lemma Entry.unique (h : Entry α β l i j n k x v) (h' : Entry α β l i j n k x v')
    (ha : α ≠ 0) (hx : FullFiber x) : v = v' := by
  cases l with
  | outer | hole => exact EvalEntry.unique h h'
  | pole => exact PoleEntry.unique h h' ha hx

lemma entry_jet (ha : α ≠ 0) (hb : ‖b.a‖ < l.radius) (hx : x ∈ l.region) :
    Entry α β l i j n k x
      (b.jet x 0 n (l.entry b i j) k * weight α β l i j * α⁻¹^k) := by
  have H (f : Pt P → K)
      (he : f = fun w => l.entry b i j w * weight α β l i j) :
      EvalEntry α f n k x (b.jet x 0 n (l.entry b i j) k * weight α β l i j * α⁻¹^k) := by
    subst f
    obtain ⟨_,h⟩ := (l.control hb).exists
    have hf := ((h i j).small (l.guard hb) hx).reg
    exact ⟨b,hf.mul (on_const _),by rw [jet_mul_const hf]⟩
  cases l with
  | outer g | hole g =>
    apply H
    funext w
    rw [Letter.entry, weight, mul_pow β]
    ring
  | pole t ht r hr =>
    have hx' : r ≤ dist x t := hx
    have hd := hb.trans_le hx'
    refine ⟨_,pole_num (b:=b) ha k,b,_,(fraction_on hd n k).mul (on_const (α⁻¹^(k+1))),?_,?_⟩
    · intro w hw
      rw [← fraction_disk hd n k w hw]
      ring
    · rw [coef_mul_const (fraction_on hd n k),Letter.pole_jet t ht r hr hb i j x hx',weight]
      unfold localFraction
      ring

/-- Layout of a jet matrix: columns by letter and orders, rows by
indices (usually in the range `[0,n)`). -/
structure Plan (Λ I J : Type) where
  n : ℕ
  letter : I → Λ
  i : I → ℕ
  j : I → ℕ
  row : J → ℕ

def signed (neg : Bool) (a : K) := if neg then -a else a

namespace Plan

variable {Λ I J : Type} (T : Plan Λ I J)

def tile (L : Λ → Letter P) (α β : K) (neg : Bool) : Tile p Λ I J where
  order := T.n
  letter := T.letter
  i := T.i
  j := T.j
  row := T.row
  weight s := weight α β (L (T.letter s)) (T.i s) (T.j s)
  rowWeight r := signed neg (α⁻¹ ^ T.row r)

variable {L : Λ → Letter P} {neg : Bool}

lemma entry (ha : α ≠ 0) (hb : ∀ l, ‖b.a‖ < (L l).radius)
    (hx : ∀ l, x ∈ (L l).region) (r : J) (s : I) :
    Entry α β (L (T.letter s)) (T.i s) (T.j s) T.n (T.row r) x
      (signed neg ((T.tile L α β neg).matrix L b x r s)) := by
  rw [Tile.matrix_apply _ r s (hb _) (hx _)]
  have H (a v : K) : signed neg (a * signed neg v) = a * v := by cases neg <;> simp [signed]
  simp only [tile,H]
  exact entry_jet ha (hb _) (hx _)

lemma fixed {E : Subfield K} (ha : α ∈ E) (hb : β ∈ E) : (T.tile L α β neg).Fixed E := by
  have H {a : K} (ha : a ∈ E) : signed neg a ∈ E := by cases neg <;> simp [signed,ha]
  refine ⟨fun s => ?_,fun _ => H (E.pow_mem (E.inv_mem ha) _)⟩
  simp only [tile]
  cases L (T.letter s) with
  | outer | hole => exact E.pow_mem hb _
  | pole => exact E.pow_mem (E.inv_mem ha) _

def Fits (d : ℕ) : Prop :=
  T.n ≤ d ∧ (∀ s, T.i s < d) ∧ (∀ s, T.j s ≤ d) ∧ (∀ r, T.row r ≤ d)

lemma bound {B : ℝ} (hB : 1 ≤ B) (ha : ‖α⁻¹‖ ≤ B) (hb : ‖β‖ ≤ B)
    {d : ℕ} (h : T.Fits d) : (T.tile L α β neg).Bound d (B^d) := by
  have H {u : K} (hu : ‖u‖ ≤ B) {m : ℕ} (hm : m ≤ d) : ‖u^m‖ ≤ B^d := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hu m).trans (pow_le_pow_right₀ hB hm)
  have H' {a : K} (ha : ‖a‖ ≤ B^d) : ‖signed neg a‖ ≤ B^d := by
    cases neg <;> simpa [signed]
  refine ⟨h.1,fun s => (h.2.1 s).le,fun s => ?_,fun r => H' (H ha (h.2.2.2 r))⟩
  simp only [tile]
  cases L (T.letter s) with
  | outer | hole => exact H hb (h.2.2.1 s)
  | pole => exact H ha (h.2.1 s)

end Plan

theorem fullFiber_of_roots
    (h : ∀ u, (baseEval P.F x.z).eval u = 0 → ∃ y : Pt P, y.z = x.z ∧ y.u = u) :
    FullFiber x := by
  have hm : (baseEval P.F x.z).Monic := P.monic.map _
  have hs (u) (hu : (baseEval P.F x.z).eval u = 0) :
      (Polynomial.derivative (baseEval P.F x.z)).eval u ≠ 0 := by
    obtain ⟨y,hy,rfl⟩ := h _ hu
    rw [← hy]
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) y.deriv)
  obtain ⟨u,hi,hu⟩ := roots_enum hm.ne_zero (P.monic.natDegree_map _) hs
  intro q hq he
  by_contra hn
  apply hn
  apply q.eq_zero_of_natDegree_lt_card_of_eval_eq_zero hi
  · intro i
    obtain ⟨y,hy,hy'⟩ := h _ (hu i)
    exact hy' ▸ he y hy
  · rw [mem_degreeLT,degree_eq_natDegree hn] at hq
    simpa using hq

open Filter Reel BLine

variable {S : StudyOf p}

theorem sheet_fullFiber {A : S.Star} (L : Sheet A) {y} (hy : pt y ∈ A.dom.set) :
    FullFiber (L.vision.scan.focus y) := by
  change FullFiber (L.vision.focus y)
  rw [L.vision.focus_eq hy]
  apply fullFiber_of_roots
  intro u hu
  obtain ⟨z,hz,hz'⟩ := L.surj (L.maps ⟨y,hy⟩) hu
  exact ⟨L.vision.obs z,hz,hz'⟩

/-- All manuscript evaluation and pole matrices on a scanned lift,
recognized with either sign as good fountains on all appropriate regions.
For poles use the transposed orientation. Entries characterized by
`Entry` (Taylor readings / principal-part prescription);
unique by `Entry.unique` when lift has full fibers.

`x` ranges over classical points, `V.spots` are the good ones.
Block row/column orders by arbitrary plans of linear size.
`Z = α z`, `U = β u` for use with scaled coordinates; gauges in
normalized coordinates (so dimensionless quantities unchanged).
-/
theorem matrices (V : Scan S) {Λ : Type} [Finite Λ] (L : Λ → Letter V.P)
    (α β : K) (ha : α ≠ 0) (halg : α ∈ algField p) (hblg : β ∈ algField p)
    (neg : Bool) (X Y : Block) (T : ∀ k, Plan Λ (X.idx k) (Y.idx k))
    (D : ℕ) (size : ∀ k, (T k).Fits (D*(k+1))) :
    ∃ F : Fountain p X Y, ∀ U : Region p,
      U ⊆ V.dom →
      (∀ x, pt x ∈ U → ∀ l, V.focus x ∈ (L l).region) →
      F.Good S U ∧ F.transpose.Good S U ∧
      ∀ x, pt x ∈ U →
        (F.obs x ∈ F.blue ↔ x ∈ V.spots) ∧
        ∀ k r s, Entry α β (L ((T k).letter s)) ((T k).i s) ((T k).j s)
          (T k).n ((T k).row r) (V.focus x) (signed neg (F.entry (F.obs x) k r s)) := by
  let B := max 1 (max ‖α⁻¹‖ ‖β‖)
  have hB : 1 ≤ B := le_max_left ..
  have haB : ‖α⁻¹‖ ≤ B := le_max_of_le_right (le_max_left ..)
  have hbB : ‖β‖ ≤ B := le_max_of_le_right (le_max_right ..)
  obtain ⟨b,hb⟩ := pin_for_letters L
  let TT k := (T k).tile L α β neg
  have bound (k) : (TT k).Bound (D*(k+1)) ((B^D)^(k+1)) := by
    rw [← pow_mul]
    exact (T k).bound hB haB hbB (size k)
  have fixed : ∀ᶠ E in stages p, ∀ k, (TT k).Fixed E := by
    filter_upwards [stages_mem halg,stages_mem hblg] with E h1 h2 k
    exact (T k).fixed h1 h2
  obtain ⟨C,hC⟩ := V.recognize L b hb X Y TT D (B^D) (one_le_pow₀ hB) bound fixed
  refine ⟨V.tiles L b TT C,fun U hu hv => ⟨(hC U hu hv).1,(hC U hu hv).2,fun x hx => ?_⟩⟩
  exact ⟨⟨fun h => ⟨hu hx,h.2⟩,fun h => ⟨hv x hx,h.2⟩⟩,fun k => (T k).entry ha hb (hv x hx)⟩

end Parts

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Panel
