module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork.Sees
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Raw
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op.Writes
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Album

/-!
# Mask graph in raw fabric

We define masked operations via the graph of a relation *before*
modding out by unobserved cuts. To specify a read, migrate to the
stage fibers and use there the all-cell congruence criterion of
`Sees`. This means that even a job affecting unboundedly many cells
admits one criterion on the row representatives.

Here: stability of this graph and uniqueness modulo cuts.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork

open DC Filter Studio Scale
open scoped ENNReal

/-! ## Row coordinates after migration -/

section

open Studio.Lens

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
  {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}
  (U : Raw P b T) (I : ℕ → Type)

/-- Row of a migrated cochain. -/
abbrev row (x : (U.F I).A) (ω : T.Ω) (i : I (T.idx ω)) : (U.base (T.idx ω)).A :=
  T.rep ((U.migrate I).f x) ω i

variable {I}

lemma row_add (x y : (U.F I).A) :
    ∀ᶠ ω in T.env, ∀ i, row U I (x+y) ω i = row U I x ω i + row U I y ω i := by
  unfold row
  rw [map_add]
  filter_upwards [T.rep_add ((U.migrate I).f x) ((U.migrate I).f y)] with ω h
  intro i; exact congrFun h i

lemma row_sub (x y : (U.F I).A) :
    ∀ᶠ ω in T.env, ∀ i, row U I (x-y) ω i = row U I x ω i - row U I y ω i := by
  unfold row
  rw [map_sub]
  filter_upwards [T.rep_sub ((U.migrate I).f x) ((U.migrate I).f y)] with ω h
  intro i; exact congrFun h i

lemma row_zero (I) :
    ∀ᶠ ω in T.env, ∀ i, row U I 0 ω i = 0 := by
  filter_upwards [row_sub U (I := I) 0 0] with ω h
  intro i; simpa using h i

lemma row_d (x : (U.F I).A) :
    ∀ᶠ ω in T.env, ∀ i, row U I ((U.F I).A.d x) ω i =
      (U.base (T.idx ω)).A.d (row U I x ω i) := by
  unfold row
  rw [← Hom.d_f]
  exact T.rep_dc_d _ _

lemma row_p (j) (x : (U.F I).A) :
    ∀ᶠ ω in T.env, ∀ i, row U I ((U.F I).A.p j x) ω i =
      (U.base (T.idx ω)).A.p j (row U I x ω i) := by
  unfold row
  rw [← Hom.p_f]
  exact T.rep_dc_p _ _ _

lemma row_w (u : U.OK) {d : HD I K} {d' : RowSeq I (Paint K)} (hd : Draw d d')
    {x : (U.F I).A} (hx : x ∈ ((U.F I).w d).space) :
    ∀ᶠ ω in T.env, ∀ i,
      row U I x ω i ∈ ((U.base (T.idx ω)).w (d' _ i)).space := by
  rw [← u.migrate_w, T.fleet_w _ hd, T.mem_lane] at hx
  exact hx

lemma row_den_iff {d : HD I K} {d' : RowSeq I (Paint K)} (hd : Draw d d')
    {c : Set (HD I K)} {c' : RowSeq I (Set (Paint K))} (hc : Cart c c')
    (x : (U.F I).A) :
    (U.migrate I).f x ∈ ((U.pool I).den c d).space ↔
    ∀ᶠ ω in T.env, ∀ i,
      row U I x ω i ∈ ((U.base (T.idx ω)).den (c' _ i) (d' _ i)).space := by
  rw [T.fleet_den _ hc hd, T.mem_lane]

variable {m : ℕ}

/-- Image at a row of a tap. -/
def back (n : ℕ) (j : Dot m) :
    U.M n →ₗ[(E n).R] (U.base n).A :=
  ((burst (E n).R (U.M n) _).comp
    (pad (insertDepth n) (E n).R _ m).f).comp
      (LinearMap.single (E n).R (fun _ => U.M n) j)

lemma row_tap (j : Dot m) (x : U.ambient I) :
    ∀ᶠ ω in T.env, ∀ i, row U I (tap T.target.R _ j x) ω i =
      back U (T.idx ω) j (T.rep x ω i) := by
  unfold row
  rw [← burst_single]
  filter_upwards [U.rep_migrate I m (Pi.single j x),
    T.rep_zero (X := fun n => I n → U.M n)] with ω h hz
  intro i
  rw [h]
  have e : (fun k => T.rep ((Pi.single j x : Dot m → U.ambient I) k) ω i) =
      Pi.single j (T.rep x ω i) := by
    funext k
    by_cases hk : k = j
    · subst k; simp
    simp [hk, hz]
  rw [e]
  rfl

/-- A tapped row witness is still in the requested denominator or numerator,
given membership at the shifted bill. -/
lemma back_w (u : U.OK) {n : ℕ} (hn : m ≤ n) (j : Dot m) (d : Paint K)
    {x : U.M n} (hx : x ∈ (P.bar b).sat (U.X n) (d + (rowScore K n).bill j)) :
    back U n j x ∈ ((U.base n).w d).space := by
  apply ((u.reveals_base n).pad_w _ (rowScore K n) m
    (fun k hk => row_block K n k (lt_of_lt_of_le hk hn)) d (Pi.single j x)).mpr
  intro i
  by_cases hi : i = j
  · subst i; simpa
  · simp [hi]

private lemma paired_smul {X : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module (E n).R (X n)]
    (Rel : ∀ n, Submodule (E n).R (X n × X n))
    (a : T.target.R) (x y : T.Obj X)
    (h : ∀ᶠ ω in T.env, (T.rep x ω, T.rep y ω) ∈ Rel (T.idx ω)) :
    ∀ᶠ ω in T.env, (T.rep (a • x) ω, T.rep (a • y) ω) ∈ Rel (T.idx ω) := by
  have cmp (x y : T.Obj X) :
      (∀ᶠ ω in T.env, (T.rep x ω, T.rep y ω) ∈ Rel (T.idx ω)) ↔
      T.splitLinear.symm (x, y) ∈ T.submodule Rel := by
    rw [T.mem_submodule]
    apply eventually_congr
    filter_upwards [T.rep_pair x y] with ω h
    change _ ↔ T.rep (T.pair x y) ω ∈ _
    rw [h]
  rw [cmp] at h ⊢
  change T.splitLinear.symm (a • (x, y)) ∈ _
  rw [map_smul]
  exact Submodule.smul_mem _ _ h

/-- Rowwise linear conditions on two cochains are stable under
scalar multiplication. -/
lemma row_smul (Rel : ∀ n, I n → (U.base n).A → (U.base n).A → Prop)
    (zero : ∀ n i, Rel n i 0 0)
    (add : ∀ n i, ∀ ⦃x y x' y'⦄, Rel n i x y → Rel n i x' y' → Rel n i (x+x') (y+y'))
    (smul : ∀ n i, ∀ (a : (E n).R), ∀ ⦃x y⦄, Rel n i x y → Rel n i (a•x) (a•y))
    (a : T.target.R) {x y : (U.F I).A}
    (h : ∀ᶠ ω in T.env, ∀ i, Rel (T.idx ω) i (row U I x ω i) (row U I y ω i)) :
    ∀ᶠ ω in T.env, ∀ i, Rel (T.idx ω) i (row U I (a•x) ω i) (row U I (a•y) ω i) := by
  unfold row
  rw [map_smul, map_smul]
  let X (n : ℕ) := I n → (U.base n).A
  let S (n : ℕ) : Submodule (E n).R (X n × X n) := {
    carrier := {p | ∀ i, Rel n i (p.1 i) (p.2 i)}
    zero_mem' := zero n
    add_mem' := fun hx hy i => add n i (hx i) (hy i)
    smul_mem' := fun a _ hx i => smul n i a (hx i)
  }
  exact paired_smul S a ((U.migrate I).f x) ((U.migrate I).f y) h

end

/-! ## Cut data -/

variable {I : ℕ → Type}
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable (I K) in
/-- A mark cut whose rowwise representatives have been partitioned.
The partitions need no regularity in the row or batch indices. -/
structure Knot where
  axis : ℕ
  pole : HP I K
  rl : ∀ n, I n → Clasp (Pole K)
  draw_pole : Draw pole (fun n i => (rl n i).total)

/-- One integer per cell. -/
abbrev Color (a b : Knot I K) :=
  ∀ n (i : I n), (a.rl n i).J → (b.rl n i).J → ℤ

namespace Knot
variable (a b c : Knot I K)

def cut : HD I K := mark a.axis a.pole

def cut' (n : ℕ) (i : I n) : Paint K :=
  mark a.axis (a.rl n i).total

abbrev pieces (n : ℕ) (i : I n) : (a.rl n i).J → Paint K :=
  (a.rl n i).cuts (mark a.axis)

lemma draw_cut : Draw a.cut a.cut' := a.draw_pole.mark a.axis

lemma pole_nonneg : 0 ≤ a.pole :=
  (draw_zero.le a.draw_pole).mpr
    (Eventually.of_forall fun n i => (a.rl n i).total_nonneg)

lemma cut_nonneg : 0 ≤ a.cut := mark_nonneg.mpr a.pole_nonneg

lemma cut'_nonneg (n i) : 0 ≤ a.cut' n i :=
  mark_nonneg.mpr (a.rl n i).total_nonneg

lemma pieces_le (n i j) : a.pieces n i j ≤ a.cut' n i :=
  mark_le_mark.mpr ((a.rl n i).piece_le j)

lemma cart₂ : Cart {a.cut, b.cut} (fun n i => {a.cut' n i, b.cut' n i}) :=
  (Cart.singleton b.draw_cut b.cut_nonneg).insert a.draw_cut a.cut_nonneg

lemma cart₃ : Cart {a.cut, b.cut, c.cut}
    (fun n i => {a.cut' n i, b.cut' n i, c.cut' n i}) :=
  (b.cart₂ c).insert a.draw_cut a.cut_nonneg

lemma forest₂ (ab : a.axis ≠ b.axis) :
    Forest (hRoad I K) {a.cut, b.cut} := by
  refine ⟨.cons (.tag a.axis a.pole) (.cons (.tag b.axis b.pole) .nil), ?_, ?_⟩
  · simp [Route.Legal, Route.used, ab, pole_nonneg]
  · simp [Route.cuts, cut]

lemma forest₃ (ab : a.axis ≠ b.axis) (ac : a.axis ≠ c.axis) (bc : b.axis ≠ c.axis) :
    Forest (hRoad I K) {a.cut, b.cut, c.cut} := by
  refine ⟨.cons (.tag a.axis a.pole)
    (.cons (.tag b.axis b.pole) (.cons (.tag c.axis c.pole) .nil)), ?_, ?_⟩
  · simp [Route.Legal, Route.used, ab, ac, bc, pole_nonneg]
  · simp [Route.cuts, cut]

end Knot

/-! ## Reads: the mask graph -/

variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
  {P : Packets K} {β : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}
  (U : Raw P β T)

abbrev space (n) (d : Paint K) : Submodule (E n).R (U.base n).A :=
  ((U.base n).w d).space

variable {a b c : Knot I K}

structure Reading (k : Color a b) (d : HD I K) (x y : (U.F I).A) : Prop where
  src : x ∈ ((U.F I).w d).space
  tgt : y ∈ ((U.F I).w d).space
  sees : ∀ᶠ ω in T.env, ∀ i,
    Sees (space U (T.idx ω)) (reps d (T.idx ω) i) (a.pieces _ i) (b.pieces _ i) (k _ i)
      (row U I x ω i) (row U I y ω i)

lemma reading_of {k : Color a b} {d : HD I K} {d' : RowSeq I (Paint K)}
    (hd : Draw d d') {x y : (U.F I).A} (hx : x ∈ ((U.F I).w d).space)
    (hy : y ∈ ((U.F I).w d).space)
    (h : ∀ᶠ ω in T.env, ∀ i,
      Sees (space U (T.idx ω)) (d' (T.idx ω) i) (a.pieces _ i) (b.pieces _ i) (k _ i)
        (row U I x ω i) (row U I y ω i)) :
    Reading U k d x y := by
  refine ⟨hx, hy, ?_⟩
  filter_upwards [h, T.eventually hd.eventually] with ω h eq i
  rw [eq i]
  exact h i

namespace Reading

variable {U} {k : Color a b} {d : HD I K} {x y z : (U.F I).A}

lemma larger (h : Reading U k d x y) {e} (l : d ≤ e) :
    Reading U k e x y := by
  refine ⟨(U.F I).mono l h.src, (U.F I).mono l h.tgt, ?_⟩
  filter_upwards [h.sees, T.eventually (((draw d).le (draw e)).mp l)] with ω h le i
  have mono (p : Paint K) : space U (T.idx ω) (reps d (T.idx ω) i - p) ≤
      space U (T.idx ω) (reps e (T.idx ω) i - p) :=
    (U.base _).mono (sub_le_sub (le i) le_rfl)
  exact (h i).larger (fun _ => mono _) (fun _ => mono _)

lemma zero : Reading U k d 0 0 := by
  refine ⟨zero_mem _, zero_mem _, ?_⟩
  filter_upwards [row_zero U I] with ω h i
  rw [h i]; exact .zero

lemma add (h : Reading U k d x y) {x' y'} (h' : Reading U k d x' y') :
    Reading U k d (x+x') (y+y') := by
  refine ⟨add_mem h.src h'.src, add_mem h.tgt h'.tgt, ?_⟩
  filter_upwards [h.sees, h'.sees, row_add U x x', row_add U y y'] with ω h h' ex ey i
  rw [ex i, ey i]
  exact (h i).add (h' i)

lemma smul (h : Reading U k d x y) (r : T.target.R) :
    Reading U k d (r • x) (r • y) := by
  refine ⟨Submodule.smul_mem _ _ h.src, Submodule.smul_mem _ _ h.tgt, ?_⟩
  exact row_smul U
    (fun n i => Sees (space U n) (reps d n i) (a.pieces n i) (b.pieces n i) (k n i))
    (fun _ _ => .zero) (fun _ _ _ _ _ _ => Sees.add) (fun _ _ c _ _ h => h.smul c)
    r h.sees

lemma diff (h : Reading U k d x y) :
    Reading U k d ((U.F I).A.d x) ((U.F I).A.d y) := by
  refine ⟨DC.Sub.d_mem _ h.src, DC.Sub.d_mem _ h.tgt, ?_⟩
  filter_upwards [h.sees, row_d U x, row_d U y] with ω h ex ey i
  rw [ex i, ey i]
  exact (h i).send _ (fun _ _ => DC.Sub.d_mem _) (fun _ _ => DC.Sub.d_mem _)

lemma grade (h : Reading U k d x y) (j) :
    Reading U k d ((U.F I).A.p j x) ((U.F I).A.p j y) := by
  refine ⟨DC.Sub.p_mem _ _ h.src, DC.Sub.p_mem _ _ h.tgt, ?_⟩
  filter_upwards [h.sees, row_p U j x, row_p U j y] with ω h ex ey i
  rw [ex i, ey i]
  exact (h i).send _ (fun _ _ => DC.Sub.p_mem _ _) (fun _ _ => DC.Sub.p_mem _ _)

lemma addKey (h : Reading U k d x y) {l : Color a b} (h' : Reading U l d x z) :
    Reading U (k+l) d x (y+z) := by
  refine ⟨h.src, add_mem h.tgt h'.tgt, ?_⟩
  filter_upwards [h.sees, h'.sees, row_add U y z] with ω h h' e i
  rw [e i]
  exact (h i).addKey (h' i)

lemma comp (h : Reading U k d y z) {l : Color a b} (h' : Reading U l d x y) :
    Reading U (k*l) d x z := by
  refine ⟨h'.src, h.tgt, ?_⟩
  filter_upwards [h.sees, h'.sees] with ω h h' i
  exact (h i).comp (h' i)

lemma swap (h : Reading U k d x y) :
    Reading U (a := b) (b := a) (fun n i j k' => k n i k' j) d x y := by
  refine ⟨h.src, h.tgt, ?_⟩
  filter_upwards [h.sees] with ω h i
  exact (h i).swap

lemma one (h : x ∈ ((U.F I).w d).space) :
    Reading U (1 : Color a b) d x x := by
  refine ⟨h, h, Eventually.of_forall fun _ _ => ?_⟩
  intro i j
  change _ - (1 : ℤ) • _ ∈ _
  rw [one_smul, sub_self]
  exact zero_mem _

end Reading

def story (k : Color a b) :
    Fabric.Op.Story (U.F I) (U.F I) (fun d => d) where
  reads := Reading U k
  src := Reading.src
  tgt := Reading.tgt
  post h he := h.larger he
  zero _ := .zero
  add h h' := h.add h'
  smul r h := h.smul r
  diff := Reading.diff
  grade j h := h.grade j

/-! ## Uniqueness -/

variable (I) in
/-- Hypotheses for uniqueness of mask reads via migration. -/
structure Bridge : Prop where
  ok : U.OK
  slats (n : ℕ) (j : ℕ) :
    Slatted (space U n) (fun _ => True) (mark j)
  reflect {d : HD I K} {cuts : Set (HD I K)} (f : Forest (hRoad I K) cuts)
    {x : (U.F I).A} (hx : x ∈ ((U.F I).w d).space) :
    (U.migrate I).f x ∈ ((U.pool I).den cuts d).space →
    x ∈ ((U.F I).den cuts d).space

private theorem knot_le_den (n : ℕ) (i : I n) (a : Knot I K)
    {cuts : Set (Paint K)} (mem : a.cut' n i ∈ cuts) (d : Paint K) :
    space U n (d - a.cut' n i) ≤ ((U.base n).den cuts d).space :=
  (U.base n).le_den mem (a.cut'_nonneg n i) d

variable {U}

theorem Bridge.exact (g : Bridge I U) (ab : a.axis ≠ b.axis) (k : Color a b) :
    (story U k).Exact {a.cut, b.cut} := by
  intro d y h
  change Reading U k d 0 y at h
  apply g.reflect (a.forest₂ b ab) h.tgt
  rw [row_den_iff U (draw d) (a.cart₂ b)]
  filter_upwards [h.sees, row_zero U I, row_w U g.ok (draw d) h.tgt]
    with ω sees zero yw i
  specialize sees i
  rw [zero i] at sees
  apply sup_le (knot_le_den U _ i a (by simp) _) (knot_le_den U _ i b (by simp) _)
  exact sees.detect (g.slats _ _) (g.slats _ _) trivial (yw i)

def leftColor (a b : Knot I K) (f : ∀ n (i : I n), (a.rl n i).J → ℤ) : Color a b :=
  fun n i j _ => f n i j

theorem Bridge.shared (g : Bridge I U)
    (ab : a.axis ≠ b.axis) (ac : a.axis ≠ c.axis) (bc : b.axis ≠ c.axis)
    (f : ∀ n (i : I n), (a.rl n i).J → ℤ) {d : HD I K} {x y z : (U.F I).A}
    (h : Reading U (leftColor a b f) d x y)
    (h' : Reading U (leftColor a c f) d x z) :
    y - z ∈ ((U.F I).den {a.cut, b.cut, c.cut} d).space := by
  apply g.reflect (a.forest₃ b c ab ac bc) (sub_mem h.tgt h'.tgt)
  rw [row_den_iff U (draw d) (a.cart₃ b c)]
  filter_upwards [h.sees, h'.sees, row_sub U y z, row_w U g.ok (draw d) h.src,
      row_w U g.ok (draw d) h.tgt, row_w U g.ok (draw d) h'.tgt]
    with ω sees sees' sub xw yw zw i
  rw [sub i]
  exact Sees.shared (f _ i) (sees i) (sees' i)
    (g.slats _ _) (g.slats _ _) (g.slats _ _) trivial trivial (xw i) (yw i) (zw i)
    (knot_le_den U _ i a (by simp) _)
    (knot_le_den U _ i b (by simp) _)
    (knot_le_den U _ i c (by simp) _)

/-! ## Operator assembly -/

variable (I U) in
structure Ready : Prop extends Bridge I U where
  full {a b : Knot I K} (ab : a.axis ≠ b.axis) (k : Color a b) : (story U k).Full

open Studio.Fabric

namespace Ready
variable (g : Ready I U)
include g

lemma choose_reading (ab : a.axis ≠ b.axis) (k : Color a b)
    {d : HD I K} {x : (U.F I).A} (h : x ∈ ((U.F I).w d).space) :
    ∃ y, Reading U k d x y :=
  g.full ab k d h

private theorem exists_map (ab : a.axis ≠ b.axis) :
    ∃ f : Color a b →+* Op (U.F I) (U.F I) {a.cut, b.cut} 0,
      ∀ {k d x y}, Reading U k d x y → (f k).Writes d d x y := by
  choose f hf using fun k => (story U k).realize (r := 0)
    (fun d => (add_zero d).symm) (g.full ab k) (g.exact ab k)
  have add (k l) : f (k+l) = f k + f l := by
    refine Op.ext_writes_paired (v := id) (fun d => (add_zero d).symm) ?_
    intro d x hx
    obtain ⟨y, h⟩ := g.choose_reading ab k hx
    obtain ⟨z, h'⟩ := g.choose_reading ab l hx
    exact ⟨_, hf _ (h.addKey h'), (hf k h).add_op (hf l h')⟩
  refine ⟨{ toFun := f, map_add' := add, map_zero' := ?_, map_mul' := ?_, map_one' := ?_ },
    fun {k _ _ _} h => hf k h⟩
  · refine Op.ext_writes_paired (v := id) (fun d => (add_zero d).symm) ?_
    intro d x hx
    exact ⟨_, hf 1 (Reading.one hx), Op.Writes.id _ hx⟩
  · intro k l
    refine Op.ext_writes_paired (v := id) (fun d => (add_zero d).symm) ?_
    intro d x hx
    obtain ⟨y, h⟩ := g.choose_reading ab l hx
    obtain ⟨z, h'⟩ := g.choose_reading ab k h.tgt
    rw [Op.mul_eq]
    exact ⟨_, hf _ (h'.comp h), ((hf k h').comp (hf l h)).pay _ (add_zero d).le⟩
  · simpa using add 0 0

/-- Mask map at a pair of partitioned cuts in the raw fabric. -/
@[no_expose]
def map (ab : a.axis ≠ b.axis) :
    Color a b →+* Op (U.F I) (U.F I) {a.cut, b.cut} 0 :=
  (g.exists_map ab).choose

lemma writes (ab : a.axis ≠ b.axis) {k : Color a b} {d x y}
    (h : Reading U k d x y) : (g.map ab k).Writes d d x y :=
  (g.exists_map ab).choose_spec h

lemma swap (ab : a.axis ≠ b.axis) (k : Color a b)
    (cov : (U.F I).Covers {b.cut, a.cut} {a.cut, b.cut}) :
    (g.map (a := b) (b := a) ab.symm (fun n i j j' => k n i j' j)).restrict cov =
      g.map ab k := by
  refine Op.ext_writes_paired (v := id) (fun d => (add_zero d).symm) ?_
  intro d x hx
  obtain ⟨_, h⟩ := g.choose_reading ab k hx
  exact ⟨_, (g.writes ab.symm h.swap).restrict cov, g.writes ab h⟩

lemma left (ab : a.axis ≠ b.axis) (ac : a.axis ≠ c.axis) (bc : b.axis ≠ c.axis)
    (cov : (U.F I).Covers {a.cut, b.cut} {a.cut, b.cut, c.cut})
    (cov' : (U.F I).Covers {a.cut, c.cut} {a.cut, b.cut, c.cut})
    (f : ∀ n (i : I n), (a.rl n i).J → ℤ) :
    (g.map ab (leftColor a b f)).restrict cov =
      (g.map ac (leftColor a c f)).restrict cov' := by
  refine Op.ext_writes_paired (v := id) (fun d => (add_zero d).symm) ?_
  intro d x hx
  obtain ⟨_, h⟩ := g.choose_reading ab (leftColor a b f) hx
  obtain ⟨_, h'⟩ := g.choose_reading ac (leftColor a c f) hx
  exact ⟨_, (((g.writes ab h).restrict cov).by_den h'.tgt).mpr (g.shared ab ac bc f h h'),
    (g.writes ac h').restrict cov'⟩

end Ready

end OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork
