module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork.Story
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spin
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Album

/-!
# Compatibility of raw masks with row actions

Three principles/criteria:

* Diagonal scalar actions, including nonstandard (unbounded) ones, read as masks.
* A raw operator commutes with masks if after migration it acts rowwise (and
  respective row actions are themselves strict operators of the corresponding fee).
* Masks flat along rows commute with mixing along those rows.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork

open DC Filter Studio Scale
open scoped ENNReal
open Studio.Fabric

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
  {P : Packets K} {β : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}
  (U : Raw P β T)
variable {U}

section
variable {I : ℕ → Type} {a b : Knot I K}

variable (U I) in
lemma row_map (p : ∀ n, I n → U.M n →ₗ[(E n).R] U.M n) (x : (U.F I).A) :
    ∀ᶠ ω in T.env, ∀ i,
      row U I ((Lens.map (T.flock p)).f x) ω i =
      (Lens.map (p (T.idx ω) i)).f (row U I x ω i) := by
  unfold row
  rw [U.migrate_map I U p]
  exact T.rep_dcMap _ _

private lemma lens_mul {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) (z : ℤ) (h : ∀ x, f x = z • x)
    (y) : (Lens.map f).f y = z • y := by
  have eq : Lens.map f = z • Lens.map (LinearMap.id : M →ₗ[R] M) := by
    have e : f = z • LinearMap.id := LinearMap.ext (fun x => h x)
    rw [e]
    exact map_zsmul Lens.mapAdd _ _
  rw [eq, Lens.map_id]
  rfl

variable (U I) in
lemma row_map_mul (p : ∀ n, I n → U.M n →ₗ[(E n).R] U.M n)
    (z : ∀ n, I n → ℤ) (h : ∀ n i x, p n i x = z n i • x) (x : (U.F I).A) :
    ∀ᶠ ω in T.env, ∀ i,
      row U I ((Lens.map (T.flock p)).f x) ω i = z (T.idx ω) i • row U I x ω i := by
  filter_upwards [row_map U I p x] with ω eq i
  rw [eq, lens_mul _ _ (h _ i)]

theorem Ready.pays (g : Ready I U) (ab : a.axis ≠ b.axis)
    {f : (U.F I).A ⟶d (U.F I).A} (hf : (U.F I).Carries (U.F I) f 0)
    (z : ∀ n, I n → ℤ)
    (square : ∀ x, ∀ᶠ ω in T.env, ∀ i,
      row U I (f.f x) ω i = z (T.idx ω) i • row U I x ω i) :
    g.map ab (fun n i _ _ => z n i) = hf.op _ := by
  refine Op.ext_writes_paired (v := id) (fun d => (add_zero d).symm) ?_
  intro d x hx
  have hd := (add_zero d).le
  have hy : f.f x ∈ ((U.F I).w d).space := hf.w hd hx
  refine ⟨_, g.writes ab ⟨hx, hy, ?_⟩, hd, hx, hy, hf.map_rf _ hd _⟩
  filter_upwards [square x] with ω h i
  rw [h i]
  exact .const _ _

variable {f : (U.F I).A ⟶d (U.F I).A} {v : HD I K}
  (hf : (U.F I).Carries (U.F I) f v)
  (r : ℕ → Paint K) (vr : Draw v (fun n _ => r n))
  (p : ∀ n, (U.base n).A ⟶d (U.base n).A)
  (cp : ∀ n, (U.base n).Carries (U.base n) (p n) (r n))
  (square : ∀ x, ∀ᶠ ω in T.env, ∀ i,
      row U I (f.f x) ω i = (p (T.idx ω)).f (row U I x ω i))
  {d e : HD I K}
include hf vr cp square

private lemma carry {k : Color a b} {x y}
    (l : d + v ≤ e) (h : Reading U k d x y) :
    Reading U k e (f.f x) (f.f y) := by
  refine ⟨hf.w l h.src, hf.w l h.tgt, ?_⟩
  filter_upwards [square x, square y,
      T.eventually ((((draw d).add vr).le (draw e)).mp l), h.sees]
    with ω ex ey le h i
  have ls (t : Paint K) :
      reps d _ i - t + r (T.idx ω) ≤ reps e _ i - t := by
    rw [sub_add_eq_add_sub]; exact sub_le_sub (le i) le_rfl
  rw [ex i, ey i]
  exact (h i).send _
    (fun _ _ hx => (cp _).w (ls _) hx) (fun _ _ hx => (cp _).w (ls _) hx)

theorem Ready.inter (g : Ready I U) (ab : a.axis ≠ b.axis) (k : Color a b)
    (l : d + v ≤ e) (x) :
    ((hf.op _).map l).f (((g.map ab k).diag d).f x) =
      ((g.map ab k).diag e).f (((hf.op _).map l).f x) := by
  obtain ⟨x, rfl⟩ := (U.F I).rf_surj _ _ x
  obtain ⟨_, h⟩ := g.choose_reading ab k x.prop
  unfold Op.diag
  rw [(g.writes ab h).eqn, Carries.op_map, hf.map_rf, hf.map_rf]
  exact (g.writes ab (carry hf r vr p cp square l h)).eqn.symm

end

private lemma sees_sum {R M D J J' L : Type} [Ring R] [AddCommGroup M]
    [Module R M] [_root_.Sub D]
    {W : D → Submodule R M} {d} {a : J → D} {b : J' → D}
    {k : J → J' → ℤ} {x y : L → M}
    (s : Finset L) (h : ∀ l, Sees W d a b k (x l) (y l)) :
    Sees W d a b k (∑ l ∈ s, x l) (∑ l ∈ s, y l) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact .zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a).add ih

variable {I : Batch} {a b : Knot I K}
  (k : Color a b) (s' : (U.F I).Spin) (u : I.Mix)
  (square : ∀ x, ∀ᶠ ω in T.env, ∀ i,
    row U I ((s'.mix u).f x) ω i = ∑ j, u.val (T.idx ω) i j • row U I x ω j)
  (flat : ∀ᶠ n in uf.f, ∀ i j, u.val n i j ≠ 0 → ∀ d x y,
    Sees (space U n) d (a.pieces n j) (b.pieces n j) (k n j) x y →
    Sees (space U n) d (a.pieces n i) (b.pieces n i) (k n i) x y)

include square flat

private lemma mix_reading {d : HD I K} (hd : Laid u d)
    {x y} (h : Reading U k d x y) :
    Reading U k d ((s'.mix u).f x) ((s'.mix u).f y) := by
  refine ⟨s'.stay hd _ h.src, s'.stay hd _ h.tgt, ?_⟩
  filter_upwards [square x, square y, T.eventually (((draw d).laid u).mp hd),
      h.sees, T.eventually flat] with ω ex ey laid h eq i
  rw [ex, ey]
  apply sees_sum
  intro j
  by_cases z : u.val (T.idx ω) i j = 0
  · rw [z, zero_smul, zero_smul]
    exact .zero
  rw [laid i j z]
  exact (eq i j z _ _ _ (h j)).zsmul _

theorem Ready.stirs (g : Ready I U) (ab : a.axis ≠ b.axis) :
    (g.map ab k).Stirs s' s' u := by
  apply Op.Stirs.of_spread
  intro hs d e l hd he x
  have de : d ≤ e := (add_zero d).symm.le.trans l
  obtain ⟨x, rfl⟩ := (U.F I).rf_surj _ _ x
  obtain ⟨_, h⟩ := g.choose_reading ab k x.prop
  rw [((g.writes ab h).post de).eqn, s'.act_rf hs he, s'.act_rf hs hd]
  exact ((g.writes ab (mix_reading k s' u square flat hd h)).post de).eqn.symm

end OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork
