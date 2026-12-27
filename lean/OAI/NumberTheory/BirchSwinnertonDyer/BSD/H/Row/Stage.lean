module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Coords
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Rig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.CoreRaw

/-!
# The row realization interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open CategoryTheory MonoidalCategory H2 Filter Topology

variable {I R J K : Type} [Nonempty I] [CommRing R] [CharZero R] [NormedField K]

namespace SiteMap

section

variable (s : SiteMap I R J K) {A B C : Shape I}

/-- A sufficient condition for comparison of two scored bases in a site.
The weights are on *columns*. -/
def Carries (d : Coords A B R) (f : Score B) (e : Coords A C R) (g : Score C) : Prop :=
  ∀ᶠ j in s.u, ∀ c b, ‖s.ϕ ((e.inv ◆ d.mat) (s.σ j) c b)‖ ≤
    Real.exp (s.L j * s.t j * (g (s.σ j) c - f (s.σ j) b))

omit [Nonempty I] [CharZero R] in
theorem carries_of (d : Coords A B R) (f : Score B) (e : Coords A C R) (g : Score C)
    (h : ∀ᶠ j in s.u, ∀ c b, (e.inv ◆ d.mat) (s.σ j) c b ≠ 0 →
      f (s.σ j) b ≤ g (s.σ j) c) : s.Carries d f e g := by
  filter_upwards [h] with j hj c b
  by_cases hc : (e.inv ◆ d.mat) (s.σ j) c b = 0
  · rw [hc, map_zero, norm_zero]; exact (Real.exp_pos _).le
  · exact (s.integral _).trans <| Real.one_le_exp <| mul_nonneg
      (mul_nonneg (s.L_pos j).le (s.t_pos j).le) (sub_nonneg.mpr (hj _ _ hc))


omit [Nonempty I] [CharZero R] in
theorem carries_self (d : Coords A B R) {f g : Score B} (h : f ≤ g) : s.Carries d f d g := by
  classical
  apply carries_of
  refine Eventually.of_forall fun j a b hc => ?_
  rw [d.inv_mat, Mat.one_apply, Matrix.one_apply] at hc
  split at hc
  · subst b; exact h _ _
  · contradiction

end

abbrev RowType (s : SiteMap I R J K) {m : Menu I} (X : m.rig R) :=
  Scroll (X.shape.pull s.σ) K

end SiteMap

/-- Realized geometry for a given register rig and site.
In addition to this interface, the specific realization
`SiteMap.stage` has:

* the exact Mellin law for pairs;
* a thermal property on all windows.

See separate modules.
-/
structure Stage (s : SiteMap I R J K) (m : Menu I) where
  geo : Raw (m.rig R)
  eval (X : m.rig R) : s.RowType X → geo.pt X
  [complete (X) : CompleteSpace (geo.pt X)]
  [tight (X) : Tight (geo.pt X)]
  dist_ten_sq {X Y} (a a' : geo.pt X) (b b' : geo.pt Y) :
    dist (a ⊗ₛ b) (a' ⊗ₛ b') ^ 2 =
      dist a a' ^ 2 + dist b b' ^ 2 + 2 * (vol a' - vol a) * (vol b' - vol b)


  pair_table (X : m.rig R) {B} (e : Coords X.shape B R) (f : Score B) :
    s.Pair (s.table e.dual (-f)) (s.table e f)

  pair_tensor (X Y : m.rig R) {y x : s.RowType X} {y' x' : s.RowType Y}
      (h : s.Pair y x) (k : s.Pair y' x') :
    s.Pair (y.tensor y') (x.tensor x')

  pair_shift (X : m.rig R) {y x : s.RowType X} (h : s.Pair y x) (c : ℝ) :
    s.Pair (y.shift (fun j => s.L j * -c)) (x.shift (fun j => s.L j * c))

  pair_act {X Y : m.rig R} (e : X ≅ Y) {y x : s.RowType X} (h : s.Pair y x) :
    s.Pair (y.act (s.map (Reg.mat e.inv).tr)) (x.act (s.map (Reg.mat e.hom)))

  eval_congr (X : m.rig R) {x x' : s.RowType X} (hx : s.Aligned x)
      (e : ∀ᶠ j in s.u, x j = x' j) : eval X x = eval X x'

  eval_origin (X : m.rig R) : eval X (.origin _) = 0

  eval_tensor (X Y : m.rig R) {x : s.RowType X} {y : s.RowType Y}
      (hx : s.Aligned x) (hy : s.Aligned y) :
    eval (X ⊗ Y) (x.tensor y) = eval X x ⊗ₛ eval Y y

  eval_shift (X : m.rig R) {x : s.RowType X} (hx : s.Aligned x) (c : ℝ) :
    eval X (x.shift (fun j => s.L j * c)) = shift c (eval X x)

  eval_act {X Y : m.rig R} (e : X ≅ Y) {x : s.RowType X} (hx : s.Aligned x) :
    eval Y (x.act (s.map (Reg.mat e.hom))) = e ◃ eval X x

  table_le (X : m.rig R) {B C} {d : Coords X.shape B R} {f : Score B}
      {e : Coords X.shape C R} {g : Score C} (h : s.Carries d f e g) :
    eval X (s.table d f) ≤ eval X (s.table e g)

  table_blk {X Y Z : m.rig R} (t : SumFrame X Y Z) {B C}
      (d : Coords X.shape B R) (e : Coords Y.shape C R) (f : Score B) (g : Score C) :
    eval Z (s.table ((Coords.frame t).mul (d.bidi e)) (f.concat g)) =
      t⟬eval X (s.table d f), eval Y (s.table e g)⟭

  vol_table (X : m.rig R) {B} (e : Coords X.shape B R) (f : Score B) :
    Tendsto (fun j => (∑ b, f (s.σ j) b) / B.card (s.σ j)) s.u
      (𝓝 (vol (eval X (s.table e f))))

  dist_table (X : m.rig R) {B} (e : Coords X.shape B R) (f g : Score B) :
    Tendsto (fun j => (∑ b, (f (s.σ j) b - g (s.σ j) b)^2) / B.card (s.σ j)) s.u
      (𝓝 (dist (eval X (s.table e f)) (eval X (s.table e g)) ^ 2))

attribute [instance] Stage.complete Stage.tight

namespace Stage

variable {s : SiteMap I R J K} {m : Menu I} (p : Stage s m) (X Y : m.rig R)
variable {B C : Shape I}

/-- Eval of a scored basis. -/
def basis (e : Coords X.shape B R) (f : Score B) : p.geo.pt X :=
  p.eval X (s.table e f)

include p in
theorem pair_origin :
    s.Pair (Scroll.origin (X.shape.pull s.σ)) (.origin _) := by
  simpa only [Coords.dual_refl, neg_zero, SiteMap.table_refl_zero] using
    p.pair_table X (.refl _ _) 0

include p in
theorem aligned_table (e : Coords X.shape B R) (f : Score B) :
    s.Aligned (s.table e f) := (p.pair_table X e f).aligned

theorem basis_le {d : Coords X.shape B R} {f : Score B}
    {e : Coords X.shape C R} {g : Score C} (h : s.Carries d f e g) :
    p.basis X d f ≤ p.basis X e g := p.table_le X h

theorem basis_mono (e : Coords X.shape B R) : Monotone (p.basis X e) :=
  fun _ _ h => p.basis_le X (s.carries_self e h)

theorem basis_kron (d : Coords X.shape B R) (e : Coords Y.shape C R)
    (f : Score B) (g : Score C) :
    p.basis (X ⊗ Y) (d.kron e) (f.kron g) = p.basis X d f ⊗ₛ p.basis Y e g := by
  unfold basis
  rw [s.table_kron]
  exact p.eval_tensor X Y (p.aligned_table X d f) (p.aligned_table Y e g)

variable {X Y}

theorem basis_act (a : X ≅ Y) (d : Coords X.shape B R) (f : Score B) :
    p.basis Y ((Coords.iso a).mul d) f = a ◃ p.basis X d f := by
  unfold basis
  rw [s.table_mul]
  exact p.eval_act a (p.aligned_table X d f)

theorem basis_blk {Z} (t : SumFrame X Y Z) (d : Coords X.shape B R)
    (e : Coords Y.shape C R) (f : Score B) (g : Score C) :
    p.basis Z ((Coords.frame t).mul (d.bidi e)) (f.concat g) =
      t⟬p.basis X d f, p.basis Y e g⟭ := p.table_blk ..

variable (X Y)

theorem basis_bidi (h : X.grade = Y.grade) (d : Coords X.shape B R)
    (e : Coords Y.shape C R) (f : Score B) (g : Score C) :
    p.basis (Menu.sum X Y h) (d.bidi e) (f.concat g) =
      (Menu.frame h)⟬p.basis X d f, p.basis Y e g⟭ := by
  have he := p.basis_blk (Menu.frame h) d e f g
  rw [Coords.frame_frame, Coords.refl_mul] at he
  exact he

theorem basis_column (d : Coords X.shape B R) (f : Score B) (e : Reindex C B) :
    p.basis X (d.mul (.perm e R)) (f.comp (fun i => e i)) = p.basis X d f := by
  unfold basis; rw [s.table_column]

theorem basis_shift (d : Coords X.shape B R) (f : Score B) (c : ℝ) :
    p.basis X d (f + .const _ c) = shift c (p.basis X d f) := by
  unfold basis
  rw [s.table_add_const, p.eval_shift X (p.aligned_table X d f)]


@[simp] theorem basis_zero (d : Coords X.shape B R) :
    p.basis X d 0 = 0 := by
  have h : p.basis X (.refl _ _) 0 = 0 := by
    unfold basis; rw [SiteMap.table_refl_zero, p.eval_origin]
  rw [← h]
  apply le_antisymm <;> exact p.basis_le X
    (s.carries_of _ _ _ _ (.of_forall fun _ _ _ _ => le_rfl))

@[simp] theorem basis_const (d : Coords X.shape B R) (c : ℝ) :
    p.basis X d (.const _ c) = shift c 0 := by
  simpa using p.basis_shift X d 0 c

theorem vol_basis (e : Coords X.shape B R) (f : Score B) :
    Tendsto (fun j => (∑ b, f (s.σ j) b) / B.card (s.σ j)) s.u
      (𝓝 (vol (p.basis X e f))) := p.vol_table ..

theorem dist_basis (e : Coords X.shape B R) (f g : Score B) :
    Tendsto (fun j => (∑ b, (f (s.σ j) b - g (s.σ j) b)^2) / B.card (s.σ j)) s.u
      (𝓝 (dist (p.basis X e f) (p.basis X e g) ^ 2)) := p.dist_table ..

theorem dist_basis_zero (e : Coords X.shape B R) (f : Score B) :
    Tendsto (fun j => (∑ b, f (s.σ j) b ^ 2) / B.card (s.σ j)) s.u
      (𝓝 (dist (p.basis X e f) 0 ^ 2)) := by simpa using p.dist_basis X e f 0


theorem dist_basis_smul (e : Coords X.shape B R) (f : Score B) (r t : ℝ) :
    dist (p.basis X e (r • f)) (p.basis X e (t • f)) =
      |r - t| * dist (p.basis X e f) 0 := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
  rw [mul_pow,sq_abs]
  apply tendsto_nhds_unique (p.dist_basis ..)
  simpa only [Score.smul_apply, ← sub_mul, mul_pow, ← Finset.mul_sum, mul_div_assoc] using
    (p.dist_basis_zero X e f).const_mul ((r-t)^2)

theorem bound_basis (e : Coords X.shape B R) (f : Score B) {c : ℝ}
    (h : ∀ i b, |f i b| ≤ c) :
    shift (-c) 0 ≤ p.basis X e f ∧ p.basis X e f ≤ shift c 0 := by
  constructor
  · rw [← p.basis_const X e]
    exact p.basis_mono X e (fun i b => (abs_le.mp (h i b)).1)
  · rw [← p.basis_const X e]
    exact p.basis_mono X e (fun i b => (abs_le.mp (h i b)).2)

end Stage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
