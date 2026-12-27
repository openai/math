module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Raw.FilterMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Test
import OAI.NumberTheory.BirchSwinnertonDyer.Cross
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Mix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Raw.Balance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Maps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Carry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Charge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Raw.Separation
import Mathlib.Order.Zorn


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync
open _root_.Filter Filter Topology CAT CategoryTheory MonoidalCategory H2

variable {R : Rig} {A B C : R}

section
variable {X Y : Raw R} [X.Geo] [Y.Geo]

/-- Agreement between a point and its image on all test pairings. -/
def Match (f : X.FilterMap Y) (x : X.pt A) : Prop :=
  ∀ m : Test A, pair (f.map x) (m.eval Y) = pair x (m.eval X)

namespace Match

variable {f : X.FilterMap Y} {x : X.pt A}

theorem volume (hx : Match f x) : vol (f.map x) = vol x := by
  simpa [pair_shift_right] using hx (.shift 1 (.zero A))

theorem closed : IsClosed {x : X.pt A | Match f x} := by
  unfold Match
  simp only [_root_.Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)

theorem act (hx : Match f x) (e : A ≅ B) : Match f (e ◃ x) := by
  intro m
  rw [f.map_act, ← pair_act e.symm, ← pair_act (X := X) e.symm,
    Device.symm_act_act, Device.symm_act_act]
  exact hx (.act e.symm m)

private theorem pair_power {y : X.pt A} (hy : Centered y) (n : ℕ) :
    pair (tenPow x n) (tenPow y n) = n * pair x y := by
  rw [pair_tenPow, cross_comm, hy.cross_zero, mul_zero, add_zero]

private theorem pow_norm (hx : Centered x) (n : ℕ) :
    dist 0 (tenPow x n) = √n * dist 0 x := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pair_self, ← pair_self, pair_power hx]

omit [X.Geo] [Y.Geo] in
private theorem vol_test (m : Test A) : vol (m.eval X) = vol (m.eval Y) := by
  induction m <;> simp [*]

private theorem test_pure (m : Test A) : PureMean (m.eval X) := by
  induction m with
  | zero => exact centered_zero.pureMean
  | act _ _ ih => exact ih.act _
  | shift _ _ ih => exact (pureMean_shift ..).2 ih
  | blk _ _ _ ih k => exact ih.blk k _
  | ten _ _ ih k => exact ih.ten k

private theorem pennies_aux {m : Test A} (hm : Centered (m.eval X)) (hk : Centered (m.eval Y))
    {c : ℝ} (app : ∀ n : ℕ, ∃ z, Match f z ∧
      dist (tenPow x (2*n)) z ^ 2 ≤ c * √(2*n : ℝ)) :
    pair (f.map x) (m.eval Y) = pair x (m.eval X) := by
  obtain ⟨b,hb⟩ := f.bound
  rw [← sub_eq_zero, ← abs_nonpos_iff]
  refine Raw.balance_gap (L := dist 0 (m.eval X) + b * dist 0 (m.eval Y))
    (C := c) (fun n => ?_)
  obtain ⟨z,hz,r⟩ := app n
  refine ⟨_,r,?_⟩
  have e := hz (m.pow (2*n))
  rw [Test.eval_pow, Test.eval_pow] at e
  rw [← show ↑(2*n : ℕ) = (2*n:ℝ) by push_cast; rfl]
  conv_lhs =>
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (2*n)), ← abs_mul, mul_sub, ← pair_power hk,
      ← pair_power hm, ← map_tenPow _ (f.map_zero _) f.map_ten]
  apply (abs_sub_le _ (pair (f.map z) (tenPow (m.eval Y) (2*n))) _).trans
  rw [pair_comm, pair_comm (f.map z)]
  apply (add_le_add ((pair_lipschitz ..).trans
    (mul_le_mul_of_nonneg_left (hb ..) dist_nonneg)) le_rfl).trans
  rw [pair_comm _ (f.map z), e, abs_sub_comm, pair_comm, pair_comm z]
  apply (add_le_add le_rfl (pair_lipschitz ..)).trans
  rw [pow_norm hm, pow_norm hk]
  exact le_of_eq (by ring)

/-- Approximation by matched points on powers, with a sublinear squared-distance error,
suffices to match at a point with volume preserved. -/
private theorem pennies (hv : vol (f.map x) = vol x)
    {c : ℝ} (app : ∀ n : ℕ, ∃ z, Match f z ∧
      dist (tenPow x (2*n)) z ^ 2 ≤ c * √(2*n : ℝ)) :
    Match f x := by
  intro m
  have e := pennies_aux (m := m.shift (-vol (m.eval X))) (test_pure m)
    (by rw [vol_test (X := X) (Y := Y)]; exact test_pure m) app
  rwa [Test.eval_shift, Test.eval_shift, pair_shift_right, pair_shift_right, hv,
    add_left_inj] at e

variable [X.AllTight] [Y.AllTight] [X.Conical] [Y.Conical]

private theorem split {z : X.pt C} (h : Match f z) (s : SumFrame A B C)
    (a : Test A) (b : Test B) :
    share A B * pair (f.map (prj s z)) (a.eval Y) +
      share B A * pair (f.map (rst s z)) (b.eval Y) =
    share A B * pair (prj s z) (a.eval X) + share B A * pair (rst s z) (b.eval X) := by
  rw [f.map_prj, f.map_rst]
  refine tendsto_nhds_unique_of_eventuallyEq (Raw.pair_grade_limit ..) (Raw.pair_grade_limit ..)
    (.of_forall fun t => ?_)
  exact congrArg₂ (·-·) (h (.blk s a (.shift t b)))
    (h (.blk s (.zero _) (.shift t (.zero _))))

theorem project {z : X.pt C} (h : Match f z) (s : SumFrame A B C) :
    Match f (prj s z) := fun m =>
  mul_left_cancel₀ (share_pos A B).ne' (by simpa using h.split s m (.zero _))

theorem restrict {z : X.pt C} (h : Match f z) (s : SumFrame A B C) :
    Match f (rst s z) := fun m =>
  mul_left_cancel₀ (share_pos B A).ne' (by simpa using h.split s (.zero _) m)

end Match

end

/-! ### Synchronized hull -/

abbrev Pool (X : Raw R) := ∀ A, Set (X.pt A)

variable {I : Type*} {X : Raw R} {Y : I → Raw R}
  [X.Geo] [∀ i, (Y i).Geo]
  (f : ∀ i, X.FilterMap (Y i))
  {s : Pool X} {x : X.pt A} {y : X.pt B}

/-- Volume rigidity. -/
def Strong : Prop :=
  ∀ {A : R} (x : X.pt A), vol x = 0 → (∀ i, vol ((f i).map x) = 0) → Centered x

variable [X.Conical]

structure Star (s : Pool X) : Prop where
  test {A : R} (m : Test A) : m.eval X ∈ s A
  ten {A B : R} {x : X.pt A} {y : X.pt B} :
    x ∈ s A → y ∈ s B → x ⊗ₛ y ∈ s _
  scale {A : R} {x : X.pt A} : x ∈ s A → ∀ t : ℝ, scale t x ∈ s A
  flashed {A : R} {x : X.pt A} : x ∈ s A → ∀ i, Match (f i) x

structure Full (s : Pool X) : Prop extends Star f s where
  max : ∀ ⦃t : Pool X⦄, Star f t → s ≤ t → t ≤ s

variable {f}

theorem Star.expand (h : Star f s) : ∃ t ≥ s, Full f t := by
  refine (zorn_le_nonempty₀ {s | Star f s} ?_ s h).imp fun _ ⟨hst,ht,ht'⟩ => ⟨hst,ht,ht'⟩
  intro c hc l z hz
  change ∀ {_}, _ → Star f _ at hc
  refine ⟨fun A => {x | ∃ t ∈ c, x ∈ t A},
    ⟨fun m => ⟨z,hz,(hc hz).test m⟩,?_,?_,?_⟩,fun t ht _ _ hx => ⟨t,ht,hx⟩⟩
  · rintro A B x y ⟨r,hr,hx⟩ ⟨t,ht,hy⟩
    obtain ⟨u,hu,ru,tu⟩ := l.directedOn r hr t ht
    exact ⟨u,hu,(hc hu).ten (ru _ hx) (tu _ hy)⟩
  · rintro A x ⟨r,hr,hx⟩ t
    exact ⟨r,hr,(hc hr).scale hx t⟩
  · rintro A x ⟨r,hr,hx⟩
    exact (hc hr).flashed hx

namespace Full

variable (h : Full f s)
include h

theorem zero (A : R) : (0 : X.pt A) ∈ s A := h.test (.zero A)

private theorem hull (t : Pool X) (incl : s ≤ t)
    (flash : ∀ {A} {x}, x ∈ t A → ∀ i, Match (f i) x)
    (hom : ∀ {A} {x}, x ∈ t A → ∀ c, scale c x ∈ t A)
    (prod : ∀ {A B} {x} {y}, x ∈ t A → y ∈ t B → x ⊗ₛ y ∈ t _) : t ≤ s :=
  h.max ⟨fun m => incl _ (h.test m),prod,hom,flash⟩ incl

theorem act (hx : x ∈ s A) (e : A ≅ B) : e ◃ x ∈ s B := by
  refine h.hull (fun A => {x | ∃ (B : R) (e : B ≅ A), ∃ y ∈ s B, e ◃ y = x})
    (fun _ _ hx => ⟨_,.refl _,_,hx,Device.act_refl ..⟩) ?_ ?_ ?_ _ ⟨_,e,x,hx,rfl⟩
  · rintro _ _ ⟨_,e,_,hx,rfl⟩ i
    exact (h.flashed hx i).act e
  · rintro _ _ ⟨_,e,_,hx,rfl⟩ c
    exact ⟨_,e,_,h.scale hx c,Raw.act_scale ..⟩
  · rintro _ _ _ _ ⟨_,e,_,hx,rfl⟩ ⟨_,g,_,hy,rfl⟩
    exact ⟨_,e ⊗ᵢ g,_,h.ten hx hy,Device.act_tensor ..⟩

theorem shifts (hx : x ∈ s A) (c : ℝ) : shift c x ∈ s A := by
  simpa [Raw.shift_ten, Raw.act_shift, Raw.act_leftUnitor] using h.act (h.ten (h.test (.shift c (.zero (𝟙_ R)))) hx) (λ_ A)

theorem closed (A : R) : IsClosed (s A) := by
  rw [← closure_subset_iff_isClosed]
  refine h.hull (fun B => closure (s B)) (fun _ => subset_closure) ?_ ?_ ?_ _
  · intro B x hx i
    exact closure_minimal (fun _ h' => h.flashed h' i) Match.closed hx
  · intro B x hx c
    exact (show Set.MapsTo (scale c) (s B) (s B) from fun _ h' => h.scale h' c).closure
      (by fun_prop) hx
  · intro A B x y hx hy
    apply map_mem_closure₂ (f := X.ten) (X.continuous_ten ..) hx hy
    exact fun _ hh _ kk => h.ten hh kk

private inductive Graded (s : Pool X) : {A : R} → X.pt A → Prop
| old {A : R} {x : X.pt A} : x ∈ s A → Graded s x
| left {A B C : R} (p : SumFrame A B C) {z : X.pt C} : Graded s z → Graded s (prj p z)
| right {A B C : R} (p : SumFrame A B C) {z : X.pt C} : Graded s z → Graded s (rst p z)

private theorem graded_ten (hx : Graded s x) (hy : Graded s y) :
    Graded s (x ⊗ₛ y) := by
  induction hx with
  | old hx =>
    induction hy with
    | old hy => exact .old (h.ten hx hy)
    | left p _ ih => simpa using Graded.left (p.left _) ih
    | right p _ ih => simpa using Graded.right (p.left _) ih
  | left p _ ih => simpa using Graded.left (p.right _) ih
  | right p _ ih => simpa using Graded.right (p.right _) ih

section

variable [X.AllTight] [∀ i, (Y i).AllTight] [∀ i, (Y i).Conical]

private theorem graded (hx : Graded s x) : x ∈ s A := by
  refine h.hull (fun _ => {x | Graded s x}) (fun _ _ => Graded.old) ?_ ?_
    (fun hx hy => h.graded_ten hx hy) _ hx
  · intro A x hx i
    induction hx with
    | old hx => exact h.flashed hx i
    | left p _ ih => exact ih.project _
    | right p _ ih => exact ih.restrict _
  · intro A x hx c
    have grade {A B C : R} (p : SumFrame A B C) :=
      Raw.grade_map (X := X) p p _ _ _ (scale_sup c) (scale_inf c)
        (fun _ _ => (Raw.blk_scale ..).symm)
    induction hx with
    | old hx => exact Graded.old (h.scale hx c)
    | left p _ ih =>
      rw [← (grade p _).1]
      exact Graded.left p ih
    | right p _ ih =>
      rw [← (grade p _).2]
      exact Graded.right p ih

theorem project (p : SumFrame A B C) {z} (hz : z ∈ s C) : prj p z ∈ s A :=
  h.graded (.left p (.old hz))

theorem restrict (p : SumFrame A B C) {z} (hz : z ∈ s C) : rst p z ∈ s B :=
  h.graded (.right p (.old hz))

end

private def Penny (f : ∀ i, X.FilterMap (Y i)) (s : Pool X) (x : X.pt A) : Prop :=
  (∀ i, vol ((f i).map x) = vol x) ∧
  ∃ c : ℝ, ∀ n : ℕ, ∃ z ∈ s _, dist (tenPow x (2*n)) z ^ 2 ≤ c * √(2*n : ℝ)

private theorem penny_ten (hx : Penny f s x) (hy : Penny f s y) :
    Penny f s (x ⊗ₛ y) := by
  obtain ⟨vx,c,px⟩ := hx
  obtain ⟨vy,d,py⟩ := hy
  refine ⟨by simp [vx,vy], 2*(c+d), fun n => ?_⟩
  obtain ⟨z,hz,b⟩ := px n
  obtain ⟨w,hw,g⟩ := py n
  refine ⟨_, h.act (h.ten hz hw) (tPowMul A B _).symm, ?_⟩
  rw [← X.dist_act (tPowMul A B _), Device.act_symm_act, act_tPowMul]
  apply (pow_le_pow_left₀ dist_nonneg (Device.dist_ten_le ..) 2).trans
  linarith only [b,g,sq_nonneg (dist (tenPow x (2*n)) z - dist (tenPow y (2*n)) w)]

private theorem power (hx : x ∈ s A) (n : ℕ) : tenPow x n ∈ s _ := by
  induction n with
  | zero => exact h.zero _
  | succ n ih => exact h.ten ih hx

variable [∀ i, (Y i).Conical]

private theorem penny_nonneg (hx : Penny f s x) {r : ℝ} (hr : 0 ≤ r) :
    Penny f s (scale r x) := by
  obtain ⟨vx,c,px⟩ := hx
  refine ⟨by simp [vol_scale hr, vx], r^2*c, fun n => ?_⟩
  obtain ⟨z,hz,e⟩ := px n
  refine ⟨_,h.scale hz r, ?_⟩
  rw [← map_tenPow (scale r) (by simp) (fun _ _ => (Raw.ten_scale ..).symm),
    dist_scale_scale hr, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left e (sq_nonneg _)

private theorem penny (hx : Penny f s x) : x ∈ s A := by
  refine h.hull (fun _ => {x | Penny f s x}) ?_ ?_
    (fun hx c => by rw [← scale_max]; exact h.penny_nonneg hx (le_max_right ..))
    (fun hx hy => h.penny_ten hx hy) _ hx
  · exact fun _ _ hx => ⟨fun i => (h.flashed hx i).volume, 0, fun n =>
      ⟨_,h.power hx _,by simp⟩⟩
  rintro _ _ ⟨vx,c,px⟩ i
  exact Match.pennies (vx i) (c := c) fun n =>
    (px n).imp fun _ ⟨hz,e⟩ => ⟨h.flashed hz i,e⟩

variable (hf : Strong f)
include hf

omit [∀ i, (Y i).Conical] in
private theorem pure_point (hx : x ∈ s A) : Centered (shift (-vol x) x) :=
  hf _ (by simp) fun i => by simp [(h.flashed hx i).volume]

omit [∀ i, (Y i).Conical] in
private theorem thin {y : X.pt A} (hx : x ∈ s A) (hy : y ∈ s A) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ k : ℕ, ∃ t, dist (tenPow x k) (shift t (tenPow y k)) ^ 2 ≤ c*k := by
  refine ⟨(dist 0 (shift (-vol x) x) + dist 0 (shift (-vol y) y)) ^ 2, sq_nonneg _,
    fun k => ⟨k*(-vol y)-k*(-vol x), ?_⟩⟩
  rw [← dist_shift_shift (k*(-vol x)), shift_shift, add_sub_cancel, ← tenPow_shift,
    ← tenPow_shift]
  apply (pow_le_pow_left₀ dist_nonneg (dist_triangle _ 0 _) 2).trans
  rw [dist_comm, Match.pow_norm (h.pure_point hf hx), Match.pow_norm (h.pure_point hf hy),
    ← mul_add, mul_pow, Real.sq_sqrt (by positivity), mul_comm]

private theorem double {y : X.pt A} (p : SumFrame A A B) (hx : x ∈ s A) (hy : y ∈ s A) :
    p⟬x,y⟭ ∈ s B := by
  obtain ⟨c,b,k⟩ := h.thin hf hx hy
  apply h.penny
  refine ⟨fun i => by simp [(h.flashed hx i).volume, (h.flashed hy i).volume], c, fun n => ?_⟩
  obtain ⟨_, _, m,e,d⟩ := Raw.balance p b k n
  exact ⟨_, h.act (h.ten (h.ten (h.power hx _) (h.power hy _)) (h.test m)) e, d⟩

variable [X.AllTight] [∀ i, (Y i).AllTight]

theorem blk (p : SumFrame A B C) (hx : x ∈ s A) (hy : y ∈ s B) : p⟬x,y⟭ ∈ s C :=
  Raw.padding_closure (fun x => x ∈ s _) h.zero (fun _ _ hx => h.act hx _)
    (fun p _ hx => by simpa using h.restrict p hx) (fun p _ _ hx hy => h.double hf p hx hy) p hx hy

theorem lattice {y : X.pt A} (hx : x ∈ s A) (hy : y ∈ s A) :
    x ⊔ y ∈ s A ∧ x ⊓ y ∈ s A := by
  obtain ⟨_,⟨p⟩⟩ := (Gd.refl A).sum
  have hz := h.act (h.blk hf p hx hy) (p.shearIso (𝟙 A))
  obtain ⟨u,v⟩ := Raw.shear_id_grade p x y
  rw [← u, ← v]
  exact ⟨h.project _ hz, h.restrict _ hz⟩

private theorem gap_map (i : I) {y : X.pt A} (hx : x ∈ s A) (hy : y ∈ s A) (t) :
    gap ((f i).map x) (shift t ((f i).map y)) = gap x (shift t y) := by
  have hz := h.shifts hy t
  rw [← (f i).map_shift, gap, gap, ← (f i).map_sup, (h.flashed (h.lattice hf hx hz).1 i).volume,
    (h.flashed hz i).volume]

theorem isometry_on (i : I) {y : X.pt A} (hx : x ∈ s A) (hy : y ∈ s A) :
    dist ((f i).map x) ((f i).map y) = dist x y :=
  le_antisymm
    (dist_le_of_gap (near _ _) (fun _ _ => (h.gap_map hf i hx hy _).le)
      (fun _ _ => (h.gap_map hf i hy hx _).le))
    (dist_le_of_gap (near _ _) (fun _ _ => (h.gap_map hf i hx hy _).ge)
      (fun _ _ => (h.gap_map hf i hy hx _).ge))

end Full
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync
