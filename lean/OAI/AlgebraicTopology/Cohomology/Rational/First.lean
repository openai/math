module

public import OAI.AlgebraicTopology.Cohomology.Rational.Basic
public import OAI.AlgebraicTopology.Homotopy.Groups
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# First cohomology and loop integrals

For a path-connected space, evaluation on loops identifies rational
first cohomology with the rational characters of the fundamental group.
-/

open OAI.AlgebraicTopology.Homotopy

noncomputable section

/-!
## Path integrals of one-cocycles
-/

@[expose] public section

namespace OAI.AlgebraicTopology.Cohomology.Rational

open scoped unitInterval
open Convexity.StdSimplex

variable {X : Type*} [TopologicalSpace X] {x y z : X} {n m : ℕ}

/-- Δ¹ = [0,1]. -/
def interval : Delta 1 ≃ₜ I := homeomorphI

lemma interval_zero : interval (single 0) = 0 := homeomorphI_single_zero
lemma interval_one : interval (single 1) = 1 := homeomorphI_single_one

/-- Singular 1-simplex of a path. -/
def segment (p : Path x y) : Sing X 1 :=
  p.toContinuousMap.comp ⟨_, interval.continuous⟩

lemma segment_apply (p : Path x y) (t : Delta 1) : segment p t = p (interval t) := rfl

lemma segment_source (p : Path x y) : segment p (single 0) = x := by
  rw [segment_apply, interval_zero, p.source]
lemma segment_target (p : Path x y) : segment p (single 1) = y := by
  rw [segment_apply, interval_one, p.target]

/-- Path of a 1-simplex. -/
def path (s : Sing X 1) : Path (s (single 0)) (s (single 1)) where
  toFun t := s (interval.symm t)
  source' := by rw [← interval_zero, interval.symm_apply_apply]
  target' := by rw [← interval_one, interval.symm_apply_apply]

lemma segment_path (s : Sing X 1) : segment (path s) = s :=
  ContinuousMap.ext fun _ ↦ congrArg s (interval.symm_apply_apply _)

lemma segment_ind {P : Sing X 1 → Prop} (h : ∀ {x y : X} (p : Path x y), P (segment p)) (s) :
    P s := segment_path s ▸ h (path s)

lemma segment_injective {p q : Path x y} (h : segment p = segment q) : p = q := by
  ext t
  obtain ⟨a, rfl⟩ := interval.surjective t
  exact DFunLike.congr_fun h a

/-- Interval coordinate associated to a cut on the vertices. -/
def coord (f : Fin (n + 1) → Fin 2) : Sing I n :=
  pre (n := 1) ⟨_, interval.continuous⟩ f

lemma coord_map (f : Fin (n + 1) → Fin 2) (g : Fin (m + 1) → Fin (n + 1)) (t : Delta m) :
    coord f (map g t) = coord (f ∘ g) t := congrArg interval (map_comp t g f).symm

lemma coord_id (t : Delta 1) : coord id t = interval t := congrArg interval (map_id _)

lemma delta_zero (t : Delta 0) : t = single 0 := by
  have : Subsingleton (Delta 0) := inferInstanceAs (Subsingleton (Convexity.StdSimplex ℝ (Fin 1)))
  exact Subsingleton.elim ..

lemma coord_const (i : Fin 2) (t : Delta n) :
    coord (fun _ ↦ i) t = interval (single i) := by
  let g : Fin (n + 1) → Fin (0 + 1) := fun _ ↦ 0
  rw [show coord (fun _ ↦ i) t = coord (fun _ ↦ i) (map g t) from
    (coord_map (n := 0) (fun _ ↦ i) g t).symm, delta_zero (map g t)]
  exact congrArg interval (map_single (0 : Fin 1) (fun _ ↦ i))

def cut (k : Fin n) (i : Fin (n + 1)) : Fin 2 := if i.val ≤ k.val then 0 else 1

/-- Integral of a cocycle along a path. -/
def integral (p : Path x y) : Z X 1 →ₗ[ℚ] ℚ where
  toFun a := a.val (segment p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- In a square, bottom plus right gives diagonal. -/
lemma integral_diag (a : Z X 1) (F : C(I × I, X)) (p : Path x y) (q : Path y z)
    (r : Path x z) (hp : ∀ t, F (t, 0) = p t) (hq : ∀ t, F (1, t) = q t)
    (hr : ∀ t, F (t, t) = r t) :
    integral r a = integral p a + integral q a := by
  let s : Sing X 2 := ⟨fun t ↦ F (coord (cut 0) t, coord (cut 1) t), by fun_prop⟩
  have edge i (t : Delta 1) : face s i t =
      F (coord (cut 0 ∘ i.succAbove) t, coord (cut 1 ∘ i.succAbove) t) := by
    rw [← coord_map, ← coord_map]; rfl
  have h0 : face s 0 = segment q := by
    apply ContinuousMap.ext; intro t
    rw [edge, show cut 0 ∘ Fin.succAbove (0 : Fin 3) = fun _ ↦ 1 by decide,
      show cut 1 ∘ Fin.succAbove (0 : Fin 3) = id by decide,
      coord_const, interval_one, coord_id, hq, segment_apply]
  have h1 : face s 1 = segment r := by
    apply ContinuousMap.ext; intro t
    rw [edge, show cut 0 ∘ Fin.succAbove (1 : Fin 3) = id by decide,
      show cut 1 ∘ Fin.succAbove (1 : Fin 3) = id by decide, coord_id, hr, segment_apply]
  have h2 : face s 2 = segment p := by
    apply ContinuousMap.ext; intro t
    rw [edge, show cut 0 ∘ Fin.succAbove (2 : Fin 3) = id by decide,
      show cut 1 ∘ Fin.succAbove (2 : Fin 3) = fun _ ↦ 0 by decide,
      coord_const, interval_zero, coord_id, hp, segment_apply]
  simpa only [h0, h1, h2] using! cocycle_iff.mp a.property s

lemma integral_square {w : X} (a : Z X 1) (F : C(I × I, X))
    (p : Path x y) (q : Path y z) (r : Path x w) (s : Path w z)
    (hp : ∀ t, F (t, 0) = p t) (hq : ∀ t, F (1, t) = q t)
    (hr : ∀ t, F (0, t) = r t) (hs : ∀ t, F (t, 1) = s t) :
    integral p a + integral q a = integral r a + integral s a := by
  let e : Path x z := {
    toFun t := F (t, t)
    source' := (hp 0).trans p.source
    target' := (hq 1).trans q.target }
  rw [← integral_diag a F p q e hp hq (fun _ ↦ rfl)]
  exact integral_diag a ⟨fun t ↦ F (t.2, t.1), by fun_prop⟩ r s e hr hs fun _ ↦ rfl

lemma integral_trans (a : Z X 1) (p : Path x y) (q : Path y z) :
    integral (p.trans q) a = integral p a + integral q a := by
  apply integral_diag a ⟨fun t ↦ (p.trans q).extend ((t.1 + (t.2 : ℝ)) / 2), by fun_prop⟩
  · intro t
    change (p.trans q).extend (((t : ℝ) + 0) / 2) = _
    rw [Path.extend_trans_of_le_half _ _ (by linarith [t.property.2]),
      show 2 * (((t : ℝ) + 0) / 2) = t by ring, Path.extend_apply _ t.property]
  · intro t
    change (p.trans q).extend ((1 + (t : ℝ)) / 2) = _
    rw [Path.extend_trans_of_half_le _ _ (by linarith [t.property.1]),
      show 2 * ((1 + (t : ℝ)) / 2) - 1 = t by ring, Path.extend_apply _ t.property]
  · intro t
    change (p.trans q).extend (((t : ℝ) + t) / 2) = _
    rw [add_self_div_two, Path.extend_apply _ t.property]

lemma integral_refl (a : Z X 1) (x : X) : integral (.refl x) a = 0 := by
  simpa using integral_trans a (.refl x) (.refl x)

lemma integral_homotopic (a : Z X 1) {p q : Path x y} (h : p.Homotopic q) :
    integral p a = integral q a := by
  obtain ⟨F⟩ := h
  simpa [integral_refl] using (integral_square a F.toContinuousMap (.refl x) q p (.refl y)
    F.source F.apply_one F.apply_zero F.target).symm

lemma face_segment (p : Path x y) :
    face (segment p) 0 = .const _ y ∧ face (segment p) 1 = .const _ x := by
  have h i (t : Delta 0) :
      face (segment p) i t = segment p (single (i.succAbove 0)) := by
    rw [delta_zero t]
    exact congrArg (segment p) (map_single 0 i.succAbove)
  exact ⟨ContinuousMap.ext fun t ↦ (h 0 t).trans (segment_target p),
    ContinuousMap.ext fun t ↦ (h 1 t).trans (segment_source p)⟩

lemma d_segment (f : Cochain X 0) (p : Path x y) :
    d f (segment p) = f (.const _ y) - f (.const _ x) := by
  rw [d_zero_apply, (face_segment p).1, (face_segment p).2]

end OAI.AlgebraicTopology.Cohomology.Rational

end

/-!
## H¹ and characters of the fundamental group

We prove directly that evaluation on loops identifies H¹ with
the homomorphisms π₁ → ℚ when path connected.
-/

namespace OAI.AlgebraicTopology.Cohomology.Rational

open _root_.HomotopyGroup
open scoped Topology unitInterval

variable {X : Type*} [TopologicalSpace X] {x y : X}

public section

/-- Integrating classes over a loop. -/
def period (p : Path x x) : H X 1 →ₗ[ℚ] ℚ :=
  (B X 1).liftQ (integral p) (by
    intro a ha
    obtain ⟨f, rfl⟩ := mem_B.mp ha
    change d f (segment p) = 0
    rw [d_segment, sub_self])

lemma period_cl (a : Z X 1) (p : Path x x) :
    period p (cl a) = integral p a := by rfl

private lemma loop_surj : Function.Surjective (HomotopyGroup.loop (x := x)) := by
  intro b
  induction b using HomotopyGroup.loop_ind with | loop p => exact ⟨p, rfl⟩

/-- Loops pair with H¹. -/
def pair (b : π_ 1 X x) : H X 1 →ₗ[ℚ] ℚ :=
  period (loop_surj b).choose

lemma pair_loop (p : Path x x) : pair (HomotopyGroup.loop p) = period p := by
  ext a
  obtain ⟨f, rfl⟩ := cl_surjective a
  rw [pair, period_cl, period_cl]
  exact integral_homotopic f (HomotopyGroup.loop_eq_loop.mp (loop_surj (HomotopyGroup.loop p)).choose_spec)

lemma pair_mul (b c : π_ 1 X x) (a : H X 1) :
    pair (b * c) a = pair b a + pair c a := by
  obtain ⟨p, rfl⟩ := loop_surj b
  obtain ⟨q, rfl⟩ := loop_surj c
  obtain ⟨f, rfl⟩ := cl_surjective a
  simp [← HomotopyGroup.loop_trans, pair_loop, period_cl, integral_trans, add_comm]

/-- The map from H¹ to Hom(π₁, ℚ). -/
def character (x : X) : H X 1 →ₗ[ℚ] (Additive (π_ 1 X x) →+ ℚ) where
  toFun a := .mk' (fun b ↦ pair b.toMul a) fun _ _ ↦ pair_mul ..
  map_add' _ _ := AddMonoidHom.ext fun b ↦ map_add (pair b.toMul) _ _
  map_smul' _ _ := AddMonoidHom.ext fun b ↦ map_smul (pair b.toMul) _ _

lemma character_apply (a : H X 1) (b : π_ 1 X x) :
    character x a (.ofMul b) = pair b a := by rfl

lemma pair_pullback {Y : Type*} [TopologicalSpace Y] {z : Y} (u : C(X, Y)) (h : u x = z)
    (b : π_ 1 X x) (a : H Y 1) :
    pair b (pullback u a) = pair (HomotopyGroup.map u h b) a := by
  obtain ⟨p, rfl⟩ := loop_surj b
  obtain ⟨f, rfl⟩ := cl_surjective a
  rw [pullback_cl, HomotopyGroup.map_loop, pair_loop, pair_loop, period_cl, period_cl]; rfl

lemma pair_change (p : Path x y) (b : π_ 1 X x) (a : H X 1) :
    pair (HomotopyGroup.change p b) a = pair b a := by
  obtain ⟨c, rfl⟩ := (HomotopyGroup.bijective_map_eval 0 p.toContinuousMap p.source).2 b
  obtain ⟨q, rfl⟩ := loop_surj c
  obtain ⟨f, rfl⟩ := cl_surjective a
  rw [HomotopyGroup.change_eval]
  erw [HomotopyGroup.map_loop, HomotopyGroup.map_loop, pair_loop, pair_loop, period_cl, period_cl]
  rw [← add_left_cancel_iff (a := integral p f)]
  conv_rhs => rw [add_comm]
  exact integral_square f ⟨fun t ↦ q t.2 t.1, by fun_prop⟩ p _ _ p
    (DFunLike.congr_fun q.source) (fun _ ↦ rfl) (fun _ ↦ rfl) (DFunLike.congr_fun q.target)

lemma character_injective [PathConnectedSpace X] (x : X) :
    Function.Injective (character x) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro a ha
  obtain ⟨f, rfl⟩ := cl_surjective a
  have van (p : Path x x) : integral p f = 0 := by
    rw [← period_cl, ← pair_loop, ← character_apply, ha]; rfl
  -- If loop integrals vanish, take primitive by integrating from x.
  have eqInt {y : X} (p q : Path x y) : integral p f = integral q f :=
    add_right_cancel (b := integral p.symm f) (by simp [← integral_trans, van])
  let F (y : X) := integral (PathConnectedSpace.somePath x y) f
  refine exact_iff.mpr ⟨fun s ↦ F (s (.single 0)), ?_⟩
  funext s
  induction s using segment_ind with | h p =>
  rw [d_segment]
  exact sub_eq_of_eq_add' ((eqInt _ ((PathConnectedSpace.somePath x _).trans p)).trans
    (integral_trans ..))

end

namespace Construct

variable (r : ∀ y, Path x y)
variable {z w : X}

/-- Close a path to a loop using the reference paths. -/
def word (p : Path y z) := HomotopyGroup.loop (((r y).trans p).trans (r z).symm)

open _root_.Path.Homotopic.Quotient in
lemma word_trans (p : Path y z) (q : Path z w) :
    word r (p.trans q) = word r q * word r p := by
  rw [word, word, word, ← HomotopyGroup.loop_trans, HomotopyGroup.loop_eq_loop, ← Path.Homotopic.Quotient.eq]
  simp only [mk_trans, mk_symm, trans_assoc]
  rw [← trans_assoc _ (.mk (r z)), symm_trans, refl_trans]

lemma word_homotopic {p q : Path y z} (h : p.Homotopic q) :
    word r p = word r q := HomotopyGroup.loop_eq_loop.mpr (.hcomp (.hcomp (.refl _) h) (.refl _))

lemma word_loop (hr : r x = .refl x) (p : Path x x) : word r p = HomotopyGroup.loop p := by
  simp [word, hr]

open Convexity.StdSimplex

def edge (i : Fin 3) :
    Path (single (i.succAbove 0) : Delta 2) (single (i.succAbove 1)) where
  toFun t := map i.succAbove (interval.symm t)
  continuous_toFun := (continuous_map ℝ _).comp interval.symm.continuous
  source' := by rw [← interval_zero, interval.symm_apply_apply, map_single]
  target' := by rw [← interval_one, interval.symm_apply_apply, map_single]

lemma triangle (s : Sing X 2) : ∃ (a b c : X) (p : Path a b) (q : Path b c) (e : Path a c),
    face s 2 = segment p ∧ face s 0 = segment q ∧ face s 1 = segment e ∧
    e.Homotopic (p.trans q) := by
  let p : Path (single 0 : Delta 2) (single 1) := edge 2
  let q : Path (single 1 : Delta 2) (single 2) := edge 0
  let e : Path (single 0 : Delta 2) (single 2) := edge 1
  have he (i : Fin 3) : face s i = segment ((edge i).map s.continuous) :=
    ContinuousMap.ext fun t ↦ congrArg (face s i) (interval.symm_apply_apply t).symm
  refine ⟨_, _, _, p.map s.continuous, q.map s.continuous, e.map s.continuous,
    he 2, he 0, he 1, ?_⟩
  have : ContractibleSpace (Delta 2) := by
    rw [(isEmbedding_toFun_comp_weights ℝ (Fin 3)).toHomeomorph.contractibleSpace_iff]
    apply Convex.contractibleSpace _ (Set.range_nonempty _)
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ a b ha hb hab
    refine ⟨Convexity.convexCombPair a b ha hb hab u v, ?_⟩
    simp
  rw [← Path.map_trans]
  exact (SimplyConnectedSpace.paths_homotopic e (p.trans q)).map s

variable (g : Additive (π_ 1 X x) →+ ℚ)

def cochain : Cochain X 1 := fun s ↦ g (.ofMul (word r (path s)))

lemma word_ext {y' z' : X} {p : Path y z} {q : Path y' z'} (h : segment p = segment q) :
    word r p = word r q := by
  have h₀ : y = y' := (segment_source p).symm.trans (h.symm ▸ segment_source q)
  have h₁ : z = z' := (segment_target p).symm.trans (h.symm ▸ segment_target q)
  subst y' z'
  rw [segment_injective h]

lemma cochain_segment (p : Path y z) :
    cochain r g (segment p) = g (.ofMul (word r p)) := by
  rw [cochain, word_ext r (segment_path _)]

lemma mem : cochain r g ∈ Z X 1 := by
  rw [cocycle_iff]
  intro s
  obtain ⟨_, _, _, p, q, e, hp, hq, he, h⟩ := triangle s
  rw [hp, hq, he, cochain_segment, cochain_segment, cochain_segment,
    word_homotopic r h, word_trans, add_comm]
  exact map_add g (.ofMul (word r q)) (.ofMul (word r p))

end Construct

public section

variable [PathConnectedSpace X]

open Construct in
lemma character_surjective (x : X) : Function.Surjective (character x) := by
  classical
  intro g
  let r := Function.update (PathConnectedSpace.somePath x) x (.refl x)
  have hr : r x = .refl x := Function.update_self ..
  refine ⟨cl ⟨_, mem r g⟩, ?_⟩
  apply AddMonoidHom.ext
  intro b
  cases b using Additive.rec with | ofMul b =>
  obtain ⟨p, rfl⟩ := loop_surj b
  rw [character_apply, pair_loop, period_cl]
  change cochain r g (segment p) = _
  rw [cochain_segment, word_loop r hr]

/-- Evaluation on loops identifies H¹ with Hom(π₁, ℚ) for a path-connected space. -/
def first (x : X) : H X 1 ≃ₗ[ℚ] (Additive (π_ 1 X x) →+ ℚ) :=
  .ofBijective (character x) ⟨character_injective x, character_surjective x⟩

lemma first_apply (a : H X 1) (b : π_ 1 X x) :
    first x a (.ofMul b) = pair b a := by rfl

end

end OAI.AlgebraicTopology.Cohomology.Rational
