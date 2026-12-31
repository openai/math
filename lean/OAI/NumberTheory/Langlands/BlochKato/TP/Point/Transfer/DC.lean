module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Lane
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Sub

/-!
# Batch transfer of complexes

Like `lanes`, transfer the entire product over the batch as one object.
Every cochain has representatives indexed by the environment; the standard
degree projectors and differential commute with taking representatives (a.e.).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer

open Filter Function DC
open scoped ENNReal

variable {Ω : Type} {E : Ω → Point} {s : Ω → ℝ≥0∞} {κ : Ω → Cardinal.{0}} {u : Ultrafilter Ω}
  (T : Transfer E u s κ) {I : Ω → Type}
  {X Y Z : ∀ n, I n → DC (E n).R}

section

variable {M : ∀ n, I n → Type} [∀ n i, AddCommGroup (M n i)] [∀ n i, Module (E n).R (M n i)]

lemma lanes_ext {x y : T.lanes M}
    (h : ∀ᶠ ω in T.env, ∀ i, T.rep x ω i = T.rep y ω i) : x = y :=
  T.ext (h.mono fun _ h => funext h)

variable (M) in
lemma lanes_zero : ∀ᶠ ω in T.env, ∀ i, T.rep (0 : T.lanes M) ω i = 0 := by
  filter_upwards [T.rep_zero (X := fun n => ∀ i, M n i)] with ω h i
  exact congrFun h i

end

def dcData (X : ∀ n, I n → DC (E n).R) :
    DCData (Ob.of T.target.R (T.lanes (fun n i => X n i))) where
  d := T.flock fun n i => (X n i).d
  p j := T.flock fun n i => (X n i).p j
  dd x := by
    rw [← LinearMap.comp_apply, ← flock_comp]
    have h n i : (X n i).d.comp (X n i).d = 0 := LinearMap.ext (X n i).dd
    simp only [h, flock_zero, LinearMap.zero_apply]
  pp j k x := by
    rw [← LinearMap.comp_apply, ← flock_comp]
    by_cases h : j = k
    · subst k
      have hh n i : ((X n i).p j).comp ((X n i).p j) = (X n i).p j :=
        LinearMap.ext ((X n i).pp_self _)
      simp only [hh, ↓reduceIte]
    · have hh n i : ((X n i).p j).comp ((X n i).p k) = 0 :=
        LinearMap.ext fun x => ((X n i).pp _ _ x).trans (ite_eq_right h)
      simp only [hh, flock_zero, LinearMap.zero_apply, ite_eq_right h]
  dp j x := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← flock_comp, ← flock_comp]
    have h n i : (X n i).d.comp ((X n i).p j) = ((X n i).p (j+1)).comp (X n i).d :=
      LinearMap.ext ((X n i).dp _)
    simp only [h]

abbrev dc (X : ∀ n, I n → DC (E n).R) : DC T.target.R := ⟨_, T.dcData X⟩

lemma rep_dc_d (X : ∀ n, I n → DC (E n).R) (x : T.dc X) :
    ∀ᶠ ω in T.env, ∀ i, T.rep ((T.dc X).d x) ω i = (X _ i).d (T.rep x ω i) :=
  T.rep_flock _ _
lemma rep_dc_p (X : ∀ n, I n → DC (E n).R) (j) (x : T.dc X) :
    ∀ᶠ ω in T.env, ∀ i, T.rep ((T.dc X).p j x) ω i = (X _ i).p j (T.rep x ω i) :=
  T.rep_flock _ _

lemma dc_d_zero_iff (x : T.dc X) : (T.dc X).d x = 0 ↔
    ∀ᶠ ω in T.env, ∀ i, (X _ i).d (T.rep x ω i) = 0 := by
  constructor
  · intro e
    filter_upwards [T.rep_dc_d X x, T.lanes_zero fun n i => X n i] with ω h h0 i
    rw [← h, e, h0]
  · intro h
    apply T.lanes_ext
    filter_upwards [T.rep_dc_d X x, T.lanes_zero fun n i => X n i, h] with ω h h0 a i
    rw [h, h0, a]

lemma dc_part_iff (j) (x : T.dc X) : x ∈ (T.dc X).part j ↔
    ∀ᶠ ω in T.env, ∀ i, T.rep x ω i ∈ (X _ i).part j := by
  simp only [mem_part]
  constructor
  · intro e
    filter_upwards [T.rep_dc_p X j x] with ω h i
    rw [← h, e]
  · intro h
    apply T.lanes_ext
    filter_upwards [T.rep_dc_p X j x, h] with ω h a i
    rw [h, a]

lemma dc_cycles (X : ∀ n, I n → DC (E n).R) (j) :
    (T.dc X).cycles j = T.lane (fun n i => (X n i).cycles j) := by
  ext x
  rw [mem_lane, mem_cycles, ← mem_part, dc_part_iff, dc_d_zero_iff]
  simp only [mem_cycles, mem_part, forall_and, eventually_and]

def dcMap (f : ∀ n i, X n i ⟶d Y n i) : T.dc X ⟶d T.dc Y where
  f := T.flock (fun n i => (f n i).f)
  d_f x := by
    let g n i := (f n i).f
    apply T.lanes_ext
    filter_upwards [T.rep_flock g x, T.rep_flock g ((T.dc X).d x), T.rep_dc_d X x,
      T.rep_dc_d Y (T.flock g x)] with ω h k d e i
    rw [e, h, k, d]
    exact (f _ _).d_f _
  p_f j x := by
    let g n i := (f n i).f
    apply T.lanes_ext
    filter_upwards [T.rep_flock g x, T.rep_flock g ((T.dc X).p j x), T.rep_dc_p X j x,
      T.rep_dc_p Y j (T.flock g x)] with ω h k d e i
    rw [e, h, k, d]
    exact (f _ _).p_f _ _

lemma rep_dcMap (f : ∀ n i, X n i ⟶d Y n i) (x : T.dc X) :
    ∀ᶠ ω in T.env, ∀ i, T.rep ((T.dcMap f).f x) ω i = (f _ i).f (T.rep x ω i) :=
  T.rep_flock _ _

lemma dcMap_comp (g : ∀ n i, Y n i ⟶d Z n i) (f : ∀ n i, X n i ⟶d Y n i) :
    T.dcMap (fun n i => (g n i).comp (f n i)) = (T.dcMap g).comp (T.dcMap f) :=
  DC.Hom.ext (T.flock_comp _ _)

lemma dcMap_id (X : ∀ n, I n → DC (E n).R) :
    T.dcMap (fun n i => (X n i).id) = (T.dc X).id :=
  DC.Hom.ext (T.flock_id _)

lemma dcMap_congr {f g : ∀ n i, X n i ⟶d Y n i}
    (h : ∀ᶠ n in u, ∀ i, f n i = g n i) :
    T.dcMap f = T.dcMap g :=
  DC.Hom.ext (T.flock_congr (h.mono fun _ e i => congrArg _ (e i)))

def dcSub (A : ∀ n i, (X n i).Sub) : (T.dc X).Sub where
  space := T.lane (fun n i => (A n i).space)
  d_mem {x} := by
    rw [mem_lane, mem_lane]
    intro h
    filter_upwards [h, T.rep_dc_d X x] with ω hx d i
    rw [d]
    exact (A _ _).d_mem (hx i)
  p_mem j {x} := by
    rw [mem_lane, mem_lane]
    intro h
    filter_upwards [h, T.rep_dc_p X j x] with ω hx p i
    rw [p]
    exact (A _ _).p_mem _ (hx i)

lemma dcSub_mono {A B : ∀ n i, (X n i).Sub}
    (h : ∀ᶠ n in u, ∀ i, A n i ≤ B n i) : T.dcSub A ≤ T.dcSub B :=
  T.lane_mono h

variable (M : ∀ n, I n → Type) [∀ n i, AddCommGroup (M n i)]
  [∀ n i, Module (E n).R (M n i)] (j : ∀ n, I n)

def pickLane : T.lanes M →ₗ[T.target.R] T.Obj (fun n => M n (j n)) :=
  T.lin (fun n => LinearMap.proj (j n))

lemma rep_pickLane (x : T.lanes M) :
    ∀ᶠ ω in T.env, T.rep (T.pickLane M j x) ω = T.rep x ω (j _) := by
  unfold pickLane
  filter_upwards [T.rep_lin (fun n => LinearMap.proj (j n)) x] with ω e
  exact e.trans (LinearMap.proj_apply _ _)

lemma pickLane_surjective : Surjective (T.pickLane M j) := by
  classical
  have h n : Surjective (LinearMap.proj (j n) : (∀ i, M n i) →ₗ[(E n).R] _) :=
    fun x => ⟨Pi.single _ x, by simp⟩
  exact T.surjective_map (linearStable _) (.of_forall h)

lemma pickLane_bijective [∀ n, Subsingleton (I n)] : Bijective (T.pickLane M j) := by
  refine ⟨?_, T.pickLane_surjective M j⟩
  intro x y h
  apply T.lanes_ext
  filter_upwards [T.rep_pickLane M j x, T.rep_pickLane M j y] with ω a b i
  rw [Subsingleton.elim i (j _), ← a, h, b]

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer
