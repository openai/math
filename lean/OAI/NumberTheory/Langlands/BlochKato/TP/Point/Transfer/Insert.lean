module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.DC
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lens.Map

/-!
# Inserting a Lens complex into a family of Lens complexes

On stage m we insert at the depth given by any family p, thus in stage p+m.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer

open Studio Lens Filter Function DC
open scoped ENNReal

variable {Ω : Type} {E : Ω → Point} {s : Ω → ℝ≥0∞} {κ : Ω → Cardinal.{0}} {u : Ultrafilter Ω}
  (T : Transfer E u s κ) {I : Ω → Type}
  {X Y Z : ∀ n, I n → DC (E n).R}

  (M : ∀ n, I n → Type)
  [∀ n i, AddCommGroup (M n i)] [∀ n i, Module (E n).R (M n i)]

section

variable (J : Type) [Fintype J]

open scoped Classical in
def bundle : (J → T.lanes M) →ₗ[T.target.R] T.lanes (fun n i => J → M n i) :=
  ∑ j, (T.flock (fun n i => LinearMap.single (E n).R (fun _ : J => M n i) j)).comp
    (LinearMap.proj j)

omit [Fintype J] in
lemma lanes_sum (t : Finset J) (x : J → T.lanes M) :
    ∀ᶠ ω in T.env, ∀ i, T.rep (∑ j ∈ t, x j) ω i = ∑ j ∈ t, T.rep (x j) ω i := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using T.lanes_zero M
  | @insert j t hn ih =>
    filter_upwards [ih,T.rep_add (x j) (∑ k ∈ t, x k)] with ω h he i
    rw [Finset.sum_insert hn, Finset.sum_insert hn, he, Pi.add_apply, h]

lemma rep_bundle (x : J → T.lanes M) :
    ∀ᶠ ω in T.env, ∀ i, T.rep (T.bundle M J x) ω i = fun j => T.rep (x j) ω i := by
  classical
  let f (j : J) n i := LinearMap.single (E n).R (fun _ : J => M n i) j
  rw [bundle, LinearMap.sum_apply]
  filter_upwards [T.lanes_sum _ J Finset.univ (fun j => T.flock (f j) (x j)),
    eventually_all.mpr (fun j => T.rep_flock (f j) (x j))] with ω h e i
  refine (h i).trans ?_
  simp only [e, f, LinearMap.single_apply]
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

end

lemma lanes_delta (m) (x : Dot m → T.lanes M) (j : Dot m) :
    ∀ᶠ ω in T.env, ∀ i, T.rep (delta T.target.R _ m x j) ω i =
      delta (E (T.idx ω)).R (M (T.idx ω) i) m (fun k => T.rep (x k) ω i) j := by
  induction m with
  | zero =>
    filter_upwards [T.lanes_zero M] with ω h i
    rw [delta_zero, delta_zero]
    exact h i
  | succ m ih =>
    simp only [delta_succ]
    cases j with
    | l j => exact ih (left x) j
    | r j => exact ih (right x) j
    | b j =>
      simp only [glue_b, Pi.sub_apply]
      filter_upwards [ih (both x) j, T.rep_sub (left x j) (right x j),
        T.rep_sub (left x j - right x j) (delta T.target.R _ m (both x) j)] with ω h e e' i
      rw [e', e, Pi.sub_apply, h]
      rfl

def laneStage (m) : stage T.target.R (T.lanes M) m ⟶d
    T.dc (fun n i => stage (E n).R (M n i) m) where
  f := T.bundle M (Dot m)
  d_f x := by
    let X n i := stage (E n).R (M n i) m
    apply T.lanes_ext
    rw [d_stage]
    filter_upwards [T.rep_dc_d X (T.bundle M _ x), T.rep_bundle M _ x,
      T.rep_bundle M _ (delta T.target.R _ m x),
      eventually_all.mpr (T.lanes_delta M m x)] with ω a b c d i
    refine (a i).trans (Eq.trans ?_ (c i).symm)
    rw [b]
    exact funext fun j => (d j i).symm
  p_f k x := by
    let X n i := stage (E n).R (M n i) m
    apply T.lanes_ext
    rw [p_stage]
    filter_upwards [T.rep_dc_p X k (T.bundle M _ x), T.rep_bundle M _ x,
      T.rep_bundle M _ (project T.target.R _ m k x),
      T.lanes_zero M] with ω a b c z i
    refine (a i).trans (Eq.trans ?_ (c i).symm)
    rw [b]
    funext j
    unfold X
    rw [p_stage, project_apply, project_apply]
    split
    · rfl
    · exact (z i).symm

variable (p : Ω → ℕ)

def inoculate (m) : stage T.target.R (T.lanes M) m ⟶d
    T.dc (fun n i => Lens.T (E n).R (M n i)) :=
  (T.dcMap (fun n _ => (flash _ _ _).comp (pad (p n) _ _ m))).comp (T.laneStage M m)

lemma rep_inoculate (m) (x : Dot m → T.lanes M) :
    ∀ᶠ ω in T.env, ∀ i, T.rep ((T.inoculate M p m).f x) ω i =
      burst (E (T.idx ω)).R (M (T.idx ω) i) _
        ((pad (p (T.idx ω)) (E (T.idx ω)).R _ m).f (fun k => T.rep (x k) ω i)) := by
  let g n i := (flash _ _ _).comp (pad (p n) (E n).R (M n i) m)
  filter_upwards [T.rep_dcMap g ((T.bundle M _ x)), T.rep_bundle M _ x] with ω h e i
  refine (h i).trans ?_
  rw [e]
  rfl

lemma inoculate_step (m) (x : Dot m → T.lanes M) :
    (T.inoculate M p (m+1)).f ((step _ _ m).f x) = (T.inoculate M p m).f x := by
  apply T.lanes_ext
  filter_upwards [T.rep_inoculate M p (m+1) ((step T.target.R _ m).f x),
    T.rep_inoculate M p m x, T.lanes_zero M] with ω h e z i
  rw [h,e]
  have f : (fun k => T.rep ((step T.target.R _ m).f x k) ω i) =
      (step (E (T.idx ω)).R _ m).f (fun k => T.rep (x k) ω i) :=
    funext fun | .l _ | .r _ => rfl | .b _ => z i
  rw [f, pad_step]
  exact burst_step ..

/-- Insert a lens complex into a family, after all stages up to `p`. -/
def insertLens : Lens.T T.target.R (T.lanes M) ⟶d
    T.dc (fun n i => Lens.T (E n).R (M n i)) :=
  desc (T.inoculate M p) (T.inoculate_step M p)

lemma rep_insertLens (m) (x : Dot m → T.lanes M) :
    ∀ᶠ ω in T.env, ∀ i, T.rep ((T.insertLens M p).f (burst _ _ m x)) ω i =
      burst (E (T.idx ω)).R (M (T.idx ω) i) _
        ((pad (p (T.idx ω)) (E (T.idx ω)).R _ m).f (fun k => T.rep (x k) ω i)) := by
  rw [insertLens, desc_burst]
  exact T.rep_inoculate M p m x

private lemma pad_inj (R N : Type) [Ring R] [AddCommGroup N] [Module R N] (p m : ℕ) :
    Injective (pad p R N m).f := by
  obtain ⟨a,h⟩ : ∃ a : Dot p, a.wt = 0 := by
    induction p with
    | zero => exact ⟨.root,rfl⟩
    | succ p ih =>
      obtain ⟨a,h⟩ := ih
      exact ⟨a.l,h⟩
  intro x y he
  funext j
  have g := congrFun he (joinAt p m a j)
  rwa [pad_join, pad_join, ite_eq_left h, ite_eq_left h] at g

lemma insertLens_injective : Injective (T.insertLens M p).f := by
  intro x y he
  obtain ⟨m,⟨a,rfl⟩,⟨b,rfl⟩⟩ := ((burst_late x).and (burst_late y)).exists
  congr 1
  funext j
  apply T.lanes_ext
  filter_upwards [T.rep_insertLens M p m a, T.rep_insertLens M p m b] with ω ha hb i
  rw [he] at ha
  exact congrFun (pad_inj _ _ _ _ (burst_inj _ _ _ ((ha i).symm.trans (hb i)))) j

lemma insertLens_eta (x : T.lanes M) : (T.insertLens M p).f (eta _ _ x) =
    T.flock (fun n i => eta (E n).R (M n i)) x := by
  rw [← burst_seed T.target.R _ 0 x]
  apply T.lanes_ext
  filter_upwards [T.rep_insertLens M p 0 (seed _ T.target.R _ x),
    T.rep_flock (fun n i => eta (E n).R (M n i)) x] with ω h k i
  rw [h, k, pad_root]
  exact burst_seed ..

private lemma coeff_pad {R A B : Type} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] (p) (f : A →ₗ[R] B) (m) (x : Dot m → A) :
    (pad p R B m).f (fun k => f (x k)) = fun k => f ((pad p R A m).f x k) := by
  funext k
  obtain ⟨a,b,rfl⟩ : ∃ a b, joinAt p m a b = k := ⟨_,_,join_split ..⟩
  rw [pad_join, pad_join]
  split
  · rfl
  · rw [map_zero]

variable {M} {N : ∀ n, I n → Type} [∀ n i, AddCommGroup (N n i)] [∀ n i, Module (E n).R (N n i)]

lemma insertLens_map (f : ∀ n i, M n i →ₗ[(E n).R] N n i) (x) :
    (T.insertLens N p).f ((Lens.map (T.flock f)).f x) =
      (T.dcMap (fun n i => Lens.map (f n i))).f ((T.insertLens M p).f x) := by
  obtain ⟨m,y,rfl⟩ := burst_exists x
  rw [map_burst]
  apply T.lanes_ext
  filter_upwards [T.rep_insertLens N p m (fun k => T.flock f (y k)), T.rep_insertLens M p m y,
    T.rep_dcMap (fun n i => Lens.map (f n i)) ((T.insertLens M p).f (burst _ _ m y)),
    eventually_all.mpr (fun k => T.rep_flock f (y k))] with ω h k d e i
  rw [h,d,k,map_burst,← coeff_pad]
  simp only [e]

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer
