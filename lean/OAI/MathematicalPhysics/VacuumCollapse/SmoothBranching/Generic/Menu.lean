module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Scale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Criterion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Meter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Page.StabPageGauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl.Topology
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Smooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeRegularity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# A per-menu test for genericity

See Criterion for the underlying Baire argument. Here we specialize to
the space of tape pages and finitely many releases, acquiring ordinary
regularity on some weaker norm by difference estimates, and testing any
obstruction to genericity on probe grids.

Two kinds of differences appear:
* order through 4, ordinary finite difference bounds in shrinking
  halos; expressed using nonstandard analysis.
* square-free probes at our fixed step, smaller than any power of the
  frequency K. Their mixed coefficient picks up a Hessian pairing on
  the two directions, once an obstruction has been used to zero the
  first derivative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped FastInstances FastInstances.Normed Weyl.Fast
open Ultra

@[expose] public section
abbrev Rel (B : Finset Stab.Meter) := B → ℝ
abbrev Params (B : Finset Stab.Meter) := Page × Rel B

variable {B : Finset Stab.Meter}

structure Cue (p : Params B) (b : Hy Box) (q : HC (Params B)) : Prop where
  dim : Ev (b.dim ≤ 4)
  mesh : b.mesh ≺ 1
  halo : ∀ t : Hy (Finset ℕ), Ev (t ⊆ b.axes) → Near (𝓝 p) (vertex t q)
  page : ∀ n : ℕ, ∀ t : Hy (Finset ℕ), Ev (t ⊆ b.axes) → Weyl.size n (b.coeff t q.1) ≲ 1
  r : b.N q.2 ≲ 1

/-- Hypothesis for a smooth parameterization. -/
def Fine (p : Params B) {E : Type} [NormedAddCommGroup E] (g : Params B → E) : Prop :=
  ∀ b : Hy Box, ∀ q : HC (Params B), Cue p b q → b.N (g q) ≲ 1

/-- Row probe axis 0 and column probe axis 1. -/
def duo : Finset ℕ := {0,1}

structure Path (p : Params B) (q : HC (Params B)) : Prop where
  root : Ev (vertex ∅ q = p)
  page : ∀ n : ℕ, ∀ t ⊆ duo, Weyl.size n (coef t q.1) ≲[poly] 1
  r : Regular duo q.2

structure Grid (p : Params B) {ι : Type} (q : ι → ι → HC (Params B)) : Prop where
  path : ∀ i j, Path p (q i j)
  row : ∀ i j k, Ev (vertex {0} (q i j) = vertex {0} (q i k))
  col : ∀ i j k, Ev (vertex {1} (q i j) = vertex {1} (q k j))

/-- No arbitrarily large grid can get a signal on precisely
the diagonal. -/
def Rule (p : Params B) {α : Type*} (Good : HC (Params B) → α → Prop) (Small : α → Prop) : Prop :=
  ∃ n : ℕ, ∀ (q : Fin n → Fin n → HC (Params B)) (a : Fin n → Fin n → α), Grid p q →
    (∀ i j, Good (q i j) (a i j)) →
    (∀ i j, i ≠ j → Small (a i j)) →
    ∃ i, Small (a i i)

/-- Smaller than the signal scale. -/
def Dim (x : Hy ℝ) : Prop := √K * x ≺ 1

end

variable {B : Finset Stab.Meter} {p : Params B} {q : HC (Params B)}
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

private def Weak (_ : ℕ) := Page

private instance (n : ℕ) : NormedAddCommGroup (Weak n) :=
  let a : AddGroupNorm Page := { Weyl.size n with
    neg' := fun x => map_neg_eq_map (Weyl.size n) x
    eq_zero_of_map_eq_zero' := fun _ => (Weyl.size_eq_zero ..).mp }
  a.toNormedAddCommGroup

private instance (n : ℕ) : NormedSpace ℝ (Weak n) where
  toModule := inferInstanceAs (Module ℝ Page)
  norm_smul_le c x := (map_smul_eq_mul (Weyl.size n) c (x : Page)).le

private def ink (n : ℕ) : Page →L[ℝ] Weak n :=
  let i : Page →ₗ[ℝ] Weak n := ⟨⟨fun x => x,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  ⟨i, continuous_of_continuousAt_zero i <| by
    rw [ContinuousAt,map_zero,tendsto_zero_iff_norm_tendsto_zero]
    simpa using! (Weyl.size_continuous n).tendsto (0:Page)⟩

private abbrev W (B : Finset Stab.Meter) (n : ℕ) := Weak n × Rel B

private def down (n : ℕ) : Params B → W B n := fun q => (ink n q.1,q.2)
private def up {n : ℕ} (x : W B n) : Params B := (x.1,x.2)

private lemma near_down {x : Hy (Params B)}
    (h : ∀ n, Near (𝓝 (down n p)) (down n x)) :
    Near (𝓝 p) x := by
  have hs := (continuous_snd.tendsto _).comp (h 0)
  refine Tendsto.prodMk_nhds ?_ hs
  rw [(Weyl.size_withSeminorms _ _).tendsto_nhds]
  intro n ε hε
  exact (Metric.tendsto_nhds.mp ((continuous_fst.tendsto _).comp (h n)) ε hε).mono
    fun i e => by rw [dist_eq_norm] at e; exact e

/-- Raw test condition on cubes. -/
private def Test (p : Params B) (b : Box) (x : Cu (Params B)) (n : ℕ) (r : ℝ) :=
  b.dim ≤ 4 ∧ b.mesh ≤ r ∧ b.Aff 1 (down n x) ∧ b.At (dist (down n x) (down n p) < r)

private lemma Test.mono {b : Box} {x : Cu (Params B)} {n m} {r}
    (h : Test p b x n r) (l : m ≤ n) : Test p b x m r := by
  let L : W B n →+ W B m := ⟨⟨fun x => x,rfl⟩,fun _ _ => rfl⟩
  have le (x) : ‖L x‖ ≤ ‖x‖ := max_le_max (Weyl.size_mono l x.1) le_rfl
  have a := h.2.2.1.map L zero_le_one (fun x => (le x).trans_eq (one_mul _).symm)
  rw [one_mul] at a
  refine ⟨h.1,h.2.1,a,?_⟩
  intro i hi
  have d := h.2.2.2 hi
  change dist (down m x) _ < _
  change dist (down n x) _ < _ at d
  rw [dist_eq_norm] at d ⊢
  exact lt_of_le_of_lt (le (down n x - down n p)) d

private lemma Test.N {b : Box} {x : Cu (Params B)} {n r}
    (h : Test p b x n r) (hr : r ≤ 1) :
    b.N (down n x) ≤ 1 + ‖down n p‖ + 4 := by
  rw [Box.N_eq]
  refine add_le_add ?_ (h.2.2.1.osc_le.trans ?_)
  · have d : dist (vertex ∅ (down n x)) (down n p) ≤ 1 :=
      le_trans (le_of_lt (@h.2.2.2 ⟨∅⟩ (Finset.empty_subset _))) hr
    rw [dist_eq_norm] at d
    exact sub_le_iff_le_add.mp ((norm_sub_norm_le ..).trans d)
  · rw [mul_one]
    exact_mod_cast h.1

private lemma cue_of_tests {b : Hy Box} {r : Hy ℝ}
    (hr : r ≺ 1) (h : ∀ n : ℕ, Ev (Test p b q n r)) : Cue p b q := by
  have bound (n : ℕ) : b.N (down n q) ≲ 1 := by
    refine Bound.trans ?_ (.const (1 + ‖down n p‖ + 4))
    refine .of_le (.of_forall (b.N_nonneg _)) ?_
    filter_upwards [h n,hr.lt] with _ t lt using t.N ((le_abs_self _).trans (by simpa using lt.le))
  refine ⟨(h 0).mono fun t => t.1,
    Bound.trans_strict (.of_le (.of_forall b.mesh_nonneg) ((h 0).mono fun t => t.2.1)) hr,
    fun s hs => near_down fun n => near_nhds_iff.mpr (Bound.trans_strict ?_ hr),
    fun n s hs => Bound.trans ?_ (bound n), Bound.trans ?_ (bound 0)⟩
  · refine .of_le (.of_forall dist_nonneg) ?_
    filter_upwards [h n,hs] with _ t hs using le_of_lt (@t.2.2.2 ⟨s⟩ hs)
  · refine .of_le (.of_forall (Weyl.size_nonneg ..)) ?_
    filter_upwards [hs] with _ hs
    exact le_trans (b.coeff_le hs (down n q).1) (b.N_fst_le (down n q))
  · exact .of_le (.of_forall (b.N_nonneg _)) (.of_forall (b.N_snd_le (down 0 q)))

private lemma Fine.test {g : Params B → E} (h : Fine p g) :
    ∃ n r C, 0 < r ∧ ∀ b : Box, ∀ x : Cu (Params B), Test p b x n r → b.N (g x) ≤ C := by
  by_contra! bad
  obtain ⟨b,t⟩ := ev_exists.mp (.of_forall (bad (fresh 0) step K step_pos))
  obtain ⟨x,t⟩ := ev_exists.mp t
  have cue : Cue p b x := by
    refine cue_of_tests step_tiny.strict fun n => ?_
    filter_upwards [t, (huge_fresh (k := 0)).const_lt (n:ℝ)] with _ t l
    exact t.1.mono (by exact_mod_cast l.le)
  obtain ⟨C,_,q⟩ := h b x cue
  obtain ⟨i,t,lt,q⟩ := (t.and ((huge_K.const_lt C).and q)).exists_point
  exact (lt.trans t.2).not_ge ((le_abs_self _).trans (by simpa using q))

private lemma Fine.smooth [CompleteSpace E] [NormedSpace ℝ E]
    {g : Params B → E} (h : Fine p g) :
    ∃ n, ContDiffAt ℝ 3 (g ∘ up) (down n p) := by
  obtain ⟨n,r,C,rp,t⟩ := h.test
  have ax : AxBound 4 (Metric.ball (down n p) r) 1 r (fun _ => C) (g ∘ up) := by
    intro b dim mesh x aff mem
    exact (div_le_iff₀ (b.step_pos _)).mp ((b.cdif_div_le (by rfl) _).trans
      (t b (up x) ⟨dim,mesh,aff,mem⟩))
  exact ⟨n,(ax.contDiffOn zero_lt_one rp (.inl Metric.isOpen_ball) (by decide : 3 < 4)).contDiffAt
    (Metric.ball_mem_nhds _ rp)⟩

private lemma Path.downReg (h : Path p q) (n : ℕ) : Regular duo (down n q) := by
  exact Regular.pair (x := ink n q.1) (fun s hs => h.page n s hs) h.r

private lemma Path.downRoot (h : Path p q) (n : ℕ) :
    Ev (vertex ∅ (down n q) = down n p) := h.root.mono fun e => congrArg _ e

public section
@[simp] lemma card_duo : duo.card = 2 := by decide

lemma Path.regular [CompleteSpace E] [NormedSpace ℝ E] (h : Path p q)
    {g : Params B → E} (hg : Fine p g) : Regular duo (g q) := by
  obtain ⟨n,d⟩ := hg.smooth
  exact (h.downReg n).smooth (.of_ev (h.downRoot n)) (d.of_le (by rw [card_duo]; decide))

lemma Fine.continuousAt [CompleteSpace E] [NormedSpace ℝ E] {g : Params B → E}
    (h : Fine p g) : ContinuousAt g p := by
  obtain ⟨n,d⟩ := h.smooth
  exact d.continuousAt.comp (((ink n).continuous.comp continuous_fst).prodMk continuous_snd).continuousAt

lemma Fine.pair {g : Params B → E} {j : Params B → F} (h : Fine p g) (k : Fine p j) :
    Fine p (fun x => (g x,j x)) :=
  fun b x cue => Bound.trans (.of_le (.of_forall (b.N_nonneg _)) (.of_forall (b.N_prodMk_le _ _)))
    ((h b x cue).add (k b x cue))

lemma Path.halo (h : Path p q) {t : Finset ℕ} (ht : t ⊆ duo) : Near (𝓝 p) (vertex t q) := by
  refine near_down fun n => near_nhds_iff.mpr ?_
  have c := ((h.downReg n).close_vertex ht).trans (.of_ev (h.downRoot n))
  simp only [dist_eq_norm]
  exact Budget.StrictBound.strict c

lemma Path.eventually (h : Path p q) {P : Params B → Prop} (hP : ∀ᶠ x in 𝓝 p, P x) :
    Ev (OnCube duo (P q)) :=
  ev_cube.mpr fun t ht => (show Ev (P (vertex t q)) from Tendsto.eventually (h.halo ht) hP)

lemma Cue.eventually {b : Hy Box} (h : Cue p b q) {P : Params B → Prop}
    (hP : ∀ᶠ x in 𝓝 p, P x) : Ev (OnCube b.axes (P q)) := by
  simp only [onCube_iff,ev_forall,ev_imp]
  exact fun t ht => Tendsto.eventually (h.halo t ht) hP

namespace Dim
open scoped Ultra.Grow

variable {x y : Hy ℝ}

lemma of_le (h : Dim y) (le : x ≲ y) : Dim x :=
  (Bound.mul .rfl le).trans_strict h

lemma congr (h : Dim x) (e : Ev (x = y)) : Dim y :=
  h.of_le (.of_ev_eq (e.mono Eq.symm))

lemma add (h : Dim x) (g : Dim y) : Dim (x + y) := by
  simp only [Dim,mul_add]
  exact StrictBound.add h g

lemma sub (h : Dim x) (g : Dim y) : Dim (x - y) := by
  simp only [Dim,mul_sub]
  exact StrictBound.sub h g

lemma abs (h : Dim x) : Dim |x| := h.of_le (.of_abs_le (.of_forall (abs_abs _).le))

lemma mul (h : Dim x) (g : y ≲ 1) : Dim (x * y) := h.of_le (by simpa using Bound.rfl (x := x) |>.mul g)

lemma tiny (h : x ≺[poly] 1) : Dim x :=
  by
    have a : √K ≲[poly] K := .of_le (.of_forall (Real.sqrt_nonneg _))
      (huge_K.one_lt.mono fun hk => Real.sqrt_le_left (zero_lt_one.trans hk).le |>.mpr
        (by nlinarith))
    unfold Dim
    apply Budget.StrictBound.strict (b := poly)
    ugrow [K_poly,h,a]

lemma zero : Dim 0 := .tiny (by ugrow [])

lemma close (h : Dim y) (c : Close x y) : Dim x := by
  have t : x - y ≺[poly] 1 := by unfold Close at c; ugrow [c]
  simpa using (tiny t).add h

lemma sum {ι : Type} (s : Finset ι) (f : Hy (ι → ℝ)) (h : ∀ i ∈ s, Dim (f i)) :
    Dim (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun _ h' => h _ (Finset.mem_insert_of_mem h'))

end Dim

lemma Grid.reindex {ι κ : Type} {x : ι → ι → HC (Params B)}
    (h : Grid p x) (f : κ → ι) :
    Grid p (fun i j => x (f i) (f j)) :=
  ⟨fun _ _ => h.path .., fun _ _ _ => h.row .., fun _ _ _ => h.col ..⟩

namespace Rule

variable {α β : Type*} {G : HC (Params B) → α → Prop} {S : α → Prop}
  {H : HC (Params B) → β → Prop} {T : β → Prop}

lemma transfer (h : Rule p G S)
    (f : ∀ (x : HC (Params B)), Path p x → ∀ b, H x b → ∃ a, G x a ∧ (T b ↔ S a)) :
    Rule p H T := by
  obtain ⟨n,t⟩ := h
  refine ⟨n,fun x b grid good off => ?_⟩
  choose a ga iff using fun i j => f _ (grid.path i j) _ (good i j)
  obtain ⟨i,d⟩ := t x a grid ga (fun i j ne => (iff i j).mp (off i j ne))
  exact ⟨i,(iff i i).mpr d⟩

lemma multi (h : Rule p G S) (L : Type*) [Finite L] :
    ∃ n : ℕ, ∀ (x : L → Fin n → Fin n → HC (Params B)) (a : L → Fin n → Fin n → α),
      (∀ l, Grid p (x l)) → (∀ l i j, G (x l i j) (a l i j)) →
      (∀ l i j, i ≠ j → S (a l i j)) → ∃ i, ∀ l, S (a l i i) := by
  classical
  let := Fintype.ofFinite L
  obtain ⟨n,t⟩ := h
  refine ⟨Fintype.card L * n + 1,fun x a grid good off => ?_⟩
  by_contra! bad
  choose f hf using bad
  obtain ⟨l,hl⟩ : ∃ l, n ≤ Fintype.card {i // f i = l} := by
    by_contra! h
    have q := Fintype.sum_fiberwise f (fun _ => (1:ℕ))
    simp at q
    have d := Finset.sum_le_sum (s := Finset.univ) fun l _ => (h l).le
    simp [q] at d
  let e := (Fin.castLEEmb hl).trans (Fintype.equivFin _).symm.toEmbedding
  obtain ⟨i,d⟩ := t _ (fun i j => a l (e i) (e j)) ((grid l).reindex (fun i => (e i).1))
    (fun _ _ => good ..) (fun i j ne => off l _ _ fun q => ne (e.injective (Subtype.ext q)))
  exact hf (e i) (by rwa [(e i).2])

end Rule
end

private lemma pick {n : ℕ} {P : Hy (Fin n → Prop)}
    (h : Ev (∃ i, P i)) : ∃ i : Fin n, Ev (P i) := by
  by_contra bad
  have q : Ev (∀ i : Fin n, ¬ P i) := eventually_all.mpr fun i => ev_not.mpr fun g => bad ⟨i,g⟩
  obtain ⟨_,⟨i,p⟩,t⟩ := (h.and q).exists_point
  exact t i p

private lemma obsRule {n} {g : W B n → ℝ} (d : ContDiffAt ℝ 3 g (down n p))
    (o : Obstruction g (down n p)) :
    Rule p Eq (fun q => Dim (coef duo (g (down n q)))) := by
  obtain ⟨m,r⟩ := o.deficient
  refine ⟨m,fun x a grid eq off => ?_⟩
  have : x = a := funext fun i => funext (eq i)
  subst a
  let H := fderiv ℝ (fderiv ℝ g) (down n p)
  let v : Hy (Fin m → W B n) := fun i => coef {0} (down n (x i i))
  let w : Hy (Fin m → W B n) := fun j => coef {1} (down n (x j j))
  have tiny (i j) : Close (coef duo (g (down n (x i j)))) (H (w j) (v i)) := by
    refine (Regular.hessian (by decide) ((grid.path i j).downReg n)
      ((grid.path i j).downRoot n) d o.critical).trans (.of_ev ?_)
    filter_upwards [grid.row i j i,grid.col i j j,(grid.path i j).root,
      (grid.path i i).root,(grid.path j j).root] with _ row col a b c
    simp only [H,w,v,coef_eq,cdif_singleton]
    simp only [vertex] at *
    rw [row,col,a,b,c]
  obtain ⟨j,q⟩ := pick (.of_forall (r v))
  refine ⟨j, Dim.close ?_ (tiny j j)⟩
  have sum : Dim (∑ i ∈ Finset.univ.erase j, |H (w j) (v i)|) :=
    Dim.sum _ _ fun i hi => (Dim.close (off i j (Finset.mem_erase.mp hi).1) (tiny i j).symm).abs
  refine sum.of_le (.of_abs_le (q.mono fun h => ?_))
  exact le_trans (h (w j)) (le_abs_self _)

variable [NormedSpace ℝ E] [CompleteSpace E]
  {A D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]

open scoped Weyl

/-- A deficient test on arbitrarily large menus of probes, given fat zeros. -/
public theorem rule {g : Params B → E} {F : E × A → D}
    {p : Page} {a : A} {I : Type} {l : Filter I} [l.NeBot] {x : I → Page} {y : I → A}
    (fin : Fine (p,0) g)
    (df : ContDiffAt ℝ 3 F (g (p,0),a))
    (hd : Module.finrank ℝ A < Module.finrank ℝ D)
    (hp : Tendsto x l (𝓝 p)) (ha : Tendsto y l (𝓝 a))
    (hr : Tendsto x l (residual Page))
    (hz : ∀ᶠ i in l, F (g (x i,0), y i) = 0) :
    ∃ L : D →L[ℝ] ℝ, L ≠ 0 ∧ ∃ w : Rel B →L[ℝ] ℝ,
      Rule (B := B) (p,0) Eq (fun q => Dim (coef duo (L (F (g q,a)) + w q.2))) := by
  obtain ⟨n,d⟩ := fin.smooth
  let b := down (B := B) n (p,0)
  let f (z : W B n × A) := F (g (up z.1),z.2)
  have dt : ContDiffAt ℝ 3 f (b,a) :=
    df.comp (f := fun z => (g (up z.1),z.2)) (b,a) ((d.comp (f := Prod.fst) (b,a) contDiffAt_fst).prodMk contDiffAt_snd)
  obtain ⟨L,ne,w,ob⟩ := release (ι := ink n) (fun x => ⟨x,rfl⟩) hd
    (dt.of_le (by decide)) hp ha hr hz
  have de : ContDiffAt ℝ 3 (fun z => L (f (z,a)) + w z.2) b :=
    (L.contDiff.comp_contDiffAt _ (dt.comp (f := fun z => (z,a)) b (contDiffAt_id.prodMk contDiffAt_const))).add
      (w.contDiff.comp_contDiffAt _ contDiffAt_snd)
  exact ⟨L,ne,w,obsRule (p := (p,0)) (g := fun z => L (f (z,a)) + w z.2) de ob⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic
