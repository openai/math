module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Clock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.CostRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-!
# Control of rectangular systems and analytic operators

The input estimates for the analytic clocks are

* `Dial.Weighed`: joint weight for the absolute step projections (together with
  support bounds as needed);
* `Pane.Controlled`: both dials weighed; in addition the ambiguity rectangles have
  small rank.

The output is the weight and convergence assertions on all the operations. See
`Clockwork.lean` for the stripe approximation error and convergence.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time

open CategoryTheory BSD.P3.Vol BSD.Bound
open Real Filter Topology

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]

variable {I : Type*} {X : I → C} {u : I → ℝ}

structure Ticks.Allowed (u : I → ℝ) (g : I → Ticks) : Prop where
  mesh : Moderate u (fun i => (g i).h)
  loss : Moderate u (fun i => (g i).loss)

namespace Dial

/-- Jointly in the choice of tidy set. -/
structure Weighed (u : I → ℝ) (d : ∀ i, Dial (X i)) : Prop where
  joint : Weight (fun p : I × Zone => u p.1) (fun _ => 0)
    (fun p => (d p.1).p p.2)

variable {d : ∀ i, Dial (X i)}

theorem Weighed.weight (h : Weighed u d) (U : I → Zone) :
    Weight u (fun _ => 0) (fun i => (d i).p (U i)) :=
  h.joint.reindex fun i => (i,U i)

theorem Weighed.reindex (h : Weighed u d) {J : Type*} (f : J → I) :
    Weighed (fun j => u (f j)) (fun j => d (f j)) :=
  ⟨h.joint.reindex fun q : J × Zone => (f q.1,q.2)⟩

theorem Weighed.mono (h : Weighed u d) {v} (k : Poly v u) : Weighed v d :=
  ⟨h.joint.mono (k.comp Prod.fst)⟩

variable [Linear ℝ C] {Y Z : C}

/-- Absolute time. -/
def tick (d : Dial Y) : End Y :=
  limUnder atTop (fun n => d.snap (Ticks.std n))

/-- Exponential of absolute time. -/
def xp (d : Dial Y) (r : ℝ) : End Y :=
  limUnder atTop (fun n => d.xps (Ticks.std n) r)

/-- Pointwise convergence statement. -/
structure Runs (e : Dial Y) : Prop where
  bounded : e.Bounded
  tick : Tendsto (fun n => e.snap (Ticks.std n)) atTop (𝓝 e.tick)
  xp (r : ℝ) : Tendsto (fun n => e.xps (Ticks.std n) r) atTop (𝓝 (e.xp r))

theorem Through.tick {d : Dial Y} {e : Dial Z} {a : Y ⟶ Z} (h : d.Through e a)
    (hd : d.Runs) (he : e.Runs) :
    d.tick ≫ a = a ≫ e.tick :=
  tendsto_nhds_unique (tendsto_cost_comp hd.tick tendsto_const_nhds) <|
    (tendsto_cost_comp tendsto_const_nhds he.tick).congr
      (fun _ => (h.eval hd.bounded he.bounded _).symm)

theorem Through.xp {d : Dial Y} {e : Dial Z} {a : Y ⟶ Z} (h : d.Through e a)
    (hd : d.Runs) (he : e.Runs) (r : ℝ) :
    d.xp r ≫ a = a ≫ e.xp r :=
  tendsto_nhds_unique (tendsto_cost_comp (hd.xp r) tendsto_const_nhds) <|
    (tendsto_cost_comp tendsto_const_nhds (he.xp r)).congr
      (fun _ => (h.eval hd.bounded he.bounded _).symm)

theorem Runs.xp_neg {d : Dial Y} (h : d.Runs) (r : ℝ) :
    d.xp r * d.xp (-r) = 1 :=
  tendsto_nhds_unique ((h.xp r).mul (h.xp (-r))) <|
    tendsto_const_nhds.congr (fun _ => (d.xps_neg h.bounded _ _).symm)

theorem Runs.tick_mem {d : Dial Y} (h : d.Runs)
    (s : Subalgebra ℝ (End Y)) (hs : IsClosed (s : Set (End Y)))
    (hp : ∀ U, d.p U ∈ s) :
    d.tick ∈ s :=
  hs.mem_of_tendsto h.tick (Eventually.of_forall fun _ => d.eval_mem _ h.bounded s hp)

theorem Runs.xp_mem {d : Dial Y} (h : d.Runs)
    (s : Subalgebra ℝ (End Y)) (hs : IsClosed (s : Set (End Y)))
    (hp : ∀ U, d.p U ∈ s) (r : ℝ) :
    d.xp r ∈ s :=
  hs.mem_of_tendsto (h.xp r) (Eventually.of_forall fun _ => d.eval_mem _ h.bounded s hp)

structure Estimates (u : I → ℝ) (d : ∀ i, Dial (X i)) (B : I → ℝ) : Prop where
  runs (i) : (d i).Runs
  tick (b : Moderate u B) : Weight u (fun _ => 0) (fun i => (d i).tick)
  tick_error (g : I → Ticks) :
    Weight u (fun i => log (g i).h) (fun i => (d i).tick - (d i).snap (g i))
  xp (b : Poly u B) (r : ℝ) : Weight u (fun _ => 0) (fun i => (d i).xp r)
  xp_error (b : Poly u B) (r : ℝ) (g : I → Ticks) (gh : ∀ i, (g i).h ≤ 1) :
    Weight u (fun i => log (g i).h) (fun i => (d i).xp r - (d i).xps (g i) r)

end Dial

namespace Pane

/-- Rank allowance with loss and trim parameters. -/
def shade (P : Growth) (u : ℝ) (g : Ticks) (r : ℝ) : ℝ :=
  exp (P (|u| + ell g.loss) - |r|/8)

/-- Input estimates on a family of rectangular systems. -/
structure Controlled (u : I → ℝ) (p : ∀ i, Pane (X i)) : Prop where
  x : Dial.Weighed u (fun i => (p i).x)
  y : Dial.Weighed u (fun i => (p i).y)
  finite : ∀ i (f : End (X i)), ∃ r, IsCostRank f r
  faint : ∃ P : Growth, ∀ i g r, CostGrowth ((p i).dark g r) (shade P (u i) g r)

variable {p : ∀ i, Pane (X i)}

theorem Controlled.reindex (h : Controlled u p) {J : Type*} (f : J → I) :
    Controlled (fun j => u (f j)) (fun j => p (f j)) :=
  ⟨h.x.reindex f,h.y.reindex f,fun j => h.finite (f j),
    h.faint.imp (fun _ k j => k (f j))⟩

theorem Controlled.mono (h : Controlled u p) {v} (k : Poly v u) : Controlled v p := by
  refine ⟨h.x.mono k,h.y.mono k,h.finite,?_⟩
  obtain ⟨P,f⟩ := h.faint
  obtain ⟨Q,k⟩ := k
  refine ⟨P.comp (Q + Growth.id), fun i g r => (f i g r).mono ?_⟩
  simp only [shade,Growth.comp_apply,Growth.add_apply,Growth.id_apply]
  gcongr
  · exact (k i).trans (Q.mono (le_add_of_nonneg_right (ell_nonneg _)))
  · exact le_max_of_le_right (le_add_of_nonneg_left (abs_nonneg _))

variable [Linear ℝ C] {Y : C}

structure Resolves (p : Pane Y) : Prop where
  has : ∀ g, p.HasStripe g
  light : ∀ g, Tendsto (p.light g) atTop (𝓝 (p.stripe g))

theorem Resolves.stripe_mem {p : Pane Y} (h : p.Resolves)
    (s : Subalgebra ℝ (End Y)) (hs : IsClosed (s : Set (End Y)))
    (hx : ∀ U, p.x.p U ∈ s) (hy : ∀ V, p.y.p V ∈ s) (g) :
    p.stripe g ∈ s :=
  hs.mem_of_tendsto (h.light g) (Eventually.of_forall fun _ =>
    s.sum_mem fun _ _ => s.mul_mem (hx _) (hy _))

theorem Through.stripe {Z : C} {p : Pane Y} {q : Pane Z} {a : Y ⟶ Z} (h : p.Through q a)
    (hp : p.Resolves) (hq : q.Resolves) (g) :
    p.stripe g ≫ a = a ≫ q.stripe g :=
  (hp.has g).law.natural (hq.has g).law h

structure Estimates (u : I → ℝ) (p : ∀ i, Pane (X i)) : Prop where
  resolves : ∀ i, (p i).Resolves
  stripe : ∀ {g}, Ticks.Allowed u g → Weight u (fun _ => 0) (fun i => (p i).stripe (g i))

end Pane

namespace Ticks

variable {g : I → Ticks}

theorem Allowed.const (u : I → ℝ) (g : Ticks) : Allowed u (fun _ => g) :=
  ⟨.const ..,.const ..⟩

theorem Allowed.mono (h : Allowed u g) {v} (k : Poly v u) : Allowed v g :=
  ⟨h.mesh.mono k,h.loss.mono k⟩

theorem Allowed.reindex (h : Allowed u g) {J : Type*} (f : J → I) :
    Allowed (fun j => u (f j)) (fun j => g (f j)) :=
  ⟨h.mesh.comp f,h.loss.comp f⟩

theorem Allowed.via (h : Allowed u g) {g' : I → Ticks}
    (e : ∀ i, (g i).h = (g' i).h) : Allowed u g' :=
  ⟨h.mesh.congr e,h.loss.congr fun i => by rw [Ticks.loss,Ticks.loss,e]⟩

theorem Allowed.clock (u : I → ℝ) (a : I → ℝ) :
    Allowed u (fun i => clock (a i)) :=
  (const u unit).via fun _ => rfl

theorem loss_dyadic (g : Ticks) (n : ℕ) :
    (g.dyadic n).loss ≤ g.loss + log 2 * n := by
  have k : 0 ≤ log 2 * n := by positivity
  rw [loss,loss,dyadic_h,log_mul g.pos.ne' (Bit.mesh_pos n).ne',Bit.mesh_exp,log_exp,
    ←sub_eq_add_neg,neg_sub,sub_eq_add_neg]
  exact max_le
    (by rw [add_comm]; exact add_le_add (le_max_left ..) le_rfl)
    (add_nonneg (le_max_right ..) k)

theorem dyadic_le (g : Ticks) (n : ℕ) : (g.dyadic n).h ≤ g.h :=
  div_le_self g.pos.le (one_le_pow₀ (by norm_num))

theorem log_dyadic (g : Ticks) (n : ℕ) :
    log (g.dyadic n).h = log g.h - log 2 * n := by
  rw [dyadic_h,log_mul g.pos.ne' (Bit.mesh_pos _).ne',Bit.mesh_exp,log_exp,
    ←sub_eq_add_neg]

theorem Allowed.dyadic (h : Allowed u g) {n : I → ℕ} (hn : Moderate u (fun i => n i)) :
    Allowed u (fun i => (g i).dyadic (n i)) := by
  constructor
  · refine h.mesh.of_le' (fun i => ?_)
    rw [abs_of_pos (pos _)]
    exact dyadic_le ..
  · refine (h.loss.add ((Moderate.const u (log 2)).mul hn)).of_le' (fun i => ?_)
    rw [abs_of_nonneg (loss_nonneg _)]
    exact loss_dyadic ..

end Ticks
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
