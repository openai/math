module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleFrameFreeze
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Local -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.GasLocal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Ice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstReductionGasIntegral -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.TaylorField -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolveAllowed

-- internal

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

namespace Cycle

/-!
# Secant calculus for frames

Linearization `derr` really computes first variations, in local limits.
Field operators are second-order at most; secants converge with
just two derivatives' loss from the input convergence.

* `Step.err`: convergence in every Gear channel in `Frost`, requiring
  symmetry but *not* temporal metric along sequence (only in the limit).
  Thus follows linearity of `derr` on symmetric directions, by taking
  two increments in succession — no global smallness required.
* With temporal metrics end-to-end, get upgraded convergence
  (`secant_of`). Applications to gluing in `Slow`
  (zero-direction case needed) and the tangent construction.

Proof: one component at a time.

* Einstein: smoothness of the divided difference (`slopeAt`) on jets.
* Where a second operand enters linearly, handle it last; `second`.
* Divergence: exact difference identity `subD_eq` (metric direction).
* Gas transport and moment: first show smooth convergence of
  the whole path (metric `g + r • h`), jointly with r. Then
  take a secant via `Ice` (`gasSlope`). This lets us treat
  the transport operator as an opaque smooth-local one: we
  verify its smooth dependence but needn't write down its derivative.
* Launch: plain product rule.
-/

open scoped Accelerate FastAdditive FastGear

open Gear (Freeze)
open Red Filter Topology
variable {n : ℕ∞} {t : ℋ ℝ}

variable {u v : ℋ Frame} {r d : Frame}

variable {w j k : Frame}

-- begin internal

/-- Compare u and u+t v; their limit is r; direction v tends to d. -/
structure Step (n : ℕ∞) (t : ℋ ℝ) (u v : ℋ Frame) (r d : Frame) : Prop where
  cu : Freeze (n+2) u r
  cv : Freeze (n+2) v d
  temp : Temp r.g
  symm : d.g.Symm
  ct : Cv t 0
  ne : Ev (t ≠ 0)
  sy : Ev u.g.Symm
  sy' : Ev (u + t • v).g.Symm

namespace Step

variable (s : Step n t u v r d)

/-- Quotient converges to z on every channel. -/
def Slope {Y : Type} [Gear Y] [AddCommGroup Y] [Module ℝ Y] [Gear.Lawful Y]
    (_s : Step n t u v r d) (F : Frame → Y) (z : Y) : Prop :=
  ∀ i, Frost n (Gear.tap i (t⁻¹ • (F (u+t•v) - F u))) (Gear.tap i z)

/-! ## Differential components -/

include s

lemma cu' : Freeze (n+2) (u+t•v) r := by
  simpa using s.cu.add (s.cv.smul s.ct)

omit s
lemma leTwo : n ≤ n+2 := le_self_add
lemma succ : n+1 ≤ n+2 := by gcongr; decide
lemma two : 2 ≤ n+2 := le_add_self
lemma one : 1 ≤ n+2 := (by decide : (1:ℕ∞) ≤ 2).trans two

include s

/-- At any moving point, both metrics are eventually temporal. -/
lemma temps {j : ℕ∞} (le : j ≤ n+2) {x : X 4} {y : ℋ (X 4)}
    (hx : x ≠ 0) (hy : Cv y x) :
    Ev (TemporalAt j u.g y ∧ TemporalAt j (u+t•v).g y ∧ y ≠ 0) := by
  have aux {g : ℋ Met} (h : Freeze (n+2) g r.g) (hs : Ev g.Symm) :
      Ev (TemporalAt j g y) := by
    evt [hs, (h.lower le).reg, hy.eventually_ne hx,
      (h.frost _ hx _ hy).val.eventually (s.temp _ hx).eventually] with hs a ne tmp
    exact .of_symm (a.2 y ne) (tmp (hs y)) (.of_forall hs)
  exact (aux s.cu.metric s.sy).and ((aux s.cu'.metric s.sy').and (hy.eventually_ne hx))

lemma einstein : s.Slope (fun w => E w.g) (dE r.g d.g) := by
  intro _ x hx y hy
  change CvJet n (t⁻¹ • (E (u.g+t•v.g) - E u.g)) y (dE r.g d.g) x
  have reg := Tay.E_smooth (s.temp.atx_det hx)
  have q : CAt n (fun p => slopeAt Tay.E p.1.1 p.1.2 p.2) ((Tay.atx r.g x, Tay.atx d.g x), 0) := by
    refine contDiffAt_slopeAt (by fun_prop) (by fun_prop) (by fun_prop) (reg.lower le_top) ?_
    rw [zero_smul, add_zero]
    exact reg.lower le_top
  have lim := (((s.cu.metric.frost.atx x hx y hy).prodMk (s.cv.metric.frost.atx x hx y hy)).prodMk
    (.const s.ct)).smooth q
  simp only [Function.comp_def, slopeAt_zero] at lim
  refine lim.congr ?_ ?_
  · refine Spillover.germ ?_ hy
    intro z cz
    evt [s.temps two hx cz, s.ne, (s.cv.metric.lower two).reg] with m p l
    have a : z ≠ 0 → CAt 2 (t • v.g) z := (l.smul _).2 z
    rw [Pi.smul_apply, Pi.sub_apply,
      E_atx (g := u.g + t • v.g) (fun _ => m.2.1.metricAt), E_atx (fun _ => m.1.metricAt),
      Tay.atx_add (fun _ => m.1.smooth) a, Tay.atx_smul (l.2 z)]
    simp only [slopeAt, ite_eq_right p]
  · exact .of_forall fun z => by
      rw [dE_atx (s.temp.gearMetric (s.cu.metric.lower two).reg₀)
        ((s.cv.metric.lower two).reg₀.2 z) (fun _ => .of_forall s.symm), ← Tay.fderiv_E]

omit s in
lemma second {Y : Type} [AddCommGroup Y] [Module ℝ Y] {a b x y : Y} {t : ℝ}
    (ht : t ≠ 0) (h : b = a + t • y) :
    t⁻¹ • (b - x) = t⁻¹ • (a - x) + y := by
  rw [h, add_sub_right_comm, smul_add, inv_smul_smul₀ ht]

lemma div : s.Slope (fun w => D w.g w.S) (dD r.g d.g r.S + D r.g d.S) := by
  intro _ x hx y hy
  change CvJet n (fun z => t⁻¹ • (D (u.g+t•v.g) (u.S+t•v.S) z - D u.g u.S z)) y
    (dD r.g d.g r.S + D r.g d.S) x
  -- For change in metric the secant is dD multiplied by a matrix
  -- tending to identity. Then change S linearly.
  have c := ((s.cu.metric.lower succ).frost.dD s.temp (s.cv.metric.lower succ).frost
    (s.cu.stress.lower leTwo).frost) x hx y hy
  have sm : CAt n (fun p : (Mat 4 × Mat 4) × X 4 => (p.1.1.inv.mm p.1.2).mv p.2)
      ((r.g x, r.g x), dD r.g d.g r.S x) :=
    CAt.mv (CAt.mm (CAt.matInv contDiffAt_fst.fst
      (s.temp _ hx).lorentz.det) contDiffAt_fst.snd) contDiffAt_snd
  have v₁ := ((((s.cu'.metric.frost x hx y hy).prodMk
    (s.cu.metric.frost x hx y hy)).lower leTwo).prodMk c).smooth sm
  have v₂ := ((s.cu'.metric.lower succ).frost.D s.temp
    (s.cv.stress.lower succ).frost) x hx y hy
  refine (v₁.add v₂).congr ?_ ?_
  · refine Spillover.germ ?_ hy
    intro z cz
    evt [s.temps one hx cz, s.ne, (s.cv.metric.lower one).reg,
      (s.cu.stress.lower one).reg, (s.cv.stress.lower one).reg] with m p c a b
    have l : dD u.g (t•v.g) u.S z = t • dD u.g v.g u.S z := by
      simpa using dD_lin (f := u.S) t 0 (fun _ => m.1.metricAt) (c.2 z) (c.2 z)
    have lin : D (u.g+t•v.g) (u.S+t•v.S) z =
        D (u.g+t•v.g) u.S z + t • D (u.g+t•v.g) v.S z := by
      simpa using D_lin (g := u.g+t•v.g) 1 t (a.2 z) (b.2 z)
    rw [second p lin, ← Pi.sub_apply, D_sub, subD_eq (fun _ => m.1.metricAt)
      (g' := u.g+t•v.g) (fun _ => m.2.1.metricAt), add_sub_cancel_left, l, Mat.mv_smul,
      inv_smul_smul₀ p]
    rfl
  · filter_upwards [eventually_ne_nhds hx] with z hz
    simp only [Function.comp_apply, Pi.add_apply, Mat.inv_mm_self (s.temp z hz).lorentz.det,
      Mat.one_mv]

lemma gauge : s.Slope (fun w => C w.g) (C d.g) := by
  have j := (s.cv.metric.lower succ).C
  refine (j.congr ?_).tap
  evt [s.ne, (s.cu.metric.lower one).reg, (s.cv.metric.lower one).reg] with p a b
  have l : C (u+t•v).g = C u.g + t • C v.g := by
    funext z; simpa using! C_lin 1 t (a.2 z) (b.2 z)
  rw [l, add_sub_cancel_left, inv_smul_smul₀ p]

/-! ## Gas -/

open Function

/-- Split secant in metric then gas, with gas step linear. -/
lemma gasSlope {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E ι] [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (op : Met → Br → E → F) {x : E} {y : ℋ E} (cy : Cv y x)
    (path : Floe (n+1) (fun p : ℝ × E =>
      op (snow u.g r.g + p.1 • snow v.g d.g) (snow u.b r.b) p.2) (0, x))
    (rhs : CvJet n (op (u+t•v).g v.b) y (op r.g d.b) x)
    (lin : ∀ z : ℋ E, Cv z x →
      Ev (op (u+t•v).g (u+t•v).b z = op (u+t•v).g u.b z + t • op (u+t•v).g v.b z)) :
    CvJet n (fun z => t⁻¹ • (op (u+t•v).g (u+t•v).b z - op u.g u.b z)) y
      (fun z => pd () (fun a : ℝ => op (r.g+a•d.g) r.b z) 0 + op r.g d.b z) x := by
  refine ((path_secant path s.ct s.ne y cy).add rhs).congr ?_ ?_
  · refine Spillover.germ ?_ cy
    intro z cz; evt [s.ne, lin z cz] with p h
    rw [zero_smul, add_zero]; exact second p h
  have c : ContinuousAt (fun z => ((0 : ℝ), z)) x := by fun_prop
  filter_upwards [c.eventually ((path.reg.lower le_add_self).ev (by simp))] with z hz
  rw [pd_real]
  congr 1
  exact ((hz.diff1).hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, z)) 0
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ z))).deriv

omit s
section
variable {G : ❄ (ℝ → Met)} {B : ❄ Br} {x : X 4} {p : X 3}

lemma iceWind (h : Floe (n+1) (uncurry G) (0, x))
    (ok : Temporal (@G noon 0 x)) (hp : p ≠ 0) :
    Floe n (fun y : ℝ × RayPt => wind (G y.1) y.2.1 y.2.2) (0, x, p) := by
  let z : (ℝ × ℝ) × Ray.Phase 3 := ((0, x 0), x.tail, p)
  have ham : Floe (n+1) (fun y => Ray.H (G y.1.1) 0 y.1.2 y.2) z := by
    have i := iceId (n+1) z
    have m := (i.fst.fst.prodMk (iceCons i.fst.snd i.snd.fst)).chain
      (g := uncurry G) (by simpa [z] using! h)
    have q := (m.prodMk ((iceC (0:ℝ)).prodMk i.snd.snd)).smooth
      (g := fun q => Ray.ham q.1 q.2.1 q.2.2)
      (by
        simp only [z, uncurry, X.cons_tail]
        exact (Ray.ham_reg ok ((Ray.radicand_zero_pos ok).mpr hp)).lower le_top)
    exact q
  have rhs : Floe n (fun y => Ray.rhs (G y.1.1) 0 y.1.2 y.2) z :=
    (Floe.pi (fun i => ham.right_pd (.inr i))).prodMk (.pi fun i => (ham.right_pd (.inl i)).neg)
  have i := iceId n ((0:ℝ), x, p)
  have a := ((i.fst.prodMk (i.snd.fst.apply 0)).prodMk
    ((Floe.pi (fun j => i.snd.fst.apply (Fin.succ j))).prodMk i.snd.snd)).chain rhs
  exact (iceCons (iceC 1) a.fst).prodMk a.snd

lemma iceTr (h : Floe (n+1) (uncurry G) (0, x))
    (ok : Temporal (@G noon 0 x)) (hx : x ≠ 0) (hp : p ≠ 0)
    (b : Floe (n+1) (uncurry B) (x, p)) :
    Floe n (fun y : ℝ × RayPt => tr (G y.1) B y.2.1 y.2.2) (0, x, p) := by
  have a : CAt (n+1) (fun z : RayPt => (len z.1)⁻¹ ^ 2) (x, p) := by
    unfold CAt; fun_prop (disch := exact len_ne_zero.mpr hx)
  have r : CAt n (fun y : ℝ × RayPt => len y.2.1 ^ 3) (0, x, p) := by unfold CAt; fun_prop
  have d := (iceId n ((0:ℝ), x, p)).snd.chain (((Floe.fixed a).mul b).fderivJet)
  refine ((Floe.fixed r).mul (d.eval (iceWind h ok hp))).congr ?_ ?_
  · filter_upwards [continuousAt_snd.snd.eventually (eventually_ne_nhds hp)] with z i
    rw [tr, ite_eq_right i]; rfl
  · intro y cy
    evt [cy.snd_nhds.snd_nhds.eventually (eventually_ne_nhds hp)] with i
    filter_upwards [continuousAt_snd.snd.eventually (eventually_ne_nhds i)] with z i
    rw [tr, ite_eq_right i]; rfl

end

open MeasureTheory Set
open Red.Angular

lemma iceMom {G : ❄ (ℝ → Met)} {B : ❄ Br} {x : X 4}
    (h : Floe n (uncurry G) (0, x)) (ok : Temporal (@G noon 0 x))
    (b : ∀ p, p ≠ 0 → Floe n (uncurry B) (x, p)) :
    Floe n (fun y : ℝ × X 4 => mom (G y.1) B y.2) (0, x) := by
  have e (g : Met) (u : Br) (z) :
      mom g u z = ∫ p in belt, (Red.shell p * u z p) • kernel (g z) p :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (by
      intro p hp; simp [shell_zero hp])).symm
  simp only [e]
  apply Floe.integral compact
  intro p hp
  have i := iceId n (((0:ℝ), x), p)
  have k := ((i.fst.chain h).prodMk i.snd).smooth ((smoothKernel ok (ne_zero hp)).lower le_top)
  have u := (i.fst.snd.prodMk i.snd).chain (b p (ne_zero hp))
  exact ((i.snd.smooth ((shell_reg p).lower le_top)).mul u).smul k

lemma diff {f : Br} (h : Gear.C 1 f) {x p} (hx : x ≠ 0) (hp : p ≠ 0) :
    DifferentiableAt ℝ (uncurry f) (x, p) :=
  ((thaws_const.mp h.freeze.br) _ _ hx hp).diff1

lemma cont {f : Br} (h : Gear.C 1 f) {x} (hx : x ≠ 0) (p) (hp : p ≠ 0) :
    ContinuousAt (f x) p :=
  (diff h hx hp).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)

include s

lemma line {x} (hx : x ≠ 0) :
    Floe (n+2) (uncurry (fun a : ℝ => snow u.g r.g + a • snow v.g d.g)) (0, x) :=
  iceLine (f := snow u.g r.g) (g := snow v.g d.g) (s.cu.metric.frost x hx) (s.cv.metric.frost x hx)

lemma gas {x p} (hx : x ≠ 0) (hp : p ≠ 0) :
    Floe (n+2) (uncurry (snow u.b r.b)) (x, p) :=
  fun _ c => s.cu.bright.br _ _ hx hp _ _ c.fst_nhds c.snd_nhds

lemma matter : s.Slope (fun w => mom w.g w.b) (dmom r.g d.g r.b + mom r.g d.b) := by
  intro _ x hx y cy
  have path := iceMom (G := fun a => snow u.g r.g + a • snow v.g d.g)
    (B := snow u.b r.b) ((s.line hx).lower succ) (by simpa using! s.temp _ hx)
    (fun _ hp => (s.gas hx hp).lower succ)
  have right := (s.cv.bright.lower leTwo).br.mom
    (s.cu'.metric.lower leTwo).frost s.temp _ hx y cy
  refine (s.gasSlope mom cy path right ?_ :)
  intro z cz
  evt [s.temps one hx cz, (s.cu.bright.lower one).reg, (s.cv.bright.lower one).reg] with m a b
  simpa using! mom_lin 1 t m.2.1.temporal (cont a m.2.2) (cont b m.2.2)

lemma transport : s.Slope (fun w => tr w.g w.b) (dtr r.g d.g r.b + tr r.g d.b) := by
  intro _
  change Frost n (pack (t⁻¹ • _)) (pack _)
  refine (pack_frost (w := 4) ?_
    (s.cu.bright.reg₀.1.dtr.add s.cv.bright.reg₀.1.tr)).mpr ?_
  · evt [s.cu.bright.reg, s.cu'.bright.reg] with a c
    rw [sub_eq_add_neg, ← neg_one_smul ℝ]
    exact (c.1.tr.add (a.1.tr.smul _)).smul _
  intro x p hx hp y q cy cq
  have lev : n+1+1 ≤ n+2 := by rw [add_assoc]; exact le_rfl
  have path := iceTr (G := fun a => snow u.g r.g + a • snow v.g d.g)
    (B := snow u.b r.b) ((s.line hx).lower lev) (by simpa using! s.temp _ hx) hx hp
    ((s.gas hx hp).lower lev)
  have right := (s.cv.bright.lower succ).br.tr
    (s.cu'.metric.lower succ).frost s.temp _ _ hx hp _ _ cy cq
  refine (s.gasSlope (fun g b => uncurry (tr g b)) (cy.prodMk_nhds cq) path right ?_ :)
  intro z _
  evt [(s.cu.bright.lower one).reg, (s.cv.bright.lower one).reg] with a b
  simpa using! tr_lin (g := (u+t•v).g) (x := z.1) (p := z.2) 1 t (diff a) (diff b)

/-! ## Launch and assembly -/

lemma launch : s.Slope
    (fun w => pack (initial w.b - w.β * w.β))
    (pack (initial d.b - 2*r.β*d.β)) := by
  rw [two_mul, pack_launch_sub (a := initial d.b)]
  have j := (s.cv.bright.initial.sub
    ((s.cu.beta.add s.cu'.beta).pair s.cv.beta)).lower leTwo
  refine (j.congr ?_).tap
  evt [s.ne] with p
  have eq : initial (u+t•v).b - (u+t•v).β * (u+t•v).β =
      (initial u.b - u.β*u.β) + t • (initial v.b - (u.β + (u+t•v).β)*v.β) := by
    change initial (u.b+t•v.b) - (u.β+t•v.β)*(u.β+t•v.β) =
      _ + _ • (_ - (u.β + (u.β+t•v.β))*v.β)
    funext x q
    simp only [initial, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    ring
  rw [eq, pack_add, add_sub_cancel_left, pack_smul, inv_smul_smul₀ p, pack_launch_sub]

variable {Y : Type} [Gear Y] [AddCommGroup Y] [Module ℝ Y] [Gear.Lawful Y]
  {F G : Frame → Y} {a b : Y}

lemma sub (f : s.Slope F a) (g : s.Slope G b) : s.Slope (fun w => F w - G w) (a-b) := by
  intro i x hx y cy
  simp_rw [sub_sub_sub_comm (F _) (G _), smul_sub _ (F _ - _), map_sub]
  exact (f i _ hx _ cy).sub (g i _ hx _ cy)

lemma self (f : Freeze (n+2) (F v) a)
    (lin : ∀ (x y : Frame) (b : ℝ), F (x+b•y) = F x + b • F y) : s.Slope F a := by
  refine ((f.lower leTwo).congr ?_).tap
  evt [s.ne] with p
  rw [lin, add_sub_cancel_left, inv_smul_smul₀ p]

lemma err : s.Slope Frame.err (r.derr d) := by
  have a := s.sub (s.sub s.einstein s.matter)
    (s.self (F := Frame.S) s.cv.stress (by intros; rfl))
  have b := s.sub s.gauge (s.self (F := Frame.a) s.cv.gauge (by intros; rfl))
  rintro (i|i|i|i|i)
  · exact a i
  · exact b i
  · exact s.div i
  · exact s.transport i
  · exact s.launch i

end Step

open Step

/-! ## Linearity -/

open Gear

/-- An increment from a to b of t·x + o(t), tested just on point values of channels. -/
structure Tick {Y : Type} [Gear Y] [AddCommGroup Y] [Module ℝ Y] [Lawful Y]
    (t : ℋ ℝ) (a b : ℋ Y) (x : Y) : Prop where
  rep : Rep x
  val (i) (z) : z ≠ 0 → Cv (tap i (t⁻¹ • (b-a)) z) (tap i x z)

section
variable {Y : Type} [Gear Y] [AddCommGroup Y] [Module ℝ Y] [Lawful Y]
  {a b c : ℋ Y} {x y : Y}

lemma Tick.uniq (p : Tick t a b x) (q : Tick t a b y) : x = y :=
  Lawful.ext p.rep q.rep fun i => funext fun z =>
    if h : z = 0 then h ▸ (origin p.rep i).trans (origin q.rep i).symm
    else tendsto_nhds_unique (p.val i z h) (q.val i z h)

lemma Tick.trans (p : Tick t a b x) (q : Tick t b c y) : Tick t a c (x+y) := by
  refine ⟨p.rep.add q.rep, fun i z h => ?_⟩
  rw [map_add, Pi.add_apply]
  refine ((p.val i z h).add (q.val i z h)).congr' ?_
  evt []; rw [← Pi.add_apply, ← map_add, ← smul_add, sub_add_sub_cancel']

lemma Tick.change {r : ℝ} (ne : r ≠ 0) (p : Tick (t*r) a b x) : Tick t a b (r•x) := by
  refine ⟨p.rep.smul _, fun i z h => ?_⟩
  rw [map_smul, Pi.smul_apply]
  refine ((p.val i z h).const_smul r).congr' ?_
  evt []; rw [← Pi.smul_apply, ← map_smul, mul_inv_rev, mul_smul, smul_inv_smul₀ ne]

lemma Tick.refl : Tick t a a 0 := ⟨rep_zero, by intros; simp⟩

end

lemma delta (h : Temp w.g) (a : Gear.C 2 j) (s : j.g.Symm)
    (c : Freeze 2 u w) (sym : Ev u.g.Symm) (ht : Cv t 0) (p : Ev (t ≠ 0)) (z : ℝ) :
    Tick t u.err (u+(t*z)•j).err (z•w.derr j) := by
  obtain rfl|ne := eq_or_ne z 0
  · simpa using Tick.refl (t := t) (a := u.err)
  apply Tick.change ne
  have S : Step 0 (t*z) u j w j :=
    ⟨c, a.freeze, h, s, by simpa using ht.mul_const z,
     p.mono fun e => mul_ne_zero e ne, sym,
     sym.mono fun e => e.add (s.smul _)⟩
  exact ⟨(c.reg₀.freeze.derr (n := 0) (Ev.all h) h a.freeze (Ev.all s) s).reg₀.rep,
    fun i x hx => (S.err i _ hx _ cv_const).val⟩

lemma symAll {g : Met} (h : Temp g) (z : g 0 = 0) : g.Symm := by
  intro x
  obtain rfl|ne := eq_or_ne x 0
  · rw [z]; exact fun _ _ => rfl
  exact (h x ne).lorentz.symm

-- end internal

/-- Linearity on regular symmetric-profile directions. -/
public theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Frame.derr_lin
    (h : Temp w.g) (reg : Gear.C 2 w)
    (a : Gear.C 2 j) (b : Gear.C 2 k) (s : j.g.Symm) (symK : k.g.Symm) (x y : ℝ) :
    w.derr (x•j + y•k) = x•w.derr j + y•w.derr k := /-impl-/ by
  obtain ⟨t, ht, p⟩ := exists_follows (frequently_gt_nhds (0:ℝ))
  have nz := p.mono fun e => e.ne'
  have c := (a.smul x).add (b.smul y)
  have sy := (s.smul x).add (symK.smul y)
  have sym := Ev.all (symAll h reg.fst.fst.1)
  have l := delta h c sy reg.freeze sym ht nz 1
  have mid : Freeze 2 (w+(t*x)•j) w := by
    simpa using reg.freeze.add (a.freeze.smul (ht.mul_const x))
  have r₁ := delta h a s reg.freeze sym ht nz x
  have r₂ := delta h b symK mid (sym.mono fun e => e.add (s.smul _)) ht nz y
  rw [one_smul] at l
  apply l.uniq
  simpa only [add_assoc, mul_smul, smul_add, mul_one] using r₁.trans r₂

variable {u₀ v₀ : Frame}

/-- Both metrics temporal: full Freeze secant convergence. -/
public theorem secant_of {w : ℋ Frame} (hu : Freeze (n+2) u u₀)
    (hv : Freeze (n+2) (t⁻¹ • (w-u)) v₀)
    (ht : Cv t 0) (hne : Ev (t ≠ 0))
    (hm₀ : Temp u₀.g) (hs : v₀.g.Symm)
    (hm : Ev (Temp u.g)) (hm' : Ev (Temp w.g)) :
    Freeze n (t⁻¹ • (w.err - u.err)) (u₀.derr v₀) := /-impl-/ by
  let v : ℋ Frame := t⁻¹ • (w-u)
  have e : Ev (u+t•v = w) := by
    evt [hne]; dsimp [v]; rw [smul_inv_smul₀ hne, add_sub_cancel]
  have hw : Freeze (n+2) w u₀ :=
    (show Freeze (n+2) (u+t•v) u₀ by simpa using hu.add (hv.smul ht)).congr e
  have S : Step n t u v u₀ v₀ :=
    ⟨hu, hv, hm₀, hs, ht, hne,
     by evt [hu.metric.reg, hm] with h g; exact symAll g h.1,
     by evt [hw.metric.reg, hm', e] with h g e; rw [e]; exact symAll g h.1⟩
  refine ⟨((hw.err hm' hm₀).sub (hu.err hm hm₀)).reg.mono (fun a => a.smul _),
    (hu.reg₀.freeze.derr (Ev.all hm₀) hm₀ hv.reg₀.freeze (Ev.all hs) hs).reg₀,
    fun i x hx y cy => (S.err i x hx y cy).congr ?_ .rfl⟩
  evt [e]; rw [e]

/-- The local residual is small to the same order as the perturbation. -/
public theorem secant_minor {w : ℋ Frame} (hu : Freeze (n+2) u u₀)
    (hv : Freeze (n+2) (t⁻¹ • (w-u)) 0)
    (ht : Cv t 0) (hne : Ev (t ≠ 0))
    (hm₀ : Temp u₀.g) (hm : Ev (Temp u.g)) (hm' : Ev (Temp w.g)) :
    Freeze n (t⁻¹ • (w.err - u.err)) 0 := /-impl-/ by
  have hs : (0 : Frame).g.Symm := fun _ _ _ => rfl
  have lin := Frame.derr_lin hm₀ ((hu.lower le_add_self).reg₀)
    Gear.c_zero Gear.c_zero hs hs 0 0
  simp only [smul_zero, add_zero, zero_smul] at lin
  rw [← lin]
  exact secant_of hu hv ht hne hm₀ hs hm hm'

end Cycle

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
