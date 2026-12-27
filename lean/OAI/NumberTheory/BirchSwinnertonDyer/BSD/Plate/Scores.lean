module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Above
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.DLog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MHS.Polydisc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.J
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MHS.Frames
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.DLogClass

/-!
# Passing a local smooth cohomology calculation to a germ
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate

namespace Stage

open Filter Set Topology TopologicalSpace MHS

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {j : CMap Y X} {M : Stage Y} {x : X} {y : Y} {a : M.Form}
  {I : Type} [LinearOrder I] {T : Finset I} {z : I → Y → ℂ}

/-- Smooth unit coordinates. -/
structure Climb (M : Stage Y) {I : Type} (T : Finset I) (z : I → Y → ℂ) (y : Y) : Prop where
  smooth (i) : i ∈ T → M.SmoothAt (Room ℂ) (z i) y
  nz (i) : i ∈ T → z i y ≠ 0

/-- Ordered product of log differentials. -/
def logs (M : Stage Y) (z : I → Y → ℂ) (T : Finset I) : M.Form :=
  pword (fun i => M.dLog (z i)) T

omit [LinearOrder I] in
theorem Climb.sub {S} (h : M.Climb T z y) (s : S ⊆ T) : M.Climb S z y :=
  ⟨fun _ i => h.smooth _ (s i), fun _ i => h.nz _ (s i)⟩

omit [LinearOrder I] in
theorem Climb.pull (N : Stage X) {f : X → Y}
    (h : M.Climb T z (f x)) (hf : N.SmoothAt M f x) :
    N.Climb T (fun i x => z i (f x)) x :=
  ⟨fun i hi => hf.trans (h.smooth i hi), h.nz⟩

theorem deg_logs (M : Stage Y) (z : I → Y → ℂ) (T) :
    M.Deg T.card (M.logs z T) :=
  M.deg_pword (fun _ _ => M.deg_dLog _)

@[simp] theorem logs_empty : M.logs z ∅ = 1 := pword_empty _

theorem logs_insert {i} (h : ∀ k ∈ T, i < k) :
    M.logs z (insert i T) = M.dLog (z i) * M.logs z T :=
  pword_insert _ h

theorem Climb.good (h : M.Climb T z y) : M.Good (M.logs z T) y :=
  M.good_pword (fun i hi => (h.smooth i hi).good_dLog (h.nz i hi))

theorem Climb.closed (h : M.Climb T z y) : M.d (M.logs z T) y = 0 :=
  M.d_pword_zero (fun i hi => (h.smooth i hi).good_dLog (h.nz i hi))
    (fun i hi => (h.smooth i hi).d_dLog (h.nz i hi))

theorem pull_logs (N : Stage X) {f : X → Y} (hf : N.SmoothAt M f x)
    (h : ∀ i ∈ T, M.SmoothAt (Room ℂ) (z i) (f x)) :
    N.pull M f (M.logs z T) x = N.logs (fun i x => z i (f x)) T x := by
  rw [logs, logs, map_pword, pword_apply, pword_apply]
  exact pword_congr fun i hi => hf.pull_dLog (h i hi)

/-- Desired coefficient of conjugation on a log wedge. -/
def logsSign {I : Type} (s : Finset I) : ℂ := (-1)^s.card

variable [Fintype I]

/-- Linear combination of log monomials. -/
def comboLogs (M : Stage Y) (T : Finset I) (z : I → Y → ℂ) (c : Petals T → ℂ) : M.Form :=
  ∑ s, c s • M.logs z s.val

/-- The raw global calculation: basis, with conjugation sign. -/
structure Concert (M : Stage Y) (T : Finset I) (z : I → Y → ℂ) : Prop where
  span (a : M.Form) : (∀ y, M.Good a y) → M.d a = 0 →
    ∃ c b, (∀ y, M.Good b y) ∧ a - M.comboLogs T z c = M.d b
  free (c b) : (∀ y, M.Good b y) → M.comboLogs T z c = M.d b →
    ∀ s, c s = 0
  sign (s : Petals T) :
    ∃ b, (∀ y, M.Good b y) ∧
      M.bar (M.logs z s.val) - logsSign s.val • M.logs z s.val = M.d b

/-- The corresponding calculation for germs. -/
structure Echo (M : Stage Y) (j : CMap Y X) (x : X) (T : Finset I) (z : I → Y → ℂ) : Prop where
  climb : ∀ᶠ y in j.up x, M.Climb T z y
  span (a : M.Form) : M.Above j a x → M.Twins j x (M.d a) 0 →
    ∃ c b, M.Above j b x ∧ M.Twins j x (a - M.comboLogs T z c) (M.d b)
  free (c b) : M.Above j b x → M.Twins j x (M.comboLogs T z c) (M.d b) →
    ∀ s, c s = 0
  sign (s : Petals T) :
    ∃ b, M.Above j b x ∧
      M.Twins j x (M.bar (M.logs z s.val) - logsSign s.val • M.logs z s.val) (M.d b)

section Cut
variable {U : Opens Y}

private abbrev listen (M : Stage Y) (U : Opens Y) : M.Form →ₐ[ℂ] (M.cut U).Form :=
  (M.cut U).pull M Subtype.val

private theorem listen_apply (M : Stage Y) (U a y) :
    listen M U a y = a y.val :=
  congrFun (M.pull_cut U a) y

private theorem listen_surj (M : Stage Y) (U) : Function.Surjective (listen M U) := by
  classical
  intro b
  refine ⟨fun y => if h : y ∈ U then b ⟨y,h⟩ else 0, ?_⟩
  funext y
  rw [listen_apply, _root_.dite_eq_left y.prop]

private theorem listen_good (y) :
    (M.cut U).Good (listen M U a) y ↔ M.Good a y := by
  rw [listen, pull_cut, good_cut]

private theorem listen_d (h : ∀ y : U, M.Good a y) :
    (M.cut U).d (listen M U a) = listen M U (M.d a) :=
  (M.cut U).d_pull (M.smooth_cut U) h

private theorem listen_exact (m : (U : Set Y) ∈ j.up x)
    {b : (M.cut U).Form} (h : ∀ y, (M.cut U).Good b y)
    (e : listen M U a = (M.cut U).d b) :
    ∃ b, M.Above j b x ∧ M.Twins j x a (M.d b) := by
  obtain ⟨b, rfl⟩ := listen_surj M U b
  have g : ∀ y : U, M.Good b y := fun y => (listen_good y).mp (h y)
  refine ⟨b, mem_of_superset m (fun y hy => g ⟨y,hy⟩), ?_⟩
  rw [listen_d g, listen, pull_cut, pull_cut] at e
  exact mem_of_superset m (fun y hy => congrFun e ⟨y,hy⟩)

omit [Fintype I] in
private theorem listen_logs (h : ∀ y : U, M.Climb T z y) :
    listen M U (M.logs z T) = (M.cut U).logs (fun i y => z i y) T :=
  funext fun y => pull_logs _ (M.smooth_cut U y) (h y).smooth

private theorem listen_combo (h : ∀ y : U, M.Climb T z y) (c) :
    listen M U (M.comboLogs T z c) = (M.cut U).comboLogs T (fun i y => z i y) c := by
  rw [comboLogs, map_sum, comboLogs]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, listen_logs (fun y => (h y).sub s.prop)]

end Cut

/-- Pass the calculation to the germ using cofinally many good neighborhoods. -/
theorem echo_of_cofinal (hc : ∀ᶠ y in j.up x, M.Climb T z y)
    (h : ∀ S ∈ j.up x, ∃ U : Opens Y, (U : Set Y) ⊆ S ∧ (U : Set Y) ∈ j.up x ∧
      (M.cut U).Concert T (fun i y => z i y)) :
    M.Echo j x T z where
  climb := hc
  span a ha e := by
    obtain ⟨U, hu, m, q⟩ := h _ (hc.and (ha.and e))
    have g : ∀ y : U, M.Good a y := fun y => (hu y.prop).2.1
    have da : (M.cut U).d (listen M U a) = 0 := by
      rw [listen_d g]
      funext y; rw [listen_apply]; exact (hu y.prop).2.2
    obtain ⟨c, b, gb, eb⟩ := q.span _ (fun y => (listen_good _).mpr (g y)) da
    exact ⟨c, listen_exact m gb (by
      rw [map_sub, listen_combo (U:=U) (fun y => (hu y.prop).1)]
      exact eb)⟩
  free c b hb e := by
    obtain ⟨U, hu, _, q⟩ := h _ (hc.and (hb.and e))
    have g : ∀ y : U, M.Good b y := fun y => (hu y.prop).2.1
    refine q.free c _ (fun y => (listen_good _).mpr (g y)) ?_
    rw [← listen_combo (U:=U) (fun y => (hu y.prop).1), listen_d g]
    funext y; rw [listen_apply, listen_apply]; exact (hu y.prop).2.2
  sign s := by
    obtain ⟨U, hu, m, q⟩ := h _ hc
    have t : ∀ y : U, M.Climb s.val z y := fun y => (show M.Climb T z y from hu y.prop).sub s.prop
    obtain ⟨b, gb, e⟩ := q.sign s
    refine listen_exact m gb ?_
    rw [← listen_logs t] at e
    rw [map_sub, map_smul, listen, pull_bar]
    exact e

/-- Reduce germ calculation around a replete point to the global reel calculation. -/
theorem echo_reduction {z : I → X → ℂ}
    (glob : ∀ {Z : Type} [TopologicalSpace Z] (P : Stage Z) (z : I → Z → ℂ),
      Reel T z → (∀ y, P.Climb T z y) → P.Concert T z)
    (hc : ∀ᶠ y in j.up x, M.Climb T (fun i y => z i (j y)) y)
    (hr : Replete j x T z) :
    M.Echo j x T (fun i y => z i (j y)) := by
  apply echo_of_cofinal hc
  intro S hS
  obtain ⟨V, hv, v⟩ := inter_mem hS hc
  obtain ⟨W, w, op, hx, r⟩ := hr V hv
  let U : Opens Y := ⟨j ⁻¹' W, op.preimage j.continuous⟩
  have c : ∀ y : U, M.Climb T (fun i y => z i (j y)) y :=
    fun y => (v (w y.prop)).2
  exact ⟨U, fun _ h => (v (w h)).1, ⟨_, op.mem_nhds hx, .rfl⟩,
    glob _ _ r (fun y => (c y).pull _ (M.smooth_cut U y))⟩

end Stage

end BSD.Plate

/-!
# Logarithmic bases

Global smooth log basis implies `Concert`; `Echo` implies germ basis.
-/

namespace BSD.Plate

namespace DG

open MHS

variable {R : Type} [CommRing R] {A : DG} [Module R A] [A.Linear R]
    {I : Type} [Fintype I] {v : I → A} (h : ∀ i, A.Cycle (v i))

theorem cl_sum_smul (c : I → R) :
    A.cl (∑ i, c i • v i) (cycle_sum fun i _ => (h i).smul _) =
      ∑ i, c i • A.cl (v i) (h i) := by
  rw [cl_sum _ _ (fun i => (h i).smul (c i))]
  exact Finset.sum_congr rfl fun i _ => cl_smul (h i) _

theorem frames_cl :
    Frames R (fun i => A.cl (v i) (h i)) ↔
    (∀ a, A.Cycle a → ∃ c : I → R, A.Boundary (a - ∑ i, c i • v i)) ∧
    (∀ c : I → R, A.Boundary (∑ i, c i • v i) → ∀ i, c i = 0) := by
  rw [frames_iff_sum, spans_iff_sum]
  simp only [← cl_sum_smul h, cl_eq_zero]
  refine and_congr_left fun _ => ⟨fun g a ha => ?_, fun g a => ?_⟩
  · obtain ⟨c,e⟩ := g (A.cl a ha)
    exact ⟨c,(cl_eq _ _).mp e.symm⟩
  · obtain ⟨a,ha,rfl⟩ := A.exists_cl a
    obtain ⟨c,e⟩ := g a ha
    exact ⟨c,((cl_eq _ _).mpr e).symm⟩

end DG

namespace Stage

open Filter Set Topology TopologicalSpace MHS

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {j : CMap Y X} {M : Stage Y} {x : X} {y : Y} {a : M.Form}
  {I : Type} [LinearOrder I] {T : Finset I} {z : I → Y → ℂ}

/-- Everywhere smooth unit coordinates. -/
abbrev Score {I : Type} (M : Stage Y) (T : Finset I) (z : I → Y → ℂ) : Prop :=
  ∀ y, M.Climb T z y

namespace Score

variable (h : M.Score T z)

omit [LinearOrder I] in
include h in
theorem unit (i : T) : M.SmoothUnit (z i) :=
  ⟨fun y => (h y).smooth _ i.prop,fun y => (h y).nz _ i.prop⟩

def note (s : Petals T) : M.dR :=
  ⟨M.logs z s.val, fun y => ((h y).sub s.prop).good⟩

theorem cycle (s) : M.dR.Cycle (h.note s) :=
  M.dR_cycle.mpr (funext fun y => ((h y).sub s.prop).closed)

def cl (s : Petals T) : M.dR.H :=
  M.dR.cl (h.note s) (h.cycle _)

theorem deg (s : Petals T) : M.dR.H.Deg s.val.card (h.cl s) :=
  DG.Deg.cl (M.dR_deg.mpr (M.deg_logs z _)) _

theorem empty :
    h.cl ⟨∅, Finset.empty_subset _⟩ = M.dR.cl 1 M.dR_cycle_one :=
  DG.cl_congr (M.dR_ext logs_empty)

theorem step (i : T) (s : Petals T) (lt : ∀ k ∈ s.val, i.val < k) :
    h.cl ⟨insert i.val s.val, Finset.insert_subset i.prop s.prop⟩ =
    M.dRCup.H (h.unit i).cl (h.cl s) := by
  unfold cl SmoothUnit.cl
  rw [DG.Pair.H_cl]
  exact DG.cl_congr (M.dR_ext (logs_insert lt))

private theorem bar_cup (a b) :
    M.dRBar.H (M.dRCup.H a b) = M.dRCup.H (M.dRBar.H a) (M.dRBar.H b) := by
  obtain ⟨_,_,rfl⟩ := M.dR.exists_cl a
  obtain ⟨_,_,rfl⟩ := M.dR.exists_cl b
  simp only [DG.Hom.H_cl,DG.Pair.H_cl]
  exact DG.cl_congr (M.dRBar_mul ..)

theorem sign (s : Petals T) :
    M.dRBar.H (h.cl s) = logsSign s.val • h.cl s := by
  obtain ⟨s,hs⟩ := s
  change _ = logsSign s • _
  induction s using Finset.induction_on_min with
  | empty =>
    rw [h.empty, DG.Hom.H_cl, logsSign, Finset.card_empty, pow_zero, one_smul]
    exact DG.cl_congr M.dRBar_one
  | insert i s lt ih =>
    obtain ⟨hi,hss⟩ := Finset.insert_subset_iff.mp hs
    have en : i ∉ s := fun hh => lt_irrefl _ (lt i hh)
    have sign' : logsSign (insert i s) = -logsSign s := by
      simp [logsSign,Finset.card_insert_of_notMem en,pow_succ]
    rw [h.step ⟨i,hi⟩ ⟨s,hss⟩ lt, bar_cup, SmoothUnit.bar_cl, ih hss, sign',
        M.dRCup_bilinear.H.smul_right, neg_smul]
    simp

variable [Fintype I]

theorem combo (c : Petals T → ℂ) :
    (∑ s, c s • h.note s).val = M.comboLogs T z c := by
  rw [dR_sum_val]; rfl

theorem concert (g : Frames ℂ h.cl) : M.Concert T z := by
  obtain ⟨span,free⟩ := (DG.frames_cl h.cycle).mp g
  constructor
  · intro a ha ka
    obtain ⟨c,b,e⟩ := span ⟨a,ha⟩ (M.dR_cycle.mpr ka)
    exact ⟨c,b.val,b.prop, by rw [← h.combo]; exact congrArg Subtype.val e.symm⟩
  · intro c b hb e
    exact free c ⟨⟨b,hb⟩, M.dR_ext (by rw [h.combo]; exact e.symm)⟩
  · intro s
    have g := h.sign s
    rw [cl,DG.Hom.H_cl, ← DG.cl_smul, DG.cl_eq] at g
    obtain ⟨b,e⟩ := g
    exact ⟨b.val,b.prop,congrArg Subtype.val e.symm⟩

end Score

namespace Echo

variable [Fintype I] (h : M.Echo j x T z)
include h

theorem above (s : Petals T) : M.Above j (M.logs z s.val) x :=
  h.climb.mono fun _ c => (c.sub s.prop).good

theorem closed (s : Petals T) : M.Twins j x (M.d (M.logs z s.val)) 0 :=
  h.climb.mono fun _ c => (c.sub s.prop).closed

theorem cycle (s : Petals T) :
    ((M.jSh j).stalk x).Cycle (M.spark j x (M.logs z s.val)) :=
  (cycle_spark (h.above s)).mpr (h.closed s)

def cl (s : Petals T) : ((M.jSh j).stalk x).H :=
  ((M.jSh j).stalk x).cl _ (h.cycle s)

theorem deg (s : Petals T) : ((M.jSh j).stalk x).H.Deg s.val.card (h.cl s) :=
  ((M.deg_logs z _).spark j x).cl _

theorem combo_above (c) : M.Above j (M.comboLogs T z c) x :=
  above_sum fun s _ => (h.above s).smul _

theorem combo (c : Petals T → ℂ) :
    M.spark j x (M.comboLogs T z c) = ∑ s : Petals T, c s • M.spark j x (M.logs z s.val) := by
  rw [comboLogs,spark_sum (fun s _ => (h.above s).smul (c s))]
  exact Finset.sum_congr rfl fun s _ => spark_smul (h.above s) _

theorem frames : Frames ℂ h.cl := by
  apply (DG.frames_cl h.cycle).mpr
  constructor
  · intro a ka
    obtain ⟨a,ha,rfl⟩ := M.exists_spark j a
    obtain ⟨c,b,hb,e⟩ := h.span a ha ((cycle_spark ha).mp ka)
    exact ⟨c,by
      rw [← h.combo, ← spark_sub ha (h.combo_above c), boundary_spark (ha.sub (h.combo_above c))]
      exact ⟨_,hb,e.symm⟩⟩
  · intro c b
    rw [← h.combo, boundary_spark (h.combo_above c)] at b
    obtain ⟨b,hb,e⟩ := b
    exact h.free c b hb e.symm

theorem bar_cl (s : Petals T) :
    (M.jBar j x).H (h.cl s) = logsSign s.val • h.cl s := by
  rw [cl, DG.Hom.H_cl, ← DG.cl_smul, DG.cl_eq]
  rw [jBar_spark (h.above s), ← spark_smul (h.above s),
      ← spark_sub (h.above s).bar ((h.above s).smul _),
      boundary_spark ((h.above s).bar.sub ((h.above s).smul _))]
  obtain ⟨b,hb,e⟩ := h.sign s
  exact ⟨_,hb,e.symm⟩

end Echo

end Stage

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
