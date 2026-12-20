module
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
public import OAI.NumberTheory.BSD.C10.Query.Matrix
public import OAI.NumberTheory.BSD.C10.Query.Scale
public import OAI.NumberTheory.BSD.C10.Query.Tags
public import OAI.NumberTheory.BSD.C10.Query.Canonical
public import OAI.NumberTheory.BSD.C10.DSL.Tilt
public import OAI.NumberTheory.BSD.C10.DSL.Rank
public import OAI.NumberTheory.BSD.C10.DSL.FormulaLaws
public import OAI.NumberTheory.BSD.C10.DSL.Sum
public import OAI.NumberTheory.BSD.Prob.Penalty.OK

set_option autoImplicit false
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage
open scoped NNReal OAI.NumberTheory.ShaFiniteness.Stage.Transport.External Quaternion

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C10.Engine

variable (e : Engine)

section

variable (c : Cfg) (q : Shot.At c.A) (d : ℝ)

/-- Installing a shot, pulling targets along exits. -/
def rawMask {E : e.L.Obj}
    (P : Tags ((e.sec c).lim ⊗ₒ E).Cut) :
    ((e.sec (q.add c d)).lim ⊗ₒ E).Cut :=
  P.meet fun x => e.pull (q.face c d) (q.s.exit d x)

/-- Projecting a mask to the front of the shot's tape. -/
def rawProject {E : e.L.Obj}
    (P : Penalty ((e.sec c).lim ⊗ₒ E).Cut) (l : ℝ≥0) :
    ((e.sec c).lim ⊗ₒ E ⊗ₒ (e.out (q.s.exit d (.front l))).lim).Cut :=
  (e.exitRLim (q.face c d) (q.s.exit d (.front l)) E).map
    (e.rawMask c q d (P.tags l))

def maskFin (i : Ind) {E : e.C.Obj}
    (P : Tags ((e.sec c).fin i ⊗ₒ E).Cut) :
    ((e.sec (q.add c d)).fin i ⊗ₒ E).Cut :=
  P.meet fun x => e.pullFin (q.face c d) (q.s.exit d x) i

def projectFin (i : Ind) {E : e.C.Obj}
    (P : Penalty ((e.sec c).fin i ⊗ₒ E).Cut) (l : ℝ≥0) :
    ((e.sec c).fin i ⊗ₒ E ⊗ₒ (e.out (q.s.exit d (.front l))).fin i).Cut :=
  (e.exitRFin (q.face c d) (q.s.exit d (.front l)) i E).map
    (e.maskFin c q d i (P.tags l))

variable {E : e.P.External}

def maskCut (P : Tags (e.sec c ⊗ₓ E).Cut) :
    (e.sec (q.add c d) ⊗ₓ E).Cut :=
  P.meet fun x => e.pullCut (q.face c d) (q.s.exit d x)

def projectCut (P : Penalty (e.sec c ⊗ₓ E).Cut) (l : ℝ≥0) :
    (e.sec c ⊗ₓ E ⊗ₓ e.out (q.s.exit d (.front l))).Cut :=
  (e.exitR (q.face c d) (q.s.exit d (.front l)) E).map
    (e.maskCut c q d (P.tags l))

theorem maskCut_lim (P : Tags (e.sec c ⊗ₓ E).Cut) :
    (e.maskCut c q d P).lim = e.rawMask c q d (P.on (·.lim)) := by
  rw [maskCut, rawMask, Tags.meet_on]
  exact Tags.map_meet
    (fun U : (e.sec (q.add c d) ⊗ₓ E).Cut => U.lim)
    rfl (fun _ _ => rfl) _ _

theorem maskCut_fin (P : Tags (e.sec c ⊗ₓ E).Cut) (i) :
    (e.maskCut c q d P).fin i = e.maskFin c q d i (P.on (·.fin i)) := by
  rw [maskCut, maskFin, Tags.meet_on]
  exact Tags.map_meet
    (fun U : (e.sec (q.add c d) ⊗ₓ E).Cut => U.fin i)
    rfl (fun _ _ => rfl) _ _

theorem projectCut_lim (P : Penalty (e.sec c ⊗ₓ E).Cut) (l) :
    (e.projectCut c q d P l).lim = e.rawProject c q d (P.push (·.lim)) l := by
  rw [projectCut, Transport.External.Hom.map_lim, maskCut_lim, rawProject, Penalty.tags_push]
  rfl

theorem projectCut_fin (P : Penalty (e.sec c ⊗ₓ E).Cut) (l i) :
    (e.projectCut c q d P l).fin i = e.projectFin c q d i (P.push (·.fin i)) l := by
  rw [projectCut, Transport.External.Hom.map_fin, maskCut_fin, projectFin, Penalty.tags_push]
  rfl

end

variable (p : PConfig) (q : Shot.At p.A)

def rawW (t : ℝ) {E : e.L.Obj} (P : Penalty ((e.sec p.cfg).lim ⊗ₒ E).Cut) : ℝ :=
  if 0 < t then
    len (e.rawMask p.cfg q (t / e.a + p.floor.eval q.col) (P.tags 0))
  else 0

/-- Pressure laws for the section engine.
In `rawW_mask` tag lengths and positions are arbitrary (they need not fit
on a shot's tape).
`rawW_sum` tests on two disjoint systems and compatible shots:
for targets coming from one side, the other is a mere spectator.
-/
class Queryable (e : Engine) : Prop where
  rawW_mask (p : PConfig) (q : Shot.At p.A) {d : ℝ} (hd : 0 < d) {E : e.L.Obj}
    {P : Tags ((e.sec p.cfg).lim ⊗ₒ E).Cut} (hp : P.Apart) :
    len (e.rawMask p.cfg q d P) =
      e.rawW p q (e.a * (d - p.floor.eval q.col)) P.penalty
  rawW_ok (p : PConfig) (q : Shot.At p.A) {E : e.L.Obj} :
    PressureOK len (e.rawW p q (E := E))
  rawW_dilate (p : PConfig) (q : Shot.At p.A) {r : ℝ} (hr : 0 < r) (t : ℝ)
    {E : e.L.Obj} (P : Penalty ((e.sec p.cfg).lim ⊗ₒ E).Cut) :
    e.rawW p (q.dilate r) (r^2 * t) (P.scale (r^2)) = r^2 * e.rawW p q t P
  rawW_sum (p p' : PConfig) (q : Shot.At p.A) (q' : Shot.At (p.sum p').A)
    (hq : ∀ i, q'.atom (.inl i) = q.atom i)
    (t : ℝ) (E : e.P.External) (P : Penalty ((e.sec p.cfg).lim ⊗ₒ E.lim).Cut) :
    e.rawW (p.sum p') q' t (P.push fun U =>
        (e.splitR (p.cfg.sumBlock p'.cfg) E).lim.hom.comap (U ⊗ₛ ⊤)) =
      e.rawW p q t P * (e.sec p'.cfg).lim.vol

export Queryable (rawW_mask rawW_ok rawW_dilate rawW_sum)

theorem rawProject_inf [e.Queryable] {d : ℝ} (hd : 0 < d)
    {E : e.L.Obj} (P : Penalty ((e.sec p.cfg).lim ⊗ₒ E).Cut) (l : ℝ≥0)
    (U : ((e.sec p.cfg).lim ⊗ₒ E).Cut) :
    len (e.rawProject p.cfg q d P l ⊓ U.incR _) =
      e.rawW p q (e.a * (d - p.floor.eval q.col)) (Penalty.one l U + P) -
      e.rawW p q (e.a * (d - p.floor.eval q.col)) (Penalty.one l ⊥ + P) :=
  Query.len_project_inf (fun x => e.pull (q.face p.cfg d) (q.s.exit d x)) _
    (fun _ => e.rawW_mask p q hd) l
    (e.exitRLim (q.face p.cfg d) (q.s.exit d (.front l)) E)
    (Obj.Cut.incR _) (by simp [Obj.Cut.incR]) (fun _ => rfl) P U

end OAI.NumberTheory.BSD.C10.Engine

namespace OAI.NumberTheory.BSD.C10

variable {e : Engine} {E : e.P.External}

section
variable (c : Cfg) (q : Shot.At c.A) (d : ℝ)

def queryMask (P : Tags (Formula e c E)) : Formula e (q.add c d) E :=
  P.meet fun x => Formula.exitPull (q.face c d) (q.s.exit d x)

/-- Mask according to penalties, then project to the front of the shot tape.
Ranks can read off query pressure (see `Query.API`). See `eval_project` and
`Engine.projectCut_lim`, `Engine.projectCut_fin` here to relate to engine cuts. -/
def project (P : Penalty (Formula e c E)) (l : ℝ≥0) :
    Formula e c (E ⊗ₓ e.out (q.s.exit d (.front l))) :=
  (queryMask c q d (P.tags l)).exitMap (q.face c d) (q.s.exit d (.front l))

end

namespace PConfig

variable (p : PConfig) (X : QHerm p.A)

/-- Pressure at a shot in this configuration. -/
def wLocal (q : Shot.At p.A) (t : ℝ) (P : Penalty (Formula e p.cfg E)) : ℝ :=
  if 0 < t then
    p.rank X (project p.cfg q (t / e.a + X.eval q.col) P t.toNNReal)
  else 0

/-- Pressure at link `b`. -/
@[irreducible]
def W (b : QCol p.A) (t : ℝ) (P : Penalty (Formula e p.cfg E)) : ℝ :=
  (p.grow .unit).wLocal (p.unitCov X b) (Shot.unit.place .inr) t
    (P.push (·.tr (p.toGrow .unit).hom))

end PConfig
end OAI.NumberTheory.BSD.C10

namespace OAI.NumberTheory.BSD.C10.PConfig

inductive HasLift {e : Engine} :
    (p : PConfig) → QHerm p.A → QCol p.A → {E : e.P.External} →
    Formula e p.cfg E → ℝ → Prop where
  | zero {p} (X) {E} (U : Formula e p.cfg E) : HasLift p X 0 U 0
  | mono {p X b} {E} {U : Formula e p.cfg E} {d d'} :
      HasLift p X b U d → d' ≤ d → HasLift p X b U d'
  | embed {p p' : PConfig} (f : p.Emb p') {Y : QHerm p'.A} {b : QCol p'.A}
      {E} {U : Formula e p.cfg E} {d} :
      HasLift p (Y.submatrix f.anc) (b.submatrix f.anc id) U d →
      HasLift p' Y b (U.tr f.hom) d
  | cyl {p X b} {E} (F) {U : Formula e p.cfg E} {d} :
      HasLift p X b U d → HasLift p X b (U.cyl F) (d * F.lim.vol)
  | iso {p X b} {E F} (f : E ≅ₓ F) {U : Formula e p.cfg E} {d} :
      HasLift p X b U d → HasLift p X b (U.map f.hom) d
  | image {p : PConfig} (i : p.Install) {X : QHerm p.A} {b : QCol p.A}
      (hres : (i.res X).PD) (x : Exit i.pack)
      {E} {C : Formula e i.post.cfg E} {d} (k : ℝ)
      (hk : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 ≤ t ∧
        -capCost (i.post.rank (i.up X)) (i.post.W (i.up X) (i.jet X * b))
          (C ⊓ Formula.exitPull i.face x ⊥) t t ≤ k + ε) :
      HasLift i.post (i.up X) (i.jet X * b) C d →
      HasLift p X b (C.exitMap i.face x)
        ((i.res X).det ^ e.a * (d - k) -
          e.a * (i.tilt X).eval b * p.rank X (C.exitMap i.face x))

end OAI.NumberTheory.BSD.C10.PConfig

/-! ### Mask formula evaluations -/

namespace OAI.NumberTheory.BSD.C10

variable [FormulaLaws] {e : Engine} [e.Coherent] {E : e.P.External} {c c' : Cfg}

theorem eval_queryMask (f : c.Hom c') (q : Shot.At c.A) (d : ℝ)
    (P : Tags (Formula e c E)) :
    (queryMask c q d P).eval (q.addHom f d) =
      e.maskCut c' (q.push f.anc) d (P.on (·.eval f)) := by
  rw [queryMask, Engine.maskCut, Tags.meet_on,
    Tags.map_meet (fun U : Formula e (q.add c d) E => U.eval (q.addHom f d))
      rfl (fun _ _ => rfl)]
  exact congrArg P.meet
    (funext fun _ => funext fun _ => Formula.eval_exitPull (q.face_sq f d) _ _)

theorem eval_project (f : c.Hom c') (q : Shot.At c.A) (d : ℝ)
    (P : Penalty (Formula e c E)) (l) :
    (project c q d P l).eval f =
      e.projectCut c' (q.push f.anc) d (P.push (·.eval f)) l := by
  rw [project, Formula.eval_exitMap (q.face_sq f d), eval_queryMask, Engine.projectCut,
    Penalty.tags_push]
  rfl

theorem tr_project (f : c.Hom c') (q : Shot.At c.A) (d : ℝ)
    (P : Penalty (Formula e c E)) (l) :
    (project c q d P l).tr f =
      project c' (q.push f.anc) d (P.push (·.tr f)) l := by
  apply Formula.ext
  intro _ g
  rw [Formula.eval_tr, eval_project, eval_project, Penalty.push_push]
  rfl

end OAI.NumberTheory.BSD.C10
