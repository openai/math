module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.SingleAngleApertures
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.AnalyticInfrastructure
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.DifferentialLayer.Structure
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.NonlinearStackPrice
import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialAlgebra

/-!
# Stability of single-angle formulas

* Preservation of parameter predicates ("marks") by the frozen solution, undo and via.
  Covers analytic families; also the slot predicates at one parameter value.
  The cup is fixed; the launch can vary. On active apertures the coefficients need
  only the preceding prefix; in fact this is arranged globally (by `SingleAngleGeometry.Good`).
* Linearity properties.
* Commutation of linear operations with averaging or differentiation through later
  angles, or through this angle if the operations use only cup coefficients.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField SymbolAlgebra DifferentialLayer
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]

namespace World

variable (w : World I)

def primCL : w.Sym →L[𝓡] w.Sym where
  __ := A.prim
  map_smul' c f := (A.static_const c).prim_mul f
  cont := A.continuous_prim

def avgCL (j : I) : w.Sym →L[𝓡] w.Sym where
  __ := A.avg j
  map_smul' c f := (A.indep_const j c).avg_mul f
  cont := A.continuous_avg _

def antiCL (j : I) : w.Sym →L[𝓡] w.Sym where
  __ := w.anti j
  map_smul' c f := by
    change (w.da j)⁻¹ • A.anti j (A.const c * f) = c • ((w.da j)⁻¹ • A.anti j f)
    rw [(A.indep_const j c).anti_mul]
    exact smul_comm _ c _
  cont := continuous_const.mul (A.continuous_anti _)

theorem daAngle_mul {j} {f : w.Sym} (hf : A.Indep j f) (g) :
    w.daAngle j (f * g) = f * w.daAngle j g := by
  rw [DifferentialLayer.der_mul, daAngle_indep hf, zero_mul, zero_add]

end World

variable {w : World I}

def Curved.clm {F : DifferentialLayer.Der w.Sym} (h : Curved F) : w.Sym →L[𝓡] w.Sym where
  __ := F.toLinearMap.toAddMonoidHom
  map_smul' := h.real
  cont := h.continuous

/-- Marking parameter families. Require preservation under linear maps commuting
with angular translations. -/
structure FlowMark (M : Mark w.Sym) : Prop extends M.Laws where
  mul {f g} : M.ok f → M.ok g → M.ok (fun t => f t * g t)
  map (L : w.Sym →L[𝓡] w.Sym) : (∀ a f, w.shift a (L f) = L (w.shift a f)) →
    ∀ {f}, M.ok f → M.ok (fun t => L (f t))

theorem flow_analytic : FlowMark (Mark.analytic w.Sym) where
  toLaws := Mark.laws_analytic
  mul := Disc.mul
  map L _ _ h := Disc.map h L

namespace SingleAngleGeometry
open Matrix
variable {J : ℕ} {s : Score w J} {i : Slot J} {u : SingleAngleGeometry w}
local notation "pre" => s.stack.pref i.castSucc
local notation "post" => s.stack.pref i.succ

/-! ## The coefficients depend only on the preceding prefix -/

namespace Station
variable (h : u.Station s i)
include h

theorem before : (s.cell i).Inv1 pre := h.ok.pref_inv (Nat.le_succ _)
theorem inv : (s.cell i).Inv1 post := h.ok.pref_inv le_rfl

theorem r' : DifferentialLayer.VPred post u.r :=
    VPred.mono h.r fun _ a => Score.pref_mono a (Nat.le_succ _)
theorem F' : DifferentialLayer.DPred post u.F :=
    DPred.mono h.F fun _ a => Score.pref_mono a (Nat.le_succ _)

theorem GU : DifferentialLayer.MPred pre (DifferentialLayer.gram u.F) := h.before.gram h.F
theorem BU : DifferentialLayer.MPred pre (DifferentialLayer.beta u.F) := h.before.beta h.F
theorem cof : DifferentialLayer.MPred pre u.cof := Cell.Inv.transpose (h.before.adjugate h.F.1)
theorem K : DifferentialLayer.VPred pre u.K := h.before.mulVec h.cof h.k

theorem L : DifferentialLayer.MPred pre u.L :=
  h.before.matMul (h.before.matMul (Cell.Inv.transpose h.cof) h.P) h.cof

theorem drift : DifferentialLayer.MPred pre u.drift := h.before.matMul h.L h.small

open Filter

private theorem limit {f : DifferentialLayer.Mat3 w.Sym → DifferentialLayer.Mat3 w.Sym}
    (a : Land f) (b : ∀ {Y}, DifferentialLayer.MPred pre Y → DifferentialLayer.MPred pre (f Y)) :
      DifferentialLayer.MPred pre (fund f) := by
  have c : Set.MapsTo (advance f) (DifferentialLayer.MPred pre) (DifferentialLayer.MPred pre) :=
    fun _ ih => h.before.addM h.before.oneM fun j l => h.before.prim (b ih j l)
  intro j l
  exact h.before.closed.mem_of_tendsto (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp a j) l)
    (.of_forall fun n => c.iterate n h.before.zeroM j l)

theorem U : DifferentialLayer.MPred pre u.U :=
  h.limit h.settles.first fun hy j l => h.before.neg (h.before.matMul h.drift hy j l)

theorem V : DifferentialLayer.MPred pre u.V :=
  h.limit h.settles.second fun hy => h.before.matMul hy h.drift

end Station

/-! ## Preservation of marks -/

/-- Conditions on the mark: in particular, stable under multiplication by
fixed coefficients depending only on the preceding prefix. -/
structure Shade (u : SingleAngleGeometry w) (s : Score w J) (i : Slot J) (M : Mark w.Sym) : Prop
    extends u.Station s i where
  laws : M.Laws
  mul {f g} : M.ok f → M.ok g → M.ok (fun t => f t * g t)
  coeff {x f} : s.stack.pref i.castSucc x → M.ok f → M.ok (fun t => x * f t)
  prim {f} : M.ok f → M.ok (fun t => A.prim (f t))
  avg {f} : M.ok f → M.ok (fun t => u.avg (f t))
  d {f} : M.ok f → M.ok (fun t => u.d (f t))
  anti {f} : M.ok f → M.ok (fun t => u.anti (f t))

variable {M : Mark w.Sym}

theorem Station.shade (h : u.Station s i) (g : FlowMark M)
    (c : ∀ {x}, pre x → M.ok (fun _ => x)) : u.Shade s i M where
  toStation := h
  laws := g.toLaws
  mul := g.mul
  coeff hx := g.mul (c hx)
  prim := g.map w.primCL w.shift_prim
  avg := g.map (w.avgCL _) fun a => w.shift_avg a _
  d := g.map (Curved.daAngle _).clm fun a => w.shift_daAngle a _
  anti := g.map (w.antiCL _) fun a => w.shift_anti a _

theorem Station.analytic (h : u.Station s i) : u.Shade s i (Mark.analytic _) :=
  h.shade flow_analytic fun _ => Disc.const _

namespace Shade
variable (h : u.Shade s i M)
include h
variable {f : 𝓡 → w.Sym} {v z : 𝓡 → DifferentialLayer.Vec w.Sym}
variable {p : DifferentialLayer.Vec w.Sym}
  {B : DifferentialLayer.Mat3 w.Sym} {F : 𝓡 → DifferentialLayer.Mat3 w.Sym}

theorem coeff' {x} (hf : M.ok f) (hx : pre x) : M.ok (fun t => f t * x) :=
  h.laws.congr (h.coeff hx hf) fun _ _ => mul_comm ..

theorem dot (hp : DifferentialLayer.VPred pre p) (hv : M.vec.ok v) :
    M.ok (fun t => p ⬝ᵥ v t) :=
  h.laws.sum Finset.univ fun j _ => h.coeff (hp j) (hv j)

theorem mv (hb : DifferentialLayer.MPred pre B) (hv : M.vec.ok v) :
    M.vec.ok (fun t => B *ᵥ v t) :=
  fun j => h.dot (hb j) hv

theorem mm (hb : DifferentialLayer.MPred pre B) (hf : M.mat.ok F) :
    M.mat.ok (fun t => B * F t) :=
  fun j k => h.dot (hb j) (fun l => hf l k)

theorem dot' (hv : M.vec.ok v) (hz : M.vec.ok z) :
    M.ok (fun t => v t ⬝ᵥ z t) :=
  h.laws.sum Finset.univ fun j _ => h.mul (hv j) (hz j)

theorem outer' (hv : M.vec.ok v) (hp : DifferentialLayer.VPred pre p) :
    M.mat.ok (fun t => vecMulVec (v t) p) :=
  fun j k => h.coeff' (hv j) (hp k)

theorem outer (hv : M.vec.ok v) (hz : M.vec.ok z) :
    M.mat.ok (fun t => vecMulVec (v t) (z t)) :=
  fun j k => h.mul (hv j) (hz k)

theorem pv (hv : M.vec.ok v) :
    M.vec.ok (fun t => A.prim ∘ v t) :=
  fun j => h.prim (hv j)

theorem linear (hv : M.vec.ok v) :
    M.vec.ok (fun t => u.linear (v t)) :=
  h.laws.vec.add (h.mv h.GU hv) (h.mv h.BU (h.pv hv))

theorem quad (hv : M.vec.ok v) (hz : M.vec.ok z) :
    M.ok (fun t => u.quad (v t) (z t)) := by
  simp only [SingleAngleGeometry.quad, ← Rat.cast_smul_eq_qsmul 𝓡]
  exact h.dot' (h.pv (fun j => h.d (hv j)))
    (h.laws.vec.add (h.mv h.GU hz) (h.laws.vec.smul _ (h.mv h.BU (h.pv hz))))

theorem tangent (hv : M.vec.ok v) :
    M.vec.ok (fun t => u.tangent (v t)) :=
  have y := h.mv h.L hv
  h.laws.vec.sub y (h.mv h.drift (h.mv h.U (h.pv (h.mv h.V y))))

theorem lift (hf : M.ok f) :
    M.vec.ok (fun t => u.lift (f t)) :=
  fun j => h.coeff' (h.anti hf) (h.r j)

theorem response {x} (hx : M.state.ok x) :
    M.vec.ok (fun t => u.response (x t)) :=
  have w := h.laws.vec.sub hx.1 (fun j => h.avg (hx.1 j))
  have l := h.lift hx.2
  h.laws.vec.add l (h.tangent (h.laws.vec.sub w (h.linear l)))

theorem echo (hf : M.mat.ok F) :
    M.vec.ok (fun t => u.echo (F t)) :=
  h.tangent (h.pv (h.mv (Cell.Inv.transpose h.F.1)
    (fun i => h.laws.sum Finset.univ fun j _ => h.coeff' (hf i j) (h.K j))))

variable {m} (hm : M.vec.ok m)
include hm

theorem X : M.state.ok (fun t => u.X (m t)) :=
  have v := h.tangent hm
  ⟨v, h.anti (h.laws.add (h.dot h.r (h.laws.vec.sub (h.linear v) hm)) (h.quad v v))⟩

theorem n : M.vec.ok (fun t => u.n (m t)) :=
  h.tangent (fun j => h.d (hm j))

theorem swept : M.vec.ok (fun t => u.N (m t)) :=
  h.mv h.F.1 (h.n hm)

theorem offset : M.defo.ok (fun t => u.offset (m t)) :=
  have hm' := h.outer' (h.pv (h.n hm)) h.k
  ⟨h.mm h.F.1 hm',
    h.laws.mat.add (h.mm h.F.2 hm') (h.outer' (h.swept hm) h.k)⟩

theorem load : M.mat.ok (fun t => u.load (m t)) :=
  have s := h.mv h.F.1 (h.tangent hm)
  h.outer s s

theorem via {S} (hs : M.mat.ok S) : M.mat.ok (fun t => u.via (m t) (S t)) :=
  have e := h.mv h.F.1 (h.echo hs)
  have q := h.swept hm
  h.laws.mat.add hs (h.laws.mat.add (h.outer q e) (h.outer e q))

theorem undo {z} (hz : M.state.ok z) : M.state.ok (fun t => u.undo (m t) (z t)) :=
  have v := h.tangent hm
  have r := h.response hz
  have av : M.vec.ok (fun t => u.avg ∘ (z t).1) := fun j => h.avg (hz.1 j)
  have b := h.laws.vec.add av r
  have k := h.dot h.r (h.laws.vec.sub (h.linear r) (h.laws.vec.sub hz.1 av))
  ⟨b, h.laws.add (h.avg hz.2)
    (h.anti (h.laws.add (h.laws.add k (h.quad b v)) (h.quad v b)))⟩

end Shade

/-! ## As a special case: preservation of the slot predicates -/

variable {P Q : w.Sym → Prop}

def tint (P : w.Sym → Prop) : Mark w.Sym where
  ok f := P (f 0)

def Holds (u : SingleAngleGeometry w) (s : Score w J) (i : Slot J) (Q : w.Sym → Prop) : Prop :=
  u.Shade s i (tint Q)

namespace Holds
variable (h : u.Holds s i Q)
include h

theorem shade : u.Shade s i (tint Q) := h

variable {x : w.Sym} {m n : DifferentialLayer.Vec w.Sym}
  {z : DifferentialLayer.State w.Sym} {T : DifferentialLayer.Mat3 w.Sym}

theorem d (hx : Q x) : Q (u.d x) := h.shade.d (f := fun _ => x) hx
theorem anti (hx : Q x) : Q (u.anti x) := h.shade.anti (f := fun _ => x) hx

theorem quad (hm : DifferentialLayer.VPred Q m) (hn : DifferentialLayer.VPred Q n) : Q (u.quad m n) :=
  h.shade.quad (v := fun _ => m) (z := fun _ => n) hm hn

theorem tangent (hm : DifferentialLayer.VPred Q m) : DifferentialLayer.VPred Q (u.tangent m) :=
  h.shade.tangent (v := fun _ => m) hm

theorem echo (ht : DifferentialLayer.MPred Q T) : DifferentialLayer.VPred Q (u.echo T) :=
  h.shade.echo (F := fun _ => T) ht

variable (hm : DifferentialLayer.VPred Q m)
include hm

theorem X : DifferentialLayer.SPred Q (u.X m) := h.shade.X (m := fun _ => m) hm
theorem offset : DifferentialLayer.DPred Q (u.offset m) := h.shade.offset (m := fun _ => m) hm
theorem load : DifferentialLayer.MPred Q (u.load m) := h.shade.load (m := fun _ => m) hm

theorem undo (hz : DifferentialLayer.SPred Q z) : DifferentialLayer.SPred Q (u.undo m z) :=
  h.shade.undo (m := fun _ => m) hm (z := fun _ => z) hz

theorem via (ht : DifferentialLayer.MPred Q T) : DifferentialLayer.MPred Q (u.via m T) :=
  h.shade.via (m := fun _ => m) hm (S := fun _ => T) ht

end Holds

private theorem invariant {c : DifferentialLayer.Cell w.Sym} (h : c.Inv P)
    (smul : ∀ a : 𝓡, ∀ {x}, P x → P (a • x)) : (tint P).Laws where
  zero := h.zero
  add _ _ a := h.add a
  neg _ a := h.neg a
  smul a _ := smul a
  limit _ _ hm t := h.closed.mem_of_tendsto (t 0 (by simp)) (Filter.Eventually.of_forall hm)

namespace Station
variable (h : u.Station s i)
include h

theorem pref : u.Holds s i post :=
  have through : i.succ ≤ (s.slot u.tick).succ := by rw [h.tick]
  { toStation := h
    laws := invariant h.inv.toInv (fun a _ hx => h.inv.mul (s.pref_const _ a) hx)
    coeff := fun a => h.inv.mul (Score.pref_mono a (Nat.le_succ _))
    mul := fun a => h.inv.mul a
    prim := fun a => h.inv.prim a
    avg := fun a => h.ok.pref_avg a through
    d := fun a => (Curved.daAngle _).pref h.ok a
    anti := fun a => h.ok.pref_anti a through }

theorem loc : u.Holds s i (s.stack.compactAt i.succ) :=
  let inv := h.ok.stackLaws
  let b := h.pref.shade
  { toStation := h
    laws := invariant (Stack.Structure.compact_inv inv i.succ)
      (fun a _ hx => Stack.Structure.compact_mul inv (s.pref_const _ a) hx)
    coeff := fun a => Stack.Structure.compact_mul inv (Score.pref_mono a (Nat.le_succ _))
    mul := fun a => Stack.Structure.compact_mul inv a.1
    prim := fun {f} a => ⟨b.prim (f := f) a.1, Score.Seal.prim h.ok a.2⟩
    avg := fun {f} a => ⟨b.avg (f := f) a.1, Score.Seal.avg h.ok a.2 _⟩
    d := fun {f} a => ⟨b.d (f := f) a.1, (Curved.daAngle _).compact h.ok a.2⟩
    anti := fun {f} a => ⟨b.anti (f := f) a.1, Score.Seal.anti h.ok a.2 _⟩ }

end Station

/-! ## Linearity of the masked solver -/

section
variable (u)

theorem linear_add (a b) :
    u.linear (a + b) = u.linear a + u.linear b := by
  simp only [linear, map_comp_add, mulVec_add]
  rw [add_add_add_comm]

theorem linear_zero : u.linear 0 = 0 := by simp [linear]

theorem tangent_add (a b) :
    u.tangent (a + b) = u.tangent a + u.tangent b := by
  simp [tangent, mulVec_add, add_sub_add_comm]

theorem tangent_zero : u.tangent 0 = 0 := by simp [tangent]

theorem add_quad (a b c) :
    u.quad (a + b) c = u.quad a c + u.quad b c := by
  simp only [quad, map_comp_add, add_dotProduct]

theorem quad_add (a b c) :
    u.quad a (b + c) = u.quad a b + u.quad a c := by
  simp only [quad, map_comp_add, mulVec_add, smul_add]
  rw [add_add_add_comm, dotProduct_add]

theorem wave_add (x y) :
    u.wave (x + y) = u.wave x + u.wave y := by simp [wave, add_sub_add_comm]

/-- A bundled additive map for the tangent solve. -/
def tangentHom : DifferentialLayer.Vec w.Sym →+ DifferentialLayer.Vec w.Sym where
  toFun := u.tangent
  map_zero' := u.tangent_zero
  map_add' := u.tangent_add

end

/-! ## Through later angles; differentiation in a cup -/

variable {n : Node J} {B : w.Sym →+ w.Sym}

/-- Linear over all coefficients through a node; commutes with the time integral. -/
structure Across (s : Score w J) (n : Node J) (B : w.Sym →+ w.Sym) : Prop where
  mul {a} : s.stack.pref n a → ∀ x, B (a * x) = a * B x
  prim : Function.Commute B A.prim

namespace Across
variable (b : Across s n B)
include b

theorem shorter {m} (hm : m ≤ n) : Across s m B :=
  ⟨fun h => b.mul (Score.pref_mono h hm), b.prim⟩

theorem mul' {a} (ha : s.stack.pref n a) (x) :
    B (x * a) = B x * a := by rw [mul_comm, b.mul ha, mul_comm]

theorem dot {a} (ha : DifferentialLayer.VPred (s.stack.pref n) a) (x) :
    B (a ⬝ᵥ x) = a ⬝ᵥ (B ∘ x) := by
  rw [dotProduct, map_sum]
  exact Finset.sum_congr rfl fun j _ => b.mul (ha j) _

theorem mv {M} (hm : DifferentialLayer.MPred (s.stack.pref n) M) (x) :
    B ∘ (M *ᵥ x) = M *ᵥ (B ∘ x) :=
  funext fun j => b.dot (hm j) x

theorem pv (x) : B ∘ (A.prim ∘ x) = A.prim ∘ (B ∘ (x : DifferentialLayer.Vec w.Sym)) :=
  funext fun _ => b.prim _

end Across

theorem across_slot (hs : s.OK) (i : Slot J) :
    Across s i.castSucc (s.cell i).avg :=
  ⟨fun h => Score.avg_mul (Score.pref_step.mp h).2,
   (hs.laws i).prim_avg.symm⟩

abbrev daMap (u : SingleAngleGeometry w) := u.d.toLinearMap.toAddMonoidHom

namespace Station
variable (h : u.Station s i)
include h

theorem indep {a} (ha : pre a) : A.Indep u.tick a :=
  Score.slow_iff.mp (Score.pref_step.mp ha).2 _ h.tick

omit h in
theorem d_prim (u : SingleAngleGeometry w) : Function.Commute u.d A.prim :=
  (Curved.daAngle _).prim

theorem across_d : Across s i.castSucc u.daMap :=
  ⟨fun ha => w.daAngle_mul (h.indep ha), d_prim u⟩

section
variable (b : Across s i.castSucc B)
include b

theorem linear (x) : B ∘ u.linear x = u.linear (B ∘ x) := by
  rw [SingleAngleGeometry.linear, map_comp_add, b.mv h.GU, b.mv h.BU, b.pv, SingleAngleGeometry.linear]

theorem tangent (x) : B ∘ u.tangent x = u.tangent (B ∘ x) := by
  dsimp only [SingleAngleGeometry.tangent]
  rw [map_comp_sub, b.mv h.L, b.mv h.drift, b.mv h.U, b.pv, b.mv h.V, b.mv h.L]

theorem echo (S) : B ∘ u.echo S = u.echo (S.map B) := by
  have a : B ∘ (S *ᵥ u.K) = S.map B *ᵥ u.K := by
    funext j
    change B (_ ⬝ᵥ u.K) = _ ⬝ᵥ u.K
    rw [dotProduct_comm, b.dot h.K, dotProduct_comm]
    rfl
  rw [SingleAngleGeometry.echo, h.tangent b, b.pv, b.mv (Cell.Inv.transpose h.F.1), a, SingleAngleGeometry.echo]

end

theorem dv (m) : u.d ∘ u.v m = u.n m :=
  h.tangent h.across_d _

theorem via (b : Across s i.succ B) {m} (hm : DifferentialLayer.VPred post m) (S) :
    (u.via m S).map B = u.via m (S.map B) := by
  have n : DifferentialLayer.VPred post (u.N m) :=
    h.pref.shade.swept (m := fun _ => m) hm
  have e : B ∘ (u.F.1 *ᵥ u.echo S) = u.F.1 *ᵥ u.echo (S.map B) := by
    rw [b.mv h.F'.1, h.echo (b.shorter (Nat.le_succ _))]
  ext j k : 1
  simp only [SingleAngleGeometry.via, DifferentialLayer.odot, map_apply,
    Matrix.add_apply, vecMulVec_apply, map_add, ← e]
  rw [b.mul (n j), b.mul' (n k)]
  rfl

end Station

end SingleAngleGeometry
end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
