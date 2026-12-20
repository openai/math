module

public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Defs
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Star
public import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Basic

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

variable {s : Kit} {Ω : Samples} {D C : Type} {a : D → C} {ι : Type} [Fintype ι]

/-- Deterministic degree of a PP term. -/
def Term.h {I : Type} [Fintype I] {P : Pins I} {Y : s.N.Ob} (U : Term s P Y)
    (X : HMat I) (z : QCol I) : ℝ :=
  -(⨆ t : Set.Ici (0 : ℝ), U.F X z t t)

namespace Stage

variable (S : Stage s Ω a)

/-- Integrated pressure at parameter Z, probe x via link Bx. -/
def W (Z : HMat D) (x : QCol D) (p : Pens ι S.Tpl) (t : ℝ) : ℝ :=
  S.avg (fun ω => s.W (S.cov Z ω) (S.B * x) p t)

/-- Integrated finite-penalty cost. -/
def F (Z : HMat D) (x : QCol D) (U : S.Tpl) (t r : ℝ) : ℝ :=
  S.avg (fun ω => U.F (S.cov Z ω) (S.B * x) t r)

/-- Integrated degree. Also given by negative supremum of the costs. -/
def h (Z : HMat D) (x : QCol D) (U : S.Tpl) : ℝ :=
  S.avg (fun ω => U.h (S.cov Z ω) (S.B * x))

section

variable [Finite D] (z : ℝ) (hz : 0 ≤ z)

/-- Positive scalar shift of stage geometry. -/
@[instance_reducible] def shift : Stage s Ω a :=
  S.withGeo (S.toGeo.shift z hz)

theorem shift_cov (Z : HMat D) : (S.shift z hz).cov Z = S.cov (z • 1 + Z) :=
  S.toGeo.shift_cov z hz Z

theorem shift_B : (S.shift z hz).B = S.B := rfl

theorem mem_shift_dom {Z : HMat D} :
    Z ∈ (S.shift z hz).dom ↔ z • 1 + Z ∈ S.dom :=
  S.toGeo.mem_shift_dom z hz

variable (Z : HMat D)

theorem shift_ρ (U : S.Tpl) :
    (S.shift z hz).ρ Z U = S.ρ (z • 1 + Z) U := by
  simp only [ρ, shift_cov]; rfl

theorem shift_dist (U V : S.Tpl) :
    (S.shift z hz).dist Z U V = S.dist (z • 1 + Z) U V := by
  rw [dist, dist, shift_ρ, shift_ρ]

theorem shift_W (x : QCol D) (p : Pens ι S.Tpl) (t : ℝ) :
    (S.shift z hz).W Z x p t = S.W (z • 1 + Z) x p t := by
  simp only [W, shift_cov]; rfl

theorem shift_F (x : QCol D) (U : S.Tpl) (t r : ℝ) :
    (S.shift z hz).F Z x U t r = S.F (z • 1 + Z) x U t r := by
  simp only [F, shift_cov]; rfl

theorem shift_h (x : QCol D) (U : S.Tpl) :
    (S.shift z hz).h Z x U = S.h (z • 1 + Z) x U := by
  simp only [h, shift_cov]; rfl

variable {S} {T : Stage s Ω a}

def Ext.shift (e : Ext S T) : Ext (S.shift z hz) (T.shift z hz) :=
  ⟨e.geo.shift z hz, e.amp⟩

theorem Ext.shift_lift (e : Ext S T) (U : S.Tpl) :
    (e.shift z hz).lift U = e.lift U := rfl

end

section

variable {D' : Type} (L : QMat D D')

/-- Forget colors; change probe columns. -/
@[instance_reducible] def reprobe : Stage s Ω (fun _ : D' => ()) :=
  S.withGeo (S.toGeo.reprobe L)

theorem reprobe_cov (Z : HMat D') : (S.reprobe L).cov Z = S.cov (Z.push L) :=
  S.toGeo.reprobe_cov L Z

theorem reprobe_B : (S.reprobe L).B = S.B * L := rfl

theorem mem_reprobe_dom {Z : HMat D'} :
    Z ∈ (S.reprobe L).dom ↔ Z.push L ∈ S.dom :=
  S.toGeo.mem_reprobe_dom L

variable (Z : HMat D')

theorem reprobe_ρ (U : S.Tpl) :
    (S.reprobe L).ρ Z U = S.ρ (Z.push L) U := by
  simp only [ρ, reprobe_cov]; rfl

theorem reprobe_dist (U V : S.Tpl) :
    (S.reprobe L).dist Z U V = S.dist (Z.push L) U V := by
  rw [dist, dist, reprobe_ρ, reprobe_ρ]

theorem reprobe_W (x : QCol D') (p : Pens ι S.Tpl) (t : ℝ) :
    (S.reprobe L).W Z x p t = S.W (Z.push L) (L * x) p t := by
  simp only [W, reprobe_cov, reprobe_B, QMat.mul_assoc]; rfl

theorem reprobe_F (x : QCol D') (U : S.Tpl) (t r : ℝ) :
    (S.reprobe L).F Z x U t r = S.F (Z.push L) (L * x) U t r := by
  simp only [F, reprobe_cov, reprobe_B, QMat.mul_assoc]; rfl

theorem reprobe_h (x : QCol D') (U : S.Tpl) :
    (S.reprobe L).h Z x U = S.h (Z.push L) (L * x) U := by
  simp only [h, reprobe_cov, reprobe_B, QMat.mul_assoc]; rfl

variable {S} {T : Stage s Ω a}

def Ext.reprobe (e : Ext S T) : Ext (S.reprobe L) (T.reprobe L) :=
  ⟨e.geo.reprobe L, e.amp⟩

theorem Ext.reprobe_lift (e : Ext S T) (U : S.Tpl) :
    (e.reprobe L).lift U = e.lift U := rfl

end

end Stage
end OAI.NumberTheory.BSD.RADCOM.C10
