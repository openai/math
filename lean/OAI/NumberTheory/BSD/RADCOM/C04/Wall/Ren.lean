module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Defs
public import OAI.NumberTheory.BSD.RADCOM.HMat.Ren.Defs

/-!
# Renaming axes in wall systems
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

variable {J : Type}

namespace Wall

/-- Renaming axes of the wall, by pushing forward its row. -/
def ren (p : Wall J) (f : ℕ → ℕ) : Wall J :=
  ⟨p.v.renR f, p.j, p.t⟩

variable (p q : Wall J) (f g : ℕ → ℕ)

@[simp] theorem v_ren : (p.ren f).v = p.v.renR f := rfl
@[simp] theorem j_ren : (p.ren f).j = p.j := rfl
@[simp] theorem t_ren : (p.ren f).t = p.t := rfl

@[simp] theorem wt_ren : (p.ren f).wt = p.wt.ren f := by
  simp only [wt, v_ren, t_ren, QMat.sq_renR, HMat.ren_smul]

@[simp] theorem ren_id : p.ren id = p := Wall.ext (QMat.renR_id _) rfl rfl

@[simp] theorem ren_ren : (p.ren f).ren g = p.ren (g ∘ f) :=
  Wall.ext (QMat.renR_renR ..) rfl rfl

theorem ren_setT (t : ℝ) : (p.setT t).ren f = (p.ren f).setT t := rfl
theorem ren_add : (p + q).ren f = p.ren f + q.ren f := rfl
theorem ren_sub : (p - q).ren f = p.ren f - q.ren f := rfl
theorem ren_smul {R : Type} [SMul R ℝ] (r : R) : (r • p).ren f = r • p.ren f := rfl

variable {p q}

theorem Same.ren (h : p.Same q) : (p.ren f).Same (q.ren f) :=
  ⟨congrArg (·.renR f) h.1, h.2⟩
theorem Alt.ren (h : p.Alt q) : (p.ren f).Alt (q.ren f) :=
  ⟨congrArg (·.renR f) h.1, h.2⟩

variable {f g}

theorem ren_congr {s} (hp : p.v.Cols s) (h : Set.EqOn f g s) :
    p.ren f = p.ren g :=
  Wall.ext (hp.renR_congr h) rfl rfl

end Wall

namespace WallRep

variable {C : Sheet} (W : WallRep C J)

/-- Precompose the system by renaming (on widths and walls). -/
def preRen (f : ℕ → ℕ) : WallRep C J where
  X A := W.X (A.ren f)
  d p A := W.d (p.ren f) (A.ren f)

variable (f g : ℕ → ℕ) (p : Wall J) (A : HMat ℕ)

@[simp] theorem preRen_X : (W.preRen f).X A = W.X (A.ren f) := rfl

@[simp] theorem preRen_d :
    (W.preRen f).d p A = W.d (p.ren f) (A.ren f) := rfl

@[simp] theorem preRen_into :
    (W.preRen f).into p A = W.into (p.ren f) (A.ren f) := by
  rw [into, into, preRen_d, HMat.ren_sub, Wall.wt_ren]

@[simp] theorem preRen_im :
    (W.preRen f).im p A = W.im (p.ren f) (A.ren f) := by
  rw [im, im, preRen_into]

@[simp] theorem preRen_id : W.preRen id = W := by
  apply WallRep.ext <;> funext <;> simp

@[simp] theorem preRen_preRen : (W.preRen f).preRen g = W.preRen (f ∘ g) := by
  apply WallRep.ext <;> funext <;> simp

theorem preRen_shift : (W.preRen f).shift A = (W.shift (A.ren f)).preRen f := by
  apply WallRep.ext <;> funext <;> simp [shift]

end WallRep

end OAI.NumberTheory.BSD.RADCOM
