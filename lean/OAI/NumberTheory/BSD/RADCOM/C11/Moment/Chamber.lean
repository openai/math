module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Assay
public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Law
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Unary

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open Matrix MeasureTheory Filter
open scoped Matrix.Norms.Frobenius

structure Chamber where
  pos : Bool
  n : ℕ

namespace Chamber

variable (c : Chamber)

def pair {R : Type*} (x y : R) : Fin 2 → R :=
  if c.pos then ![x,y] else ![y,x]

def p : Fin 2 → ℝ := c.pair 1000 0
def q : Fin 2 → ℝ := c.pair 0 999

def d : TBin := diagonal (c.pair c.n (-c.n : ℤ))

def R (t : TBin) : ℝ := -(c.d + t).det

def symmetrize (β : Beta) : GBin →ₗ[ℝ] β.Form (Fin 2) :=
  β.form.toLinearMap.comp ({
    toFun m := ⟨(1/2 : ℝ) • (m + mᵀ), by simp [Matrix.IsSymm, add_comm]⟩
    map_add' := by intros; ext; simp; ring
    map_smul' := by intros; ext; simp; ring } : GBin →ₗ[ℝ] _)

def h (t : TBin) : GBin :=
  (c.R t)⁻¹ • realM (c.d + t).adjugate

def score (β : Beta) (x : GVal) (v : ℝ) : β.Form (Fin 2) :=
  symmetrize β (x.g + v • c.h x.t)

def trial (β : Beta) {α : Type} [MeasurableSpace α]
    (μ : Measure α) (g : α → GVal) (v : α → ℝ) :
    Trial (β.dims (Fin 2)) α where
  p := β.probe c.p
  q := β.probe c.q
  η := (1001/999)^2 - 1
  ν := μ.withDensity (fun x => ENNReal.ofReal (c.R (g x).t))
  s x := c.score β (g x) (v x)

end Chamber

class ChamberTheorem : Prop where
  claim {α : Type} [MeasurableSpace α] {μ : Measure α} {g : α → GVal} {v : α → ℝ}
    {β : Beta} {u : ℝ} {e : β.Euler (Fin 2)}
    (hg : GradeLaw u μ g)
    (hv : Integrable v μ) (hnn : ∀ᵐ x ∂μ, 0 ≤ v x)
    (hs : e.IsSymm)
    (he : e (β.sq (Pi.single 0 1)) (β.sq (Pi.single 1 1)) =
      ∫ x, GVal.q β (g x).g ∂μ)
    (ht : ∀ pos, ∀ᶠ n in atTop,
      let T := (Chamber.mk pos n).trial β μ g v
      T.Valid → T.rank = (n : ℝ)^2 → T.Outcome (T.rank • e)) :
    MomentClaim β u μ g v

end OAI.NumberTheory.BSD.RADCOM.C11.Moment
