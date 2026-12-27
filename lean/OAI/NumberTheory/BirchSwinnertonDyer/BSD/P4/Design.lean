module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Config
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Paddle

/-! # Endpoint designs -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open CategoryTheory BSD.Bound


open P3.Stars

/-- Recipe for endpoint residual lanes. -/
structure Design where
  P : Rope.Config
  mass : (P.window 0).mass / b₀ - 1 ∈ Set.Ioc 0 0.5

namespace Design
variable (d : Design)

def ratio : ℝ := (d.P.window 0).mass / b₀ - 1
lemma ratio_pos : 0 < d.ratio := d.mass.1
lemma ratio_le : d.ratio ≤ 0.5 := d.mass.2
lemma gap : b₀ < (d.P.window 0).mass :=
  (one_lt_div b₀_pos).mp (sub_pos.mp d.ratio_pos)

/-- Atomic Paddle for the endpoint window. -/
@[instance_reducible] def oar (B : Basin) (v : Place ℚ) : Paddle B.R.b :=
  ⟨d.P.window 0,v,B.width.trans_lt d.gap⟩

@[simp] lemma oar_w (B : Basin) (v : Place ℚ) :
    (d.oar B v).w = d.P.window 0 := rfl
@[simp] lemma oar_place (B : Basin) (v : Place ℚ) :
    (d.oar B v).place = v := rfl

variable {I J : Type}

/-- Control necessary for lanes with varying design. -/
structure Control (v : I → ℝ) (d : I → Design) : Prop where
  window : Window.Control v (fun i => (d i).P.window 0)
  gap : ExpLin v (fun i => (((d i).P.window 0).mass - b₀)⁻¹)

namespace Control
variable {v : I → ℝ} {D : I → Design}

lemma const (d : Design) (v : I → ℝ) :
    Control v (fun _ => d) :=
  ⟨.const ..,.const ..⟩


lemma comp (h : Control v D) (f : J → I) :
    Control (v ∘ f) (D ∘ f) :=
  ⟨h.window.comp f,h.gap.comp f⟩

lemma mono (h : Control v D) {w} (hw : Lin w v) :
    Control w D :=
  ⟨h.window.mono hw,h.gap.mono hw⟩

lemma oar (h : Control v D) (B : Basin) (p : I → Place ℚ)
    (hp : ExpLin v (fun i => (p i).size)) :
    Paddle.Control v (fun i => (D i).oar B (p i)) :=
  ⟨h.window, hp, by simpa only [oar_w, B.width] using h.gap⟩

end Control
end Design

lemma P₀.ratio_le_half : P₀.ratio ≤ 0.5 :=
  P₀.ratio_le.trans ((div_le_iff₀ b₀_pos).mpr (by linarith [b₀_large]))

@[instance_reducible] def D₀ : Design := ⟨P₀,P₀.ratio_pos,P₀.ratio_le_half⟩

@[simp] lemma D₀.cfg : D₀.P = P₀ := rfl
@[simp] lemma D₀.ratio_eq : D₀.ratio = P₀.ratio := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
