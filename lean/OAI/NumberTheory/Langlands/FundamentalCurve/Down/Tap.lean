module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Factory

/-! Knob settings and presets. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED Spindle Var ArithmeticIntersections Arith Vistas
open scoped Ac Analysis.Langlands.Frobenius

set_option autoImplicit false

variable [Serre.Available.{0}] {I : Type} {U : UFrame I} {R : Arith} [R.Full]
    {H : Type} [Group H]
    {D : R.wires.SubRightAct (TimeGroup H)} {X : Clear U R} {M : ModeAlg}
    {k : Cabinet D M X} {ρ : TimeGroup H → M.Mat}

structure Tap (D : R.wires.SubRightAct (TimeGroup H)) (X : Clear U R) (M : ModeAlg) where
  knob : Knob M
  port : Port D X

abbrev Panel (D : R.wires.SubRightAct (TimeGroup H)) (X : Clear U R) (M : ModeAlg) (N : Type) :=
  N → Tap D X M

namespace Tap
variable (k ρ)

def dark : Tap D X M := ⟨0,.idle D X⟩

def unitAxis (j : Fin 2) : ℝ := if j = 0 then 1 else 0

def day (b : Bool) : Tap D X M := ⟨1,k.seat 1 unitAxis b⟩

variable (x y : Tap D X M)
def tone (j : Fin 2) : M.Mat := unitAxis j • x.knob.force

def Twin : Prop := x.knob = y.knob ∧ k.Duo x.tone x.port y.port

def Lit [TopologicalSpace H] : Prop := k.Offer ρ x.tone x.port

private theorem tone_dark : (dark : Tap D X M).tone = 0 := by
  ext j : 1
  simp [tone,dark]

theorem twin_dark : Twin k dark dark := ⟨rfl,.idle tone_dark⟩

theorem twin_day (b) : Twin k (day k b) (day k (!b)) :=
  ⟨rfl,.pair _ _ _ (fun _ => by simp [tone,day])⟩

variable [TopologicalSpace H]

theorem lit_dark : Lit k ρ dark := .idle tone_dark

theorem lit_day (b) : Lit k ρ (day k b) := .raw _ _ _ (fun _ => by simp [tone,day])

open Filter _root_.Topology

theorem sunset {q : TimeMode H} (π : q.Mat →ₗ[ℝ] M.Mat) (uni : ∀ t, π (q.ρ t) ∈ unitary M.Mat)
    (b) {z : I → TimeGroup H} {t} (h : Tendsto z U.f (𝓝 t)) (hc : IsCompact (closure (Set.range z))) :
    ∃ x, Lit k (π ∘ q.S) x ∧ x.knob.force = π (q.S t) ∧ x.port = (day k b).port.move z := by
  let u : Knob M := ⟨⟨_,uni t⟩,√t.scale⟩
  have he : u.force = π (q.S t) := by rw [q.S_apply,map_smul]; rfl
  refine ⟨⟨u,_⟩, .moved 1 unitAxis b z t ⟨_,hc,fun i => subset_closure ⟨i,rfl⟩⟩ h ?_,
    he, rfl⟩
  intro i
  change unitAxis i • u.force = (unitAxis i • (1 : M.Mat)) * π (q.S t)
  rw [smul_mul_assoc,one_mul,he]

end Tap

variable {N N' : Type}

namespace Panel
variable (k ρ) (x y : Panel D X M N)

abbrev const (z : Tap D X M) : Panel D X M N := fun _ => z
abbrev dark : Panel D X M N := const .dark
abbrev pair (z : Panel D X M N') : Panel D X M (N ⊕ N') := Sum.elim x z

def knobs : N → Knob M := Tap.knob ∘ x

def set (i : Atlas.Index N) : Preset D X M i.w where
  phase := Knob.phase ∘ (x.knobs ∘ i.e.symm)
  x := castRay 1 0 (Knob.vol ∘ (x.knobs ∘ i.e.symm))
  a j := (x (i.e.symm j)).port

theorem hit (i) : Hit i (x.set i) x.knobs := rfl

private theorem tone (i) (n) :
    (fun j => Phase.probe (x.set i).phase (x.set i).x (n,j)) =
      (x (i.e.symm n)).tone := by
  funext j
  simp only [Phase.probe,set,castRay_apply,knobs,Function.comp_apply,
    Tap.tone,Knob.force,Tap.unitAxis, ← mul_smul]
  rw [mul_comm]

theorem idle_dark (i : Atlas.Index N) : ((dark : Panel D X M N).set i).Idle := fun _ => rfl

theorem duo (h : ∀ n, Tap.Twin k (x n) (y n)) (i) :
    (x.set i).Duo k (y.set i) := by
  constructor
  · have : x.knobs = y.knobs := funext fun n => (h n).1
    change aim (x.knobs ∘ i.e.symm) = aim (y.knobs ∘ i.e.symm)
    rw [this]
  intro n
  rw [tone]
  exact (h _).2

variable [TopologicalSpace H]

def Lit : Prop := ∀ n, Tap.Lit k ρ (x n)

theorem lit_dark : Lit k ρ (N := N) dark := fun _ => Tap.lit_dark ..

variable {k ρ x}

theorem Lit.pair {z : Panel D X M N'} (hx : x.Lit k ρ) (hz : z.Lit k ρ) :
    (x.pair z).Lit k ρ := by
  rintro (n|n)
  · exact hx n
  · exact hz n

theorem Lit.offer (hx : x.Lit k ρ) (i) : (x.set i).Offer k ρ := by
  intro n
  rw [tone]
  exact hx _

end Panel

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
