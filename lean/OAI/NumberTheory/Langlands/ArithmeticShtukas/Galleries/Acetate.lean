module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries.Iris
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries.Platforms
public import OAI.NumberTheory.Langlands.LowFlip

/-!
# Projection and plenum issued for passive systems
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries

open CategoryTheory.Langlands

open scoped Ac Topology
open FundamentalCurve WireSys Filter

open _root_.MeasureTheory Transverse Low

variable {A : Type} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]

structure Acetate (S : WireSys N) : Prop extends Plenary S where
  size : S.mass = len N

theorem Acetate.op {S : WireSys N} (h : Acetate S) : Acetate S.op :=
  ⟨⟨h.toPlenary.two_sides.1,h.toPlenary.two_sides.2⟩, funext fun _ =>
    (S.mass_op _).trans (congrFun h.size _)⟩

theorem Acetate.rank {S : WireSys N} (h : Acetate S)
    {X : N} (i : Simultaneous μ X)
    (p : S.pred X) {s} (hs : MeasurableSet s) :
    rk (S.map (i.proj s) (S.ten.cyl i.W p)) = min (rk p) (μ.real s * len N X) :=
  have := h.independent
  i.transverse h.size p hs

section
variable {B : Base} [B.R.NeutralTensor] (T : Tower B) [T.ProductLaws]
    (L : T.Lock) (J : Type) [Finite J]

theorem laminates :
    Acetate (L.prod J) ∧ Acetate (T.prod J) ∧ Acetate L.unary ∧ Acetate T.unary :=
  let ⟨a,b,c,d⟩ := plenary T L J
  have s : T.unary.mass = len B.R.N :=
    funext fun _ => ((T.axis ()).mass_eq _).trans (T.mass_prod _ _)
  ⟨⟨a, funext (L.mass_prod J)⟩,⟨b, funext (T.mass_prod J)⟩,⟨c,s⟩,⟨d,s⟩⟩

end

section
variable {C : Ac.{0}} [Abel C] [Measured C] [TauDepth C] [LocalCore C]
    [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    (F : TFun N (FB C))

def Sharp : Prop :=
  ∀ {A : Type} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
    {X : N} (i : Simultaneous μ X)
    {d : ℝ} (hd : 0 < d) (p : Sb (win d (F X))) {s},
    MeasurableSet s → ∀ t,
      (len C).profile (((eval F d).map (i.proj s)).push ((port F hd).cyl i.W p)).obj t =
        min ((len C).profile p.obj t) (μ.real s * len N X)

open scoped WindowOp

theorem glassy [StarTensor C] [WindowTensor C] [TensorMeasured N]
    (size : Low.rank F = len N) :
    Sharp F ∧ Sharp (flip F) :=
  have := measured_op N
  ⟨fun i _ hd => focus F hd size i,
   fun i _ hd => focus (flip F) hd (funext fun _ => congrFun size _) i⟩

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries
