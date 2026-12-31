module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North

/-!
# Intermediary source of the reference breeze

Generator convergence suffices. Before restriction to the lock.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North

open FundamentalCurve Filter
open scoped Ac Topology

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {κ : Type} {M : PackOn (Slots.book κ) B.R.N}
  {J : Type} [Finite J]

structure Source (x y : J) (b : Breeze M (T.prod J)) : Prop where
  spec (j : b.I) {d} (hd : 0 < d) :
    ∃ f : (T.prod J).Spec ((b.site j).sys hd),
      ∀ {X} (p : (T.prod J).pred X), f.sp p = (b.site j).view d p
  fix {V : B.R.N → Type} {I : Type} {X} {d} (hd : 0 < d)
      (t : PPTrial V I X) (p : ∀ {Y}, V Y → (T.prod J).pred Y) (a : I → ℝ)
      (hp : ∀ {Y} (v : V Y), (T.const y).mem (p v) ∨ (T.axis y).range.mem (p v)) :
    Tendsto (fun j => (b.site j).val d t p a) b.U.f
      (𝓝 ((T.diagRead y x 1 d).val t p a))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North
