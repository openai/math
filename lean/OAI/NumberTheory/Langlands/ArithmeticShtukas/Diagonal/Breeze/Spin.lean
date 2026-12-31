module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze.Listen
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze.Mark
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze.Sound

/-!
# Site trials converge to the weather trace
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze

open Filter
open scoped Ac Topology

open WireSys Amplifier
variable [Wires.ExtensionKit.{0,0}]
variable [GenericKit.{0}]
  {K : Ac.{0}} [Tensor K] {S : Store.{0}} {B : ChartBook S} {M : PackOn B K}
  {P Q : WireSys K} {G H : Stock K.op S}
variable [Serre.Available.{0}] [Brew]
variable (g : Console M.op P.op G) (h : Console M.op Q.op H)
variable {b : Breeze M P} {inc : Q.Emb P} {d : ℝ} (k : Harp b inc)

local notation "sky" => air g h k

variable (hd : 0 < d) {V : K → Type} {I : Type} {X : K}
  (t : PPTrial V I X) (x : ∀ {Y}, V Y → P.pred Y) (a : I → ℝ)

omit [Serre.Available.{0}] [Brew] in
def phone (s : Site M P) : (s.sys hd).Emb (roomSys s hd).op :=
  (fan s hd).base.op.comp (s.sys hd).opOp

set_option backward.isDefEq.respectTransparency.types false in
theorem field_depth (f : ℝ) :
    b.U.bsub b.rooms d (b.route X.op) (fun _ => Depths.D f _) = Depths.D f _ := by
  rw [← tau_range, ← b.U.bedge_tau, ← b.U.bsub_range]
  apply congrArg
  funext i
  exact (tau_range ..).symm

set_option backward.isDefEq.respectTransparency.types false in
include hd in
theorem hear : Tendsto (fun i => (b.site i).val d t x a / d)
    b.U.f (𝓝 ((sky).trace g d t x a / d)) := by
  have hx : ∀ {Y} (w : V Y),
      (opUL (b.lounge hd)).cls (fun i => phone hd (b.site i) ((b.site i).view d (x w))) =
        (sky).cut d (Weather.bare g (x w)) :=
    fun w => (read_base g h k hd (P.toOp _ (x w))).symm

  have ha : ∀ {Y : K} (w : I),
      (opUL (b.lounge hd)).cls (X := Y) (fun i => phone hd (b.site i)
        (tau ((b.site i).scale * a w) _).range) =
        Depths.D (d - a w) (b.field.W.eval d (b.route Y.op)) :=
    fun {Y} w => (congrArg (b.U.bsub b.rooms d (b.route Y.op))
      (funext fun i => room_depth (b.site i) hd (a w) Y)).trans (field_depth _)

  unfold Site.val Weather.trace
  simp only [div_div, sub_div]
  rw [← Length.sb_top]
  exact listen (K := K) (opUL (b.lounge hd)) (fun i => phone hd (b.site i))
    (fun i {_} w => (b.site i).view d (x w))
    (fun i {_} w => (tau ((b.site i).scale * a w) _).range)
    (fun w => (sky).cut d (Weather.bare g (x w)))
    (fun w => Depths.D (d - a w) _)
    hx ha t

include hd in
theorem air_trace : Tendsto (fun i => (b.site i).val d t x a)
    b.U.f (𝓝 ((sky).trace g d t x a)) := by
  simpa only [div_mul_cancel₀ _ hd.ne'] using (hear g h k hd t x a).mul_const d

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze
