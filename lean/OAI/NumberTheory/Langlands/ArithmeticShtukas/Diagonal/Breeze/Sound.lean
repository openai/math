module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze.Harp

/-!
# Harp strings read at sites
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

def probe (s : Site M P) (hd : 0 < d) {X} (a : P.op.pred X) :
    (s.sys hd).op.pred X :=
  (s.sys hd).toOp X.unop (s.view d ((P.toOp X.unop).symm a))

omit [Serre.Available.{0}] [Brew] in
theorem probe_cls (hd : 0 < d) {X} (a : P.op.pred X) :
    (k hd).σ.op.sp a = (opUL (k hd).u).cls (fun i => probe (b.site i) hd a) :=
  (k hd).read a

theorem read_close (hd : 0 < d) {X} (c : B.Chart) (a : P.op.pred (M.op.bat c ⊗ₒ X)) :
    (sky).cut d (g.amp.close c a) =
      b.U.bsub b.rooms d (b.route X) (fun i => (b.site i).chart hd c a) := by
  rw [air_cut g h k hd, liftSpec_close, probe_cls]
  exact relay_close (opUL (k hd).u) (b.lounge hd) (fun i => fan (b.site i) hd)
    c (fun i => probe (b.site i) hd a)

theorem read_base (hd : 0 < d) {X} (a : P.op.pred X) :
    (sky).cut d (g.amp.base a) =
      b.U.bsub b.rooms d (b.route X) (fun i => (b.site i).bare hd a) := by
  rw [air_cut g h k hd, liftSpec_base, probe_cls]
  exact relay_base (opUL (k hd).u) (b.lounge hd) (fun i => fan (b.site i) hd)
    (fun i => probe (b.site i) hd a)

theorem read_live (d : ℝ) {X} (p : Sb (G.F X)) :
    (sky).cut d p =
      b.U.bsub b.rooms d (b.route X) (fun i => (b.site i).live g d p) := by
  by_cases hd : 0 < d
  · by_cases he : ∃ a : P.op.pred X, g.amp.base a = p
    · obtain ⟨a, rfl⟩ := he
      rw [read_base g h k hd]
      apply congrArg
      funext i
      rw [Site.live, dite_eq_left hd, Console.expose_base]
    · let v := g.view p
      refine (congrArg ((sky).cut d) v.eq.symm).trans ?_
      rw [read_close g h k hd]
      apply congrArg
      funext i
      rw [Site.live, dite_eq_left hd, g.expose_view _ _ p he]
  · rw [Weather.cut, dite_eq_right hd, ← b.U.bsub_bot b.rooms d (b.route X)]
    apply congrArg
    funext i
    rw [Site.live, dite_eq_right hd]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze
