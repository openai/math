module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze.Harp
import OAI.NumberTheory.Langlands.Porthole.TagMetric

/-!
# Normalized distances on a chart are passive readings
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

/-- The passive distances computed by the harp. -/
def Tuned : Prop :=
  ∀ {d} (hd : 0 < d) {X} (p q : P.pred X),
    dist ((k hd).σ.sp p) ((k hd).σ.sp q) = b.dif d p q / d

variable {X : K.op}

def aj (g : Console M.op P.op G) (c : B.Chart) (p : P.pred (M.bat c ⊗ₒ X.unop)) : Sb (G.F X) :=
  g.amp.close c (P.toOp _ p)


set_option backward.isDefEq.respectTransparency.types false in
theorem echo (tune : Tuned k) (hd : 0 < d) (c : B.Chart)
    (p q : P.pred (M.bat c ⊗ₒ X.unop)) :
    dist ((sky).cut d (aj g c p)) ((sky).cut d (aj g c q)) / d =
      b.dif d p q / d := by
  refine ((b.port hd).dist_tag ..).symm.trans ?_
  rw [aj, aj, air_cut g h k hd, air_cut g h k hd,
    liftSpec_close, liftSpec_close, Spec.op_sp, Spec.op_sp]
  exact (((k hd).chord.hide c).dist_app _ _).trans
    (((k hd).D.dist_toOp _ _).trans (tune hd p q))

section
omit [Wires.ExtensionKit.{0,0}] [GenericKit.{0}] [Serre.Available.{0}] [Brew]

theorem original [G.Sound] (c : B.Chart) (p q : P.pred (M.bat c ⊗ₒ X.unop)) :
    dist (aj g c p) (aj g c q) = rdist p q := by
  have e := G.port.dist_tag (aj g c p) (aj g c q)
  rw [Stock.Sound.unit, div_one] at e
  exact e.symm.trans (((g.amp.hide c).dist_app _ _).trans
    ((P.dist_toOp p q).trans (dist_eq_rdist _ _)))

theorem bounce (r : P.Spec Q) (inc : Q.Emb P) (c : B.Chart)
    (p : P.pred (M.bat c ⊗ₒ X.unop)) :
    (g.tie h r.op inc.op).inc.sb ((g.tie h r.op inc.op).res.sb (aj g c p)) =
      aj g c (inc (r.sp p)) := by
  change h.full.liftEmb g.amp inc.op
    ((g.full.liftSpec h.amp r.op).sp (aj g c p)) = _
  rw [aj, liftSpec_close, liftEmb_close]
  rfl

theorem eventually_aj (a : Sb (G.F X)) :
    ∀ᶠ c in B.tails, ∃ p, aj g c p = a :=
  g.full.eventually_close a

end

theorem air_short (tune : Tuned k) (r : P.Spec Q) (hb : b.Reads r inc) (a : Sb (G.F X)) :
    Tendsto (fun d => dist ((sky).cut d a)
      ((sky).cut d ((g.tie h r.op inc.op).inc.sb ((g.tie h r.op inc.op).res.sb a))) / d)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c, p, rfl⟩ := (eventually_aj g a).exists
  rw [bounce]
  apply (hb.short p).congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact (echo g h k tune hd c p _).symm

theorem air_long [G.Sound] (tune : Tuned k) (hl : b.Long) : (sky).Long := by
  intro X a a'
  obtain ⟨c, ⟨p, rfl⟩, q, rfl⟩ :=
    ((eventually_aj g a).and (eventually_aj g a')).exists
  rw [original]
  apply (hl p q).congr'
  filter_upwards [eventually_gt_atTop 0] with d hd
  exact (echo g h k tune hd c p q).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze
