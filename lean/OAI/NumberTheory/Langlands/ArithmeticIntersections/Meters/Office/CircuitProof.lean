module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Office.Side.Fusion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Office.Validation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Office.Playing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks.Shorten

/-!
# Casting both sides of the comparison
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Entropy.Comparison _root_.Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

variable [Full B.R] {d : Press B}

open Press
variable {p : Nat.Primes}

variable [VerticalSystem] [HaveSun]

namespace Office

variable {o : Office d}

open Conservatory
variable {t : o.Side} {u : o.Orchestra}

namespace Orchestra

variable [EvalRank] [BT.AptAPI.{0}] [∀ p, BFSingAPI (B.prime p).Tors]
variable (g : u.Plays) (rd : d.Ready)
include g rd

omit [VerticalSystem] in
lemma Plays.heated {s : ℕ} (j : d.c.space p s) {z w J : ℝ}
    (hw : 0 ≤ w) (hz : w < z) (hJ : 0 < J) :
    (D j).through ((z-w)*(scale s * J))
        ((u.plainLow p z s).inlet.f ≫ₐ (u.plainLow p w s).outlet.f) =
      ↑((z-w) * o.highpay J s) :=
  through_ray _ (rd.cal.prices s) j (A := o.A.asB) (spec B p)
    (u.lead p z s) (u.lead p w s) (o.canon_good rd _) (o.canon_good rd _)
    o.f hw hz ((g.hit s).plain p (hw.trans hz.le)) ((g.hit s).plain p hw) hJ

omit [VerticalSystem] in
lemma Plays.shorten {J} (hJ : 0 < J) (s) (p) :
    (u.wires o.line J s).long 1 p ≤
      (d.c.S s).samples.shift (u.wires o.line J s).short
        (((1-o.g.κ) * o.highpay J s : ℝ) : EReal) p := by
  have k : o.g.κ < 1 :=
    pow_lt_one₀ o.g.epos.le (by linarith [o.g.small]) (by decide)

  exact (u.T s).shorten (d.c.S s) (o.line s) (mul_pos (scale_pos s) hJ).le
    o.κpos.le k.le (o.canon_good rd) (fun j => (g.heated rd j o.κpos.le k hJ).le)

end Orchestra

omit [VerticalSystem] [HaveSun] in
private lemma cancel (x y : EReal) (c d : ℝ) :
    (x + c) - (y + d + c) = x - y - d := by
  rw [EReal.add_sub_add_comm (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _)),
    ← EReal.coe_sub,sub_self,EReal.coe_zero,add_zero]
  change x + -(y+d) = x + -y + -(d:EReal)
  rw [EReal.neg_add (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _)), add_assoc]
  rfl

namespace Side

open Sail

abbrev price (t : o.Side) {s} (j : d.c.space p s)
    (r r' : Reed (Harp.port p o.A)) (H : ℝ) :=
  (wave (D j) H (o.patching o.e.inv r.inlet.f r'.outlet.f)
    (t.btm j H) (t.top j)).price - (t.btm j H * t.top j).price

variable [EvalRank] [BT.AptAPI.{0}] [∀ p, BFSingAPI (B.prime p).Tors] [TestAPI]

lemma cast (g : u.Plays) (rd : d.Ready) (a : o.Authorized)
    (pos : 0 < t.h)
    {r r' : o.StringSet p} (hr : GoodSong r t.a) (hr' : GoodSong r' t.b)
    {charge : d.c.Fee p}
    (eq : ∀ J, 0 < J → ∀ s j, charge J s j =
      t.price j (r s) (r' s) (t.h*(scale s*J)) - ↑(t.h * o.highpay J s)) :
    t.Cast charge := by
  have h₀ := g.low p a rd pos.le
  have h₁ := g.zero p a rd
  refine ⟨_,_,_,_,hr.2,hr'.2,h₀.2,h₁.2,fun i J hJ => .of_forall fun s => ?_⟩
  have heat := g.heated rd (i.rep s) le_rfl pos hJ
  rw [sub_zero] at heat
  have hp := (mul_pos pos (mul_pos (scale_pos s) hJ)).le
  rw [bill_eq,caption_eq,mul_left_comm (scale s),
    t.fuse_main _ _ _ (hr.1 s).inlet (hr'.1 s).outlet hp,
    t.fuse_ref _ _ _ (h₀.1 s).inlet (h₁.1 s).outlet hp,heat,cancel]
  exact eq J hJ s _

end Side

namespace Orchestra

variable [EvalRank] [BT.AptAPI.{0}] [∀ p, BFSingAPI (B.prime p).Tors]
variable [TestAPI] [LocalSingAPI B.R]

theorem Plays.casts (g : u.Plays) (rd : d.Ready) (a : o.Authorized) :
    o.Casts (u.wires o.line) where
  left p _ := by
    apply Side.cast (t := o.lhs) g rd a o.g.zpos (g.low_bass p a rd) (g.high_bass p a rd)
    intro J hJ s j
    unfold left Show.H
    rw [stretch_J _ hJ]
    rfl
  right p _ := by
    apply Side.cast (t := o.rhs) g rd a o.κpos (g.low p a rd o.κpos.le) (g.high p a rd)
    intro J hJ s j
    unfold right Show.H
    rw [stretch_J _ hJ]
    rfl

end Orchestra
end Office
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
