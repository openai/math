module
public import OAI.NumberTheory.EllipticRank.Rebase.Shade

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open HX.Obj
namespace Span
attribute [local implicit_reducible] sheets
variable {z : Plates true} [Rooted z] (b : Span z)

variable {s p q x y m n A}
variable (hs : b.paper.Live s) (hp : b.paper.Has p) (hq : b.paper.Seat q)
variable (hx : b.paper.Width x) (hy : b.paper.Width y)
variable (hm : b.paper.Valid m) (hn : b.paper.Valid n)
variable (ha : b.paper.CheapB A) (g : b.paper.FliesB s p m n A)
include hs hp hx hy ha

theorem muted {e} (he : b.paper.Seat e)
    (k : z.Sky s p (z.vertical p (z.powMat p e) * z.atPrime p A))
    {f : b.paper.Y₂ s p ⟶ₕ b.paper.Y₂ s p}
    (h : Sends (b.ry₂ s p) (b.ry₂ s p)
      (z.air.fly₂ s p (z.vertical p (z.powMat p e) * z.atPrime p A)) f)
    {o} {u v : (b.paper.Y₂ s p).El o} (w : u.pair v ∈ₕ b.paper.shadow s p x y A) :
    f u = b.paper.ver₂ s p (b.paper.powMat p e) v := by
  have x' : b.paper.Wide (x+b.paper.floorWide) := by trop
  have y' : b.paper.Wide (y+b.paper.floorWide+|b.paper.fare p e|) := by trop
  have i := hx.pass x'.width (by trop)
  have j : b.paper.Pass y _ (b.paper.powMat p e) :=
    ⟨hy,y'.width,b.paper.ok_powMat ..,by trop⟩
  have c := ((b.paper.cheapB_vert _).mpr j.cheap).mul ha
  have a : Sends (b.ry₂ s p) (b.ry₂ s p)
      (z.air.fly₂ s p (z.atPrime p (z.vert (z.powMat p e) * (show z.branch.El from A)))) f := by
    rw [z.atPrime_mul]
    exact h
  have one : b.paper.ver₂ s p 1 = Hom.id _ := (b.sends_ver₂ hs hp z.ok_one).self (z.double_one hs hp)
  have sh := b.paper.shadow_push hs i j ha hp w
  rw [one,Hom.id_apply] at sh
  have g : z.FliesB s p .canon .canon (z.vert (z.powMat p e) * (show z.branch.El from A)) := by
    rw [Plates.FliesB,z.atPrime_mul]
    exact k.flies
  exact Hom.pair_mem_graph.mp (b.clear_shadow hs x' y' c hp g a sh)

include hq hm hn g

theorem emits :
    b.paper.emit s p q x y m n (b.paper.MM s x y A) ≤
      (b.paper.brY s p m n A).graph := by
  rw [Plates.emit,Hom.image_le]
  intro _ w u
  rw [Hom.mem_preimage,Hom.prod_apply] at u ⊢
  rw [Hom.pair_mem_graph]
  obtain ⟨e,he,k⟩ := b.raise hs hp hm hn g
  obtain ⟨f,h⟩ := b.sends_air hs hp k
  have hv := hn.twist he
  have i := b.paper.flies_twist s p n e
  have l := b.paper.pour_ver hs hp hq hn hv (b.paper.ok_powMat p e) i
  have r := b.pour_air hs hp k h hq hm hv (b.paper.flies_mul i g)
  obtain ⟨a,c,d⟩ := l.lift w.snd
  obtain ⟨a',c',d'⟩ := r.lift w.fst
  have eq : a' = a :=
    Sub.inc_injective _ <| c'.trans ((b.muted hs hp hx hy ha he k h u).trans c.symm)
  subst a'
  apply (b.paper.verY_twist hs hp hn hv).1
  rw [← d,d',← Hom.comp_apply, Plates.verY, Plates.brY,
    ← b.paper.fly_mul hs hp hm hn hv i g]
  rfl

omit hs hp hq hx hy hm hn ha g in
instance masks : MaskPage b.paper where
  emit_MM := b.emits

end Span

end OAI.NumberTheory.RankCircuits.Square
