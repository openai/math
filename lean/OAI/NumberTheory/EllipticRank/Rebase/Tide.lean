module
public import OAI.NumberTheory.EllipticRank.Rebase.Ember
public import OAI.NumberTheory.EllipticRank.Rebase.Spout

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

variable {s p} (hs : z.Live s) (hp : z.Has p)
include hs hp

theorem raise {m n a} (hm : b.paper.Valid m) (hn : b.paper.Valid n)
    (h : z.Flies s p m n a) :
    ∃ e : ℕˢ, b.paper.Seat e ∧ z.Sky s p (z.vertical p (z.powMat p e) * a) :=
  ⟨_,b.paper.seat_liftBill hs hp hm hn,z.climb hs hp h⟩

theorem sends_air {a} (k : z.Sky s p a) :
    ∃ f, Sends (b.ry₂ s p) (b.ry₂ s p) (z.air.fly₂ s p a) f :=
  ⟨_,etch_spec (P := True)
    (h := fun _ => Preserves.between (b.fy₂ hs hp) (b.fy₂ hs hp) (k.keeps b.syncL) (k.keeps b.syncU))
    trivial⟩

theorem pour_air {a f} (k : z.Sky s p a)
    (i : Sends (b.ry₂ s p) (b.ry₂ s p) (z.air.fly₂ s p a) f)
    {q m n} (hq : b.paper.Seat q) (hm : b.paper.Valid m) (hn : b.paper.Valid n)
    (g : z.Flies s p m n a) :
    Mounts f (b.paper.fly s p m n a) (b.paper.pour s p q m) (b.paper.pour s p q n) :=
  (b.port hs hp hq hm).mount (b.port hs hp hq hn)
    i (b.sends_fly hs hp hm hn g)
    (z.breeze.pour_fly hs hp (b.seat hq) (b.valid hm) (b.valid hn) k.flies g)

variable {t} (ht : t ≤ s)
include ht

theorem coast (m) :
    (b.paper.edge s t p m).dim =
      z.B * (b.amount * z.G.res s.mu - b.amount * z.G.res t.mu) := by
  have surj := (b.sends_res₂ hs hp ht).surj (b.fy₂ hs hp) (b.fy₂ (hs.mono ht) hp)
    (b.syncU.res₂ hs hp ht)
  have w := b.double_free hs hp
  refine ((b.wraps hs hp 0 m).free_drip w (U := (b.paper.res₂ s t p).ker) ?_).dim
  rw [← top_inf_eq (b.paper.res₂ s t p).ker]
  refine Sub.Free.kernel w _ ?_
  rw [Hom.image_top,surj.range]
  exact b.double_free (hs.mono ht) hp

theorem edge_air {m n a} (hm : b.paper.Valid m) (hn : b.paper.Valid n)
    (h : z.Flies s p m n a) (k : z.Sky s p a) :
    (b.paper.fly s p m n a).image (b.paper.edge s t p m) ≤ b.paper.edge s t p n := by
  obtain ⟨f,i⟩ := b.sends_air hs hp k
  obtain ⟨g,j⟩ := b.sends_air (hs.mono ht) hp (z.sky_res hs hp k ht)
  apply (b.pour_air hs hp k i b.paper.zero_seat hm hn h).drip_le
  have r := b.sends_res₂ hs hp ht
  rw [Hom.image_le]
  intro _ x u
  rw [Hom.mem_preimage,Hom.mem_ker,← Hom.comp_apply,
    (r.comp i).eq (j.comp r) (z.breeze.fly₂_res hs hp ht k.flies),
    Hom.comp_apply,Hom.mem_ker.mp u, Hom.apply_zero]

theorem edge_all {m n a} (hm : b.paper.Valid m) (hn : b.paper.Valid n)
    (h : b.paper.Flies s p m n a) :
    (b.paper.fly s p m n a).image (b.paper.edge s t p m) ≤ b.paper.edge s t p n := by
  obtain ⟨e,w,k⟩ := b.raise hs hp hm hn h
  have hv := hn.twist w
  have f := b.paper.flies_twist s p n e
  have inj := (b.paper.verY_twist hs hp hn hv).1
  have i : (b.paper.verY s p n (n.twist e) (b.paper.powMat p e)).image (b.paper.edge s t p n) =
      b.paper.edge s t p (n.twist e) := by
    refine Sub.eq_of_le_of_dim_ge (b.edge_air hs hp ht hn hv f (z.sky_pow hs hp e)) ?_
    rw [inj.dim_image,b.coast hs hp ht,b.coast hs hp ht]
  rw [← inj.preimage_image (b.paper.edge s t p n),i,← Hom.image_le,
    ← Hom.image_comp, Plates.verY,← b.paper.fly_mul hs hp hm hn hv f h]
  exact b.edge_air hs hp ht hm hv (b.paper.flies_mul f h) k

omit hs hp ht in
instance tide : EdgePage b.paper where
  fly_edge_cleared hs ht hp hm hn h _ := b.edge_all hs hp ht hm hn h

end Span

end OAI.NumberTheory.RankCircuits.Square
