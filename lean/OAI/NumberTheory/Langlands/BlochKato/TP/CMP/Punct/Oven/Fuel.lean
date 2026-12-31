module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Rail
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Deck
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.ReceiptAPI.Receipt
public import OAI.NumberTheory.Langlands.BlochKato.TP.Valid
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.ReceiptProof

/-!
# Oil supply
-/


set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

namespace Oven

open Studio

theorem regular {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  (F : Fabric R D) {a b : D}
    (h : F.Monic {b} a) (g : 0 ≤ b) : F.Reg {a,b} := by
  apply Fabric.reg_pair h.nonneg g
  intro d
  have t := (F.monic_iff h.nonneg _).mp h (d+b+a)
  rw [F.den_singleton g,F.den_singleton g,add_sub_cancel_right,
    add_sub_cancel_right,add_right_comm,add_sub_cancel_right,inf_comm] at t
  exact t

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [HasContact K]
  (F : Oven K) (R : Rates K) [R.Valid]

include R

public theorem fuel [HaveSpray] (w : F.F.Weft) (e : F.F.Elite) (r : Pixel.ReceiptAPI K) :
    F.Oil := by
  constructor
  · intro i j k p q u ij ik jk t
    have f := Secure.fork ij ik jk p.nn q.nn p.compact q.compact
    exact ⟨regular _ (w.monic f) f.right,
      w.triangle ij ik jk p.nn q.nn u.nn p.compact q.compact u.compact t⟩
  · intro i j p a b s t ij ha hb hs ht h g
    have x := drop_nonneg F.v ha
    have f : Secure (p.cut i j) (F.pin j a) :=
      Secure.seam_mark ij p.nn ((Pole.pin_nonneg _).mpr x) p.compact
    exact ⟨regular _ (w.monic f) f.right,w.guard f
      (r.spray ij p.nn p.boxed x (drop_nonneg _ hb) hs ht h g)⟩
  · intro i j p q ij m
    have d (z) : p z = 0 ∨ q z = 0 := by
      by_contra! h
      obtain ⟨x,y⟩ := PlacePt.place_surjective K (.id ℚ) F.v
      exact m x y z z rfl ((p.nonneg z).lt_of_ne (Ne.symm h.1)) ((q.nonneg z).lt_of_ne (Ne.symm h.2))
    have l := Pixel.print_profile _ p.nn p.boxed
    have u := Pixel.print_profile _ q.nn q.boxed
    have dry := l.dry u d
    obtain ⟨y,hy,h,c⟩ := Pixel.dry_gentle R l.gentle u.gentle dry
    have f := e.disjoint ij p.nn q.nn p.compact q.compact d
    refine ⟨y,⟨hy,?_⟩,regular _ f (q.cut_nonneg i j),
      e.guard (p.cut_nonneg i j) (q.cut_nonneg i j) f
        (Pixel.eligible_bill ij l u dry hy h)⟩
    intro z hz
    by_contra ne
    obtain ⟨x,hx,a,b,g,k,s⟩ := c z ne
    rw [PlacePt.mem_D,mul_smul,inv_smul_eq_iff] at s
    exact m x (hx.trans hz) a b s.symm g k
  · exact fun x => HaveSpray.rules x

end Oven
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
