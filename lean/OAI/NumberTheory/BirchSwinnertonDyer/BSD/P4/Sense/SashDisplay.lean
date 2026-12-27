module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SashMatrix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.LampAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.SatAdd
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Extend

/-!
# Passing ordinary coordinates through a sash

The basic test: the inducing operation displays one integer matrix on
the whole slot, and the corresponding operation on the second side
displays the matrix on its matching slot. Comparing via a tap,
we match the operations on ambient points.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 P3 Log SharedCat _root_.CategoryTheory CategoryTheory
open scoped Kronecker
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I J : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {S : Sense R p I} {T : Sense R p J}
variable {x y : Wrd I} {x' y' : Wrd J}
variable {ps rs : List (Cut (STw p I))} {qs us : List (Cut (STw p J))}
variable {e : I ↪ J} {D : Type}
variable {a : x'.ι ≃ x.ι × D} {b : y'.ι ≃ y.ι × D}
variable {l : Pt (S.slot x ps) → Pt (T.slot x' qs)}
variable {m : Pt (S.slot y ps) → Pt (T.slot y' qs)}


section
variable {k k' : I → ℕ} (hk : (S.basis x).Clears k)

lemma η_back (ps) (hk' : (S.basis x)⁻¹.Clears k') :
    ∑ i, (S.η x ps _ hk i).comp (((S.eta x).back k' hk' i).qslot ps) =
      (Sat.id (S.slot x ps)).relax (add_nonneg (S.net.cost k).2 (S.net.cost k').2) := by
  simp only [η, ← Sat.comp_qslot, ← Sat.sum_qslot, Patch.Splice.out_back, Sat.relax_qslot,
    Sat.id_qslot]

variable {v w : Pt (S.slot x ps)}

lemma le_shift_of_η (hk' : (S.basis x)⁻¹.Clears k')
    (hd : v.deg ≤ w.deg)
    (h : ∀ i, (S.η x ps _ hk i).pt v ≤ (S.η x ps _ hk i).pt w) :
    v ≤ ((Sat.id _).relax (add_nonneg (S.net.cost k).2 (S.net.cost k').2)).pt w := by
  refine (v.le_relax (add_nonneg (S.net.cost k).2 (S.net.cost k').2)).trans ?_
  rw [← η_back hk ps hk']
  refine Pt.sum_le _ _ hd (fun i _ => ?_)
  rw [Sat.pt_comp, Sat.pt_comp]
  exact Sat.pt_mono _ (h _)

lemma Bright.le_of_η (hb : S.Bright ps)
    (hd : v.deg ≤ w.deg)
    (h : ∀ i, (S.η x ps _ hk i).pt v ≤ (S.η x ps _ hk i).pt w) :
    v ≤ w := by
  obtain ⟨k',hk'⟩ := (S.basis x)⁻¹.clear
  exact Pt.le_of_reg (hb _ _ ((S.fog_cost k).add (S.fog_cost k'))) hd
    (le_shift_of_η hk hk' hd h) (w.le_relax _) le_rfl

lemma Display.η_le {N : Matrix y.ι x.ι ℤ} {d} {f : Sat (S.slot x ps) (S.slot y ps) d}
    (hf : S.Display f (N.castInt _)) (hb : S.Bright ps) (hd : 0 ≤ d)
    (hy : (S.basis y).Clears k)
    (j : y.ι) (v) :
    (∑ i, N j i • S.η x ps _ hk i).pt v ≤
      (S.η y ps _ hy j).pt (f.pt v) := by
  rw [← Sat.pt_comp, Display.eq (N:=N) hf hb hd hk hy j]
  exact Sat.pt_relax ..

end

namespace Sash

open LegTwist

variable [Fintype D] [DecidableEq D] (r : Sash e a b l m)
variable (rp : QSlot.Regular (S.X 1) rs) (rq : QSlot.Regular (T.X 1) us)
variable (cuts : us = rs.map (TMap.ofHom (extendHom e)).cut)
variable (hs : S.Bright rs) (ht : T.Bright us)
variable {d d'} {F : Sat (S.slot x rs) (S.slot y rs) d}
variable {G : Sat (T.slot x' us) (T.slot y' us) d'}
variable (N : Matrix y.ι x.ι ℤ)
variable (hf : S.Display F (N.castInt _))
variable (hg : T.Display G ((flank a b N).castInt _))
variable (fee : extendHom e d ≤ d')
variable {v u} (test : F.pt (projPt rs v) = projPt rs u)

include fee test in
omit [Fintype D] [DecidableEq D] in
lemma proj_fee (G : Sat (T.slot x' us) (T.slot y' us) d') :
    (projPt us (r.Y u)).deg ≤ (G.pt (projPt us (r.X v))).deg := by
  have eq : u.deg = v.deg + d := congrArg Pt.deg test.symm
  change (r.Y u).deg ≤ (r.X v).deg + d'
  rw [r.dY, r.dX, eq, r.add]
  gcongr

include rp rq cuts hs ht hf hg fee test

private lemma compare_display_nn (hd : 0 ≤ d) :
    projPt us (r.Y u) ≤ G.pt (projPt us (r.X v)) := by
  have hd' : 0 ≤ d' := (_root_.map_nonneg (extendHom e) hd).trans fee
  refine Bright.le_of_η r.hy' ht (r.proj_fee fee test G) (fun j' => ?_)
  obtain ⟨⟨j,c⟩,rfl⟩ := b.symm.surjective j'
  have h₁ := hf.η_le r.hx hs hd r.hy j (projPt rs v)
  have h₂ := hg.η_le r.hx' ht hd' r.hy' (b.symm (j,c)) (projPt us (r.X v))
  rw [test] at h₁
  rw [flank_sum a b N (fun i z => z • T.η x' us r.k' r.hx' i) (fun _ => zero_smul ..)] at h₂
  refine Pt.le_of_common ?_ h₂ (add_le_add_left (r.proj_fee fee test G) _)
  obtain ⟨H,htap,hx,hy⟩ := r.tap rp rq cuts c
  rw [← hy u j, ← htap.add.map_zsum (projPt rs v) (projPt us (r.X v))
    Finset.univ (N j) (S.η x rs _ r.hx) (fun i => T.η x' us _ r.hx' (a.symm (i,c)))
    (r.tap_deg htap hy j v) (fun i _ => hx v i)]
  exact htap.mono h₁

omit rp rq cuts hs ht hf hg fee test [Finite I] [Finite J] [LinearOrder I] [LinearOrder J] in
private lemma fog_extend {c : Cut (STw p I)} (hc : STw.Fog c) (e : I ↪ J) :
    STw.Fog ((TMap.ofHom (extendHom e)).cut c) := by
  induction hc with
  | zero => rw [map_zero]; exact .zero
  | pin i s =>
    refine (STw.Fog.pin (e i) s).smaller (Eq.le (Subtype.ext ?_))
    exact extend_unary ..
  | leg i s =>
    refine (STw.Fog.leg (e i) s).smaller (Eq.le (Subtype.ext ?_))
    exact extend_oneLeg ..
  | add _ _ ha hb => rw [map_add]; exact ha.add hb
  | smaller _ le ih => exact ih.smaller ((TMap.ofHom (extendHom e)).cut.monotone' le)

lemma compare_display :
    projPt us (r.Y u) ≤ G.pt (projPt us (r.X v)) := by
  obtain ⟨c,hc,hd⟩ := hf.lit
  let c' := (TMap.ofHom (extendHom e)).cut c
  have fee' : extendHom e (d+c.val) ≤ d'+c'.val := by
    rw [map_add]; exact add_le_add fee le_rfl
  have add : d ≤ d+c.val := le_add_of_nonneg_right c.2
  have add' : d' ≤ d'+c'.val := le_add_of_nonneg_right c'.2
  have ud : u.deg = v.deg + d := congrArg Pt.deg test.symm
  have tu : u.deg ≤ v.deg + (d+c.val) := by rw [ud]; exact add_le_add_right add _
  have test' : (F.relax add).pt (projPt rs v) = projPt rs (u.raise tu) := by
    refine Pt.eq_of_common (F.pt_relax add (projPt rs v)) ?_
      (Eq.refl (v.deg + (d+c.val)))
    rw [test]
    exact Pt.ap_mono _ (u.le_raise tu)
  refine Pt.le_of_reg (ht _ c' (fog_extend hc e)) (r.proj_fee fee test G) ?_
    (G.pt_relax add' _) ((add_assoc ..).symm.le)
  refine le_trans (Pt.ap_mono _ (r.mono (u.le_raise tu))) ?_
  exact r.compare_display_nn rp rq cuts hs ht N (hf.relax add) (hg.relax add') fee' test' hd

end Sash
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
