module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.GlimpseRes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.GlintFlank

/-! # Passing white coordinates through a sash -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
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


namespace Sash
open LegTwist
variable {f : S.slot x ps ⟶ S.slot y ps} {g : T.slot x' qs ⟶ T.slot y' qs}
variable {F : S.slot x rs ⟶ S.slot y rs} {G : T.slot x' us ⟶ T.slot y' us}
variable (r : Sash e a b l m)

private lemma compare_nat
    (rx : QSlot.Regular (S.X x) ps) (ry : QSlot.Regular (S.X y) rs)
    (h : S.Restr rs ps) (rf : S.res x h ≫ f = F ≫ S.res y h)
    (test : ∀ v u, (projPt rs v).ap F = projPt rs u →
      projPt qs (r.Y u) = (projPt qs (r.X v)).ap g)
    (v) :
    (l v).ap g = m (v.ap f) := by
  refine Eq.symm (Pt.eq_of_le ?_ (by rw [r.dm, Pt.deg_ap, Pt.deg_ap, r.dl]))
  rw [← Sat.pt_ofNat, ← Sat.pt_ofNat]
  refine r.compare (by rw [map_zero]) rx ry (Sat.ofNat F) ?_ v
  intro v u eq
  rw [Sat.pt_ofNat] at eq
  rw [Sat.pt_ofNat, Sat.pt_ofNat]
  exact ⟨by rw [← projPt_res h v, ← Pt.ap_comp, rf, Pt.ap_comp, eq, projPt_res],
    (test v u eq).le⟩

variable [DecidableEq D] [Fintype D]
variable {i : I} {hs : S.Moored rs i} {ht : T.Moored us (e i)}

private lemma compare_glint
    (rp : QSlot.Regular (S.X 1) rs) (rq : QSlot.Regular (T.X 1) us)
    (cuts : us = rs.map (TMap.ofHom (extendHom e)).cut)
    {A z} (hf : Glint F r.hx r.hy hs A z)
    (hg : Glint G r.hx' r.hy' ht (flank a b (A.map (turnA r.low))) (turnA r.low z))
    {v u} (eq : (projPt rs v).ap F = projPt rs u) (j') :
    ((T.η y' us _ r.hy' j').pt (projPt us (r.Y u))).ap (lam ht 1 (turnA r.low z)) =
    ((T.η y' us _ r.hy' j').pt ((projPt us (r.X v)).ap G)).ap (lam ht 1 (turnA r.low z)) := by
  obtain ⟨⟨j,c⟩,rfl⟩ := b.symm.surjective j'
  obtain ⟨H,h,hx,hy⟩ := r.tap rp rq cuts c
  have act z w : H (w.ap (lam hs 1 z)) = (H w).ap (lam ht 1 (turnA r.low z)) :=
    h.act i z hs ht w
  rw [hg.pt, ← hy u j, ← act, ← eq, hf.pt, flank_sum a b _
    (fun v z => (T.η x' us _ r.hx' v).append (lam ht 1 z)) (fun _ => by rw [map_zero, Sat.append_zero])]
  refine h.add.map_sum _ _ _ _ _ (r.tap_deg h hy j v) (fun j _ => ?_)
  rw [Sat.pt_append, Sat.pt_append, act, hx v j, Matrix.map_apply]

omit [R.World] [Finite I] [Finite J] [LinearOrder I] [LinearOrder J] in
private lemma cuts_oculus (d) :
    T.oculus (e i) d = (S.oculus i d).map (TMap.ofHom (extendHom e)).cut := by
  have h : (TMap.ofHom (extendHom e)).cut (S.net.c i) = T.net.c (e i) :=
    Subtype.ext (S.carry_net T.B e i)
  rw [oculus, oculus, List.map_cons, map_nsmul, h]
  rfl

lemma compare_tint (rx : QSlot.Regular (S.X x) ps)
    (hs : S.Moored ps i) (ht : T.Moored qs (e i))
    {M M'} (hf : S.Tints i f M) (hg : T.Tints (e i) g M')
    (h : Fans r.low i (e i) a b M M') (v) :
    (l v).ap g = m (v.ap f) := by
  obtain ⟨k,hk⟩ := (T.basis y')⁻¹.clear
  obtain ⟨d,ds,dt⟩ := (hs.eventually.and ht.eventually).exists
  obtain ⟨n,⟨A,ha,u⟩,B,hb,w⟩ := ((hf.glimpse r.hx r.hy).and (hg.glimpse r.hx' r.hy')).exists
  cases (h n A ha).unique hb
  let L := d + (n + (r.k'+k) (e i))
  have le : d ≤ L := le_self_add
  have s := (ds.mono le).oculus
  have t := ((T.flood_oculus (e i) d).mono le).oculus
  obtain ⟨F,fres,hF⟩ := u L s
  obtain ⟨G,gres,hG⟩ := w L (t.trans dt.oculus)
  refine r.compare_nat rx (S.regular_oculus _ _ _) s fres ?_ v
  intro v u eq
  rw [← projPt_res (t.trans dt.oculus), ← projPt_res (t.trans dt.oculus) (r.X v),
    ← Pt.ap_comp _ g, gres, ← res_comp _ y' t dt.oculus, Pt.ap_comp, Pt.ap_comp, Pt.ap_comp]
  refine congrArg (Pt.ap _) (blink r.hy' hk (n:=n) rfl t ?_ ?_)
  · have ed : v.deg = u.deg := without_expected_type congrArg Pt.deg eq
    change (r.Y u).deg = (r.X v).deg
    rw [r.dY,r.dX,ed]
  · have ez : T.per.z^n = turnA r.low (S.per.z^n) := by rw [map_pow, turn_z]
    rw [ez] at hG ⊢
    exact r.compare_glint (S.regular_oculus _ _ _) (T.regular_oculus _ _ _)
      (cuts_oculus L) hF hG eq

end Sash
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
