module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FSeed.Tag.TagRelax
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormProto
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ExchangeSum
import OAI.NumberTheory.Langlands.Sb.Prod
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Biproducts and grids for tag degrees
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}


namespace FSeed.Tag

variable {D : Found U R} {c : UIClosed U R} {P Q S : D.gen.G}
  (x : Tag (D.F c) P) (y : Tag (D.F c) Q) (z : Tag (D.F c) S)

variable [U.CI] [∀ i, Coherent (R i)]

theorem d_add (p : Sb P) (q : Sb Q) : (x.add y).d (p.prod q) = x.d p + y.d q := by
  apply le_antisymm
  · let k : Chain x (x.add y) y := ⟨bip.inl,bip.snd,fun _ => bip.short_inl ..⟩
    have l : k.left = bip.inl := (D.F c).atMor_inl x.iso y.iso
    have r : k.right = bip.snd := (D.F c).atMor_snd x.iso y.iso
    refine (k.d_le _).trans ?_
    rw [l,r,Sb.push_snd_prod,Sb.prod,Mor.pull_inf, ← Mor.seq_pull, ← Mor.seq_pull]
    simp
  · obtain ⟨X,rfl,t⟩ := x.lower p
    obtain ⟨Y,rfl,u⟩ := y.lower q
    rw [← atCut_add]
    exact (x.add y).le (((EReal.continuousAt_add (.inl (x.ne _)) (.inr (y.ne _))).tendsto.comp
      (t.prodMk_nhds u)).congr' (.of_forall fun i => (Bundle.d_prod ..).symm))

theorem d_iso (e : IsoA x.src y.src) (p) :
    y.d ((x.arrow y e.hom).push p) = x.d p := by
  let f i := (c.sub.incl.seq (Ac.eval _ i)).seq (R i).obj
  let k : Chain x y (nil _) := ⟨e.hom,0,fun i => isoshort ((f i).iso e)⟩
  exact k.d_push p
theorem d_arrow (a : Mor x.src y.src) :
    x.d ⊤ ≤ (x.add y).d (x.arrow y a).graph := by
  obtain ⟨r,h,t⟩ := (x.add y).upper (fun i => (x.gen y a i).graph)
  rw [atCut_graph, atGen_gen] at h
  exact (le_of_tendsto_of_tendsto x.top.2 t (.of_forall fun i =>
    (Bundle.integral_iff_le_d_graph _ _ _).mp ⟨_,rfl⟩)).trans h

def total := (x.d ⊤).toReal

theorem coe_total : (x.total : EReal) = x.d ⊤ := EReal.coe_toReal (x.ne _) x.top.1

theorem tendsto_deg :
    Tendsto (fun i => (x.bd i).deg) U.f (𝓝 x.total) := by
  rw [← EReal.tendsto_coe, coe_total]
  exact x.top.2

omit [U.CI] [∀ i, Coherent (R i)] in
theorem tendsto_rk :
    Tendsto (fun i => (R i).rk (x.bd i).obj) U.f (𝓝 (D.gen.rank P)) := by
  simp_rw [← Bundle.rank_eq_rk]
  rw [← D.gen.rank_iso x.iso]
  exact D.rank x.fam

theorem total_mul : (x.mul y).total =
    D.gen.rank P * y.total + x.total * D.gen.rank Q :=
  tendsto_nhds_unique (x.mul y).tendsto_deg <|
    ((x.tendsto_rk.mul y.tendsto_deg).add (x.tendsto_deg.mul y.tendsto_rk)).congr'
      (.of_forall fun i => ((R i).deg_tensor (x.bd i).obj (y.bd i).obj).symm)

theorem Chain.d_range {x : Tag (D.F c) P} {y : Tag (D.F c) Q} {z : Tag (D.F c) S}
    (k : Chain x y z) : y.d k.left.range = x.total := by
  rw [coe_total, ← k.d_push]; simp

omit [U.CI] [∀ i, Coherent (R i)] in
private theorem Chain.rk_range {x : Tag (D.F c) P} {y : Tag (D.F c) Q} {z : Tag (D.F c) S}
    (k : Chain x y z) : rk k.left.range = D.gen.rank P :=
  (len _).rk_monic k.short.monic

theorem rect (p q) (hp : x.d p ≠ ⊥) (hq : y.d q ≠ ⊥) :
    (x.mul y).d (p.tensor q) = rk p * y.d q + x.d p * rk q := by
  obtain ⟨_,_,a,_,k,rfl⟩ := x.exists_chain hp
  obtain ⟨_,_,b,_,l,rfl⟩ := y.exists_chain hq
  rw [k.d_range,l.d_range,k.rk_range,l.rk_range, ← EReal.coe_mul, ← EReal.coe_mul,
    ← EReal.coe_add, ← total_mul, coe_total]
  have h := (k.after y).d_push ((⊤ : Sb _).tensor l.left.range)
  rw [Chain.left_after, Sb.push_tensor] at h
  simp only [Mor.push_top, Mor.aid_push] at h
  rw [h]
  have g := (l.before a).d_push ((⊤ : Sb _).tensor ⊤)
  rw [Chain.left_before, Sb.push_tensor, Mor.aid_push, Mor.push_top, Sb.top_tensor_top] at g
  exact g

/-- Through first-axis SES, split a rectangle along its width. -/
private theorem split_rect {W : D.gen.G} (t : Tag (D.F c) W)
    (k : Chain t x z) {p q} (hp : x.d p ≠ ⊥) (hq : y.d q ≠ ⊥)
    (h : k.left.range ≤ p) :
    (x.mul y).d (p.tensor q) =
      (x.mul y).d (k.left.range.tensor q) + (z.mul y).d ((k.right.push p).tensor q) := by

  have dp := k.d_pull (k.right.push p)
  rw [Mor.pull_push, ← k.short.exact.range, sup_eq_left.mpr h, ← t.coe_total,
    ← k.d_range] at dp
  have hn := EReal.add_ne_bot_iff.mp (dp ▸ hp)
  have dr : rk (k.right.push p) + rk k.left.range = rk p := by
    have e := (len _).sb_push_add k.right p
    rw [← k.short.exact.range, inf_eq_right.mpr h] at e
    exact e
  rw [rect _ _ _ _ hp hq, rect _ _ _ _ hn.1 hq, rect _ _ _ _ hn.2 hq, dp, ← dr,
    ← EReal.coe_toReal (x.ne _) hn.1, ← EReal.coe_toReal (z.ne _) hn.2,
    ← EReal.coe_toReal (y.ne _) hq]
  simp only [← EReal.coe_mul, ← EReal.coe_add]
  congr 1; ring

/-- Even only lower edge's first coordinate, upper edge's first coordinate and
lower edge's second coordinate finite suffice. -/
theorem strip (p p' : Sb P) (q q' : Sb Q) (hp : p ≤ p') (hq : q ≤ q')
    (fp : x.d p ≠ ⊥) (fp' : x.d p' ≠ ⊥) (fq : y.d q ≠ ⊥) :
    (x.mul y).d (p.tensor q' ⊔ p'.tensor q) + (x.mul y).d (p.tensor q) =
      (x.mul y).d (p.tensor q') + (x.mul y).d (p'.tensor q) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨_,_,a,b,k,e⟩ := x.exists_chain fp
    let s := p.tensor q' ⊔ p'.tensor q
    let K := k.after y
    have hr : K.left.range = (tRight Q).sub p := by
      rw [Chain.left_after, Mor.range_tensor, e]
      simp [Sb.tensor_top]
    have h : s ⊓ K.left.range = p.tensor q' := by
      rw [hr]
      apply le_antisymm
      · rw [Sb.tensor_eq_inf p q']
        refine le_inf inf_le_right (inf_le_left.trans <| sup_le ?_ ?_)
        · rw [Sb.tensor_eq_inf]; exact inf_le_right
        · rw [Sb.tensor_eq_inf]; exact inf_le_right.trans ((tLeft P).sub_mono hq)
      · refine le_inf le_sup_left ?_
        rw [Sb.tensor_eq_inf]; exact inf_le_left
    have d₁ := K.d_push (K.left.pull s)
    rw [Mor.push_pull, h] at d₁
    have d₂ : K.right.push s = (k.right.push p').tensor q := by
      have ker : k.right.push p = ⊥ := bot_unique ((k.right.gc ..).mpr <| by
        rw [← e,k.short.exact.range]; simp)

      unfold s K
      rw [Chain.right_after, Mor.push_sup, Sb.push_tensor, Sb.push_tensor, ker]
      simp
    refine (add_le_add_left (K.d_le s) _).trans ?_
    rw [← d₁,d₂,x.split_rect y b a k fp' fq (e.le.trans hp),e]
    exact le_of_eq (by ac_rfl)
  · refine ((x.mul y).super _ _).trans ?_
    have h : p.tensor q' ⊓ p'.tensor q = p.tensor q := by
      apply le_antisymm
      · rw [Sb.tensor_eq_inf, Sb.tensor_eq_inf, Sb.tensor_eq_inf]
        exact inf_le_inf inf_le_left inf_le_right
      · exact le_inf (Sb.tensor_mono le_rfl hq) (Sb.tensor_mono hp le_rfl)
    rw [h]

end FSeed.Tag

variable [U.CI] [∀ i, Coherent (R i)]

def Found.data (D : Found U R) (c : UIClosed U R) : FSeed.Data (D.F c) where
  d := FSeed.Tag.d
  d_ne_top x := FSeed.Tag.ne x
  d_bot x := FSeed.Tag.bot x
  d_top_ne_bot x := x.top.1
  d_super x := FSeed.Tag.super x
  d_plus x y := FSeed.Tag.d_add x y
  d_iso x y := FSeed.Tag.d_iso x y
  d_arrow x y := FSeed.Tag.d_arrow x y
  d_rect x y := FSeed.Tag.rect x y
  d_strip x y p p' q q' hp hq fp fp' fq _ := x.strip y p p' q q' hp hq fp fp' fq

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
