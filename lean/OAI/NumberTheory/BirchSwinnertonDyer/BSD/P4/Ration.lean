module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpinControl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.BufferCtrl

/-!
# Admission scales

A fee can certify an entire monotone relation: it suffices that for each
admitted pair some (globally admitted) fee bound the cost there. Useful
when wanting sharp guard prices, with signs, even though the move can
already be constructed with a single fee.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2

/-- Schedule of placewise output poles, with default fee. -/
structure Ration where
  pole : Place ℚ → ℝ → ℝ → Prop
  mono : ∀ {v x y x' y'}, pole v x y → x' ≤ x → y ≤ y' → pole v x' y'
  fee : Wide.Fee (Place ℚ)
  spec : ∀ v x, pole v x (fee v x)

namespace Ration

variable {r : Ration} {a b : Wide.Pole (Place ℚ)}

abbrev depth (r : Ration) v k l := r.pole v (-k) (-l)

abbrev Pay (r : Ration) (a b : Wide.Pole (Place ℚ)) :=
  ∀ v, r.pole v (a v) (b v)

abbrev Admits (r : Ration) (f : Wide.Fee (Place ℚ)) :=
  ∀ v x, r.pole v x (f v x)

lemma Pay.weaken {a' b'} (h : r.Pay a b) (x : a' ≤ a) (y : b ≤ b') :
    r.Pay a' b' :=
  fun v => r.mono (h v) (x v) (y v)

lemma Pay.dip (h : r.Pay a b) {f} (hf : r.Admits f) :
    r.Admits (f.dip a b) := by
  intro v x
  rcases f.dip_cases a b v x with e|⟨l,e⟩ <;> rw [e]
  · exact hf v x
  · exact r.mono (h v) l le_rfl

lemma Pay.exists_fee (h : r.Pay a b) : ∃ f, r.Admits f ∧ f.pay a ≤ b :=
  ⟨_, h.dip r.spec, Wide.Fee.dip_pay _ _ _⟩

lemma Admits.pay {f} (hf : r.Admits f) (h : f.pay a ≤ b) :
    r.Pay a b :=
  fun v => r.mono (hf v _) le_rfl (h v)

lemma pay (h : r.fee.pay a ≤ b) : r.Pay a b :=
  Admits.pay r.spec h

/-- Default rooted fee covers the sharp guard relation. -/
abbrev switch (X Y : Ribbon) : Ration where
  pole v x y := X.star.Buys Y.star v x (y - X.charge Y v)
  mono h hx hy := h.mono hx (sub_le_sub_right hy _)
  fee := X.switchFee Y
  spec _ _ := P3.Stars.Aster.pays_shift ..

abbrev simple (f : Wide.Fee (Place ℚ)) : Ration where
  pole v x y := f v x ≤ y
  mono h hx hy := ((f _).mono hx).trans (h.trans hy)
  fee := f
  spec _ _ := le_rfl

lemma simple_depth (f : Wide.Fee (Place ℚ)) (v k l) :
    (simple f).depth v k l ↔ l ≤ (f v).edge k :=
  by simpa using! (neg_le_neg_iff (a := -(f v (-k))) (b := l))

lemma simple_pay (f : Wide.Fee (Place ℚ)) (a b) :
    (simple f).Pay a b ↔ f.pay a ≤ b :=
  .rfl

abbrev reset (X Y : Ribbon) (v) := simple (X.resetShift Y v)

abbrev free := simple 1

lemma free_depth (v k l) : free.depth v k l ↔ l ≤ k :=
  neg_le_neg_iff

lemma free_pay (a b) : free.Pay a b ↔ a ≤ b := .rfl

end Ration

namespace WX

variable {C : Context} (W : WX C)

abbrev Pays (r : W.α → Ration) (a b : W.Cap) := ∀ i, (r i).Pay (a i) (b i)
abbrev DepthPay (r : W.α → Ration) (v : W.Plc) (k l : W.Depth) :=
  ∀ i, (r i).depth (v i) (k i) (l i)

/-- Payments can always be made within this window's budget. -/
def Funded (r : W.α → Ration) : Prop :=
  ∀ a : W.Cap, ∃ b : W.Cap, W.Pays r a b

lemma funded_free : W.Funded (fun _ => .free) :=
  fun a => ⟨a,fun _ => (Ration.free_pay ..).mpr le_rfl⟩

variable {W} {r : W.α → Ration}
variable {a b a' b' : W.Cap} {v : W.Plc} {k l : W.Depth}

lemma Pays.weaken (h : W.Pays r a b) (x : a' ≤ a) (y : b ≤ b') :
    W.Pays r a' b' :=
  fun i => (h i).weaken (x i) (y i)

lemma Pays.inf (h : W.Pays r a b) (g : W.Pays r a' b') :
    W.Pays r (a ⊓ a') (b ⊓ b') := by
  intro i u
  change (r i).pole u (_ ⊓ _) (min (b i u) (b' i u))
  rcases le_total (b i u) (b' i u) with z|z
  · rw [min_eq_left z]; exact (r i).mono (h i u) inf_le_left le_rfl
  · rw [min_eq_right z]; exact (r i).mono (g i u) inf_le_right le_rfl

lemma Pays.set (h : W.Pays r a b) (q : W.DepthPay r v k l) :
    W.Pays r (v.set a (-k)) (v.set b (-l)) := by
  classical
  intro i u
  rw [Places.set_apply,Places.set_apply,Finsupp.update_apply,Finsupp.update_apply]
  by_cases e : u = v i
  · subst u; simp only [↓reduceIte]; exact q i
  rw [ite_eq_right e,ite_eq_right e]
  exact h i u

lemma Pays.depth (h : W.Pays r a b) (ha : v.get a = -k) (hb : v.get b = -l) :
    W.DepthPay r v k l := by
  intro i
  change (r i).pole (v i) ((-k) i) ((-l) i)
  rw [← ha, ← hb]; exact h i _

lemma Funded.atDepth (g : W.Funded r) (a) (q : W.DepthPay r v k l)
    (ha : v.get a = -k) :
    ∃ b, W.Pays r a b ∧ v.get b = -l := by
  obtain ⟨b,h⟩ := g a
  refine ⟨_,?_,v.get_set b (-l)⟩
  have := h.set q
  rwa [← ha,v.set_get] at this

lemma DepthPay.caps (q : W.DepthPay r v k l) (g : W.Funded r) :
    ∃ a b, W.Pays r a b ∧ v.get a = -k ∧ v.get b = -l := by
  obtain ⟨_,h,e⟩ := g.atDepth (v.single (-k)) q (v.get_single _)
  exact ⟨_,_,h,v.get_single _,e⟩

lemma Pays.raise (h : W.Pays r a b) (g : W.Funded r) (v : W.Plc) (s t : W.Depth) :
    ∃ a' b', W.Pays r a' b' ∧ a ≤ a' ∧ b ≤ b' ∧
      v.get a' = v.get a ∧ v.get b' = v.get b ∧ s ≤ a'.deg ∧ t ≤ b'.deg := by
  have q := h.depth (v := v) (neg_neg _).symm (neg_neg _).symm
  obtain ⟨c,p,e⟩ := g.atDepth (v.spare.bump a s) q (by simp)
  exact ⟨_,c ⊔ v.spare.bump b t,p.weaken le_rfl le_sup_left,
    v.spare.le_bump _ _, (v.spare.le_bump _ _).trans le_sup_right,
    v.get_spare_bump _ _, by simp [e],
    v.spare.high_bump _ _, (v.spare.high_bump _ _).trans (Ctrl.deg_mono le_sup_right)⟩

lemma away_mark (ha : v.get a = -k) (l) :
    a - v.single (l - k) = v.set a (-l) := by
  simp only [Places.set_eq,ha,Places.single_sub,Places.single_neg]
  abel

lemma clamp_mark (v : W.Plc) (a : W.Cap) (t : W.Depth) :
    a - v.single (t ⊔ 0) = (a - v.single t) ⊓ a := by
  ext i u
  by_cases e : u = v i
  · subst u; simp [sub_sup]
  simp [e]

lemma Pays.clamp {t u} (h : W.Pays r a b)
    (k : W.Pays r (a - v.single t) (b - v.single u)) :
    W.Pays r (a - v.single (t ⊔ 0)) (b - v.single (u ⊔ 0)) := by
  rw [clamp_mark,clamp_mark]
  exact k.inf h

namespace Pose.Lays

variable {X Y : W.α → Ribbon} {p q : W.Pose}
variable (hx : p.Lays X) (hy : q.Lays Y)
include hx hy

lemma funded_switch (le : ∀ i, (X i).star ≤ (Y i).star) :
    W.Funded (fun i => .switch (X i) (Y i)) :=
  fun a => ⟨⟨_,hx.geo.switchFee_pay hy.geo le a.poleCtrl⟩,fun _ => Ration.pay le_rfl⟩

lemma funded_reset (v) :
    W.Funded (fun i => .reset (X i) (Y i) ((v : W.Plc) i)) := by
  have h := hx.geo.resetFee (b := fun i => (Y i).width) hx.ctrl.leaves_card.expLin v.ctrl hy.geo.widths
  exact fun a => ⟨a + v.single ⟨_,h⟩,fun _ _ => le_rfl⟩

end Pose.Lays
end WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
