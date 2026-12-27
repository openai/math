module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.Ctrl.Ticket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Buys
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pins
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Snip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Display
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PriceGuard
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Components

/-!
# Local edge credit from a pair rule

The charge-free slide cost is new-root pole minus old. First on
the single edge, then any further slot by descending along a
restriction. We need only regularity and guards.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
namespace BSD.P4.WX

open P2 SharedCat

variable {C : Context} (W : WX C)

def batch (a : W.Cap) : Cut (Ctrl W.b.u Pole) :=
  ⟨(a ⊔ 0).uniform,by
    rw [← Ctrl.uniform_zero,Ctrl.uniform_le_uniform]
    exact le_sup_right⟩

abbrev batchCut (i : W.I) (a : W.Cap) : Cut (OTb W.b W.I) :=
  unaryCut i (W.batch a)

@[simp] lemma leg_batchCut (i : W.I) (a : W.Cap) :
    LegTwist.plainCut (W.batchCut i a) = W.poleCut i a :=
  rfl

variable {W} {w : W.α → Spoke}
variable {i j : W.I} {a b : W.Cap}

lemma rule_pos (hw : Spoke.Ctrl W.b.u w) (ne : i ≠ j)
    (h : ∀ k v, (w k).Buys v (a k v) (b k v)) :
    FrameRule (seamCut i j hw.seamCut) (W.batchCut i a) (W.batchCut j b) :=
  .costPin ne fun k => (Seam.costPin_pole ..).mpr
    ⟨(W.batch a).property k, Pole.isPin_uniform _, Spoke.guardsBuys_pos (h k)⟩

lemma rule_neg (hw : Spoke.Ctrl W.b.u w) (ne : i ≠ j)
    (h : ∀ k v, (w k).Buys v (a k v) (b k v)) :
    FrameRule (seamCut i j hw.seamCut) (W.batchCut j (-b)) (W.batchCut i (-a)) := by
  rw [← seamCut_rev]
  exact .costPin ne.symm fun k => (Seam.costPin_pole ..).mpr
    ⟨(W.batch (-b)).property k, Pole.isPin_uniform _, Spoke.guardsBuys_neg (h k)⟩

open CategoryTheory Limits QSlot

variable {D : Type*} [Category* D] [Abelian D]
variable (W) in
def EdgeRules (F : W.T ⥤ D) : Prop :=
  ∀ ⦃p q g : Cut (OTb W.b W.I)⦄, FrameRule p q g →
    Regular F [LegTwist.plainCut p,LegTwist.plainCut q] ∧
    Killed (QSlot F [LegTwist.plainCut p,LegTwist.plainCut q]) (LegTwist.plainCut g)

namespace EdgeRules
variable {F : W.T ⥤ D} (hF : W.EdgeRules F)
include hF

lemma credit {p q g : Cut (OTb W.b W.I)} (h : FrameRule p q g) :
    Sat.Credit (QSlot F [LegTwist.plainCut p])
      ((LegTwist.plainCut g).val - (LegTwist.plainCut q).val) :=
  .of_pair (hF h).1 (hF h).2

lemma credit_edge (hw : Spoke.Ctrl W.b.u w) (ne : i ≠ j)
    (h : ∀ k v, (w k).Buys v (a k v) (b k v)) :
    Sat.Credit (QSlot F [LegTwist.plainCut (seamCut i j hw.seamCut)])
      (W.pole j b - W.pole i a) := by
  have t := (hF.credit (rule_pos hw ne h)).add (hF.credit (rule_neg hw ne h))
  simp only [leg_batchCut,coe_poleCut] at t
  rw [← pole_pos_sub_neg W j b,← pole_pos_sub_neg W i a,sub_sub_sub_comm]
  rwa [sub_sub_eq_add_sub,add_sub_assoc]

lemma credit_gate (hw : Spoke.Ctrl W.b.u w)
    (same : i = j → a ≤ b)
    (move : i ≠ j → ∀ k v, (w k).Buys v (a k v) (b k v)) :
    Sat.Credit (QSlot F ((hw.gate i j).cuts (.leg W.b W.I)))
      (W.pole j b - W.pole i a) := by
  by_cases eq : i = j
  · subst j; exact .nonneg _ (sub_nonneg.mpr ((W.pole_le ..).mpr (same rfl)))
  rw [hw.gate_move eq]
  exact hF.credit_edge hw eq (move eq)

lemma slides_gate (hw : Spoke.Ctrl W.b.u w)
    (same : i = j → a ≤ b)
    (move : i ≠ j → ∀ k v, (w k).Buys v (a k v) (b k v)) :
    Sat.Slides (QSlot F ((hw.gate i j).cuts (.leg W.b W.I)))
      (W.pole j b - W.pole i a) (W.denom i j a b) :=
  (hF.credit_gate hw same move).slides (by rw [W.denom_balance]; exact (W.denom ..).property)

end EdgeRules
end BSD.P4.WX
end

/-!
# Slides by geometry of layout

Bank a cost: denominator chosen among active pins.
The proofs need only edge guards.
-/

@[expose] public noncomputable section

namespace BSD.P4

open P2 SharedCat P3.Stars

namespace Ribbon

/-- Sharp cap payment. -/
def Pays (X Y : Ribbon) (a b : Wide.Pole (Place ℚ)) : Prop :=
  ∀ v, X.star.Buys Y.star v (a v) (b v - X.charge Y v)

variable {X Y : Ribbon} {a b a' b' : Wide.Pole (Place ℚ)}

lemma Pays.mono (h : X.Pays Y a b) (hx : a' ≤ a) (hy : b ≤ b') :
    X.Pays Y a' b' :=
  fun v => (h v).mono (hx v) (sub_le_sub_right (hy v) _)

lemma pays_same (e : X.star.root = Y.star.root) : X.Pays Y a b ↔ a ≤ b := by
  simp only [Pays,Aster.buys_same e,charge_same e,Finsupp.coe_zero,Pi.zero_apply,sub_zero]
  rfl

lemma Pays.of_pay {f} (hf : X.star.Pays Y.star (X.charge Y) f) (h : f.pay a ≤ b) :
    X.Pays Y a b :=
  fun v => (hf v _).mono le_rfl (sub_le_sub_right (h v) _)

lemma Pays.switch (h : (X.switchFee Y).pay a ≤ b) :
    X.Pays Y a b :=
  .of_pay (Aster.pays_shift _ _ _) h

end Ribbon

namespace NodePose

variable {I J : Type} (p : NodePose I)

def seats : Set I := insert p.root (p.leaves : Set I)
@[simp] lemma root_seats : p.root ∈ p.seats := .inl rfl

lemma seats_map (e : I ↪ J) : (p.map e).seats = e '' p.seats := by simp [seats,Set.image_insert_eq]

end NodePose

namespace WX

variable {C : Context} {W V : WX C}
variable {X Y : W.α → Ribbon} {p q : W.Pose}
variable {k : W.I} {a b : W.Cap}

lemma Pose.Fits.seats (hx : p.Fits X) (hy : q.Fits Y)
    (i : W.α) (le : (X i).star ≤ (Y i).star) :
    p.seats ⊆ q.seats :=
  fun _ h => (hy.mem_face i _).mp (le.1 ((hx.mem_face i _).mpr h))

open CategoryTheory QSlot

variable {D : Type*} [Category* D] [Abelian D]

namespace Pose.Lays

/-- Actual twist at a cap. -/
abbrev top (hx : p.Lays X) (a : W.Cap) : W.T := hx.twist + W.pole p.root a

@[simp] lemma top_zero (hx : p.Lays X) : hx.top 0 = hx.twist := by simp [top]

lemma top_step (hx : p.Lays X) (a : W.Cap) (s : W.Step V) :
    s.tm (hx.top a) = (hx.step s).top (s.ctrl a) := by
  rw [top, top, s.tm.add,s.tm_pole,hx.twist_step]
  rfl

/-- Can slide with active denominator. -/
def Bank (hy : q.Lays Y) (F : W.T ⥤ D) (d : W.T) : Prop :=
  ∃ r, W.Pins q.seats r ∧ Sat.Slides (QSlot F hy.box.ps) d r

variable {F : W.T ⥤ D}

namespace Bank
variable {hy : q.Lays Y} {d e : W.T}

lemma nonneg (h : 0 ≤ d) : hy.Bank F d :=
  ⟨_,.zero,.nonneg _ h _⟩

lemma mono (h : hy.Bank F d) (le : d ≤ e) : hy.Bank F e :=
  let ⟨_,hp,hs⟩ := h
  ⟨_,hp,hs.relax le⟩

lemma add (h : hy.Bank F d) (g : hy.Bank F e) : hy.Bank F (d+e) :=
  let ⟨_,hp,hs⟩ := h
  let ⟨_,hr,ht⟩ := g
  ⟨_,hp.add hr,hs.add ht⟩

lemma sum {ι : Type*} (s : Finset ι) {d : ι → W.T} (h : ∀ i ∈ s, hy.Bank F (d i)) :
    hy.Bank F (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .nonneg le_rfl
  | @insert i s ne ih =>
    rw [Finset.sum_insert ne]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

lemma credit (h : hy.Bank F d) (reg : ∀ r, W.Pins q.seats r → Reg (QSlot F hy.box.ps) r) :
    Sat.Credit (QSlot F hy.box.ps) d :=
  let ⟨_,hp,hs⟩ := h
  hs.credit (reg _ hp)

end Bank

variable (hy : q.Lays Y) (hF : W.EdgeRules F)
include hF

lemma leaf_slides (hk : k ∈ q.leaves)
    (pay : ∀ i v, ((Y i).star.spoke (W.k i k)).Buys v (a i v) (b i v)) :
    Sat.Slides (QSlot F hy.box.ps) (W.pole q.root b - W.pole k a) (W.denom k q.root a b) := by
  have ne := q.ne_root hk
  have hp : ∀ i v, ((Y i).edge (W.k i k)).Buys v (a i v) (b i v) := by
    intro i v
    rw [Ribbon.edge_of_mem _ ((hy.mem_leaves ..).mpr hk)]
    exact pay i v
  have hw := hy.geo.edge (fun i => W.k i k)
  have := hF.slides_gate hw (fun e => (ne e).elim) (fun _ => hp)
  rw [hw.gate_move ne] at this
  apply this.descend
  exact killed_of_subset _ (fun _ hz => (List.mem_singleton.mp hz).symm ▸ hy.cut_mem hk)

lemma leaf_bank (hk : k ∈ q.leaves)
    (pay : ∀ i v, ((Y i).star.spoke (W.k i k)).Buys v (a i v) (b i v)) :
    hy.Bank F (W.pole q.root b - W.pole k a) :=
  ⟨_,.denom (.inr hk) q.root_seats _ _,hy.leaf_slides hF hk pay⟩

lemma root_bank [Nonempty W.α] (hx : p.Lays X)
    (le : ∀ i, (X i).star ≤ (Y i).star)
    (pay : ∀ i v, (X i).star.Buys (Y i).star v (a i v) (b i v)) :
    hy.Bank F (W.pole q.root b - W.pole p.root a) := by
  by_cases eq : p.root = q.root
  · rw [eq]
    exact .nonneg (sub_nonneg.mpr ((W.pole_le ..).mpr fun i v =>
      (pay i v).same ((hx.root_eq_root i hy.toFits).mpr eq)))
  apply hy.leaf_bank hF (hx.root_leaf (Classical.ofNonempty : W.α) hy.toFits (le _) eq)
  intro i v
  rw [hx.root]
  exact (pay i v).move ((hx.root_eq_root i hy.toFits).not.mpr eq)

omit hF in
lemma switch_bank [Nonempty W.α] (hx : p.Lays X) (hy : q.Lays Y)
    (hF : W.EdgeRules F)
    (h : ∀ i, (X i).Switch (Y i))
    (pay : ∀ i, (X i).Pays (Y i) (a i) (b i)) :
    hy.Bank F (hy.top b - hx.top a - W.pole q.root (hx.ticket hy)) := by
  have hb : hy.Bank F (W.pole q.root (b - hx.ticket hy) - W.pole p.root a) := by
    apply hy.root_bank hF hx (fun i => (h i).star)
    intro i v
    simp only [Ctrl.sub_apply,hx.ticket_eq_charge i hy (h i).star]
    exact pay i v
  apply hb.mono
  rw [map_sub,top,top]
  have le := (hx.twist_le_iff hy.toSample).mpr fun i => (h i).base
  refine le_trans ?_ (sub_le_sub_right (sub_le_sub_right (add_le_add_left le _) _) _)
  exact le_of_eq (by abel)

end Pose.Lays
end WX
end BSD.P4
end

/-!
# Reset banking

A slide across the leaves, at the cost of reset fees.
-/

@[expose] public noncomputable section

namespace BSD.P4

open P2 SharedCat

namespace Spoke

lemma buys_toll (w : Spoke) (v s) : w.Buys v s (w.toll v (min (-s) 0)) := by
  rcases le_total 0 s with h|h
  · rw [min_eq_left (by simpa),w.toll_neg]
    exact (buys_pos h (w.toll_nonneg ..)).mpr (w.guards_toll v h)
  exact .below h (w.toll_nonneg ..)

end Spoke

namespace WX.Pose.Lays

variable {C : Context} {W : WX C}
variable {X Y : W.α → Ribbon} {p q : W.Pose}

section
variable (hx : p.Lays X) (hy : q.Lays Y) (k : W.I)

private def gap : W.Depth :=
  mass (hx.base k) - mass (hy.base k)

private lemma gap_apply (i) :
    hx.gap hy k i = (X i).width (W.k i k) - (Y i).width (W.k i k) := rfl

private def cost (v : W.Plc) : W.Depth :=
  ⟨_, (hy.geo.edge (fun i => W.k i k)).toll v.ctrl ((-(hx.gap hy k)) ⊓ 0).expLin⟩

private lemma cost_apply (v) (hk : k ∈ q.leaves) (i) :
    hx.cost hy k v i = ((Y i).star.spoke (W.k i k)).toll (v i)
      (min (-(hx.gap hy k i)) 0) := by
  rw [← Ribbon.edge_of_mem _ ((hy.mem_leaves ..).mpr hk)]; rfl

variable {v : W.Plc} (h : ∀ i, (X i).Reset (Y i) (v i))
include h

private lemma base_gap :
    (v.single (hx.gap hy k)).uniform = hx.base k - hy.base k :=
  Ctrl.ext (funext fun i => by
    simp [gap_apply]
    exact (eq_sub_iff_add_eq.mpr ((add_comm ..).trans ((h i).symm.shift _).symm)))

private lemma twist_gap :
    (∑ k ∈ q.leaves, W.pole k (v.single (hx.gap hy k))) = hx.twist - hy.twist := by
  rw [Sample.twist,Sample.twist,← map_sub]
  simp only [pole_apply,hx.base_gap hy _ h,LegTwist.unary_eq_plain,
    LegTwist.rectangle_eq_plain,← map_sum]
  congr 1
  rw [← Twist.sum_unary_eq]
  simp only [Pi.sub_apply]
  refine Finset.sum_subset (Finset.subset_univ q.leaves) ?_
  intro z _ hz
  have e : hy.base z = hx.base z :=
    Ctrl.ext (funext fun i => (h i).symm.fixed _ ((hy.mem_leaves ..).not.mpr hz))
  simp [e]

private lemma reset_cost (i) :
    (∑ k ∈ q.leaves, hx.cost hy k v i) = (X i).resetFee (v i) (Y i).width := by
  rw [Ribbon.resetFee,(h i).leaves, ← hy.leaves, Finset.sum_map,(h i).star]
  exact Finset.sum_congr rfl (fun z hz => by
    rw [hx.cost_apply hy z v hz,gap_apply,neg_sub])

end

open CategoryTheory
variable {D : Type*} [Category* D] [Abelian D] {F : W.T ⥤ D}

lemma reset_bank [Nonempty W.α] (hx : p.Lays X) (hy : q.Lays Y)
    (hF : W.EdgeRules F) {v : W.Plc}
    (h : ∀ i, (X i).Reset (Y i) (v i)) {a b : W.Cap}
    (pay : ∀ i, ((X i).resetShift (Y i) (v i)).pay (a i) ≤ b i) :
    hy.Bank F (hy.top b - hx.top a) := by
  have le : a + (∑ k ∈ q.leaves, v.single (hx.cost hy k v)) ≤ b := by
    intro i
    simp only [Ctrl.add_apply, Ctrl.sum_apply, Places.single_apply, ← Finsupp.single_finsetSum,
      hx.reset_cost hy h i]
    exact pay i
  have bank (k) (hk : k ∈ q.leaves) : hy.Bank F
      (W.pole q.root (v.single (hx.cost hy k v)) - W.pole k (v.single (hx.gap hy k))) := by
    apply hy.leaf_bank hF hk
    intro i u
    rw [Places.single_apply,Places.single_apply]
    by_cases e : u = v i
    · subst u
      rw [Finsupp.single_eq_same,Finsupp.single_eq_same,hx.cost_apply hy k v hk]
      exact Spoke.buys_toll ..
    simp [e]
  apply (Bank.sum _ bank).mono
  have er := (hx.toFits.of_star fun i => (h i).star).root_unique hy.toFits
  rw [Finset.sum_sub_distrib, ← map_sum,hx.twist_gap hy h,top,top,er]
  refine le_trans ?_ (sub_le_sub_right (add_le_add_right (map_rel (W.pole _) le) _) _)
  rw [map_add]
  exact le_of_eq (by abel)

end WX.Pose.Lays

end BSD.P4
end

end OAI.NumberTheory.BirchSwinnertonDyer
