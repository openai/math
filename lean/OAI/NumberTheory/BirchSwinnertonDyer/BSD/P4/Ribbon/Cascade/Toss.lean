module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Activation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.SpinRemoval

/-!
# Throw: return after critical activation

Pay out of one spoke's critical cash to go backwards *weakly*,
by lowering its leaf width then removing it. The weak endomorphism
on the unactivated system is `roundTrip`. We collect elementary
properties, including threshold control and naturality in the other
critical leaves.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Cascade
open _root_.CategoryTheory CategoryTheory

abbrev Height := Wide.Pole (Place ℚ)
abbrev E (C : Context) (X : Ribbon) := (X.wide C).E
abbrev High (C : Context) (X : Ribbon) := (X.wide C).High
abbrev Low (C : Context) (X : Ribbon) := (X.wide C).Low

/-- Contextualized critical star. -/
structure Gem (C : Context) (X : Ribbon) : Prop where
  valid : X.Valid C
  crit : X.Critical

/-- Activation of critical spokes. -/
structure AddOn (C : Context) (X Y : Ribbon) : Prop where
  tgt : Gem C Y
  shape : ∃ s, X = Y.keep s

variable {C : Context} {X Y Z U V : Ribbon} {i j : ℝ} {a b : Height}

lemma Gem.passive (h : Gem C X) : X.Passive :=
  h.crit.passive h.valid

lemma Gem.keep (h : Gem C X) (s : Set ℝ) : Gem C (X.keep s) :=
  ⟨h.valid.keep _ h.passive,h.crit.keep _⟩

namespace AddOn
variable (p : AddOn C X Y)
include p

lemma src : Gem C X := by obtain ⟨_,rfl⟩ := p.shape; exact p.tgt.keep _

lemma restrict : X.Restrict Y := by obtain ⟨_,rfl⟩ := p.shape; exact .keep ..

lemma root : X.star.root = Y.star.root := p.restrict.root

lemma base : X.base = Y.base := by obtain ⟨_,rfl⟩ := p.shape; rfl

lemma spoke : X.star.spoke = Y.star.spoke := by obtain ⟨_,rfl⟩ := p.shape; rfl

lemma scale : X.scale = Y.scale := by obtain ⟨_,rfl⟩ := p.shape; rfl

lemma axes : X.axes C ⊆ Y.axes C := by obtain ⟨_,rfl⟩ := p.shape; exact Y.live_keep ..

lemma high (ha : High C Y a) : High C X a := by
  obtain ⟨_,rfl⟩ := p.shape
  exact (Y.ceil_keep_le ..).trans ha

lemma low (ha : Low C Y a) : Low C X a := by
  obtain ⟨_,rfl⟩ := p.shape
  exact le_trans ha (Y.floor_le_keep ..)

lemma trans (q : AddOn C Y Z) : AddOn C X Z := by
  obtain ⟨_,rfl⟩ := p.shape; obtain ⟨_,rfl⟩ := q.shape
  exact ⟨q.tgt,_,Z.keep_keep ..⟩

lemma link : Link C X Y := p.restrict.link p.src.valid p.tgt.valid

lemma fits : (res C X Y).Fits 1 := p.restrict.fits p.src.valid p.tgt.valid

def act (ha : High C Y a) : E C X a ⟶ E C Y a :=
  (res C X Y).onE (p.high ha) ha (p.fits.refl a)

lemma act_comp (q : AddOn C Y Z) (ha : High C Z a) :
    p.act (q.high ha) ≫ q.act ha = (p.trans q).act ha := by
  unfold act
  rw [Wide.Hom.onE_onE,Wide.Hom.congr_onE (p.link.comp q.link)]

lemma beam v : ((res C X Y).localMap v).StrictEq := by
  obtain ⟨_,rfl⟩ := p.shape
  exact p.tgt.valid.activation_eq _ (fun i hi _ => p.tgt.crit i hi) v

end AddOn

lemma Gem.to (h : Gem C X) (s) : AddOn C (X.keep s) X := ⟨h,s,rfl⟩

lemma Gem.mono (h : Gem C X) {s t : Set ℝ} (e : s ⊆ t) :
    AddOn C (X.keep s) (X.keep t) :=
  ⟨h.keep _,s,by rw [keep_keep, Set.inter_eq_self_of_subset_right e]⟩

/-- Single deletion shape. -/
structure Drop (C : Context) (X Y : Ribbon) (j : ℝ) : Prop where
  gem : Gem C X
  leaf : j ∈ X.leaves
  eq : Y = X.omitLeaf j

lemma Gem.drop (h : Gem C X) (hj : j ∈ X.leaves) :
    Drop C X (X.omitLeaf j) j :=
  ⟨h,hj,rfl⟩

lemma Gem.drop_keep (h : Gem C X) (hj : j ∈ X.leaves) {s t : Set ℝ}
    (hs : s = insert j t) (ht : j ∉ t) :
    Drop C (X.keep s) (X.keep t) j := by
  subst s
  refine ⟨h.keep _,by simpa using hj,?_⟩
  rw [omitLeaf,keep_keep]
  congr 1
  ext k; by_cases hk : k = j <;> simp [hk,ht]

lemma Drop.add (d : Drop C X Y j) : AddOn C Y X :=
  d.eq.symm ▸ d.gem.to _

-- Coin and shallow lowering


private lemma paid (w : Spoke) (z : ℝ) {v : Place ℚ} (hv : v.size ≤ 3) :
    3 * w.toll v z ≤ w.core z w.mass := by
  unfold Spoke.core Spoke.toll
  have h := w.price_mono (s' := w.pull z w.mass) (show v.size ≤ Place.three.size from hv)
    (show |z| ≤ _ by unfold Spoke.pull; linarith [w.mass_nonneg, abs_nonneg w.mass])
  split <;> linarith [w.nu_nonneg, (-w.seam).credit_nonneg z, w.price_nonneg v (abs_nonneg z)]

private theorem core_cash (w : Spoke) (z : ℝ) :
    w.cash z (w.mass - z) ≤ w.cash z w.mass + w.core z w.mass := by
  apply max_le
  · apply le_trans _ (add_le_add (w.core_le_cash ..) le_rfl)
    unfold Spoke.core
    have x := w.price_mono (v := .three) le_rfl (show w.pull z (w.mass - z) ≤
      w.pull z w.mass + w.pull z w.mass by
        unfold Spoke.pull
        linarith [abs_sub w.mass z,w.mass_nonneg,abs_nonneg w.mass])
    have y := w.price_nonneg .three (show 0 ≤ 0 from le_rfl)
    unfold Spoke.price P2.Seam.price at *
    linarith [w.nu_nonneg,(-w.seam).credit_nonneg z]
  rw [show w.mass - z - w.mass = -z by abel, Spoke.toll_neg, Spoke.cash_mass]
  exact add_le_add le_rfl (paid w z le_rfl)


section
variable (X : Ribbon) (j : ℝ)

abbrev initial :=
  (X.star.spoke j).core X.scale (X.star.spoke j).mass

abbrev final :=
  (X.star.spoke j).lock X.scale .three (X.star.spoke j).mass

def advance : Height := Finsupp.single .two (initial X j)

/-- The fee. -/
def coin : Height := advance X j + Finsupp.single .three (final X j)

lemma advance_nonneg : 0 ≤ advance X j :=
  Finsupp.single_nonneg.mpr (Spoke.core_nonneg ..)

lemma le_coin : advance X j ≤ coin X j :=
  le_add_of_nonneg_right (Finsupp.single_nonneg.mpr
    (Spoke.lock_nonneg _ _ _ (Spoke.mass_nonneg _)))

lemma coin_nonneg : 0 ≤ coin X j := (advance_nonneg X j).trans (le_coin _ _)

lemma coin_le : Wide.deg (coin X j) ≤ (X.star.spoke j).cash X.scale (X.width j) := by
  apply le_trans _ (Spoke.cash_mass_le ..)
  rw [Spoke.cash_mass,coin,advance,Wide.deg_add,Wide.deg_single,Wide.deg_single]
  exact add_le_add le_rfl <|
    le_add_of_nonneg_left (Spoke.price_nonneg _ _ (abs_nonneg _))

def dip (k : ℝ) := if k = j then X.width k - X.scale else X.width k

@[instance_reducible] def lower := X.reset .two (dip X j)

lemma width_lower : (lower X j).width j = X.width j - X.scale := by simp [lower,dip]

lemma lower_away {k} (hk : k ≠ j) : (lower X j).base k = X.base k :=
  X.reset_of_eq _ _ (ite_eq_right hk)

abbrev bill := Branch.direct X j .three

end


def toss (C : Context) (X Y : Ribbon) (j : ℝ) : X.wide C ⟶ Y.wide C :=
  res C X (lower X j) ≫ remove C (lower X j) Y (bill X j)

def roundTrip (C : Context) (X Y : Ribbon) (j : ℝ) : Y.wide C ⟶ Y.wide C :=
  res C Y X ≫ toss C X Y j

namespace Drop
variable (d : Drop C X Y j)
include d

lemma critical : X.width j = (X.star.spoke j).mass :=
  d.gem.crit _ d.leaf

lemma ne : j ≠ X.star.root := (X.mem_leaves.mp d.leaf).2

lemma away (k) (hk : k ∉ X.star.face) : dip X j k = X.width k :=
  ite_eq_right fun (e : k = j) => hk (e.symm ▸ (X.mem_leaves.mp d.leaf).1)

lemma valid : (lower X j).Valid C :=
  d.gem.valid.reset _ _ d.away

lemma axes : (lower X j).axes C = X.axes C :=
  live_reset _ _ _ d.away

lemma reset : Reset X (lower X j) .two :=
  ⟨rfl,rfl,fun k hk => (lower_away X j (fun (e : k = j) => hk (e.symm ▸ d.leaf))).symm,
    fun k => by simp [lower,base_reset]⟩

lemma back : Restrict (lower X j) X := by
  refine ⟨le_refl _,rfl,rfl,fun k => ?_⟩
  rw [lower,base_reset]
  refine add_le_of_nonpos_right (smul_nonpos_of_nonpos_of_nonneg ?_ (P2.Pole.atBase_nonneg _))
  unfold dip
  split <;> linarith [d.gem.valid.pos]

lemma gap : (bill X j).gap (lower X j) = X.scale := by
  simp [Branch.gap,width_lower,d.critical]

lemma fits : (bill X j).Fits (lower X j) Y := by
  have g := d.gap.symm ▸ d.gem.valid.pos
  rw [d.eq]
  have h := Branch.applies_direct d.valid d.leaf (sub_pos.mp g) .three
  exact ⟨h.toCover,h.valid,h.width,rfl,fun _ => lower_away X j, d.back.base j⟩

lemma pin : (bill X j).pin Y = (X.star.spoke j).mass := by
  rw [d.fits.pin d.add.src.valid,d.eq]
  exact d.critical

lemma cost : (bill X j).cost (lower X j) Y = final X j := by
  rw [Branch.cost, ite_eq_left d.add.root.symm,Branch.lock,d.gap,d.pin]

lemma lowerHigh (ha : High C X a) : High C (lower X j) (a + advance X j) := by
  change X.ceil _ ≤ _ at ha
  rw [High,wide_high, Wide.deg_add, advance, Wide.deg_single]
  apply le_trans _ (add_le_add ha le_rfl)
  rw [ceil,lower,star_reset,width_reset,margin_reset,ceil,sub_add_eq_add_sub, add_assoc,
    (show dip X j X.star.root = _ from ite_eq_right d.ne.symm),buffer_reset,buffer]
  gcongr
  rw [← Finset.add_sum_erase _ _ d.leaf, ← Finset.add_sum_erase _ _ d.leaf, add_right_comm _ _ (initial X j)]
  apply add_le_add
  · simpa [dip,d.critical] using core_cash (X.star.spoke j) X.scale
  · exact Finset.sum_le_sum fun k hk => by rw [dip, ite_eq_right (Finset.ne_of_mem_erase hk)]


lemma move : Link C X (lower X j) := d.reset.link d.gem.valid d.valid

lemma undo : Link C (lower X j) X := d.back.link d.valid d.gem.valid

lemma advanceFits : (res C X (lower X j)).Fits (.shift (advance X j)) := by
  apply (d.reset.fits d.gem.valid d.valid).mono
  rw [resetShift,Wide.Fee.shift_le_shift,advance,Finsupp.single_le_single,
    resetFee,lower,width_reset,Finset.sum_eq_single_of_mem j d.leaf]
  · have f := paid (X.star.spoke j) X.scale (v := .two) (by simp)
    rw [dip, ite_eq_left rfl,sub_right_comm,sub_self,zero_sub,min_eq_left
      (neg_nonpos.mpr d.gem.valid.pos.le),Spoke.toll_neg,initial]
    linarith [(X.star.spoke j).toll_nonneg .two X.scale]
  · intro k _ ne; simp [dip,ne]

lemma endFits : (remove C (lower X j) Y (bill X j)).Fits
    (.shift (Finsupp.single .three (final X j))) := by
  have e := d.fits.remove d.valid d.add.src.valid
  rw [Branch.fee,d.cost] at e
  exact e

lemma tossFits : (toss C X Y j).Fits (.shift (coin X j)) := by
  rw [coin,add_comm,Wide.Fee.shift_add]
  exact d.advanceFits.comp d.endFits

lemma roundFits : (roundTrip C X Y j).Fits (.shift (coin X j)) := by
  simpa only [mul_one] using! d.add.fits.comp d.tossFits


lemma toss_comm (d' : Drop C U V j)
    (p : AddOn C U X) (q : AddOn C V Y) :
    toss C U V j ≫ res C V Y = res C U X ≫ toss C X Y j := by
  obtain ⟨s,rfl⟩ := p.shape
  have f : Restrict (lower (X.keep s) j) (lower X j) :=
    ⟨p.restrict.star,rfl,rfl,le_refl _⟩
  have r : (bill X j).Ride C (lower (X.keep s) j) V (lower X j) Y :=
    ⟨d'.fits.run d'.valid q.src.valid,d.fits.run d.valid q.tgt.valid,
      rfl,congrFun q.base _⟩
  unfold toss
  rw [Category.assoc]
  change (_ ≫ remove C _ V (bill X j) ≫ _) = _
  rw [r.restrict f q.restrict,← Category.assoc,d'.move.comm
    (f.link d'.valid d.valid) p.link d.move,Category.assoc]

lemma round_comm (d' : Drop C U V j)
    (p : AddOn C U X) (q : AddOn C V Y) :
    roundTrip C U V j ≫ res C V Y = res C V Y ≫ roundTrip C X Y j := by
  unfold roundTrip
  rw [Category.assoc,d.toss_comm d' p q,← Category.assoc,
    d'.add.link.comm p.link q.link d.add.link,Category.assoc]

end Drop


/-- One anchored return. -/
structure Shot (C : Context) (X Y : Ribbon) (j : ℝ) (a b : Height) : Prop
    extends Drop C X Y j where
  high : High C X a
  pay : a + coin X j = b

lemma square {R S T Z : Ribbon} {a b c d : Height}
    {f : R.wide C ⟶ S.wide C} {g : S.wide C ⟶ T.wide C}
    {f' : R.wide C ⟶ Z.wide C} {g' : Z.wide C ⟶ T.wide C}
    {ha : High C R a} {hb : High C S b} {hc : High C T c} {hd : High C Z d}
    {hf : f.Allows a b} {hg : g.Allows b c} {hf' : f'.Allows a d} {hg' : g'.Allows d c}
    (e : f ≫ g = f' ≫ g') :
    f.onE ha hb hf ≫ g.onE hb hc hg =
      f'.onE ha hd hf' ≫ g'.onE hd hc hg' := by
  rw [Wide.Hom.onE_onE,Wide.Hom.onE_onE,Wide.Hom.congr_onE e]

namespace Shot
variable (s : Shot C X Y j a b)

include s

lemma start : High C Y a := s.add.high s.high

-- Include return argument for dot notation, as for the other Shot facts.
lemma advance_le : a ≤ a + advance X j := by
  have carry : advance X j = advance Y j := by
    simp only [advance, initial, congrFun s.add.spoke j, s.add.scale]
  rw [carry]
  exact le_add_of_nonneg_right (advance_nonneg Y j)

lemma le : a ≤ b := s.pay ▸ le_add_of_nonneg_right (coin_nonneg _ _)

lemma high' : High C X (a + advance X j) := s.high.mono s.advance_le

lemma stop : High C Y b := s.start.mono s.le

lemma half : High C (lower X j) (a + advance X j) := s.lowerHigh s.high

lemma last : (a + advance X j) + Finsupp.single (bill X j).place
    ((bill X j).cost (lower X j) Y) ≤ b := by
  rw [s.cost,add_assoc]
  exact s.pay.le

lemma roundAllows : (roundTrip C X Y j).Allows a b :=
  s.roundFits.allows (by simpa using s.pay.le)

def run : E C Y a ⟶ E C Y b :=
  (roundTrip C X Y j).onE s.start s.stop s.roundAllows

def down : E C Y a ⟶ E C (lower X j) (a + advance X j) :=
  s.add.act s.high ≫ (res C _ _).onE s.high s.half (s.advanceFits.allows (by simp))

def up : E C (lower X j) (a + advance X j) ⟶ E C X (a + advance X j) :=
  (res C _ _).onE s.half s.high' ((s.back.fits s.valid s.gem.valid).refl _)


lemma down_up :
    s.down ≫ s.up = s.add.act s.high ≫ (X.wide C).inc s.high s.advance_le := by
  rw [down,up,Category.assoc,Wide.Hom.onE_onE,Wide.Hom.congr_onE (s.move.cancel s.undo)]
  rw [Wide.Hom.onE_id _ _ s.advance_le]

lemma lastAllows :
    (remove C (lower X j) Y (bill X j)).Allows (a + advance X j) b :=
  (s.fits.remove s.valid s.add.src.valid).allows (by simpa [Branch.fee] using s.last)

lemma down_remove : s.down ≫
    (remove C (lower X j) Y (bill X j)).onE s.half s.stop s.lastAllows = s.run := by
  rw [down,AddOn.act,Category.assoc,Wide.Hom.onE_onE,Wide.Hom.onE_onE]
  rfl

lemma run_comm (t : Shot C U V j a b)
    (p : AddOn C U X) (q : AddOn C V Y) :
    q.act s.start ≫ s.run = t.run ≫ q.act s.stop := by
  unfold AddOn.act run
  exact square (s.round_comm t.toDrop p q).symm

end Shot

/-- Return with exactly two leaves (hence exactly one leaf retained). -/
structure PairShot (C : Context) (X Y Z : Ribbon) (i j : ℝ) (a b : Height) : Prop
    extends Shot C X Y j a b where
  first : Drop C Y Z i
  only : Y.leaves = {i}

namespace PairShot
variable (s : PairShot C X Y Z i j a b)

def entry : E C Z a ⟶ E C Y a := s.first.add.act s.start

def exit : E C Z b ⟶ E C Y b := s.first.add.act s.stop


include s

lemma diff : i ≠ j := by
  have h := s.first.leaf
  rw [s.eq] at h; simpa using ((X.leaf_keep _).mp ((X.omitLeaf j).mem_leaves.mp h)).2

lemma leaves : X.leaves = {i,j} := by
  have h := s.fits.leaves
  change X.leaves = insert j Y.leaves at h
  rw [h,s.only,Finset.pair_comm]

lemma empty : Z.leaves = ∅ := by
  rw [s.first.eq]
  ext k
  simp only [omitLeaf,mem_leaves,leaf_keep, _root_.Set.mem_ofPred_eq, Finset.notMem_empty]
  rw [← Y.mem_leaves,s.only]; simp

lemma small : Shot C (X.omitLeaf i) Z j a b where
  gem := s.gem.keep _
  leaf := by simpa [Ne.symm s.diff] using s.leaf
  eq := by rw [s.first.eq,s.eq]; simp [keep_keep, Set.inter_comm]
  high := (s.gem.to _).high s.high
  pay := s.pay

lemma forward : ∃ g, s.entry ≫ s.run = g ≫ s.exit :=
  ⟨_,s.run_comm s.small (s.gem.to _) s.first.add⟩

/-- Equation for recovery after the return, modulo the rectangle. -/
def Reclaim (f : E C Y b ⟶ E C Y a) : Prop :=
  s.exit ≫ f = 0 ∧ ∃ z, s.run ≫ f - 𝟙 _ = z ≫ s.entry

end PairShot

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Cascade
