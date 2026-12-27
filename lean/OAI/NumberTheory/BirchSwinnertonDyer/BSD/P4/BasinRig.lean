module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinLane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.NominalCtrl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Awning
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Cells

/-! # Rigging parameters and smooth estimates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory BSD.Bound



open P3.Stars Wide Rope

variable {I J : Type} {u v : I → ℝ}

/-- Joint scale condition for ordinary and delay-sensitive estimates. -/
structure Sounder (u v : I → ℝ) : Prop where
  slow : Poly u v
  fast : ExpLin v u

namespace Sounder

lemma diagonal (u : I → ℝ) : Sounder u u :=
  ⟨.refl _, (Lin.refl _).expLin⟩

lemma log (u : I → ℝ) : Sounder u (ell ∘ u) :=
  ⟨(ExpLin.ell (Lin.refl _).expLin).poly, Lin.refl _⟩

lemma comp (s : Sounder u v) (r : J → I) : Sounder (u ∘ r) (v ∘ r) :=
  ⟨s.slow.comp r,s.fast.comp r⟩

variable (s : Sounder u v)
include s

lemma exp {x} (h : Poly u x) : ExpLin v x :=
  h.expLin_ell.mono s.fast.ell

lemma mod {x} (h : ExpLin v x) : Moderate u x :=
  h.moderate.mono s.slow

lemma poly {x} (h : Lin v x) : Poly u x :=
  h.poly.mono s.slow

lemma boost : ∃ w, Poly u w ∧ Poly w u ∧ Lin w v := by
  obtain ⟨w,t,b,d⟩ := ((boost_poly u).and ((boost_lin u).and s.slow.boost)).exists
  exact ⟨_,t,b.poly,d⟩

end Sounder


namespace Slice.Test.Control
variable {C : Context} {a b : I → C.Coast} (ha : Control u v a)
include ha

lemma rock_geo : Ribbon.Geo v (fun i => C.rock (a i)) :=
  ha.nominal_geo C

lemma rock_ctrl {w} (mu : Poly w u) (mv : Lin w v) :
    Ribbon.Ctrl C w (fun i => C.rock (a i)) :=
  (ha.mono mu mv).nominal_ctrl C (fun i => (a i).property)

variable (s : Sounder u v)
include s

lemma buoy_tame (Y : Primary) : Calm.Tame u (fun i => C.buoy Y (a i)) :=
  let ⟨_,t,g,d⟩ := s.boost
  ((ha.rock_ctrl g d).shore_tame Y).mono t

lemma rock_card : ExpLin v (fun i => (C.rock (a i)).leaves.card) :=
  (s.exp ha.card).of_le fun i => by
    simp only [Nat.abs_cast, Nat.cast_le]
    exact Finset.card_le_card (Finset.erase_subset (a i).center (a i).face)

lemma buoy_width (Y : Primary) : Calm.Width v (fun i => C.buoy Y (a i)) :=
  ha.rock_geo.tide_width (fun _ => C.rock_valid _) (ha.rock_card s) Y

lemma cCoeff {Y Z : Primary} (f : Y ⟶ Z) :
    Calm.Good u (fun i => C.cCoeff f (a i)) 0 :=
  let ⟨_,t,g,d⟩ := s.boost
  ((ha.rock_ctrl g d).good_coeff f).mono t



variable (hb : Control u v b)
include hb

lemma cArr (Y : Primary) (k : ∀ i, a i ≤ b i)
    (e : ∀ i, (a i).center = (b i).center) :
    Calm.Good u (fun i => C.cArr Y (k i) (e i)) 0 :=
  let ⟨_,t,g,d⟩ := s.boost
  ((ha.rock_ctrl g d).good_steer (hb.rock_ctrl g d)
    (fun i => C.rock_steer (k i) (e i)) Y).mono t

variable {m : I → Paddle C.R.b} (hm : Paddle.Control v m)
variable {j r : I → ℝ} (h : ∀ i, (a i).Cover (b i) (j i) (r i) (m i).w)
include hm h

lemma cRemove (Y : Primary) :
    Calm.Good u (fun i => C.cRemove Y (m i) (h i))
      (fun i => C.fare (m i) (a i) (b i) (j i) (r i)) :=
  let ⟨_,t,g,d⟩ := s.boost
  (((hm.mono d).branch_ctrl C _ j r).good_prune (hb.rock_ctrl g d)
    (ha.rock_ctrl g d) (fun i => C.rock_run _ (h i)) Y).mono t

omit s in
lemma fare_cost : ExpLin v
    (fun i => ((m i).branch (j i) (r i)).cost (C.rock (b i)) (C.rock (a i))) :=
  (hm.branch_ctrl C _ j r).cost hb.rock_geo ha.rock_geo
    (fun i => (C.rock_run _ (h i)).toFits)


omit s in
lemma fare : PoleCtrl v (fun i => C.fare (m i) (a i) (b i) (j i) (r i)) :=
  .single hm.size (ha.fare_cost hb hm h)

end Slice.Test.Control

/-- A lane family (controls the tier-zero geometry). -/
structure LaneRig (u v : I → ℝ) (D : I → Design) (n : I → ℤ) : Prop extends Sounder u v where
  design : Design.Control v D
  lane : Poly u (fun i => n i)

/-- A tier cell family; only window geometry of this tier is needed. -/
structure TierRig (u v : I → ℝ) (D : I → Design) (k : I → ℕ) (n : I → ℤ)
    : Prop extends Sounder u v where
  window : Window.Control v (fun i => (D i).P.window (k i))
  lane : Poly u (fun i => n i)

variable {D : I → Design} {n : I → ℤ} {k : I → ℕ}

lemma LaneRig.tier (h : LaneRig u v D n) : TierRig u v D 0 n :=
  ⟨h.toSounder,h.design.window,h.lane⟩

lemma LaneRig.comp (h : LaneRig u v D n) (f : J → I) :
    LaneRig (u ∘ f) (v ∘ f) (D ∘ f) (n ∘ f) :=
  ⟨h.toSounder.comp f,h.design.comp f,h.lane.comp f⟩

lemma LaneRig.fixed (s : Sounder u v) (D : Design) (hn : Poly u (fun i => n i)) :
    LaneRig u v (fun _ => D) n :=
  ⟨s,.const ..,hn⟩

lemma TierRig.fixed (s : Sounder u v) (D : Design) (k : ℕ) (hn : Poly u (fun i => n i)) :
    TierRig u v (fun _ => D) (fun _ => k) n :=
  ⟨s,.const ..,hn⟩

lemma LaneRig.reference :
    LaneRig (fun n : ℤ => (n : ℝ)) (fun n : ℤ => ell n) (fun _ => D₀) id :=
  .fixed (.log _) D₀ (.refl _)

lemma TierRig.reference (k : ℕ) :
    TierRig (fun n : ℤ => (n : ℝ)) (fun n : ℤ => ell n) (fun _ => D₀) (fun _ => k) id :=
  .fixed (.log _) D₀ k (.refl _)

lemma rig_num (hn : Poly u (fun i => n i)) : Poly u (fun i => (n i).toNat) :=
  hn.of_le fun i => by
    rw [Nat.abs_cast]
    exact_mod_cast (show ((n i).toNat : ℤ) ≤ |n i| by rw [abs_eq_max_neg]; omega)

namespace Basin

variable (B : Basin) (D : Design) (Y : Primary)

abbrev tierAwning (k n) :=
  Calm.Awning.refl (B.spur D Y k (n := n))

abbrev tierCover (k n) (p) :=
  (B.tierAwning D Y k n).cover p

lemma tierCover_post (k n p i) : (B.tierCover D Y k n p).post i =
    (Calm.ι (B.spur D Y k) i).tide := rfl

abbrev hubAwning (n) :=
  Calm.Awning.quotient (B.reef D Y (n := n))

abbrev hubCover (n) (p) :=
  (B.hubAwning D Y n).cover p

lemma hubCover_post (n p i) : (B.hubCover D Y n p).post i =
    (B.give D Y i).tide := rfl

end Basin

abbrev Spots (n : I → ℤ) := Σ i, Center (n i)

namespace TierRig
variable (h : TierRig u v D k n)
include h

lemma comp (f : J → I) :
    TierRig (u ∘ f) (v ∘ f) (D ∘ f) (k ∘ f) (n ∘ f) :=
  ⟨h.toSounder.comp f,h.window.comp f,h.lane.comp f⟩

lemma num : Poly u (fun i => (n i).toNat) := rig_num h.lane

lemma card : Moderate u (fun i => Nat.card (Center (n i))) := by
  simpa only [Nat.card_eq_fintype_card, Center.card] using h.num.moderate

lemma cell (x : ∀ i, Center (n i)) :
    Slice.Test.Control u v (fun i => (D i).P.cell (k i) (n i) (x i)) := by
  apply Slice.Test.Control.of_leaf
  · simpa [Config.cell] using h.num
  · exact h.window.comp Sigma.fst

variable (B : Basin) (Y : Primary)

lemma land (x : ∀ i, Center (n i)) :
    Slice.Test.Control u v (fun i => B.land ((D i).P.cell (k i) (n i) (x i))) :=
  (h.cell x).rename _

lemma spur_tame (x : ∀ i, Center (n i)) :
    Calm.Tame u (fun i => B.spur (D i) Y (k i) (x i)) :=
  (h.land B x).buoy_tame h.toSounder Y

lemma spur_width (x : ∀ i, Center (n i)) :
    Calm.Width v (fun i => B.spur (D i) Y (k i) (x i)) :=
  (h.land B x).buoy_width h.toSounder Y

lemma spurs :
    Calm.Tame (fun x : Spots n => u x.1) (fun x => B.spur (D x.1) Y (k x.1) x.2) :=
  (h.comp (fun x : Spots n => x.1)).spur_tame B Y (fun x => x.2)

lemma spurCoeff {Y Z : Primary} (f : Y ⟶ Z) (x : ∀ i, Center (n i)) :
    Calm.Good u (fun i => B.spurCoeff (D i) f (k i) (x i)) 0 :=
  (h.land B x).cCoeff h.toSounder f

lemma harbor_tame : Calm.Tame u (fun i => B.harbor (D i) Y (k i) (n i)) :=
  .fleet h.card (h.spurs B Y)

lemma harbor_width : Calm.Width v (fun i => B.harbor (D i) Y (k i) (n i)) :=
  Calm.width_fleet ((h.comp (fun x : Spots n => x.1)).spur_width B Y (fun x => x.2))

lemma ι (x : ∀ i, Center (n i)) :
    Calm.Good u (fun i => Calm.ι (B.spur (D i) Y (k i)) (x i)) 0 :=
  Calm.good_ι h.card (h.spurs B Y) x

lemma π (x : ∀ i, Center (n i)) :
    Calm.Good u (fun i => Calm.π (B.spur (D i) Y (k i)) (x i)) 0 :=
  Calm.good_π h.card (h.spurs B Y) x

lemma awning : Calm.Awning.Tame u (fun i => B.tierAwning (D i) Y (k i) (n i)) :=
  .refl h.card (h.spurs B Y)

lemma check (p : I → Place ℚ) :
    XTide.Cover.Check B.tame Place.sizeR u
      (fun i => B.tierCover (D i) Y (k i) (n i) (p i)) :=
  (h.awning B Y).check p

end TierRig

lemma TierRig.firm (h : TierRig u (ell ∘ u) D k n) (B : Basin) (Y : Primary) (p : I → Place ℚ) :
    XTide.Cover.Firm u (fun i => B.tierCover (D i) Y (k i) (n i) (p i)) :=
  Calm.Awning.firm _ _ (h.harbor_width B Y)


lemma Design.Control.chip (h : Design.Control v D) (p : Place ℚ) :
    ExpLin v (fun i => (D i).chip p) :=
  h.window.ctrl_spoke.lock (h.window.mass.sub (.const ..)) h.gap (.const ..) (.const ..)

namespace LaneRig
variable (h : LaneRig u v D n)
include h

lemma len : Poly u (fun i => ((n i).toNat - 1 : ℕ)) :=
  h.tier.num.of_le fun i => by
    simp only [Nat.abs_cast,Nat.cast_le]; omega

lemma rate (p : Place ℚ) : ExpLin v (fun i => (D i).rate p (n i)) :=
  (h.toSounder.exp h.len).mul (h.design.chip p)

lemma bill (p : Place ℚ) : PoleCtrl v (fun i => (D i).bill p (n i)) :=
  .single (.const ..) (h.rate p)

lemma bill_small (p : Place ℚ) : SmallPole Place.sizeR u (fun i => (D i).bill p (n i)) :=
  .single (.const ..) (h.toSounder.mod (h.rate p))

variable (B : Basin)

lemma dot {a : I → Petal} (ha : Poly u (fun i => (a i).face.card)) :
    Slice.Test.Control u v (fun i => B.dot (D i) (a i)) :=
  (Slice.Test.Control.of_leaf (a:=fun i => (a i).dot (D i).P) ha
    (h.design.window.comp Sigma.fst)).rename _

end LaneRig

namespace Calm.Good

variable {R : P2.Realization} {X Y : I → Calm R} {a : I → Pole (Place ℚ)}

lemma total {K : I → Type} [∀ i, Fintype (K i)]
    {f : ∀ i, K i → (X i ⟶ Y i)}
    (hx : Tame u X) (hy : Tame u Y) (ha : SmallPole Place.sizeR u a)
    (hc : Moderate u (fun i => Fintype.card (K i)))
    (hf : Good (fun z : Σ i, K i => u z.1) (fun z => f z.1 z.2) (fun z => a z.1)) :
    Good u (fun i => ∑ j, f i j) a where
  source := hx
  target := hy
  small := ha
  flat i := Fits.total fun j => hf.flat ⟨i,j⟩
  steady := by
    intro L w r e q mq
    have m := (hf.reindex (fun z : Σ i, K (r i) => ⟨_,z.2⟩)).mono (e.comp Sigma.fst)
    refine MapTame.congr ?_ (fun i => (sum_app ..).symm)
    exact .sum (((hx.reindex r).mono e).frame mq) (((hy.reindex r).mono e).frame mq)
      ((hc.comp r).mono e) (m.steady.app (mq.comp Sigma.fst))
      (.shift ((ha.comp r).mono e)) fun i j => hf.flat ⟨_,j⟩ _

lemma signed {f : ∀ i, X i ⟶ Y i} (hf : Good u f a) {z : I → ℤ}
    (hz : ∀ i, z i = 1 ∨ z i = -1) :
    Good u (fun i => z i • f i) a := by
  refine .patch ((Locally.cases fun i => decide (z i = 1)).mono ?_)
  rintro J _ t ⟨_ | _, e⟩
  · have en i := (hz (t i)).resolve_left (of_decide_eq_false (e i))
    simp only [en,neg_smul,one_smul]
    exact (hf.reindex t).neg
  · simp only [fun i => of_decide_eq_true (e i), one_smul]
    exact hf.reindex t

end Calm.Good

namespace Petal

/-- Row size control. -/
abbrev Small (u : I → ℝ) (A : I → Petal) :=
  Poly u (fun i => (A i).face.card)

namespace Small
variable {A : I → Petal} (ha : Small u A)
include ha

lemma reindex (t : J → I) : Small (u ∘ t) (A ∘ t) := ha.comp t

lemma bud (x : ∀ i, (A i).Bud) : Small u (fun i => (x i).a) :=
  ha.of_le fun i => by
    simp only [Nat.abs_cast,Nat.cast_le]
    exact Finset.card_le_card (x i).face

lemma leaves : Poly u (fun i => (A i).leaves.card) :=
  ha.of_le fun i => by
    simp only [Nat.abs_cast,Nat.cast_le]
    exact Finset.card_le_card (Finset.erase_subset ..)

lemma card : Moderate u (fun i => Nat.card (A i).Bud) := by
  simpa only [Nat.card_eq_fintype_card,Bud.card,Nat.cast_pow,Nat.cast_ofNat,
    Real.exp_nat_mul, Real.exp_log (show 0 < (2 : ℝ) by norm_num)] using
    (ha.leaves.mul (.const u (Real.log 2))).exp

lemma sub (P : ∀ i, (A i).Bud → Prop) [∀ i, DecidablePred (P i)] :
    Moderate u (fun i => Fintype.card {x // P i x}) :=
  ha.card.of_le fun i => by
    simp only [Nat.abs_cast,Nat.cast_le,Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_le _

end Small
end Petal

namespace LaneRig
variable (h : LaneRig u v D n) (B : Basin) (Y : Primary)
include h

/-! Rigging the whole roller. -/

section
open Petal.Bud
variable {A : I → Petal} (ha : Petal.Small u A)
include ha

lemma wools :
    Calm.Tame (fun z : Σ i, (A i).Bud => u z.1)
      (fun z => B.wool (D z.1) Y (A z.1) z.2) :=
  let t : (Σ i, (A i).Bud) → I := Sigma.fst
  let x : ∀ z, (A (t z)).Bud := fun z => z.2
  let m := (h.comp t).dot B (a := fun z => (x z).a) ((ha.reindex t).bud x)
  m.buoy_tame (h.toSounder.comp t) Y

lemma luff : Calm.Tame u (fun i => B.luff (D i) Y (A i)) :=
  .fleet ha.card (h.wools B Y ha)

lemma feed (x : ∀ i, (A i).Bud) :
    Calm.Good u (fun i => Calm.ι (B.wool (D i) Y (A i)) (x i)) 0 :=
  Calm.good_ι ha.card (h.wools B Y ha) x

lemma draw (x : ∀ i, (A i).Bud) :
    Calm.Good u (fun i => Calm.π (B.wool (D i) Y (A i)) (x i)) 0 :=
  Calm.good_π ha.card (h.wools B Y ha) x

lemma draft {j : I → ℕ} {x y : ∀ i, (A i).Bud} (s : ∀ i, (x i).Step (y i) (j i)) :
    Calm.Good u (fun i => Calm.π (B.wool (D i) Y (A i)) (x i) ≫
      B.insertLeaf (D i) Y (s i).add ≫ Calm.ι (B.wool (D i) Y (A i)) (y i)) 0 := by
  let g i := B.graft (D i) (s i).add
  have m := (h.dot B (ha.bud x)).cArr h.toSounder (h.dot B (ha.bud y)) Y
    (fun i => (g i).le) (fun i => (g i).center.symm)
  have t := (h.draw B Y ha x).comp (m.comp (h.feed B Y ha y))
  rw [add_zero,add_zero] at t
  exact t

lemma gust (j : I → ℕ) : Calm.Good u (fun i => B.gust (D i) Y (A i) (j i)) 0 := by
  have m := h.luff B Y ha
  unfold Basin.gust
  refine .total m m (.zero ..) (ha.sub _) (.signed ?_ (fun z => z.2.val.sign_cases _))
  let t : (Σ i, {x : (A i).Bud // j i ∈ x.gaps}) → I := Sigma.fst
  exact (h.comp t).draft B Y (ha.reindex t) (fun z => up z.2.property)

lemma wind : Calm.Good u (fun i => B.wind (D i) Y (A i)) 0 := by
  have m := h.luff B Y ha
  let t : (Σ i, (A i).leaves) → I := Sigma.fst
  unfold Basin.wind
  exact .total m m (.zero ..) (by simpa using ha.leaves.moderate)
    ((h.comp t).gust B Y (ha.reindex t) (fun z => z.2))

variable (p : Place ℚ)

omit ha in
lemma splinter : SmallPole Place.sizeR u (fun i => Finsupp.single p ((D i).chip p)) :=
  .single (.const ..) (h.toSounder.mod (h.design.chip p))

lemma suction {j : I → ℕ} {x y : ∀ i, (A i).Bud} (s : ∀ i, (x i).Step (y i) (j i)) :
    Calm.Good u (fun i => Calm.π (B.wool (D i) Y (A i)) (y i) ≫
      B.deleteLeaf (D i) Y p (s i).add ≫ Calm.ι (B.wool (D i) Y (A i)) (x i))
      (fun i => Finsupp.single p ((D i).chip p)) := by
  have m := (h.dot B (ha.bud x)).cRemove h.toSounder (h.dot B (ha.bud y))
    (h.design.oar B (fun _ => p) (.const ..))
    (fun i => B.cover (D i) p (s i).add) Y
  have t := (h.draw B Y ha y).comp (m.comp (h.feed B Y ha x))
  rw [add_zero,zero_add] at t
  exact t.congr (fun _ => rfl) (fun i => B.fare_leaf ..)

lemma lull (j : I → ℕ) :
    Calm.Good u (fun i => B.lull (D i) Y (A i) p (j i)) (fun i => Finsupp.single p ((D i).chip p)) := by
  have m := h.luff B Y ha
  unfold Basin.lull
  refine .total m m (h.splinter p) (ha.sub _) (.signed ?_ (fun z => z.2.val.sign_cases _))
  let t : (Σ i, {x : (A i).Bud // j i ∈ x.a.leaves}) → I := Sigma.fst
  exact (h.comp t).suction B Y (ha.reindex t) p (fun z => down z.2.property)

lemma blockWind (j : I → ℕ) :
    Calm.Good u (fun i => B.blockWind (D i) Y (A i) p (j i))
      (fun i => Finsupp.single p ((D i).chip p)) := by
  have m := h.lull B Y ha p j
  have t := h.wind B Y ha
  have a := m.comp t
  have b := t.comp m
  rw [add_zero] at a
  rw [zero_add] at b
  simp only [Basin.blockWind,sub_eq_add_neg]
  exact ((Calm.Good.id t.source).le (h.splinter p)
    (fun i => Finsupp.single_nonneg.mpr ((D i).chip_nonneg p))).add (b.add a).neg

omit h ha in
private lemma shield_eq (D : Design) (A : Petal) (l : List ℕ) :
    B.shield D Y A p l =
    spoolEnd (fun j : Fin l.length => B.blockWind D Y A p (l.get j.rev)) := by
  induction l with
  | nil => simp [spoolEnd,Basin.shield_nil]
  | cons i l ih =>
    rw [Basin.shield_cons, ih]
    conv => rhs; rw [spoolEnd,chain_snoc]
    simp only [src_eq,lastV_eq,Fin.rev_castSucc,Fin.rev_last]
    rfl

variable {l : I → List ℕ} (hl : Poly u (fun i => (l i).length))
include hl

omit ha in
lemma listed :
    SmallPole Place.sizeR u (fun i => Finsupp.single p ((l i).length * (D i).chip p)) :=
  .single (.const ..) (hl.moderate.mul (h.toSounder.mod (h.design.chip p)))

lemma shield :
    Calm.Good u (fun i => B.shield (D i) Y (A i) p (l i))
      (fun i => Finsupp.single p ((l i).length * (D i).chip p)) := by
  let t : (Σ i, Fin (l i).length) → I := Sigma.fst
  have hf := (h.comp t).blockWind B Y (ha.reindex t) p (fun z => (l z.1).get z.2.rev)
  obtain ⟨v,hv⟩ := exists_ne p
  simp only [shield_eq]
  refine Calm.Good.spool (v := v) (h.luff B Y ha) hl hf (h.listed p hl)
    (fun i => ?_) ?_
  · rw [← shield_eq]
    exact B.shield_fits _ _ _ _ _
  · exact fun i j => (hf.flat ⟨i,j⟩).shade (Finsupp.single_eq_of_ne hv)

lemma shelter :
    Calm.Good u (fun i => B.shelter (D i) Y (A i) p (l i))
      (fun i => Finsupp.single p ((l i).length * (D i).chip p)) := by
  have m := h.luff B Y ha
  let t : (Σ i, Fin (l i).length) → I := Sigma.fst
  unfold Basin.shelter
  refine .total m m (h.listed p hl) (by simpa using hl.moderate) ?_
  let r z := (l (t z)).drop (z.2.val + 1)
  have hr : Poly (u ∘ t) (fun z => (r z).length) :=
    (hl.comp t).of_le fun z => by simp [r]
  have a := (h.comp t).shield B Y (ha.reindex t) p (l := r) hr
  have b := (h.comp t).lull B Y (ha.reindex t) p (fun z => (l z.1).get z.2)
  exact (a.comp b).le ((h.listed p hl).comp t) (fun z => Basin.shelter_fee _ _ _ z.2)
end

variable (p : Place ℚ) (x : ∀ i, Center (n i))

lemma small : Petal.Small u (fun i => .cell (n i) (x i)) := by
  unfold Petal.Small
  simpa [Petal.cell] using h.tier.num

lemma list : Poly u (fun i => (Petal.cell (n i) (x i)).leaves.toList.length) := by
  simpa using (h.small x).leaves

lemma sailback :
    Calm.Good u (fun i => B.sailback (D i) Y (.cell (n i) (x i)) p)
      (fun i => (D i).bill p (n i)) := by
  have m := h.shelter B Y (h.small x) p (h.list x)
  simp only [Finset.length_toList, Petal.leaves_cell_card] at m
  exact m

lemma weight :
    Calm.Good u (fun i => B.weight (D i) Y p (.cell (n i) (x i)))
      (fun i => (D i).bill p (n i)) := by
  have m := h.small x
  have t := (h.feed B Y m (fun _ => (Petal.cell _ _).crown)).comp
    ((h.shield B Y m p (h.list x)).comp (h.draw B Y m (fun _ => (Petal.cell _ _).crown)))
  simp only [Finset.length_toList, Petal.leaves_cell_card, add_zero, zero_add] at t
  refine t.congr (fun i => ?_) (fun _ => rfl)
  rw [Basin.shield_all, Category.assoc, Calm.ι_π_self_assoc, Category.assoc,
      Calm.ι_π_self, Category.comp_id]


lemma reef : Calm.Reef.Tame u (fun i => B.reef (D i) Y (x i)) where
  place e := .const u (Design.pay e).sizeR
  cost e := h.toSounder.mod (h.rate (Design.pay e))
  good e := h.weight B Y (Design.pay e) x
  x := h.feed B Y (h.small x) (fun _ => (Petal.cell _ _).crown)
  y := h.draw B Y (h.small x) (fun _ => (Petal.cell _ _).crown)
  d := h.wind B Y (h.small x)
  lift e := h.sailback B Y (Design.pay e) x

lemma quay_tame : Calm.Tame u (fun i => B.quay (D i) Y (x i)) :=
  (h.reef B Y x).quay

lemma quay_width : Calm.Width v (fun i => B.quay (D i) Y (x i)) :=
  Calm.Reef.width (r:=fun i => B.reef (D i) Y (x i))
    (h.tier.spur_width B Y x) (h.rate _)

lemma quayCoeff {Y Z : Primary} (f : Y ⟶ Z) :
    Calm.Good u (fun i => B.quayCoeff (D i) f (x i)) 0 :=
  (h.reef B Y x).map (h.reef B Z x) (h.tier.spurCoeff B f x)
    (fun i => B.reef_coeff (D i) f (x i) false)

lemma quays : Calm.Tame (fun x : Spots n => u x.1) (fun x => B.quay (D x.1) Y x.2) :=
  (h.comp (fun x : Spots n => x.1)).quay_tame B Y (fun x => x.2)

lemma hub_tame : Calm.Tame u (fun i => B.hub (D i) Y (n i)) :=
  .fleet h.tier.card (h.quays B Y)

lemma hub_width : Calm.Width v (fun i => B.hub (D i) Y (n i)) :=
  Calm.width_fleet ((h.comp (fun x : Spots n => x.1)).quay_width B Y (fun x => x.2))

lemma hubCoeff {Y Z : Primary} (f : Y ⟶ Z) :
    Calm.Good u (fun i => B.hubCoeff (D i) f (n i)) 0 :=
  Calm.good_diag h.tier.card (.zero ..)
    ((h.comp (fun x : Spots n => x.1)).quayCoeff B (fun x => x.2) f)

lemma give : Calm.Good u (fun i => B.give (D i) Y (x i)) 0 := by
  have t := (h.reef B Y x).give.comp (Calm.good_ι (X:=fun i => B.quay (D i) Y) h.tier.card (h.quays B Y) x)
  rw [zero_add] at t
  exact t

lemma haul (e : Bool) : Calm.Good u (fun i => B.haul (D i) Y (x i) e)
    (fun i => (D i).bill (Design.pay e) (n i)) := by
  have t := (Calm.good_π (X:=fun i => B.quay (D i) Y) h.tier.card (h.quays B Y) x).comp ((h.reef B Y x).take e)
  rw [zero_add] at t
  exact t

lemma take : Calm.Good u (fun i => B.take (D i) Y (x i))
    (fun i => (D i).bill (.infinite ()) (n i)) :=
  h.haul B Y x false

lemma awning : Calm.Awning.Tame u (fun i => B.hubAwning (D i) Y (n i)) :=
  .quotient h.tier.card ((h.comp (fun x : Spots n => x.1)).reef B Y (fun x => x.2))

lemma check (p : I → Place ℚ) :
    XTide.Cover.Check B.tame Place.sizeR u (fun i => B.hubCover (D i) Y (n i) (p i)) :=
  (h.awning B Y).check p

end LaneRig

lemma LaneRig.firm (h : LaneRig u (ell ∘ u) D n) (B : Basin) (Y : Primary) (p : I → Place ℚ) :
    XTide.Cover.Firm u (fun i => B.hubCover (D i) Y (n i) (p i)) :=
  Calm.Awning.firm _ _ (h.hub_width B Y)

namespace Basin
variable (B : Basin) (Y : Primary)

lemma lane_tame : Shore.Tame (fun n : ℤ => n) (B.lane Y) :=
  LaneRig.reference.hub_tame B Y

lemma lane_width : Shore.Width (fun n : ℤ => ell n) (B.lane Y) :=
  LaneRig.reference.hub_width B Y

lemma pier_tame (k) : Shore.Tame (fun n : ℤ => n) (B.pier Y k) :=
  (TierRig.reference k).harbor_tame B Y

lemma pier_width (k) : Shore.Width (fun n : ℤ => ell n) (B.pier Y k) :=
  (TierRig.reference k).harbor_width B Y

end Basin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
