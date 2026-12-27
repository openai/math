module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Chimes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Complete
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Approx
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Product
import OAI.NumberTheory.BirchSwinnertonDyer.FMExact

/-!
# The finite-depth projection

Send the completed stages to sections of a marked quotient, then
through its connecting map. This induces the natural comparison
from P_S to H¹, identifying the latter with P_S modulo the indicated
depths. Indeed at a high enough stage compare the two cokernels:

* completed stage modulo sections is P_S;
* mark (= stage modulo deeper tails) modulo sections is H¹.

Also gives the transition formula everywhere the poles are paid.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category BSD.SharedCat

namespace BSD.P4.Wide
variable {B C : Type*} [Category* B] [Abelian B] [Category* C] [Abelian C]
    {V : Type} {G : Twin B C} {X Z : Wide V C}
variable [Infinite V] [HasLimitsOfSize.{0,0} C]
    {o a p b : Pole V} {S : Set V} [Finite S]

structure Range (S : Set V) (o a : Pole V) : Prop where
  le : o ≤ a
  lower : Supported S o
  upper : Supported S a

namespace Roof

variable (R : Roof G X)

omit [HasLimitsOfSize.{0,0} C] in
lemma iso (r : Range S o a) : IsIso (R.chimes S r.le) :=
  R.chimes_iso r.le (fun w h => by rw [r.lower w h,r.upper w h])

def strike (r : Range S o a) : X.tails S (depths S a) ⟶ R.mark r.le :=
  have := R.iso r
  (Pi.lift fun v => Pi.π _ v ≫ (X.band v.val).jetπ _ _) ≫ inv (R.chimes S r.le)

@[reassoc] lemma strike_peek (r : Range S o a) (v : S) :
    R.strike r ≫ R.peek r.le v.val le_rfl le_rfl =
      Pi.π (fun w : S => (X.band w.val).J (-a w.val)) v ≫ (X.band v.val).jetπ _ _ := by
  have := R.iso r
  rw [← chimes_π,strike,assoc,IsIso.inv_hom_id_assoc,Pi.lift_comp_π]

@[reassoc] lemma lit_strike (r : Range S o a) (ha : X.High a) :
    (R.lit ha).hom ≫ X.tailsRead S ha ≫ R.strike r = R.light r.le := by
  have := R.iso r
  rw [← cancel_mono (R.chimes S r.le)]
  apply Pi.hom_ext; intro v
  simp only [assoc,chimes_π,strike_peek,tailsRead_π_assoc,jetRead_π,light_peek _ _ ha]

@[reassoc] lemma Fly.strike_carry {R : Roof G X} {W : Roof G Z} (F : Fly R W)
    (r : Range S o a) (s : Range S p b) (u : F.pay o p) (v : F.pay a b) :
    R.strike r ≫ F.carry r.le s.le u v =
      F.m.mapTails (fun w => F.afford v w.val) ≫ W.strike s := by
  have := W.iso s
  rw [← cancel_mono (W.chimes S s.le)]
  apply Pi.hom_ext; intro w
  simp only [assoc,chimes_π]
  rw [F.carry_peek _ _ _ _ _ le_rfl le_rfl le_rfl le_rfl (F.afford v w.val) (F.afford u w.val),
    strike_peek_assoc,strike_peek,Hom.mapTails_π_assoc,Band.Hom.mapJ_π]

open FM

lemma exact_strike (r : Range S o a) :
    ExactPair (X.tailsInc (show depths S a ≤ depths S o from
      fun v => neg_le_neg (r.le v.val))) (R.strike r) := by
  have := R.iso r
  refine ⟨?_,?_⟩
  · rw [← cancel_mono (R.chimes S r.le)]
    apply Pi.hom_ext; intro v
    simp only [assoc,chimes_π,strike_peek,tailsInc_π_assoc,Band.jetInc_π_zero,
      comp_zero,zero_comp]
  · rw [exact_mk_iff]; intro x h
    have part (v : S) : ∃ y,
        ap ((X.band v.val).jetInc (neg_le_neg (r.le v.val))) y =
          ap (Pi.π (fun v : S => (X.band v.val).J (-a v.val)) v) x := by
      apply (exact_mk_iff ..).mp (Band.jet_exact ..)
      rw [← ap_comp,← strike_peek R r,ap_comp,h,map_zero]
    choose z ez using part
    obtain ⟨y,ey⟩ := pi_exists z
    refine ⟨y,pi_ext (fun v => ?_)⟩
    rw [← ap_comp,tailsInc_π,ap_comp,ey,ez]

instance [Replete C] (r : Range S o a) : Epi (R.strike r) := by
  have := R.iso r
  rw [FM.epi_iff_surjective]
  intro z
  choose y e using fun v : S =>
    surjective_ap ((X.band v.val).jetπ _ _) (ap (R.peek r.le v.val le_rfl le_rfl) z)
  obtain ⟨x,t⟩ := pi_exists y
  refine ⟨x,injective_ap (R.chimes S r.le) (pi_ext (fun v => ?_))⟩
  rw [← ap_comp,chimes_π,← ap_comp,strike_peek,ap_comp,t,e,
    ← ap_comp,chimes_π]

/-- The connecting map at bounded poles. -/
abbrev toll (r : Range S o a) := R.strike r ≫ R.bell r.le

@[reassoc] lemma Fly.toll_go {R : Roof G X} {W : Roof G Z} (F : Fly R W)
    (r : Range S o a) (s : Range S p b) (u : F.pay o p) (v : F.pay a b) :
    R.toll r ≫ G.H.map (F.go u) =
      F.m.mapTails (fun w => F.afford v w.val) ≫ W.toll s := by
  rw [toll, assoc, ← F.carry_bell r.le s.le u v, F.strike_carry_assoc r s]

@[reassoc] lemma inc_toll (r : Range S o a) (s : Range S o b) (v : a ≤ b) :
    X.tailsInc (fun w => neg_le_neg (v w.val)) ≫ R.toll s = R.toll r := by
  have h := R.wind.toll_go r s le_rfl v
  change R.toll r ≫ G.H.map (R.step le_rfl) =
    Hom.mapTails (𝟙 X) _ ≫ R.toll s at h
  rw [refl,G.H.map_id,comp_id] at h
  rw [h]; congr 1
  apply Pi.hom_ext; intro w
  rw [tailsInc_π, Hom.mapTails_π,← Band.Hom.mapJ_id _ (neg_le_neg (v w.val))]
  rfl

end Roof

omit [Infinite V] [Finite S] in
lemma range_bump (ho : Supported S o) (w : S) (h : Bump w.val o a) : Range S o a where
  le := h.le
  lower := ho
  upper v hv := (h.away (fun e : v = w.val => hv (e.symm ▸ w.property))).symm.trans (ho v hv)

variable [Nonempty S]

omit [Infinite V] [Finite S] [HasLimitsOfSize.{0,0} C] in
lemma range_high (X : Wide V C) (ho : Supported S o) : ∃ a, Range S o a ∧ X.High a :=
  let w : S := Classical.arbitrary _
  let ⟨_,ha,h⟩ := X.raise o w.val
  ⟨_,range_bump ho w h, ha⟩

variable [HasColimitsOfSize.{0,0} C] [SubobjectComplete C] [AB5OfSize.{0,0} C]

namespace Roof

variable (R : Roof G X)

private lemma desc_toll (r : Range S o a) (ha : X.High a) :
    ∃ f : X.Y S ⟶ R.Q o, X.tailsY S (depths S a) ≫ f = R.toll r := by
  have e := (X.tails_high ha r.upper).ses
  have z : X.tailsRead S ha ≫ R.toll r = 0 := by
    rw [← cancel_epi (R.lit ha).hom,toll,lit_strike_assoc,(R.exact_mid r.le).zero,comp_zero]
  exact ⟨_,e.g_desc (R.toll r) z⟩

private lemma exists_projection (ho : Supported S o) :
    ∃ f : X.Y S ⟶ R.Q o,
      ∀ {a} (r : Range S o a), X.tailsY S (depths S a) ≫ f = R.toll r := by
  obtain ⟨a,r,ha⟩ := X.range_high ho
  obtain ⟨f,e⟩ := R.desc_toll r ha
  refine ⟨f,fun {b} s => ?_⟩
  have t : Range S o (a ⊔ b) :=
    ⟨r.le.trans le_sup_left,ho,
     fun v hv => by rw [Finsupp.sup_apply,r.upper v hv,s.upper v hv,sup_idem]⟩
  obtain ⟨g,d⟩ := R.desc_toll t (ha.mono le_sup_left)
  have : Epi (X.tailsY S (depths S a)) := (X.tails_high ha r.upper).epi_g
  have fg : f = g := by
    rw [← cancel_epi (X.tailsY S (depths S a)),e,← inc_toll R r t le_sup_left,← d,tailsInc_Y_assoc]
  rw [fg,← inc_toll R s t le_sup_right,← d,tailsInc_Y_assoc]

/-- Principal parts project onto H¹ by the connecting map at any
sufficiently high bounded poles; in fact it agrees for *all* bounds. -/
def ring (ho : Supported S o) : X.Y S ⟶ R.Q o :=
  (R.exists_projection ho).choose

@[reassoc] lemma tails_ring (r : Range S o a) :
    X.tailsY S (depths S a) ≫ R.ring r.lower = R.toll r :=
  (R.exists_projection r.lower).choose_spec r

instance [Replete C] (ho : Supported S o) : Epi (R.ring ho) := by
  obtain ⟨a,r,ha⟩ := X.range_high ho
  have : Epi (X.tailsY S (depths S a) ≫ R.ring ho) := by
    rw [tails_ring R r]
    have := R.bell_epi r.le ha
    infer_instance
  exact epi_of_epi (X.tailsY S (depths S a)) _

open FM

lemma exact_ring (ho : Supported S o) : ExactPair (X.tailsY S (depths S o)) (R.ring ho) := by
  obtain ⟨a,r,ha⟩ := X.range_high ho
  have u : depths S a ≤ depths S o := fun w => neg_le_neg (r.le w.val)
  refine ⟨?_,?_⟩
  · rw [← tailsInc_Y X u,assoc,tails_ring R r,toll,
      ← assoc,(R.exact_strike r).zero,zero_comp]
  · rw [exact_mk_iff]
    intro y h
    have : Epi (X.tailsY S (depths S a)) := (X.tails_high ha r.upper).epi_g
    obtain ⟨x,rfl⟩ := surjective_ap (X.tailsY S (depths S a)) y
    rw [← ap_comp,tails_ring R r,toll,ap_comp] at h
    obtain ⟨z,e⟩ := (exact_mk_iff ..).mp (R.exact_mid r.le).exact _ h
    rw [← lit_strike R r ha,ap_comp,ap_comp] at e
    have z0 : ap (R.strike r) (x - ap (X.tailsRead S ha) (ap (R.lit ha).hom z)) = 0 := by
      rw [map_sub,e,sub_self]
    obtain ⟨w,p⟩ := (exact_mk_iff ..).mp (R.exact_strike r).exact _ z0
    refine ⟨w,?_⟩
    rw [← tailsInc_Y X u,ap_comp,p,map_sub,← ap_comp,
      tailsRead_Y _ _ _ r.upper.allowed,ap_zero,sub_zero]

@[reassoc] lemma Fly.ring_go {R : Roof G X} {W : Roof G Z}
    (F : Fly R W) (ho : Supported S o) (hp : Supported S p)
    (u : F.pay o p) (i : F.m.Integral S) :
    R.ring ho ≫ G.H.map (F.go u) = F.m.mapY i ≫ W.ring hp := by
  let w : S := Classical.arbitrary _
  obtain ⟨a,b,x,y,v,ha,_⟩ := F.higher u w.val
  have r := range_bump ho w x
  have s := range_bump hp w y
  have := (X.tails_high ha r.upper).epi_g
  have d : F.m.AllowsTails (depths S a) (depths S b) := fun w => F.afford v w.val
  rw [← cancel_epi (X.tailsY S (depths S a)),← assoc,tails_ring R r,
    F.toll_go r s u v, Hom.tailsY_mapY_assoc _ i d,tails_ring W s]

@[reassoc] lemma ring_step (ho : Supported S o) (hp : Supported S p) (u : o ≤ p) :
    R.ring ho ≫ G.H.map (R.step u) = R.ring hp := by
  have h := R.wind.ring_go ho hp u (Hom.Integral.id _ _)
  change _ = Hom.mapY (𝟙 X) _ ≫ _ at h
  rw [Hom.mapY_id,id_comp] at h
  exact h

end Roof
end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
