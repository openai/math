module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Good
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.AFExact
public import OAI.NumberTheory.Langlands.MulFrame

/-!
# Good transport in frames
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
  {m : GoodModel p} {A B C D : ∀ i, (R i).C} {X Y Z W : S.C}

/-- Bridge for a good family, relative to a chosen good model. -/
structure GoodBridge (m : GoodModel p) (A : ∀ i, (R i).C) (X : S.C) where
  good : Good U A
  iso : IsoA (m.f ⟨A,good⟩) X

namespace GoodModel

def unit (m : GoodModel p) : GoodBridge m (fun i => tUnit (R i).C) (tUnit S.C) :=
  ⟨m.closed.unit, m.f.unit.symm⟩

def bridge (m : GoodModel p) (h : Good U A) : GoodBridge m A (m.f ⟨A,h⟩) :=
  ⟨h, .refl _⟩

end GoodModel

namespace GoodBridge

variable (a : GoodBridge m A X) (b : GoodBridge m B Y) (c : GoodBridge m C Z) (d : GoodBridge m D W)

@[instance_reducible]
def source : GoodSeq m.closed := ⟨A,a.good⟩

def via (e : IsoA X Y) : GoodBridge m A Y := ⟨a.good,a.iso.trans e⟩

def comp (b : GoodBridge m A Y) : IsoA X Y := a.iso.symm.trans b.iso

def bip : GoodBridge m (fun i => Langlands.bip (A i) (B i)) (Langlands.bip X Y) :=
  ⟨m.closed.add a.good b.good, m.f.bipFrame a.iso b.iso⟩

def tensor : GoodBridge m (fun i => A i ⊗ₒ B i) (X ⊗ₒ Y) :=
  ⟨m.closed.mul a.good b.good, m.f.mulFrame a.iso b.iso⟩

def arr (f : ∀ i, Mor (A i) (B i)) : Mor a.source b.source := GoodSeq.mor _ _ f

def mor (f : ∀ i, Mor (A i) (B i)) : Mor X Y :=
  m.f.atMor a.iso b.iso (a.arr b f)

theorem mor_aid :
    a.mor a (fun _ => aid _) = aid _ :=
  m.f.atMor_aid a.iso

theorem mor_zero :
    a.mor b (fun _ => 0) = 0 :=
  m.f.atMor_zero a.iso b.iso

theorem mor_add (f g : ∀ i, Mor (A i) (B i)) :
    a.mor b (fun i => f i + g i) = a.mor b f + a.mor b g :=
  m.f.atMor_add a.iso b.iso (a.arr b f) (a.arr b g)

theorem mor_neg (f : ∀ i, Mor (A i) (B i)) :
    a.mor b (fun i => -f i) = -a.mor b f :=
  m.f.atMor_neg a.iso b.iso (a.arr b f)

theorem mor_seq (f : ∀ i, Mor (A i) (B i)) (g : ∀ i, Mor (B i) (C i)) :
    a.mor c (fun i => f i ≫ₐ g i) = a.mor b f ≫ₐ b.mor c g :=
  m.f.atMor_seq a.iso b.iso c.iso (a.arr b f) (b.arr c g)

theorem mor_fst :
    (a.bip b).mor a (fun _ => bip.fst) = bip.fst :=
  m.f.atMor_fst a.iso b.iso

theorem mor_snd :
    (a.bip b).mor b (fun _ => bip.snd) = bip.snd :=
  m.f.atMor_snd a.iso b.iso

theorem mor_inl :
    a.mor (a.bip b) (fun _ => bip.inl) = bip.inl :=
  m.f.atMor_inl a.iso b.iso

theorem mor_inr :
    b.mor (a.bip b) (fun _ => bip.inr) = bip.inr :=
  m.f.atMor_inr a.iso b.iso

theorem mor_lift (f : ∀ i, Mor (A i) (B i)) (g : ∀ i, Mor (A i) (C i)) :
    a.mor (b.bip c) (fun i => bip.lift (f i) (g i)) = bip.lift (a.mor b f) (a.mor c g) :=
  m.f.atMor_lift b.iso c.iso a.iso (a.arr b f) (a.arr c g)

theorem mor_desc (f : ∀ i, Mor (A i) (C i)) (g : ∀ i, Mor (B i) (C i)) :
    (a.bip b).mor c (fun i => bip.desc (f i) (g i)) = bip.desc (a.mor c f) (b.mor c g) :=
  m.f.atMor_desc a.iso b.iso c.iso (a.arr c f) (b.arr c g)

theorem mor_bip_map (f : ∀ i, Mor (A i) (C i)) (g : ∀ i, Mor (B i) (D i)) :
    (a.bip b).mor (c.bip d) (fun i => bip.map (f i) (g i)) =
      bip.map (a.mor c f) (b.mor d g) :=
  m.f.atMor_bip_map a.iso b.iso c.iso d.iso (a.arr c f) (b.arr d g)

theorem mor_tMap (f : ∀ i, Mor (A i) (C i)) (g : ∀ i, Mor (B i) (D i)) :
    (a.tensor b).mor (c.tensor d) (fun i => f i ⊗ₐ g i) = a.mor c f ⊗ₐ b.mor d g :=
  m.f.atMor_tMap a.iso b.iso c.iso d.iso (a.arr c f) (b.arr d g)

theorem mor_tLUnit :
    (m.unit.tensor a).mor a (fun _ => (tLUnit _).hom) = (tLUnit _).hom :=
  m.f.atMor_tLUnit a.iso

theorem mor_tRUnit :
    (a.tensor m.unit).mor a (fun _ => (tRUnit _).hom) = (tRUnit _).hom :=
  m.f.atMor_tRUnit a.iso

theorem mor_tAssoc :
    ((a.tensor b).tensor c).mor (a.tensor (b.tensor c)) (fun _ => (tAssoc _ _ _).hom) =
      (tAssoc _ _ _).hom :=
  m.f.atMor_tAssoc a.iso b.iso c.iso

theorem mor_tBraid :
    (a.tensor b).mor (b.tensor a) (fun _ => (tBraid _ _).hom) = (tBraid _ _).hom :=
  m.f.atMor_tBraid a.iso b.iso

def morIso (e : ∀ i, IsoA (A i) (B i)) : IsoA X Y where
  hom := a.mor b fun i => (e i).hom
  inv := b.mor a fun i => (e i).inv
  hom_inv := by rw [← mor_seq]; simp [mor_aid]
  inv_hom := by rw [← mor_seq]; simp [mor_aid]

theorem ext {a b : GoodBridge m A X} (h : a.iso.hom = b.iso.hom) : a = b := by
  cases a
  cases b
  exact congrArg (GoodBridge.mk _) (IsoA.ext h)

theorem via_iso (e : IsoA X Y) : (a.via e).iso = a.iso.trans e := rfl

@[simp] theorem via_refl : a.via (.refl _) = a :=
  ext (by simp [via_iso])

theorem comp_hom (a' : GoodBridge m A Y) :
    (a.comp a').hom = a.mor a' (fun _ => aid _) := by
  change _ = a.iso.inv ≫ₐ m.f.map (aid a.source) ≫ₐ a'.iso.hom
  erw [m.f.map_aid,Mor.aid_seq]
  rfl

theorem comp_via (e : IsoA X Y) : a.comp (a.via e) = e :=
  IsoA.ext (by simp [via_iso,comp])

theorem via_mor_right (e : IsoA Y Z) (f : ∀ i, Mor (A i) (B i)) :
    a.mor (b.via e) f = a.mor b f ≫ₐ e.hom := by
  erw [mor,mor, AF.atMor, AF.atMor, via_iso,Mor.seq_assoc,Mor.seq_assoc]; rfl

include a in
theorem deg :
    Tendsto (fun i => (R i).deg (A i)) U.f (𝓝 (S.deg X)) := by
  rw [← S.deg_iso a.iso]
  exact m.deg _

include a in
theorem rank :
    Tendsto (fun i => (R i).rk (A i)) U.f (𝓝 (S.rk X)) := by
  rw [Arith.rk, ← S.rank_iso (S.η.iso a.iso)]
  exact m.rank _

theorem mor_congr {f g : ∀ i, Mor (A i) (B i)} (h : ∀ᶠ i in U.f, f i = g i) :
    a.mor b f = a.mor b g := by
  erw [mor,mor,AF.atMor,AF.atMor,m.cong (a := a.arr b f) (b := a.arr b g) h]

theorem mor_monic {f : ∀ i, Mor (A i) (B i)} (h : ∀ᶠ i in U.f, (f i).Monic) :
    (a.mor b f).Monic :=
  a.iso.inv_monic.seq ((m.mono (a := a.arr b f) h).seq b.iso.hom_monic)
private theorem mor_eq (f : ∀ i, Mor (A i) (B i)) :
    m.f.map (a.arr b f) ≫ₐ b.iso.hom = a.iso.hom ≫ₐ a.mor b f := by
  erw [mor, AF.atMor, IsoA.hom_inv_seq]

theorem mor_short {f : ∀ i, Mor (A i) (B i)} {g : ∀ i, Mor (B i) (C i)}
    (h : ∀ᶠ i in U.f, ShortExactA (f i) (g i)) :
    ShortExactA (a.mor b f) (b.mor c g) :=
  (m.ses (a := a.arr b f) (b := b.arr c g) h).of_iso _ _ _ (a.mor_eq ..) (b.mor_eq ..)

end GoodBridge

namespace Bridge

variable {A B : ∀ i, (R i).Bundle} {X Y : S.Bundle}
  (a : Bridge p A X) (b : Bridge p B Y) (m : GoodModel p)

def good : GoodBridge m (fun i => (A i).obj) X.obj :=
  ⟨m.closed.of_ui a.ui, (m.iso.app a.source).symm.trans a.iso⟩

private theorem good_eq_iff (g : GoodBridge m (fun i => (A i).obj) X.obj) :
    a.good m = g ↔ m.iso.Frames a.frame (.refl _) (.refl _) g.iso := by
  have iff : ∀ {P Q : S.C} {x y : IsoA P Q}, x = y ↔ x.hom = y.hom :=
    ⟨congrArg IsoA.hom, IsoA.ext⟩
  erw [TI.Frames, iff]
  have L : (p.bundleT.seqFrame S.objT.toAF a.frame (.refl _)).hom = a.iso.hom :=
    Mor.seq_aid a.iso.hom
  have R : ((m.closed.ofBundle p.closed).seqFrame m.f.toAF (.refl
      ((m.closed.ofBundle p.closed) a.source)) g.iso).hom = g.iso.hom := by
    change m.f.map (aid _) ≫ₐ _ = _
    rw [AF.map_aid,Mor.aid_seq]
  erw [L, IsoA.trans_hom,R, eq_comm (a := a.iso.hom), IsoA.hom_seq_eq_iff, eq_comm (a := a.good m)]
  exact ⟨fun e => by cases e; rfl, GoodBridge.ext (a := g) (b := a.good m)⟩

private theorem good_frame : m.iso.Frames a.frame (.refl _) (.refl _) (a.good m).iso :=
  (a.good_eq_iff ..).mp rfl

theorem good_mor (f : ∀ i, Mor (A i).obj (B i).obj) :
    (a.good m).mor (b.good m) f = a.mor b f := by
  have h := (a.good_frame m).atMor (b.good_frame m) (UISeq.mor a.source b.source f)
  rw [AF.atMor_refl, AF.atMor_refl] at h
  exact h.symm

theorem good_unit : p.unit.good m = m.unit :=
  (good_eq_iff ..).mpr m.iso.frames_unit

theorem good_tensor : (a.tensor b).good m = (a.good m).tensor (b.good m) := by
  have h := (a.good_frame m).tensor (b.good_frame m)
  rw [STFun.mulFrame_refl, STFun.mulFrame_refl] at h
  exact (good_eq_iff ..).mpr h

private theorem bip_refl :
    S.objT.bipFrame (.refl (S.objT X.inB)) (.refl (S.objT Y.inB)) = IsoA.refl _ :=
  (S.objT.eq_bipFrame _ _ (.refl _) (AF.atMor_refl _ _) (AF.atMor_refl _ _)).symm

private theorem bip_refl' (X Y : UISeq p.closed) :
    (m.closed.ofBundle p.closed).bipFrame (.refl ((m.closed.ofBundle p.closed) X)) (.refl ((m.closed.ofBundle p.closed) Y)) = IsoA.refl _ :=
by
  symm
  refine (m.closed.ofBundle p.closed).eq_bipFrame
    (.refl ((m.closed.ofBundle p.closed) X)) (.refl ((m.closed.ofBundle p.closed) Y)) (.refl _) ?_ ?_
  · exact AF.atMor_refl _ _
  · exact AF.atMor_refl _ _

theorem good_bip : (a.bip b).good m = (a.good m).bip (b.good m) := by
  have h := (a.good_frame m).bip (b.good_frame m)
  rw [bip_refl, bip_refl' m] at h
  exact (good_eq_iff ..).mpr h

end Bridge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
