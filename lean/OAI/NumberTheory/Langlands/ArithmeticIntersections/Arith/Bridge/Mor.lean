module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge
import OAI.NumberTheory.Langlands.MulFrame

/-!
# Algebra of passing integral arrows

Raw coherence (source tuples to target) follows from maps under frames for the
underlying tensor functor. Exactness and invariance under eventual equality
require more, and are treated separately.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge

open scoped Ac

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
  {A B C D : ∀ i, (R i).Bundle} {X Y Z W : S.Bundle}
  (a : Bridge p A X) (b : Bridge p B Y) (c : Bridge p C Z) (d : Bridge p D W)

/-- Frame in the target bundle category. -/
def frame : IsoA (p.bundleT a.source) X.inB :=
  isoObj a.iso

private def arr (f : ∀ i, Mor (A i).obj (B i).obj) : Mor a.source b.source :=
  UISeq.mor a.source b.source f

theorem mor_aid :
    a.mor a (fun _ => aid _) = aid _ :=
  p.bundleT.atMor_aid a.frame

theorem mor_zero :
    a.mor b (fun _ => 0) = 0 :=
  p.bundleT.atMor_zero a.frame b.frame

theorem mor_add (f g : ∀ i, Mor (A i).obj (B i).obj) :
    a.mor b (fun i => f i + g i) = a.mor b f + a.mor b g :=
  p.bundleT.atMor_add a.frame b.frame (a.arr b f) (a.arr b g)

theorem mor_neg (f : ∀ i, Mor (A i).obj (B i).obj) :
    a.mor b (fun i => -f i) = -a.mor b f :=
  p.bundleT.atMor_neg a.frame b.frame (a.arr b f)

theorem mor_seq (f : ∀ i, Mor (A i).obj (B i).obj) (g : ∀ i, Mor (B i).obj (C i).obj) :
    a.mor c (fun i => f i ≫ₐ g i) = a.mor b f ≫ₐ b.mor c g :=
  p.bundleT.atMor_seq a.frame b.frame c.frame (a.arr b f) (b.arr c g)

theorem mor_fst :
    (a.bip b).mor a (fun _ => bip.fst) = bip.fst :=
  p.bundleT.atMor_fst a.frame b.frame

theorem mor_snd :
    (a.bip b).mor b (fun _ => bip.snd) = bip.snd :=
  p.bundleT.atMor_snd a.frame b.frame

theorem mor_inl :
    a.mor (a.bip b) (fun _ => bip.inl) = bip.inl :=
  p.bundleT.atMor_inl a.frame b.frame

theorem mor_inr :
    b.mor (a.bip b) (fun _ => bip.inr) = bip.inr :=
  p.bundleT.atMor_inr a.frame b.frame

theorem mor_lift (f : ∀ i, Mor (A i).obj (B i).obj) (g : ∀ i, Mor (A i).obj (C i).obj) :
    a.mor (b.bip c) (fun i => bip.lift (f i) (g i)) = bip.lift (a.mor b f) (a.mor c g) :=
  p.bundleT.atMor_lift b.frame c.frame a.frame (a.arr b f) (a.arr c g)

theorem mor_desc (f : ∀ i, Mor (A i).obj (C i).obj) (g : ∀ i, Mor (B i).obj (C i).obj) :
    (a.bip b).mor c (fun i => bip.desc (f i) (g i)) = bip.desc (a.mor c f) (b.mor c g) :=
  p.bundleT.atMor_desc a.frame b.frame c.frame (a.arr c f) (b.arr c g)

theorem mor_bip_map (f : ∀ i, Mor (A i).obj (C i).obj) (g : ∀ i, Mor (B i).obj (D i).obj) :
    (a.bip b).mor (c.bip d) (fun i => bip.map (f i) (g i)) =
      bip.map (a.mor c f) (b.mor d g) :=
  p.bundleT.atMor_bip_map a.frame b.frame c.frame d.frame (a.arr c f) (b.arr d g)

theorem mor_tMap (f : ∀ i, Mor (A i).obj (C i).obj) (g : ∀ i, Mor (B i).obj (D i).obj) :
    (a.tensor b).mor (c.tensor d) (fun i => f i ⊗ₐ g i) = a.mor c f ⊗ₐ b.mor d g :=
  p.bundleT.atMor_tMap a.frame b.frame c.frame d.frame (a.arr c f) (b.arr d g)

theorem mor_tLUnit :
    (p.unit.tensor a).mor a (fun _ => (tLUnit _).hom) = (tLUnit _).hom :=
  p.bundleT.atMor_tLUnit a.frame


theorem mor_tRUnit :
    (a.tensor p.unit).mor a (fun _ => (tRUnit _).hom) = (tRUnit _).hom :=
  p.bundleT.atMor_tRUnit a.frame

theorem mor_tAssoc :
    ((a.tensor b).tensor c).mor (a.tensor (b.tensor c)) (fun _ => (tAssoc _ _ _).hom) =
      (tAssoc _ _ _).hom :=
  p.bundleT.atMor_tAssoc a.frame b.frame c.frame

theorem mor_tBraid :
    (a.tensor b).mor (b.tensor a) (fun _ => (tBraid _ _).hom) = (tBraid _ _).hom :=
  p.bundleT.atMor_tBraid a.frame b.frame

def morIso (e : ∀ i, IsoA (A i).obj (B i).obj) : IsoA X.obj Y.obj where
  hom := a.mor b fun i => (e i).hom
  inv := b.mor a fun i => (e i).inv
  hom_inv := by rw [← mor_seq]; simp [mor_aid]
  inv_hom := by rw [← mor_seq]; simp [mor_aid]


theorem ext {a b : Bridge p A X} (h : a.iso.hom = b.iso.hom) : a = b := by
  cases a
  cases b
  exact congrArg (Bridge.mk _) (IsoA.ext h)

theorem via_iso (e : IsoA X.obj Y.obj) : (a.via e).iso = a.iso.trans e := rfl

@[simp] theorem via_refl : a.via (.refl _) = a :=
  ext (by simp [via_iso])

theorem via_via (e : IsoA X.obj Y.obj) (f : IsoA Y.obj Z.obj) :
    (a.via e).via f = a.via (e.trans f) :=
  ext (by simp [via_iso])

theorem comp_hom (a' : Bridge p A Y) :
    (a.comp a').hom = a.mor a' (fun _ => aid _) := by
  change a.iso.inv ≫ₐ a'.iso.hom = a.iso.inv ≫ₐ
    S.obj.map (p.bundleT.map (aid a.source)) ≫ₐ a'.iso.hom
  rw [AF.map_aid, S.obj.map_aid]
  exact Mor.pre _ (Mor.aid_seq _).symm

theorem via_comp (a' : Bridge p A Y) : a.via (a.comp a') = a' :=
  ext (by simp [via_iso, comp])

theorem comp_via (e : IsoA X.obj Y.obj) :
    a.comp (a.via e) = e :=
  IsoA.ext (by simp [via_iso, comp])

theorem via_mor (e : IsoA X.obj Z.obj) (e' : IsoA Y.obj W.obj)
    (f : ∀ i, Mor (A i).obj (B i).obj) :
    (a.via e).mor (b.via e') f = e.inv ≫ₐ a.mor b f ≫ₐ e'.hom :=
  p.bundleT.atMor_trans a.frame b.frame
    (isoObj (Y := Z.inB) e) (isoObj (Y := W.inB) e') (a.arr b f)


theorem via_bip (e : IsoA X.obj Z.obj) (e' : IsoA Y.obj W.obj) :
    (a.bip b).via (B' := Z.bip W) (bip.iso e e') = (a.via e).bip (b.via e') :=
  have h := congrArg IsoA.hom <|
    p.bundleT.bipFrame_trans a.frame b.frame
      (isoObj (Y := Z.inB) e) (isoObj (Y := W.inB) e')
  ext h

theorem via_tensor (e : IsoA X.obj Z.obj) (e' : IsoA Y.obj W.obj) :
    (a.tensor b).via (B' := Z.tensor W) (e.tensor e') = (a.via e).tensor (b.via e') :=
  have h := congrArg IsoA.hom <|
    p.bundleT.mulFrame_trans a.frame b.frame
      (isoObj (Y := Z.inB) e) (isoObj (Y := W.inB) e')
  ext h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge
