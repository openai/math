module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Loc
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful

/-!
# Wide generic frames of bridges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {T L : Arith} {s : Map T L} {l : ALim U R s}
  {P Q : ∀ i, (R i).G} {X Y : L.G}

/-- A wide generic frame exhibited by a family of generic objects. -/
structure Raw (l : ALim U R s) (P : ∀ i, (R i).G) (X : L.G) where
  bdd : ∃ c, ∀ᶠ i in U.f, (R i).rank (P i) ≤ c
  iso : IsoA (l.g ⟨P,bdd⟩) X

namespace Raw

variable (a : Raw l P X) (b : Raw l Q Y)

abbrev src : GSeq U R := ⟨P,a.bdd⟩

theorem ext {a b : Raw l P X} (e : a.iso = b.iso) : a = b := by
  cases a; cases b; cases e; rfl

def cut (p : ∀ i, Sb (P i)) : Sb X :=
  l.g.atSub a.iso (U.seqCut _ p)

def map (f : ∀ i, Mor (P i) (Q i)) : Mor X Y :=
  l.g.atMor a.iso b.iso (U.seqMor _ _ f)

def via (i : IsoA X Y) : Raw l P Y :=
  ⟨a.bdd, a.iso.trans i⟩

def bip : Raw l (fun i => bip (P i) (Q i)) (bip X Y) :=
  ⟨(Langlands.bip a.src b.src).2, l.g.bipFrame a.iso b.iso⟩

def tensor : Raw l (fun i => P i ⊗ₒ Q i) (X ⊗ₒ Y) :=
  ⟨(a.src ⊗ₒ b.src).2, l.g.mulFrame a.iso b.iso⟩

def unit (l : ALim U R s) : Raw l (fun i => tUnit (R i).G) (tUnit L.G) :=
  ⟨(tUnit (GSeq U R)).2, l.g.unit.symm⟩
@[simp] theorem via_refl : a.via (.refl _) = a :=
  ext (IsoA.trans_refl _)

theorem via_via {Z} (i : IsoA X Y) (j : IsoA Y Z) :
    (a.via i).via j = a.via (i.trans j) :=
  ext (IsoA.trans_assoc ..)

theorem via_bip {Z W} (i : IsoA X Z) (j : IsoA Y W) :
    (a.bip b).via (bip.iso i j) = (a.via i).bip (b.via j) :=
  ext (l.g.bipFrame_trans ..)

theorem via_tensor {Z W} (i : IsoA X Z) (j : IsoA Y W) :
    (a.tensor b).via (i.tensor j) = (a.via i).tensor (b.via j) :=
  ext (l.g.mulFrame_trans ..)

theorem via_cut (i : IsoA X Y) (p) :
    (a.via i).cut p = i.hom.push (a.cut p) := Mor.seq_push ..

theorem via_map {Z W} (i : IsoA X Z) (j : IsoA Y W) (f) :
    (a.via i).map (b.via j) f = i.inv ≫ₐ a.map b f ≫ₐ j.hom :=
  l.g.atMor_trans ..

theorem cut_surjective : Function.Surjective a.cut :=
  a.iso.sub.surjective.comp (l.cuts _)

@[simp] theorem map_aid : a.map a (fun _ => aid _) = aid _ := l.g.atMor_aid _

theorem via_map_aid (i : IsoA X Y) :
    a.map (a.via i) (fun _ => aid _) = i.hom := by
  simpa using a.via_map a (.refl _) i (fun _ => aid _)

theorem ext_aid {a b : Raw l P X} (h : a.map b (fun _ => aid _) = aid _) : a = b := by
  have h : l.g.map (aid a.src) ≫ₐ b.iso.hom = a.iso.hom ≫ₐ aid _ :=
    (l.g.atMor_eq_iff ..).mp h
  rw [AF.map_aid, Mor.aid_seq, Mor.seq_aid] at h
  exact ext (IsoA.ext h.symm)

theorem map_fst : (a.bip b).map a (fun _ => bip.fst) = bip.fst := l.g.atMor_fst ..
theorem map_snd : (a.bip b).map b (fun _ => bip.snd) = bip.snd := l.g.atMor_snd ..

theorem ext_bip (c : Raw l (fun i => Langlands.bip (P i) (Q i)) (Langlands.bip X Y))
    (h : c.map a (fun _ => bip.fst) = bip.fst)
    (h' : c.map b (fun _ => bip.snd) = bip.snd) :
    c = a.bip b :=
  ext (l.g.eq_bipFrame a.iso b.iso c.iso h h')

end Raw

namespace Bridge

variable {A C : ∀ i, (R i).Bundle} {B D : T.Bundle}
  (b : Bridge l.pass A B) (d : Bridge l.pass C D)

/-- Underlying frame of a bridge on an arithmetic limit. -/
def raw : Raw l (fun i => (A i).gen) (s.g B.gen) :=
  ⟨b.ui.rank, b.left.symm.trans (s.g.iso b.right)⟩

@[instance_reducible]
private def hub : b.Loc where
  X := B.gen
  Y := s.g B.gen
  center := b.right
  left := .refl _
  base := b.raw.iso
  right := .refl _
  fldLeft := (loc_left_iff ..).mpr (by
    rw [IsoA.refl_hom,Mor.seq_aid]
    exact (IsoA.hom_inv_seq ..).symm)

  fldRight := (loc_right_iff ..).mpr (Mor.seq_aid _)

theorem cut_iff_raw (p X) : b.Cut p X ↔ b.raw.cut p = s.g.sub X := by
  rw [b.hub.Cut_iff]
  change (∃ Z, s.g.atSub (.refl _) Z = _ ∧ (AF.id _).atSub (.refl _) Z = _) ↔ _
  simp only [AF.atSub,AF.id_sub,IsoA.refl_hom,Mor.aid_push]
  constructor
  · rintro ⟨_,e,rfl⟩; exact e.symm
  · exact fun e => ⟨X,e.symm,rfl⟩

theorem genMor_iff_raw (f g) : b.GenMor d f g ↔ b.raw.map d.raw f = s.g.map g := by
  rw [b.hub.GenMor_iff d.hub]
  constructor
  · rintro ⟨h,⟨e,k⟩⟩
    have : h = g := Eq.trans (l.pass.outMap.g.atMor_refl h).symm k
    subst h
    exact e.symm.trans (s.g.atMor_refl g)
  · intro e
    exact ⟨g,(s.g.atMor_refl g).trans e.symm,l.pass.outMap.g.atMor_refl g⟩

theorem raw_mor (f : ∀ i, Mor (A i).obj (C i).obj) :
    b.raw.map d.raw (fun i => (A i).map (C i) (f i)) =
      s.g.map (B.map D (b.mor d f)) :=
  (b.genMor_iff_raw ..).mp (b.GenMor_mor ..)

theorem via_raw (e : IsoA B.obj D.obj) :
    (b.via e).raw = b.raw.via (s.g.iso (B.mapIso D e)) := by
  apply Raw.ext; apply IsoA.ext
  change b.left.inv ≫ₐ s.g.map ((l.pass.lim b.ui).map D (b.iso.hom ≫ₐ e.hom)) =
    (_ ≫ₐ _) ≫ₐ _
  rw [Bundle.map_seq _ B,s.g.map_seq,Mor.seq_assoc]; rfl


theorem raw_injective {b d : Bridge l.pass A B} (h : b.raw = d.raw) : b = d := by
  have q := congrArg (β := Mor (l.g b.ui.gen) _) (fun a => a.iso.hom) h
  exact ext ((l.pass.lim b.ui).map_inj B |>.mp
    (s.faithfulG (b.left.inv_isIso.cancel_left.mp q)))

private theorem normalized (h : b.Loc) :
    b.raw.iso.hom = h.base.hom ≫ₐ h.left.inv ≫ₐ s.g.map h.right.hom := by
  change b.left.inv ≫ₐ s.g.map b.right.hom = _
  apply b.left.hom_isIso.cancel_left.mp
  rw [IsoA.hom_inv_seq, ← Mor.seq_assoc, ← (loc_left_iff ..).mp h.fldLeft,
    Mor.seq_assoc, IsoA.hom_inv_seq, ← (loc_right_iff ..).mp h.fldRight, AF.map_seq]
  rfl

theorem tensor_raw :
    (b.tensor d).raw = (b.raw.tensor d.raw).via (s.gT.mul B.gen D.gen) := by
  apply Raw.ext; apply IsoA.ext
  refine ((b.tensor d).normalized (b.hub.tensor d.hub)).trans ?_
  change _ ≫ₐ (s.gT.mulFrame (.refl _) (.refl _)).inv ≫ₐ
    s.g.map ((TFun.id _).mulFrame (IsoA.refl B.gen) (IsoA.refl D.gen)).hom = _
  erw [STFun.mulFrame_refl, STFun.mulFrame_refl,show
    ((TFun.id T.G).mul B.gen D.gen).symm.hom = aid _ from rfl,
    s.g.map_aid,Mor.seq_aid]
  rfl


theorem unit_raw :
    l.pass.unit.raw = (Raw.unit l).via s.gT.unit := by
  apply Raw.ext; apply IsoA.ext
  refine (l.pass.unit.normalized (Loc.unit _)).trans ?_
  change _ ≫ₐ _ ≫ₐ s.g.map (aid _) = _
  rw [s.g.map_aid, Mor.seq_aid]; rfl

theorem bip_raw :
    (b.bip d).raw = (b.raw.bip d.raw).via (s.g.bipIso B.gen D.gen).symm := by
  apply Raw.ext; apply IsoA.ext
  refine ((b.bip d).normalized (b.hub.bip d.hub)).trans ?_
  have h : (AF.id T.G).bipFrame (.refl B.gen) (.refl D.gen) = IsoA.refl _ := by
    symm
    exact (AF.id _).eq_bipFrame _ _ _ ((AF.id _).atMor_refl _) ((AF.id _).atMor_refl _)
  change _ ≫ₐ (s.g.bipFrame (.refl _) (.refl _)).inv ≫ₐ
    s.g.map ((AF.id _).bipFrame (IsoA.refl B.gen) (IsoA.refl D.gen)).hom = _
  erw [s.g.bipFrame_refl, h,IsoA.refl_hom,s.g.map_aid,Mor.seq_aid]; rfl

end Bridge

theorem Raw.eq_via
    (x : Raw l P X) (y : Raw l P Y) (e : IsoA X Y)
    (h : x.map y (fun _ => aid _) = e.hom) :
    y = x.via e := by
  symm; apply Raw.ext_aid
  rw [← y.via_refl,Raw.via_map,h]; simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
