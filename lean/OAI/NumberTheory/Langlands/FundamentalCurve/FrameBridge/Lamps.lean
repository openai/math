module


public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Input
public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Gate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Arrives
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.GraphRat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ExchangeSum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.RelA.RelABasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AcProjectors
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.ArrivesOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut

/-!
# Presenting a clear projector by a span

Paper 2, attainment argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open ArithmeticIntersections Arith ED Spec Filter _root_.MeasureTheory
open scoped Ac Analysis.Langlands.Frobenius Topology


section

private theorem d_flip {R : Arith} (X Y : R.Bundle) (r : RelA X.gen Y.gen) :
    (Y.bip X).d r.flip.sb = (X.bip Y).d r.sb := by
  rw [RelA.sb_flip]
  have h := (X.bip Y).d_map_iso (Y.bip X) (bip.swap _ _) r.sb
  simpa only [bip.swap,Bundle.map_lift,Bundle.map_snd,Bundle.map_fst] using h

variable {I : Type} {U : UFrame I}
variable {R S : Arith} {p : Passage U (fun _ => R) S}
variable {X Y : I → R.B} {A B : S.B} {a : Bridge p X A} {b : Bridge p Y B}

set_option backward.isDefEq.respectTransparency.types false in
theorem flips [RelRules p] {r} (e : IsoA A B) (h : a.Lifts b r e.hom) :
    b.Lifts a (fun i => (r i).flip) e.inv := by
  have eq : (Bundle.map A B e.hom).asRel.flip = (Bundle.map B A e.inv).asRel :=
    RelA.flip_asRel (S.gen.iso e)
  have c := h.rel.flip
  rw [eq] at c
  refine ⟨c.cut, Bundle.rat_map .., ?_⟩
  simp only [d_flip]
  have k := d_flip _ _ (Bundle.map A B e.hom).asRel
  rw [eq] at k
  erw [k]
  exact h.recover.degree

end


private theorem joined {S : Arith} {X Y Z : S.G}
    {p : Mor Z Z} {f : Mor X Z} {g : Mor Y Z}
    (hp : p.Idem) (hf : f.Monic) (hg : g.Monic)
    (ef : f.range = p.range) (eg : g.range = p.ker) :
    (bip.desc f g).IsIso ∧ bip.desc f g ≫ₐ p = bip.desc f 0 := by
  have ep : (bip.desc f g).Epic := Mor.epic_iff_range.mpr (by
    rw [bip.range_desc,ef,eg]
    exact hp.isCompl.sup_eq_top)
  constructor
  · have eq : len S.G (bip X Y) = len S.G Z := by
      rw [Length.bip, ← Length.rk_monic _ hf, ← Length.rk_monic _ hg,add_comm]
      unfold Length.rk
      rw [ef,eg]
      exact Length.ker_add_rk _ _
    have n : (len S.G).Faithful := len_faithful _
    exact n.isIso_iff.mpr ⟨((len S.G).rk_epic ep).trans eq.symm,(len S.G).rk_epic ep⟩
  · have fl : f ≫ₐ (aid _ - p) = 0 := Mor.range_le_ker_iff.mp (by rw [ef,hp.ker_compl])
    have gl : g ≫ₐ p = 0 := Mor.range_le_ker_iff.mp eg.le
    have fl' : f ≫ₐ p = f := by symm; simpa [Mor.seq_sub,sub_eq_zero] using fl
    rw [bip.desc_seq,fl',gl]

variable {I : Type} {U : UFrame I}
variable {R S : Arith} {p : Passage U (fun _ => R) S}
variable {X : I → R.N} {A : S.B}

set_option backward.isDefEq.respectTransparency.types false in
structure Lamp (a : Bridge p (fun i => R.ofN (X i)) A)
    (q : Mor A A) where
  src : I → R.N
  B : S.B
  b : Bridge p (fun i => R.ofN (src i)) B
  num : ∀ i, Mor (R.ofN (src i)).inB (R.ofN (X i)).inB
  den : ∀ i, Mor (R.ofN (src i)).inB (R.ofN (X i)).inB
  iso : IsoA B A
  bot : b.Arrives a den iso.hom
  top : b.Arrives a num (iso.hom ≫ₐ q)

set_option backward.isDefEq.respectTransparency.types false in
private structure Half (a : Bridge p (fun i => R.ofN (X i)) A) (W : Sb (S.gen A)) where
  Y : I → R.N
  B : S.B
  neutral : Bundle.Neutral B
  b : Bridge p (fun i => R.ofN (Y i)) B
  up : ∀ i, Mor (R.ofN (Y i)).inB (R.ofN (X i)).inB
  f : Mor B A
  monic : (S.gen.map f).Monic
  arr : b.Arrives a up f
  range : (S.gen.map f).range = W

private theorem exists_half [Full R] (a : Bridge p (fun i => R.ofN (X i)) A)
    {W : Sb (S.gen A)}
    (h : ∃ F, (∀ i, Bundle.Clear (R.ofN (X i)) (F i)) ∧ a.Cut F W) :
    Nonempty (Half a W) := by
  obtain ⟨F,hf,hw⟩ := h
  choose E he using fun i => (R.exists_sub_nGen_iff (X i) (F i)).mpr (hf i)
  let Y i := (E i).obj
  let up (i) : Mor (R.ofN (Y i)).inB (R.ofN (X i)).inB := (E i).incl
  have mono (i) : (R.gen.map (up i)).Monic :=
    R.exact_nGen.map_monic (E i).incl_monic
  have ui : UI (R := fun _ => R) U (fun i => R.ofN (Y i)) := by
    obtain ⟨c,hc⟩ := exists_gt (Bundle.rank A)
    exact UI.of_neutral
      ⟨c,(a.tendsto_rank.eventually (ge_mem_nhds hc)).mono fun i h =>
        ((len R.G).monic_le (mono i)).trans h⟩
      (.of_forall fun _ => R.neutral_ofN _)
  let b := p.bridge ui
  have gen := b.GenMor_mor a up
  exact ⟨{
    Y := Y
    B := _
    neutral := b.neutral (.of_forall fun _ => R.neutral_ofN _)
    b := b
    up := up
    f := b.morB a up
    monic := gen.monic (.of_forall mono)
    arr := rfl
    range := gen.range.unique (hw.congr (.of_forall fun i => (he i).symm))
  }⟩


private theorem reflect {B : S.B} {f : Mor B A}
    (hb : Bundle.Neutral B) (ha : Bundle.Neutral A)
    (h : (S.gen.map f).IsIso) : f.IsIso := by
  let u : Mor hb.inN ha.inN := f
  exact S.nIncl.map_isIso (f := u) (S.faithful_nGen.of_map_isIso h)

private theorem lamp {a : Bridge p (fun i => R.ofN (X i)) A} {q : Mor A A}
    (hq : q ≫ₐ q = q) (ha : Bundle.Neutral A)
    (l : Half a (S.gen.map q).range) (r : Half a (S.gen.map q).ker) :
    Nonempty (Lamp a q) := by
  let f := bip.desc l.f r.f
  have map : ∀ g : Mor r.B A, S.gen.map (bip.desc l.f g) =
      bip.desc (S.gen.map l.f) (S.gen.map g) :=
    fun _ => Bundle.map_desc ..
  have hp : (S.gen.map q).Idem := by
    change S.gen.map q ≫ₐ S.gen.map q = _
    rw [← S.gen.map_seq,hq]
  obtain ⟨ti,te⟩ := joined hp l.monic r.monic l.range r.range
  have fi : f.IsIso := reflect (l.neutral.bip r.neutral) ha (by rwa [map])
  have eq : f ≫ₐ q = bip.desc l.f 0 := by
    apply S.faithful_gen
    rwa [S.gen.map_seq, map, map, S.gen.map_zero]
  exact ⟨{
    src := fun i => bip (l.Y i) (r.Y i)
    B := bip l.B r.B
    b := l.b.bip r.b
    num := fun i => bip.desc (l.up i) 0
    den := fun i => bip.desc (l.up i) (r.up i)
    iso := fi.iso
    bot := l.arr.desc r.arr
    top := by
      rw [fi.iso_hom,eq]
      exact l.arr.desc (r.b.arrives_zero _)
  }⟩

theorem backed [LiftRules p] {Y Z : I → R.B} {C D : S.B}
    {c : Bridge p Y C} {d : Bridge p Z D} {f g} (h : c.Arrives d f g) :
    c.Lifts d (fun i => (R.gen.map (f i)).asRel) g := by
  rw [← h.eq]
  exact c.lifts_mor d _

theorem Lamp.lifts [RelRules p] [LiftRules p] {a : Bridge p (fun i => R.ofN (X i)) A}
    {q} (h : Lamp a q) : ∃ y, a.Lifts a y q := by
  have t := backed h.top
  have s := backed h.bot
  have k := flips h.iso s
  have e := k.seq t
  have eq : h.iso.inv ≫ₐ h.iso.hom ≫ₐ q = q := by simp
  erw [eq] at e
  exact ⟨_,e⟩

variable [Full R]
variable {H : Type} [Group H] [MeasurableSpace H] [MeasurableMul₂ H]
variable {Q : S.B} {r : Label (Q ⊗ₒ Q) H}
variable {P : I → R.N} {b : Bridge p (fun i => R.ofN (P i)) Q}

def Lit (b : Bridge p (fun i => R.ofN (P i)) Q) (r : Label (Q ⊗ₒ Q) H) : Prop :=
  ∀ E, MeasurableSet E →
    Nonempty (Lamp (X := fun i => P i ⊗ₒ P i) (b.tensor b) (project r E))

theorem ClearCutLift.lit [Division] [Full S] [FrameAPI]
    (h : ClearCutLift b r) (hr : Edge r) : Lit b r := by
  intro E he
  have m := (edge_integral hr).isProject he
  refine lamp m.idem (hr.neutral.tensor hr.neutral)
    (exists_half _ ?_).some (exists_half _ ?_).some
  · rw [m.range]; exact h E he
  · rw [m.ker]; exact h Eᶜ he.compl

end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge
