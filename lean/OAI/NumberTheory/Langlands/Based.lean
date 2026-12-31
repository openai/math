module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RatAbel
public import OAI.NumberTheory.Langlands.TransverseStable
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Based arithmetic

Rationally based bundles are those obtainable rationally from neutrals by
taking subquotients. Form a smaller arithmetic category by retaining these
bundles and their quotients.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac

theorem Mor.Monic.pull_epi {K : Ac} [Abel K] {U V Z : K} {f : Mor U V}
    (hf : f.Monic) {p : Mor Z V} (hp : p.Epic) :
    ∃ (T : K) (i : Mor T Z) (q : Mor T U),
      q ≫ₐ f = i ≫ₐ p ∧ i.Monic ∧ q.Epic := by
  let S := p.pull f.range
  have h : (S.incl ≫ₐ p).range = f.range := by
    rw [Mor.range_seq, Sb.range_incl]; exact hp.push_pull _
  obtain ⟨q,hq⟩ := hf.exists_lift _ h.le
  refine ⟨_,_,q,hq,S.incl_monic, epic_iff_range.mpr (hf.push_injective ?_)⟩
  rw [← range_seq, hq, h, push_top]

namespace TFun

open CategoryTheory.Langlands

variable {A K : Ac} [Tensor A] [Tensor K] [Abel K] {j : TFun A K} {U V : K}

theorem Covered.of_mono (h : j.Covered V) {f : Mor U V} (hf : f.Monic) : j.Covered U := by
  obtain ⟨X,Z,i,p,m,e⟩ := h
  obtain ⟨T,a,q,_,t,r⟩ := hf.pull_epi e
  exact ⟨X,T,_,q,t.seq m,r⟩

theorem covered_zero : j.Covered 0 :=
  (j.covered 0).of_epi j.zeroIso.hom_epic

theorem covered_unit : j.Covered (tUnit K) :=
  (j.covered _).of_mono j.unit.hom_monic

theorem Covered.add (h : j.Covered U) (k : j.Covered V) : j.Covered (bip U V) := by
  obtain ⟨X,Z,i,p,m,e⟩ := h
  obtain ⟨Y,W,l,q,n,d⟩ := k
  exact ⟨bip X Y,bip Z W,_,_,
    (bip.monic_map m n).seq (j.bipIso X Y).inv_monic, bip.epic_map e d⟩

theorem Covered.tensor [TensorExact K] (h : j.Covered U) (k : j.Covered V) :
    j.Covered (U ⊗ₒ V) := by
  obtain ⟨X,Z,i,p,m,e⟩ := h
  obtain ⟨Y,W,l,q,n,d⟩ := k
  exact ⟨X ⊗ₒ Y, Z ⊗ₒ W, _, _,
    (((tRight_exact W).map_monic m).seq ((tLeft_exact (j X)).map_monic n)).seq
      (j.mul X Y).hom_monic,
    ((tRight_exact W).map_epic e).seq ((tLeft_exact U).map_epic d)⟩

end TFun

namespace ArithmeticIntersections.Arith

variable {R : Arith} [R.NeutralTensor]

def nRat (R : Arith) [R.NeutralTensor] : TFun R.N R.RatCat :=
  R.nSub.restrictT R.ratClass.inclT

theorem nRat_scales : R.nRat.toAF.Scales 1 := by
  refine ⟨fun _ _ _ _ _ h => (rat_short _ _).mpr ?_, fun _ => ?_, zero_le_one⟩
  · exact R.exact_nGen h
  · rw [one_mul]; rfl

/-- Quotient of a rationally based bundle. -/
def Based (X : R.C) : Prop :=
  ∃ (Y : R.C), IsBundle Y ∧ R.nRat.Covered (R.toRat Y) ∧ ∃ p : Mor Y X, p.Epic

namespace Based

variable {X Y : R.C}

theorem covered (h : Based X) : R.nRat.Covered (R.toRat X) :=
  let ⟨_,_,ha,_,he⟩ := h
  ha.of_epi (R.toRat_exact.map_epic he)

theorem of_covered [IsBundle X] (h : R.nRat.Covered (R.toRat X)) : Based X :=
  ⟨X, inferInstance, h, _, (IsoA.refl X).hom_epic⟩

theorem bundle_iff (A : R.Bundle) : Based A.obj ↔ R.nRat.Covered A.inRat :=
  ⟨fun h => h.covered.of_epi A.toRatIso.hom_epic, fun h => of_covered
    (h.of_mono A.toRatIso.hom_monic)⟩

theorem neutral (U : R.N) : Based (R.nObj U) :=
  (bundle_iff (R.ofN U)).mpr (R.nRat.covered U)

theorem generic (h : Based X) : R.nGenT.Covered (R.η X) :=
  let ⟨U,_,_,_,m,e⟩ := h.covered
  ⟨U,_,_,_,rat_exact.map_monic m, rat_exact.map_epic e⟩

theorem of_epi (h : Based X) {p : Mor X Y} (hp : p.Epic) : Based Y :=
  let ⟨Z,hb,ha,_,he⟩ := h
  ⟨Z,hb,ha,_,he.seq hp⟩

theorem of_mono (h : Based Y) {f : Mor X Y} (hf : f.Monic) : Based X := by
  obtain ⟨Z,hb,ha,p,he⟩ := h
  obtain ⟨T,i,q,_,m,e⟩ := hf.pull_epi he
  exact ⟨T, IsBundle.of_monic m, ha.of_mono (toRat_exact.map_monic m), q,e⟩

theorem zero : Based (0 : R.C) :=
  (neutral (0 : R.N)).of_epi R.nObj.zeroIso.hom_epic

theorem unit : Based (tUnit R.C) := neutral (tUnit R.N)

theorem add (h : Based X) (k : Based Y) : Based (bip X Y) :=
  let ⟨Z,_hb,hz,_,e⟩ := h
  let ⟨W,_kb,kw,_,d⟩ := k
  ⟨bip Z W,inferInstance,
    (hz.add kw).of_mono (R.toRat.bipIso ..).hom_monic, _, bip.epic_map e d⟩

theorem tensor (h : Based X) (k : Based Y) : Based (X ⊗ₒ Y) :=
  let ⟨Z,_hb,hz,_,e⟩ := h
  let ⟨W,_kb,kw,_,d⟩ := k
  ⟨Z ⊗ₒ W,inferInstance,(hz.tensor kw).of_epi (R.toRatT.mul ..).hom_epic, _,
    ((R.rightExact_right W).map_epic e).seq ((R.rightExact_left X).map_epic d)⟩

end Based

def basedC (R : Arith) [R.NeutralTensor] : FullSub R.C :=
  ⟨Based,Based.zero,Based.add⟩

def basedG (R : Arith) [R.NeutralTensor] : FullSub R.G :=
  ⟨R.nGenT.Covered,TFun.covered_zero,TFun.Covered.add⟩

instance : R.basedC.Stable :=
  R.basedC.stable_of_chosen
    (fun f h _ => Based.of_mono h f.ker.incl_monic)
    (fun f _ h => Based.of_epi h f.range.proj_epic)

instance : R.basedC.MulClosed := ⟨Based.tensor⟩
instance : R.basedC.UnitClosed := ⟨Based.unit⟩

instance : R.basedG.Stable :=
  R.basedG.stable_of_chosen
    (fun f h _ => TFun.Covered.of_mono h f.ker.incl_monic)
    (fun f _ h => TFun.Covered.of_epi h f.range.proj_epic)

instance : R.basedG.MulClosed := ⟨TFun.Covered.tensor⟩
instance : R.basedG.UnitClosed := ⟨TFun.covered_unit⟩

@[instance_reducible] def basedEta (R : Arith) [R.NeutralTensor] :
    TFun R.basedC.cat R.basedG.cat :=
  R.basedG.liftT (R.basedC.restrictT R.ηT) (fun X => Based.generic X.2)


theorem basedEta_exact : R.basedEta.toAF.Exact := by
  intro _ _ _ _ _ h
  have g := R.exact (R.basedC.incl_exact h)
  exact ⟨g.monic,g.exact,g.epic⟩

private theorem sub_surj {C : Ac} [Abel C] (P : FullSub C) [P.Stable]
    (X : P.cat) (h : ∀ U : Sb (P.incl X), P.mem U.obj) :
    Function.Surjective (P.incl.sub (X := X)) := by
  intro U
  let i : Mor (⟨U.obj,h U⟩ : P.cat) X := U.incl
  refine ⟨i.range, ?_⟩
  erw [P.incl_exact.sub_range]
  exact U.range_incl

theorem basedC_sub (X : R.basedC.cat) : Function.Surjective (R.basedC.incl.sub (X := X)) :=
  sub_surj _ X (fun U => Based.of_mono X.2 U.incl_monic)

theorem basedG_sub (X : R.basedG.cat) : Function.Surjective (R.basedG.incl.sub (X := X)) :=
  sub_surj _ X (fun U => TFun.Covered.of_mono X.2 U.incl_monic)

private theorem tors_iff {X : R.basedC.cat} (U : Sb X) :
    IsZeroA (R.basedEta U.obj) ↔ IsZeroA (R.η (R.basedC.incl.sub U).obj) := by
  have h := map_eq_zero_iff_range basedEta_exact U.incl
  rw [U.range_incl] at h
  exact h.symm.trans (map_eq_zero_iff_range R.exact (R.basedC.incl.map U.incl))

theorem based_detect (X : R.basedC.cat) :
    DetectInto R.basedEta.toAF X ↔ DetectInto R.η X.1 := by
  constructor
  · intro h
    refine (detectInto_iff R.exact).mpr ?_
    intro U hu
    let V : R.basedC.cat := ⟨U.obj,Based.of_mono X.2 U.incl_monic⟩
    let i : Mor V X := U.incl
    have hz : R.basedEta.map i = 0 := hu.eq_from (R.η.map U.incl)
    have hf : U.incl = 0 := h hz
    apply U.incl_monic.cancel.mp
    simp [hf]
  · intro h _ f hf
    exact h (f := R.basedC.incl.map f) hf

@[instance_reducible] def based (R : Arith) [R.NeutralTensor] : Arith where
  C := R.basedC.cat
  G := R.basedG.cat
  ηT := R.basedEta
  exact := basedEta_exact
  rightExact_left X := by
    intro _ _ _ f g h
    exact R.rightExact_left X.1 (f := R.basedC.incl.map f) (g := R.basedC.incl.map g) h
  exact_leftG X := by
    intro _ _ _ _ _ h
    have g := R.exact_leftG X.1 (R.basedG.incl_exact h)
    exact ⟨g.monic,g.exact,g.epic⟩
  rank X := R.rank X.1
  deg X := R.deg X.1
  rank_exact _ _ _ _ _ h := R.rank_exact (R.basedG.incl_exact h)
  rank_pos {X} h := R.rank_pos (P := X.1) h
  rank_unit := R.rank_unit
  rank_tensor X Y := R.rank_tensor X.1 Y.1
  deg_exact _ _ _ _ _ h := R.deg_exact (R.basedC.incl_exact h)
  tors_max' X := by
    obtain ⟨T,ht,h⟩ := R.tors_max' (R.basedC.incl X)
    obtain ⟨U,rfl⟩ := basedC_sub X T
    exact ⟨U,(tors_iff U).mpr ht,fun V v =>
      R.basedC.incl_faithful.sub_le_sub.mp (h _ ((tors_iff V).mp v))⟩
  cover' X := by
    obtain ⟨Y,h,hy,p,e⟩ := (show Based X.1 from X.2)
    exact ⟨⟨Y,Based.of_covered hy⟩, p, (based_detect _).mpr h.detectInto,e⟩
  unit_bundle' := (based_detect _).mpr R.unit_bundle'
  deg_pos' X := R.deg_pos' X.1
  exact_left' X hx := by
    intro _ _ _ _ _ h
    have g := R.exact_left' X.1 ((based_detect _).mp hx) (R.basedC.incl_exact h)
    exact ⟨g.monic,g.exact,g.epic⟩
  bundle_tensor' X Y hx hy := (based_detect _).mpr (R.bundle_tensor' X.1 Y.1
    ((based_detect _).mp hx) ((based_detect _).mp hy))
  deg_tensor' X Y hx := R.deg_tensor' X.1 Y.1 ((based_detect _).mp hx)

theorem based_bundle (X : R.based.C) : IsBundle X ↔ IsBundle X.1 :=
  ⟨fun h => ⟨(based_detect _).mp h.detectInto⟩, fun h => ⟨(based_detect _).mpr h.detectInto⟩⟩

set_option backward.isDefEq.respectTransparency.types false in
@[instance_reducible] def unbase (R : Arith) [R.NeutralTensor] : Map R.based R where
  c := R.basedC.incl
  g := R.basedG.incl
  exactC := R.basedC.incl_exact
  exactG := R.basedG.incl_exact
  isBundle {X} := (based_bundle X).mp inferInstance
  tc := R.basedC.inclT.monoidal
  tg := R.basedG.inclT.monoidal
  fiber := AI.refl _
  rank_eq _ := rfl
  deg_eq _ := rfl
  fiber_mul X Y := by
    change _ ≫ₐ R.η.map (aid _) ≫ₐ aid _ =
      aid _ ⊗ₐ aid _ ≫ₐ aid _ ≫ₐ _
    simp
    rfl
  fiber_unit := by
    change _ ≫ₐ R.η.map (aid _) ≫ₐ aid _ = aid _ ≫ₐ _
    simp
    rfl

theorem unbase_based (X : R.based.C) : Based (R.unbase.c X) := X.2

theorem unbase_full : R.unbase.c.Full := R.basedC.incl_full
theorem unbase_fullG : R.unbase.g.Full := R.basedG.incl_full

theorem unbase_faithful : R.unbase.c.Faithful := R.basedC.incl_faithful
theorem unbase_faithfulG : R.unbase.g.Faithful := R.basedG.incl_faithful

theorem unbase_sub (X : R.based.C) : Function.Surjective (R.unbase.c.sub (X := X)) :=
  basedC_sub _
theorem unbase_subG (X : R.based.G) : Function.Surjective (R.unbase.g.sub (X := X)) :=
  basedG_sub _

@[instance_reducible] def Based.lift {X : R.C} (h : Based X) : R.based.C := ⟨X,h⟩

@[instance_reducible] def Bundle.basedLift (A : R.Bundle) (h : Based A.obj) :
    R.based.Bundle where
  obj := h.lift
  isBundle := (based_bundle _).mpr A.isBundle
  gen := ⟨A.gen, h.generic.of_epi A.iso.hom_epic⟩
  iso := R.basedG.liftIso A.iso

theorem Bundle.unbase_iso (A : R.based.Bundle) :
    (R.unbase.bundle A).iso = R.unbase.g.iso A.iso := by
  apply IsoA.ext
  exact Mor.aid_seq _

@[simp] theorem Bundle.unbase_basedLift (A : R.Bundle) (h : Based A.obj) :
    R.unbase.bundle (A.basedLift h) = A :=
  congrArg (fun e => {A with iso := e}) ((A.basedLift h).unbase_iso)

end ArithmeticIntersections.Arith
end OAI.NumberTheory.Langlands
