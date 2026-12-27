module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Globals
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide.Service
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.RankMap

/-!
# Uniform prices for reading and splitting on globals
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

universe v u₀
open CategoryTheory BSD.Bound Wide

variable {V : Type} [Nontrivial V] {v : V}
variable {C : Type u₀} [Category.{v} C] [Preadditive C]

open Depth Laurent Depth.DSeq
variable [RankCat C] {T : TameSys C} [T.Law] {I : Type} {u : I → ℝ}

lemma Docks.ZeroLag.coreMap
    {A B : I → C} {f : ∀ i, A i ⟶ B i} {r : Regime}
    (a : T.GoodObj u A) (b : T.GoodObj u B) (h : T.GoodMap u f) :
    Docks.ZeroLag T r u (fun i => coreMap (f i)) :=
  RWt.core a b h

namespace Docks

variable [IntegralCat C] {A B D : I → DSeq C} {f : ∀ i, A i ⟶ B i} {g : ∀ i, B i ⟶ D i}

/-- Strong estimate, zero delay, regime H. -/
abbrev Flat (T : TameSys C) (u : I → ℝ) (f : ∀ i, A i ⟶ B i) : Prop :=
  SRWt T .H u (fun _ => Label.basic) (fun i => (f i).mat)



lemma Flat.coreMap {A B : I → C} {f : ∀ i, A i ⟶ B i}
    (a : T.strong.GoodObj u A) (b : T.strong.GoodObj u B) (h : T.strong.GoodMap u f) :
    Flat T u (fun i => coreMap (f i)) where
  toRWt := RWt.core a.1 b.1 h.1
  source_int := fun i _ => a.2 i
  target_int := fun i _ => b.2 i
  clear := h.2.imp (fun _ _ _ h _ _ => h)

lemma Flat.comp [T.RankComplete] [T.integral.RankComplete]
    (hf : Flat T u f) (hg : Flat T u g) :
    Flat T u (fun i => f i ≫ g i) := by
  have e : Label.basic * Label.basic = Label.basic := by ext <;> simp
  simpa only [e,Flat,DSeq.mat_comp] using SRWt.comp hf hg (.const ..) (.const ..)

omit [T.Law] in
lemma Flat.congr (hf : Flat T u f) {f' : ∀ i, A i ⟶ B i} (h : ∀ i, f i = f' i) :
    Flat T u f' :=
  (funext h) ▸ hf

end Docks
open Docks


universe v' u'
variable {D : Type u'} [Category.{v'} D] [Preadditive D] [RankCat D] [IntegralCat D]
variable {S : TameSys D} [S.Law]
variable {F : C ⥤ D} [F.Additive] (tr : RTransport T S.integral F)
include tr

omit [S.Law] in
lemma Docks.ZeroLag.flat {A B : I → DSeq C} {f : ∀ i, A i ⟶ B i} (hf : ZeroLag T .H u f) :
    Flat S u (fun i => (f i).map F) :=
  (tr.rwt hf).strong

namespace XTide

variable [T.RankComplete] [S.RankComplete] {ht : V → ℝ}
variable {q r : ℝ} {g : q ≤ r}

namespace Single

variable [S.AllObj] [S.AllMap] {X : XTide v C} (h : Single T ht X)
variable (P : Pack C) [T.Packs P]

include h
lemma sound {K : D} (R : (X.push F).toTide.Form K) (l : R.Vanishes q)
    (r : ℝ) (a : Pole V) :
    IsRMap S .H (X.sound P R r a).mat := by
  rw [X.sound_formula P R a (min_le_right q r) (l.mono (min_le_left q r))]
  exact (ZeroLag.comp
    (((h.fleet.toPad P (min q r) r (.const _ a)).flat tr).toRWt)
    (.coreMap (TameSys.AllObj.const_obj ..) (TameSys.AllObj.const_obj ..)
      (TameSys.AllMap.const_map ..))).isRMap


lemma soundSplit_s (step : (X.push F).toTide.Step g) (a : Pole V) :
    IsRMap S .H (X.soundSplit P a step).s.mat := by
  rw [X.soundSplit_s P a step (step.splits (X.pad_fst q r a) (X.pad_snd q r a)).some]
  exact (ZeroLag.comp
    (.coreMap (TameSys.AllObj.const_obj ..) (TameSys.AllObj.const_obj ..)
      (TameSys.AllMap.const_map ..))
    (ZeroLag.comp
      (((h.fleet.padded P q r (.const _ a)).up.flat tr).toRWt)
      (((h.fleet.brake P q r (.const _ a)).flat tr).toRWt))).isRMap

end Single

namespace Service

variable [S.integral.RankComplete]
variable {X : I → XTide v C} (h : Fleet T ht u X)
variable {A : ∀ i, ((X i).push F).toTide.Atlas} (m : Service S.strong ht u A)
variable (P : Pack C) [T.Packs P] {a : I → Pole V} (ma : TightPole u a)

include h m ma

lemma sound (g : q ≤ r) (t : ℝ) :
    Flat S u (fun i => (X i).sound P ((A i).read g) t (a i)) := by
  have p := h.pad P (min q t) t ma
  exact (((h.toPad P (min q t) t ma).flat tr).comp (.coreMap
    ((m.tame.here.frame (.const _ t)).obj.E (p.small ht) (fun i => (X i).pad_snd _ _ _))
    (m.anchored.K g) (m.read g p (fun i => (X i).pad_snd _ _ _)))).congr
      (fun i => ((X i).sound_formula P _ _ (min_le_right q t)
        (Tide.Form.Vanishes.mono ((A i).step g).read_lo (min_le_left ..))).symm)


lemma soundSplit_s (g : q ≤ r) :
    Flat S u (fun i => ((X i).soundSplit P (a i) ((A i).step g)).s) := by
  have p := h.pad P q r ma
  have hr := fun i => (X i).pad_snd q r (a i)
  have sz := m.sectionSplitting g p (fun i => (X i).pad_fst q r _) hr
  have cost := Flat.coreMap (m.anchored.K g)
    ((m.tame.here.frame (.const _ r)).obj.E (p.small ht) hr) sz.s
  exact (cost.comp (((h.padded P q r ma).up.flat tr).comp
    ((h.brake P q r ma).flat tr))).congr
    (fun i => ((X i).soundSplit_s P _ _ _).symm)

end Service
end XTide
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
