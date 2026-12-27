module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Clock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Joint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Daybreak
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Region
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spend


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Limits SharedCat Log P2 P3.Vol P4 BSD.Bound

namespace P6.Translate


set_option maxHeartbeats 30000

open Motion Epoch

namespace Stage
variable (X : Stage) {I : Type}

/-- First leg, spectator leg, total. -/
abbrev starBase (b : Bgt I) := X.source.base X.s b
abbrev specBase (b : Bgt I) := X.source.base {X.y} b
abbrev playBase (b : Bgt I) := X.source.base X.t b

abbrev starCat (b : Bgt I) := PCat (X.starBase b)
abbrev specCat (b : Bgt I) := X.C.exactCat {X.y} b.u
abbrev playCat (b : Bgt I) := PCat (X.playBase b)

lemma joint : (X.C.region X.s).Joint (X.C.region {X.y}) (X.C.region X.t) :=
  X.split.joint X.zone

abbrev join (b : Bgt I) :
    BiAdd (X.starCat b) (X.specCat b) (X.playCat b) :=
  X.joint.pairing b

lemma del_join {b : Bgt I} {x y : X.starCat b} {a} {f : x ⟶ y} (hf : Del a f)
    {u v : X.specCat b} (g : u ⟶ v) :
    Del a ((X.join b).map f g) :=
  X.joint.pair_del hf g

abbrev pair : BiAdd X.Stars X.Specs X.Play := X.join .spark

def unit : X.pair.right (vunit _) ⋙ PCat.evalEntire _ () ≅ PCat.evalEntire _ () :=
  Functor.isoWhiskerRight (X.joint.unitor Bgt.spark) (PCat.evalEntire _ ())

end Stage

/-- Spectator representatives at a common twist. -/
structure Scenario (X : Stage) where
  d : (X.specWX Bgt.spark.u).T
  spec : Bool → X.Specs
  badge (i : Bool) : RepAt (X.specSlot Bgt.spark.u i) d (spec i)

/-- A nominal switched point. -/
structure Spot (X : Stage) where
  star : Short X.s
  q : ℝ

namespace Spot
variable {X : Stage}

abbrev Live (A : Spot X) : Prop := A.star.val.mask.Nonempty
abbrev Admissible (A B : Spot X) (a : ℝ) : Prop := Adm a A.q B.q A.star B.star

abbrev light (A : Spot X) (i : Bool) : X.Stars :=
  (X.epoch i).y X.starZone none A.q A.star

abbrev lightMap (A B : Spot X) (i : Bool) (e : A.star ≤ B.star) :
    A.light i ⟶ B.light i :=
  (X.epoch i).pointMap X.starZone none A.q B.q e

lemma dark (A : Spot X) (h : ¬A.Live) (i : Bool) : IsZero (A.light i) :=
  ((X.epoch i).good_const Bgt.spark none A.q A.star).dead X.starZone
    (fun _ => Set.not_nonempty_iff_eq_empty.mp h)

end Spot

namespace Scenario
variable {X : Stage} (S : Scenario X) (i : Bool)

abbrev play : X.Stars ⥤ X.Play := X.pair.right (S.spec i)

/-- Paired object in total zone. -/
abbrev point (A : Spot X) : X.Play := (S.play i).obj (A.light i)

abbrev hop (A B : Spot X) (e : A.star ≤ B.star) : S.point i A ⟶ S.point i B :=
  (S.play i).map (A.lightMap B i e)

lemma dark (A : Spot X) (h : ¬A.Live) : IsZero (S.point i A) :=
  (S.play i).map_isZero (A.dark h i)

@[reassoc] lemma hop_hop (A B C : Spot X) (e : A.star ≤ B.star) (f : B.star ≤ C.star) :
    S.hop i A B e ≫ S.hop i B C f = S.hop i A C (e.trans f) := by
  rw [hop,hop,← Functor.map_comp,Spot.lightMap,Spot.lightMap,pointMap_comp]

instance hop_iso (A : Spot X) (q : ℝ) :
    IsIso (S.hop i A { A with q } le_rfl) := by
  let f : A.light i ⟶ ({ A with q } : Spot X).light i :=
    (X.epoch i).pointMap X.starZone none A.q q (le_refl A.star)
  have : IsIso f := (X.epoch i).pointMap_iso ..
  exact (S.play i).map_isIso f

end Scenario

abbrev Stage.plus (X : Stage) : X.Play ⥤ X.Play :=
  PCat.translate _ 1

/-- It suffices to give the shift isomorphism on live spots, commuting
for admissible switches. -/
structure Shift {X : Stage} (S : Scenario X) where
  iso (A : Spot X) (h : A.Live) : S.point false A ≅ S.point true A
  comm (A B : Spot X) (hA : A.Live) (hB : B.Live) {a : ℝ} (h : A.Admissible B a) :
    S.hop false A B h.le ≫ (iso B hB).hom =
      (iso A hA).hom ≫ X.plus.map (S.hop true A B h.le)

namespace Shift
variable {X : Stage} {S : Scenario X} (T : Shift S)
open Classical

def full (A : Spot X) : S.point false A ≅ S.point true A :=
  if h : A.Live then T.iso A h else (S.dark false A h).iso (S.dark true A h)

private lemma full_adm (A B : Spot X) {a} (h : A.Admissible B a) :
    S.hop false A B h.le ≫ (T.full B).hom =
      (T.full A).hom ≫ X.plus.map (S.hop true A B h.le) := by
  by_cases hA : A.Live; swap
  · exact (S.dark false A hA).eq_of_src ..
  by_cases hB : B.Live; swap
  · exact (S.dark true B hB).eq_of_tgt ..
  rw [full, full, dite_eq_left hA, dite_eq_left hB]
  exact T.comm A B hA hB h

lemma full_comm (A B : Spot X) (e : A.star ≤ B.star) :
    S.hop false A B e ≫ (T.full B).hom =
      (T.full A).hom ≫ X.plus.map (S.hop true A B e) := by
  obtain ⟨q, le, can⟩ := Short.existsCan e A.q B.q
  obtain ⟨a, h⟩ := Short.adm e can
  let D := { B with q }
  have h₂ : B.Admissible D 0 := .same le_rfl rfl le
  rw [← cancel_mono (X.plus.map (S.hop true B D le_rfl)), Category.assoc, Category.assoc,
    ← T.full_adm B D h₂, ← Functor.map_comp,
    Scenario.hop_hop_assoc, Scenario.hop_hop]
  exact T.full_adm A D h

/-- Spark shift, after tensoring by spectators. -/
def isoSpark : X.spark false ⋙ S.play false ≅ X.spark true ⋙ S.play true ⋙ X.plus :=
  NatIso.ofComponents (fun A => T.full ⟨A,0⟩)
    (fun {A B} f => T.full_comm ⟨A,0⟩ ⟨B,0⟩ (leOfHom f))

def isoEval :
    X.spark false ⋙ S.play false ⋙ PCat.evalEntire _ () ≅
    X.spark true ⋙ S.play true ⋙ PCat.evalEntire _ () ⋙
      FKar.map (Depth.EntCat.center (1 : ℝ) 1) := by
  rw [← PCat.translate_eval]
  exact Functor.isoWhiskerRight T.isoSpark (PCat.evalEntire _ ())

end Shift

lemma nonempty_certificate (X : Stage) (h : ∀ S : Scenario X, Nonempty (Shift S)) :
    Nonempty X.Certificate := by
  refine ⟨X.pair, ⟨X.unit⟩, ?_⟩
  intro d U T e k
  let S : Scenario X := ⟨d, Bool.rec U T, Bool.rec e k⟩
  obtain ⟨G⟩ := h S
  exact ⟨G.isoEval⟩

/-! ## Change to a family

Our spots are fixed. In precision tests and reconstruction we copy to
a family over arbitrary `b`.
-/

namespace Stage
variable (X : Stage)
variable {I J : Type}

lemma amplify (b : Bgt I) : Bgt.spark.Change b (fun _ => ()) :=
  Bgt.change_basic _ (Lin.const ..)

abbrev copy (b : Bgt I) : X.Play ⥤ X.playCat b :=
  PCat.reindex ((amplify b).can X.source X.t)

abbrev copyStar (b : Bgt I) : X.Stars ⥤ X.starCat b :=
  PCat.reindex ((amplify b).can X.source X.s)

abbrev copySpec (b : Bgt I) : X.Specs ⥤ X.specCat b :=
  X.C.exactPull {X.y} (amplify b).param

lemma copy_join (b : Bgt I) {x y : X.Stars} {u v : X.Specs}
    (f : x ⟶ y) (g : u ⟶ v) :
    (X.copy b).map (X.pair.map f g) =
      (X.join b).map ((X.copyStar b).map f) ((X.copySpec b).map g) := rfl

lemma copy_plus (b : Bgt I) :
    X.plus ⋙ X.copy b = X.copy b ⋙ PCat.translate _ 1 := rfl

variable {b : Bgt I} {c : Bgt J} {r : J → I}

lemma copy_trans (h : b.Change c r) :
    X.copy b ⋙ PCat.reindex (h.can X.source X.t) = X.copy c := rfl

abbrev starPrec (p : Spend b) := p.atZone X.source X.s
abbrev specPrec (p : Spend b) := p.atZone X.source {X.y}
abbrev playPrec (p : Spend b) := p.atZone X.source X.t

abbrev canvas (p : Spend b) := p.rail.Cat X.C X.t

abbrev inkJoin (b : Bgt I) :
    BiAdd (X.starBase b).arch.Cat (X.specCat b) (X.playBase b).arch.Cat :=
  X.zone.exactTensor X.split b.u

abbrev pmJoin (p : Spend b) :=
  p.rail.tensor X.zone X.split

open Proj

abbrev inkZip (x : X.starCat b) (u : X.specCat b) (d : Rise b.u) :
    Relabel ((X.inkJoin b).obj (x.cut d) u)
      (((X.join b).obj x u).cut d) :=
  X.joint.zip x u d

abbrev pmZip (p : Spend b) (x : X.starCat b) (u : X.specCat b) (d : Rise b.u) :
    Relabel ((X.pmJoin p).obj ((X.starPrec p).obj x d) ((X.specPrec p).embed.obj u))
      ((X.playPrec p).obj ((X.join b).obj x u) d) :=
  X.joint.pmZip (R := X.starPrec p) (S := X.specPrec p) (T := X.playPrec p)
    (p.rail.kron X.zone X.split) x u d

lemma pmZip_hom (p : Spend b) (x : X.starCat b) (u : X.specCat b) (d : Rise b.u) :
    (X.pmZip p x u d).hom =
      ((p.rail.softCmp X.zone X.split).app (x.cut d) u).hom ≫
      (p.rail.soft X.C X.t).map (X.inkZip x u d).hom :=
  X.joint.pmZip_hom (R := X.starPrec p) (S := X.specPrec p) (T := X.playPrec p)
    (p.rail.kron X.zone X.split) x u d

lemma ok_join {p : Spend b} {x y : X.starCat b} {u v : X.specCat b}
    {f : x ⟶ y} (g : u ⟶ v) (hf : (X.starPrec p).Ok f) :
    (X.playPrec p).Ok ((X.join b).map f g) :=
  fun h => X.del_join (hf h) g

lemma pmZip_square {p : Spend b} (d e : Rise b.u)
    {x y : X.starCat b} {u v : X.specCat b} (f : x ⟶ y) (g : u ⟶ v)
    (hf : (X.starPrec p).Ok f) :
    (X.pmJoin p).map ((X.starPrec p).cut d e f hf) ((X.specPrec p).embed.map g) ≫
        (X.pmZip p y v e).hom =
      (X.pmZip p x u d).hom ≫ (X.playPrec p).cut d e ((X.join b).map f g) (X.ok_join g hf) :=
  X.joint.pmZip_square (R := X.starPrec p) (S := X.specPrec p) (T := X.playPrec p)
    (p.rail.kron X.zone X.split) d e f g hf _

lemma pmZip_π (p : Spend b) (x : X.starCat b) (u : X.specCat b) (d e : Rise b.u) :
    (X.pmJoin p).map ((X.starPrec p).π x d e) (𝟙 _) ≫ (X.pmZip p x u e).hom =
      (X.pmZip p x u d).hom ≫ (X.playPrec p).π ((X.join b).obj x u) d e := by
  have h := X.pmZip_square d e (𝟙 x) (𝟙 u) (X.starPrec p).ok_id
  rw [(X.specPrec p).embed.map_id] at h
  simpa only [BiAdd.map_id,Precision.cut_id] using h

lemma pull_pmZip {p : Spend b} {q : Spend c} (h : p.Change q r)
    (x : X.starCat b) (u : X.specCat b) (d : Rise b.u) :
    (h.pass.pull X.C X.t).map (X.pmZip p x u d).hom =
      (X.pmZip q ((PCat.reindex (h.budget.can X.source X.s)).obj x)
        ((X.C.exactPull {X.y} h.budget.param).obj u)
        (d.pull r h.budget.param)).hom := rfl

end Stage

end P6.Translate
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
