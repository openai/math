module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate.Spell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Telescope
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Recon.Inversion


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Limits SharedCat Log P2 P3.Vol P4 BSD.Bound

namespace P6.Translate

set_option maxHeartbeats 30000
open Epoch Filter

variable {X : Stage}
variable {A B C : Avatar X}
variable {S : Scenario X}

abbrev Avatar.Symbol (A B : Avatar X) := A.Plan B Trial.p
abbrev Avatar.shift (M : A.Symbol B) : A.Symbol B := Trial.p.rail.shiftMer X.zone M

abbrev Test := Rise Trial.b.u

namespace Scenario

abbrev Link (S : Scenario X) (A B : Avatar X) := S.obj A ⟶ S.obj B

abbrev cut (S : Scenario X) (d e : Test) (F : S.Link A B) :
    S.hem A Trial.p d ⟶ S.hem B Trial.p e :=
  (X.playPrec Trial.p).cut d e ((X.copy Trial.b).map F) (Trial.ok _)

lemma detect {d e : Test} {F G : S.Link A B} (hd : Trial.low ≤ d) (he : Trial.low ≤ e)
    (h : S.cut d e F = S.cut d e G) : F = G :=
  Trial.detect hd he h

/-- Stationary model of a propagator. At sufficiently high target,
then source depth, a signed prefix prescription for the cut. -/
def Models (S : Scenario X) (M : A.Symbol B) (F : S.Link A B) : Prop :=
  ∀ᶠ e : Test in atTop, ∀ᶠ d : Test in atTop, S.Signed Trial.p M d e (S.cut d e F)

namespace Models

lemma id (S : Scenario X) (A : Avatar X) :
    S.Models (A := A) (B := A) (.id _ _) (𝟙 _) := by
  filter_upwards [eventually_ge_atTop (A.head Trial.b)] with e he
  filter_upwards [eventually_ge_atTop e] with d hd
  have eq : S.cut (A := A) (B := A) d e (𝟙 _) = S.π A Trial.p d e :=
    Precision.cut_congr (hg := (X.playPrec Trial.p).ok_id) ((X.copy Trial.b).map_id _)
  rw [eq]
  exact .id S Trial.p he hd

variable {M : A.Symbol B} {F G : S.Link A B}

lemma unique (h : S.Models M F) (k : S.Models M G) : F = G :=
  let ⟨_,he,u,v⟩ := ((eventually_ge_atTop Trial.low).and (h.and k)).exists
  let ⟨_,hd,c,g⟩ := ((eventually_ge_atTop Trial.low).and (u.and v)).exists
  detect hd he (c.unique g)

lemma comp {N : B.Symbol C} {G : S.Link B C}
    (h : S.Models M F) (k : S.Models N G) :
    S.Models (M.comp N) (F ≫ G) := by
  filter_upwards [k] with e he
  obtain ⟨q,_,st⟩ := Trial.p.stable_more (Trial.ok ((X.copy Trial.b).map G)) Trial.low e
  obtain ⟨r,hr,g,H⟩ := ((eventually_ge_atTop q).and (he.and h)).exists
  filter_upwards [H] with d f
  have eq : S.cut d e (F ≫ G) = S.cut d r F ≫ S.cut r e G :=
    (Precision.cut_congr ((X.copy Trial.b).map_comp F G)).trans
      ((st.mono hr le_rfl).cut_comp (Trial.ok _))
  rw [eq]
  exact f.comp g

lemma shift (h : S.Models M F) :
    S.Models (Avatar.shift M) (X.plus.map F) := by
  filter_upwards [h] with e he
  filter_upwards [he] with d hd
  have eq : (X.playPrec Trial.p).translates.shift 1 (S.cut d e F) =
      S.cut (A := A) (B := B) d e (X.plus.map F) :=
    Precision.shift_cut _ _ _ _
  rw [← eq]
  exact hd.shift

lemma iso {N : B.Symbol A} {G : S.Link B A}
    (h : S.Models M F) (k : S.Models N G) (p : M.comp N = .id _ _) :
    F ≫ G = 𝟙 _ :=
  unique (p ▸ h.comp k : S.Models (A := A) (B := A) (.id _ _) _) (id S A)

end Models
end Scenario

/-! ## Pairing criterion -/
namespace Spot

variable {D E : Spot X} {i : Bool}

abbrev Solo (D E : Spot X) (i : Bool) := D.light i ⟶ E.light i
abbrev Duo (D E : Spot X) (i : Bool) := (D.atTag i).Symbol (E.atTag i)
abbrev single (D : Spot X) (i : Bool) := (D.atTag i).roster Trial.b

abbrev cut (d e : Test) (F : D.Solo E i) :
    (D.single i).hem Trial.p d ⟶ (E.single i).hem Trial.p e :=
  (X.starPrec Trial.p).cut d e ((X.copyStar Trial.b).map F) (Trial.ok _)

/-- Compute a single-switch operation in a crown pair. -/
abbrev Gate (D : Spot X) (i : Bool) := (D.atTag i).Gate Trial.b

def Match (M : D.Duo E i) (F : D.Solo E i) {d e t t' : Test}
    (g : D.Gate i d t) (g' : E.Gate i e t') : Prop :=
  ∃ z, ∃ k : (D.single i).Op (E.single i) Trial.p z,
    Roster.Spell Trial.p g g' k (cut d e F) ∧
    ∃ z', ∃ f : (D.atTag i).Op (E.atTag i) Trial.p z',
      ((D.atTag i).softStack Trial.p).Rel ((E.atTag i).softStack Trial.p) k (Sat.id _) f ∧
      Mer.ofSat _ f = M

def Paired (M : D.Duo E i) (F : D.Solo E i) : Prop :=
  ∀ᶠ e : Test in atTop, ∀ᶠ d : Test in atTop, ∀ᶠ t : Test in atTop,
    ∃ (t' : Test) (g : D.Gate i d t) (g' : E.Gate i e t'), Match M F g g'

end Spot

namespace Scenario

variable {D E : Spot X} {i : Bool}

abbrev playMap (S : Scenario X) (F : D.Solo E i) : S.Link (D.atTag i) (E.atTag i) :=
  (S.play i).map F

lemma copy_play (S : Scenario X) (F : D.Solo E i) :
    (X.copy Trial.b).map (S.playMap F) =
      (X.join Trial.b).map ((X.copyStar Trial.b).map F) (𝟙 (S.guest Trial.b i)) :=
  (X.copy_join Trial.b F (𝟙 _)).trans (congrArg _ ((X.copySpec Trial.b).map_id _))

lemma zip_play (S : Scenario X) (F : D.Solo E i) (d e : Test) :
    (S.tandem Trial.p i).map (Spot.cut d e F) ≫ (S.zip (E.atTag i) Trial.p e).hom =
      (S.zip (D.atTag i) Trial.p d).hom ≫ S.cut d e (S.playMap F) := by
  have t := X.pmZip_square (p := Trial.p) d e ((X.copyStar Trial.b).map F)
    (𝟙 (S.guest Trial.b i)) (Trial.ok _)
  rw [(X.specPrec Trial.p).embed.map_id] at t
  exact t.trans (congrArg _ (Precision.cut_congr (S.copy_play F).symm))

lemma Models.pair (S : Scenario X) {M : D.Duo E i} {F : D.Solo E i}
    (h : Spot.Paired M F) : S.Models M (S.playMap F) := by
  filter_upwards [h] with e he
  filter_upwards [he] with d hd
  intro u
  obtain ⟨t,l,t',g,g',_,_,w,_,f,m,rfl⟩ := ((eventually_ge_atTop u).and hd).exists
  exact ⟨_,l,_,g,g', (Spell.pair w m (S.zip_play F d e)).sign⟩

end Scenario

/-! ## Symbol reconstruction criterion -/

variable {I J : Type} {b : Bgt I} {c : Bgt J} {r : J → I}

structure Close (L : ℝ) (_p : Spend b) (d e : Rise b.u) : Prop where
  high (i) : L ≤ e i
  le : e ≤ d

/-- Gate pricing depth gap. -/
structure Gap (L : ℝ) (p : Spend b) (d e : Rise b.u) : Prop extends Close L p d e where
  wide (i) : (e i : ℝ) + L * (p.N i + 1) ≤ d i

lemma Close.pull {L : ℝ} {p : Spend b} {d e} (H : Close L p d e) {q : Spend c} (h : p.Change q r) :
    Close L q (d.pull r h.budget.param) (e.pull r h.budget.param) :=
  ⟨fun _ => H.high _, fun _ => H.le _⟩

lemma Close.src {L : ℝ} {p : Spend b} {d e} (H : Close L p d e) : Close L p d d :=
  ⟨fun i => (H.high i).trans (Nat.cast_le.mpr (H.le i)),le_rfl⟩

lemma Close.tgt {L : ℝ} {p : Spend b} {d e} (H : Close L p d e) : Close L p e e :=
  ⟨H.high,le_rfl⟩

/-- Reconstruction criterion on stationary slots. A fee-zero operation "exact"
(available for equal depths; compatible with changes)
and a reverse symbol (available for depth gaps).
The reverse needs no naturality data! -/
structure Blueprint (A B : Avatar X) where
  L : ℝ
  one_le : 1 ≤ L
  exactOp {I : Type} {b : Bgt I} (p : Spend b) : A.Op B p 0
  changes {I J : Type} {b : Bgt I} {c : Bgt J} {r : J → I}
    {p : Spend b} {q : Spend c} (h : p.Change q r) :
    (A.softTxn h).Rel (B.softTxn h) (exactOp p) (exactOp q)
  free (S : Scenario X) {I : Type} {b : Bgt I} {p : Spend b} {d e} :
    Close L p d e → S.Affordable A B b d e 0
  reverse {I : Type} {b : Bgt I} (p : Spend b) : B.Plan A p
  both {I : Type} {b : Bgt I} (p : Spend b) :
    (Mer.ofSat _ (exactOp p)).comp (reverse p) = .id _ _ ∧
    (reverse p).comp (Mer.ofSat _ (exactOp p)) = .id _ _
  returns (S : Scenario X) {I : Type} {b : Bgt I} {p : Spend b} {d e} :
    Gap L p d e → ∃ a, S.Signed p (reverse p) d e a

namespace Blueprint

variable (K : Blueprint A B) (S : Scenario X)
variable {p : Spend b} {q : Spend c} {d e : Rise b.u}

abbrev forward (p : Spend b) : A.Plan B p := .ofSat _ (K.exactOp p)

private abbrev answer (H : Close K.L p d e) :=
  ((K.free S H).cast (K.exactOp p)).choose

private lemma answered (H : Close K.L p d e) :
    S.Signed p (K.forward p) d e (K.answer S H) :=
  ((K.free S H).cast (K.exactOp p)).choose_spec

private lemma pulled (H : Close K.L p d e) (h : p.Change q r) :
    S.Signed q (K.forward q) (d.pull r h.budget.param) (e.pull r h.budget.param)
      ((h.pass.pull X.C X.t).map (K.answer S H)) :=
  (K.answered S H).pull h (K.changes h) (K.free S H) (K.free S (H.pull h))

private lemma step (H : Close K.L p d e) (h : p.Change q r) {d' e'} (H' : Close K.L q d' e')
    (hd : d.pull r h.budget.param ≤ d') (he : e.pull r h.budget.param ≤ e') :
    K.answer S H' ≫ S.π B q e' (e.pull r h.budget.param) =
      S.π A q d' (d.pull r h.budget.param) ≫ (h.pass.pull X.C X.t).map (K.answer S H) :=
  let i := K.answered S H'
  let j := K.pulled S H h
  (i.post j.heads.2 he).unique (j.pre hd)

private lemma gap (H : Recon.Paid K.L (Stage.amplify b) p d e) : Gap K.L p d e := by
  have t : K.L * Bgt.spark.rate () = K.L := mul_one _
  exact ⟨⟨fun i => t ▸ H.high i, H.le K.one_le⟩, fun i => t ▸ H.wide i⟩

private def oracle : Recon.Oracle (e := X.source) (s := X.t) (b := Bgt.spark)
    (S.obj A) (S.obj B) K.L where
  answer H := K.answer S (K.gap H).toClose
  step H _ _ _ h _ _ H' hd he := K.step S (K.gap H).toClose h (K.gap H').toClose hd he

private lemma paid (L : ℝ) :
    ∀ᶠ e : Test in atTop, ∀ᶠ d : Test in atTop, Recon.Paid L Trial.change Trial.p d e := by
  obtain ⟨_,m,-,-,hm⟩ := Recon.pay_more L Trial.change Trial.p Trial.low Trial.low
  filter_upwards [eventually_ge_atTop m] with e he
  obtain ⟨d,hd⟩ := Recon.raise_for L Trial.change Trial.p e
    (fun i => (hm.high i).trans (Nat.cast_le.mpr (he i)))
  exact (eventually_ge_atTop d).mono (fun _ => hd.raise)

section
variable {K S}
variable {F : S.Link A B}

private lemma recover (sol : (K.oracle S).Solves F) (H : Close K.L p d e) :
    ∃ st : (X.playPrec p).Stable d e ((X.copy b).map F),
      S.Signed p (K.forward p) d e ((X.playPrec p).cut d e ((X.copy b).map F) st.ok) := by
  have j := K.answered S H
  obtain ⟨st,eq⟩ := sol.recover (h := Stage.amplify b) (K.answer S H)
    (fun H' hd he => ((K.answered S (K.gap H').toClose).post j.heads.2 he).unique (j.pre hd))
  exact ⟨st,eq.symm ▸ j⟩

private lemma reciprocal (sol : (K.oracle S).Solves F) (H : Gap K.L p d e) :
    ∃ (st : (X.playPrec p).Stable d d ((X.copy b).map F))
      (st' : (X.playPrec p).Stable e e ((X.copy b).map F)) (a : S.hem B p d ⟶ S.hem A p e),
      S.Signed p (K.reverse p) d e a ∧
      (X.playPrec p).cut d d ((X.copy b).map F) st.ok ≫ a = S.π A p d e ∧
      a ≫ (X.playPrec p).cut e e ((X.copy b).map F) st'.ok = S.π B p d e := by
  obtain ⟨st,w⟩ := recover sol H.src
  obtain ⟨st',w'⟩ := recover sol H.tgt
  obtain ⟨a,k⟩ := K.returns S H
  have l := w.comp k
  have r := k.comp w'
  rw [(K.both p).1] at l
  rw [(K.both p).2] at r
  exact ⟨st,st',a,k,l.unique (.id S p k.heads.2 H.le), r.unique (.id S p w'.heads.2 H.le)⟩

private lemma turns (sol : (K.oracle S).Solves F) :
    Recon.TurnsAt (e := X.source) (s := X.t) F K.L :=
  ⟨K.one_le, fun H =>
    let ⟨st,st',a,_,l,r⟩ := reciprocal sol (K.gap H)
    ⟨st,st',a,l,r⟩⟩

private lemma turns_signed (sol : (K.oracle S).Solves F) (H : Recon.Paid K.L (Stage.amplify b) p d e) :
    S.Signed p (K.reverse p) d e ((turns sol).answer H) := by
  have t := turns sol
  obtain ⟨st,_,a,k,l,-⟩ := reciprocal sol (K.gap H)
  have := t.epi (h := Stage.amplify b) p st.ok (t.high H)
  exact ((cancel_epi _).mp (l.trans (t.answer_spec H).1.symm)) ▸ k

end

theorem isomorphism :
    ∃ U : S.obj B ≅ S.obj A, S.Models (K.reverse Trial.p) U.hom := by
  obtain ⟨F,h⟩ := (K.oracle S).reconstruct K.one_le
  have w : S.Models (K.forward Trial.p) F := by
    filter_upwards [paid K.L] with e he
    filter_upwards [he] with d hd
    obtain ⟨_,g⟩ := recover h (K.gap hd).toClose
    exact g
  obtain ⟨G,k⟩ := (turns h).oracle.reconstruct K.one_le
  have v : S.Models (K.reverse Trial.p) G := by
    filter_upwards [paid K.L] with e he
    filter_upwards [he] with d hd
    have eq : S.cut (A := B) (B := A) d e G = (turns h).answer hd := k.cut hd
    rw [eq]
    exact turns_signed h hd
  exact ⟨⟨G,F,v.iso w (K.both _).2,w.iso v (K.both _).1⟩,v⟩

end Blueprint

/-! ## Symbol criterion for translation -/

namespace Spot

abbrev GaugeKey (D : Spot X) := (D.atTag false).Symbol (D.atTag true)

/-- Gives a forward isomorphism. -/
def Opens {D : Spot X} (τ : D.GaugeKey) : Prop :=
  ∀ S : Scenario X, ∃ U : S.point false D ≅ S.point true D, S.Models τ U.hom

/-- Compatible with translation on an edge. -/
def Matches {D E : Spot X} (τ : D.GaugeKey) (σ : E.GaugeKey) (h : D.star ≤ E.star) : Prop :=
  ∃ M : ∀ i, D.Duo E i,
    (∀ (S : Scenario X) i, S.Models (M i) (S.hop i D E h)) ∧
    (M false).comp σ = τ.comp (Avatar.shift (M true))

end Spot

lemma certificate_of_key (key : ∀ D : Spot X, D.GaugeKey)
    (ok : ∀ D, Spot.Opens (key D))
    (comm : ∀ (D E : Spot X), D.Live → E.Live →
      ∀ {a} (h : D.Admissible E a), Spot.Matches (key D) (key E) h.le) :
    Nonempty X.Certificate := by
  apply nonempty_certificate
  intro S
  choose U hU using fun D => ok D S
  refine ⟨fun D _ => U D, ?_⟩
  intro D E hD hE a h
  obtain ⟨M,g,k⟩ := comm D E hD hE h
  have p := (g S false).comp (hU E)
  rw [k] at p
  exact p.unique ((hU D).comp (g S true).shift)

end P6.Translate
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
