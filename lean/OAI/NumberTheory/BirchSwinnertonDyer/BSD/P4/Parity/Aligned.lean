module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GraphVerse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Telegram
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Calculator
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Flutter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Quote
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Pivot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.BoxPlace

/-!
# Arithmetic alignment

If the local lane lattices are the unit lattices of a slim
arithmetic pair, then we have the required folded compatibility.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Probe SharedCat P3 Vol
open scoped ENNReal

local notation:max "F" p:max => Frac.functor (some (p:ℕ))
local notation:max "Q" p:max => Frac.obj (some (p:ℕ))

variable {P : Probe.{0}} [P.Saturated] (p : Nat.Primes)

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Paired Fold

attribute [local irreducible] Adic.Hat Frac.functor

variable {R : ℤ → P.RAb} {s : Paired.Sums R} {B : ∀ n, Subobject (R n)}

/-- Local pair aligned with the adelic pair. -/
structure Aligned (s : Paired.Sums R) (d : Diff s)
    (B : ∀ n, Subobject (R n)) (t : Graph.Inland P p) where
  u : ∀ n, (Lat.adicFunctor P p).obj (t.x.R n) ≅ R n
  inter : Paired.Inter t.loud
    (Blocks.ofD s d) (fun n => (u n).hom)
  unit : ∀ n, B n=imageSubobject ((t.x.R n).unitι p ≫ (u n).hom)

namespace Aligned

variable {p} {d : Diff s} {t : Graph.Inland P p}
  (a : Aligned p s d B t)
include a

lemma rapid : Rapid p B :=
  calibrated_rapid p _ t.slim.decay a.u a.unit

private def shuttle : Shuttle R t.reply.R :=
  fun n i hn => (Lat.adicFunctor P p).map (t.slim.π n i hn) ≫ (a.u n).hom

omit a in
private lemma boxed (i : ZMod 2) :
    ∃ e : (t.slim.rolls i).unit p ≅ tot (fun n => (t.x.R n).unit p) i,
      ∀ n hn, e.hom ≫ tot.π _ n hn ≫ (t.x.R n).unitι p =
        (t.slim.rolls i).unitι p ≫ (Lat.adicFunctor P p).map (t.slim.π n i hn) := by
  let Y (n : Slice i) := t.x.R n.val
  refine ⟨Lat.boxUnitIso Y (t.slim.goodBox.single i) p, fun n hn => ?_⟩
  exact (Lat.boxUnitIso_π_assoc Y _ p ⟨n, hn⟩ _).trans (Lat.boxUnitπ_ι ..)

private lemma total_iso (i : ZMod 2) :
    ∃ e : (t.slim.rolls i).unit p ≅ tot (jar B) i,
      ∀ n hn, e.hom ≫ read B i n hn =
        (t.slim.rolls i).unitι p ≫ a.shuttle n i hn := by
  obtain ⟨b, hb⟩ := boxed (t:=t) i
  choose e he using calibrated_iso p _ a.u a.unit
  have := tot.isIso_map (fun n => (e n).hom) i (fun _ => by infer_instance)
  refine ⟨b ≪≫ asIso (tot.map (fun n => (e n).hom) i), fun n hn => ?_⟩
  rw [Iso.trans_hom, asIso_hom, read, assoc, tot.map_π_assoc, he, ← assoc (tot.π _ n hn), ← assoc,
    hb, assoc]
  rfl

private lemma fits : Fits p B a.shuttle := by
  choose e he using a.total_iso
  refine ⟨fun i => (F p).mapIso (e i).symm, fun i n hn => ?_⟩
  change _ = _ ≫ (F p).map (e i).inv ≫ a.shuttle n i hn
  erw [Frac.ι_map_assoc]
  rw [← cancel_epi (e i).hom, Iso.hom_inv_id_assoc]
  exact he i n hn

private def term (n) :
    let Y := t.wave
    (std Y.R n).pt ≅ (s n).pt :=
  (BinSum.mapIso _ _ (a.u _) (a.u n))

private lemma comm (n) :
    let Y := t.wave
    (a.term n).hom ≫ d n = Y.blocks.d (std Y.R) n ≫ (a.term (n+1)).hom := by
  intro Y
  rw [← Blocks.d_ofD _ d]
  exact a.inter.d _ _ _

private lemma square :
    let Y := t.reply
    let ρ := a.shuttle.terms s (std Y.R)
    Step ρ ρ .suc d (Y.blocks.d (std Y.R)) := by
  intro Y ρ
  let Z := t.wave
  let π : Shuttle Z.R Y.R := t.slim.π.map (Lat.adicFunctor P p)
  let τ := π.terms (std Z.R) (std Y.R)
  have v : Step τ τ .suc (Z.blocks.d (std Z.R)) (Y.blocks.d (std Y.R)) :=
    t.steps.d _ _
  have w n i hn : τ n i hn ≫ (a.term n).hom = ρ n i hn :=
    BinSum.map_map ..
  refine ⟨fun n i hn => ?_⟩
  erw [← w, ← w, ← assoc, v.comm n i hn, assoc, assoc, a.comm n]

end Aligned

/-! ### The a priori arithmetic orientation -/

namespace Aligned

open Graph

variable {p} {J U : Lat P}
  (v : Verse J U)
  (f : (Lat.adicFunctor P p).obj U ≅ (Lat.adicFunctor P p).obj J)

local notation "G" => Lat.adicFunctor P p
local notation:max "applyG" => CategoryTheory.Functor.map G
local notation "Ar" => Telex.reply (v.send G f)
local notation:max "η" => Frac.ι (some p.val)
local notation:max "♭" => CategoryTheory.Functor.map (F p)

/-- Reply slot in desk coordinates. -/
def door (i : ZMod 2) :
    (Ar).complex.X i ≅ (G).obj v.B :=
  BinSum.mapIso (std (Ar).R i) (v.desk G i) (Iso.refl _) (Iso.refl _)

lemma door_d (i) :
    (Ar).complex.d i (i+1) ≫ (door v f (i+1)).hom =
      (door v f i).hom ≫ v.echoBack G f i := by
  erw [← v.sent_reply, ← (Ar).complex'_d _ _]
  exact (((Ar).changeSums (std _) (v.desk G)).hom.comm ..).symm

variable {d : Diff s}

variable {v f} in
/-- Local slot calibration. -/
def ruler (a : Aligned p s d B (v.send (Lat.adicFunctor P p) f)) (n : ℤ) :
    (G).obj (v.s n).pt ≅ (s n).pt :=
  (v.slot G n).mapIso (s n) (a.u _) (a.u _)

variable {v f} in
private lemma ruler_π (a : Aligned p s d B (v.send (Lat.adicFunctor P p) f)) (n i hn) :
    a.shuttle.terms s (std (Ar).R) n i hn =
      (door v f i).hom ≫ applyG (v.π n i hn) ≫ (a.ruler n).hom := by
  dsimp only [door, ruler, Verse.π, Shuttle.terms, Shuttle.bin]
  rw [BinSum.image_map, BinSum.mapIso_hom, BinSum.mapIso_hom]
  erw [BinSum.map_map, BinSum.map_map, id_comp, id_comp]
  rfl

variable {W : P.RAb}
  {V : CochainComplex P.RAb ℤ}
  {b : Frac.obj (some p.val) W ⟶ Frac.obj (some p.val) (V.homology 1)}

lemma pullTip
    (m : Peg V b Ar) (φ : Q p W ⟶ Q p ((G).obj J)) [Mono φ]
    (tip : m.tip ≫ φ = (door v f 0).hom ≫ applyG v.rest ≫ η _) :
    ExactPair (m.tooth 0 ≫ (door v f 0).hom) (applyG v.rest) := by
  have : IsIso (η ((G).obj J)) := (Frac.isLocal_obj _ _).isIso_ι
  rw [← exactPair_comp_mono_iff (η _)]
  exact (exactPair_iff (𝟙 _) (door v f 0).hom φ (id_comp _) tip.symm).mp
    m.even.shortExact.ses.toExactPair

variable {v f}
  (a : Aligned p s d B (v.send (Lat.adicFunctor P p) f))
  {L : Jars s} {w : W ⟶ (s 0).pt} {k : Into s V}
  (h : Dials p s d B L w V k)
  (hb : Focus p s d w V k b)
include a h hb

/-- The arithmetic orientation data on the positive model. In
particular the comparison is by the calibrated component projections,
on the kernel and on the quotient respectively. See `Peg.orientation`
and `Peg.priced`. -/
lemma graticule :
    ∃ m : Peg V b Ar,
      m.rate = altSum p (pad s L w) (split s B) ∧
      (∀ i n hn,
        m.tooth i ≫ (door v f i).hom ≫ applyG (v.π n i hn) ≫ η _ =
          ♭ (tot.π _ _ hn ≫ k n ≫ (a.ruler n).inv)) ∧
      m.tip ≫ ♭ (w ≫ (a.ruler 0).inv ≫ applyG v.seat.inv) =
        (door v f 0).hom ≫ applyG v.rest ≫ η _ := by
  obtain ⟨m, c, base, tip⟩ := h.peg (X := Ar) hb a.fits a.square
  have pins : m.tip ≫ ♭ (w ≫ (a.ruler 0).inv ≫ applyG v.seat.inv) =
      (door v f 0).hom ≫ applyG v.rest ≫ η _ := by
    rw [Functor.map_comp, ← assoc, tip, assoc, Frac.ι_map, a.ruler_π, assoc,
      assoc, assoc, Iso.hom_inv_id_assoc, Verse.rest, Functor.map_comp, assoc]
  refine ⟨m, c, fun i n hn => ?_, pins⟩
  rw [← assoc (tot.π _ n hn), Functor.map_comp, ← base, assoc, assoc,
    Frac.ι_map, a.ruler_π, assoc, assoc, Iso.hom_inv_id_assoc]

end Aligned

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity
