module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Casting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Prediction


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive

namespace BSD.P4.Rec

variable {C : Type*} [Category C] [Abelian C] [HasLimitsOfSize.{0,0} C]

open Rope P3.Paired

variable {P : Config}

/-- One application of the script theorem (meromorphic or germ). -/
structure World (s : Script P) (C : Type*) [Category C] [Abelian C] [HasLimitsOfSize.{0,0} C] where
  sys : Sys P C
  law : sys.Laws
  F : Expansion law
  X : Pair C ℤ
  line : Lines sys X.R
  realizes : s.Realizes X line
  x : Sums X.R
  ok : s.Correct F

variable {s : Script P}

namespace World
variable (W : World s C)

abbrev cx := W.X.complex' W.x

lemma pred : s.Prediction W.F W.X W.line W.x :=
  W.ok.prediction W.realizes _

abbrev q := W.pred.projection

abbrev cell := W.sys.cell
abbrev zone := W.sys.zone
abbrev eye (k n i) := W.F.select n ≫ W.F.probe k n i
abbrev read (n i) := s.read W.line W.x n i

lemma q_f (n) : W.q.f n = ∑ i, W.eye 1 n i ≫ W.read n i := by
  rw [q, Script.Prediction.projection_f, Script.project, Script.row,comp_sum]
  simp only [eye,assoc,read]

@[reassoc] lemma zone_read (n i) : W.zone 1 n i ≫ W.read n i = W.read n i := by
  have h := W.ok.sound.supports
  simp [zone, read, Script.read, BinSum.comp_lift, comp_sum, h.pre_readOld_assoc,
          h.pre_readNew_assoc]

lemma read_one :
    W.read 1 first =
    W.sys.arr (P.cellShrink (Nat.zero_le 1) 1 first).le ≫
      W.line.give 1 first ≫ (W.x 1).inr := by
  simp [read,Script.read,BinSum.lift]
  erw [show (default : Center 1) = first by rfl, W.ok.sound.initial]

variable {A B : C} {k n} (u : Stencil W.sys k n A)

lemma face :
    u.face W.F = ∑ i, W.eye k n i ≫ W.zone k n i ≫ u.entry i := by
  rw [Stencil.face,Stencil.localize,comp_sum]
  simp only [eye,zone,assoc]

lemma back (a : A ⟶ B) (v : (W.x n).pt ⟶ B)
    (h : u.face W.F ≫ a = W.q.f n ≫ v) :
    u.delayed s W.line W.x ≫ a = (W.X.shiftIter W.x (k+1)).f n ≫ v := by
  let u' : Stencil W.sys k n B := ⟨fun i => u.entry i ≫ a⟩
  have h' : u'.face W.F = s.project W.F W.line W.x n ≫ v := by
    simpa [W.face, sum_comp, u', q] using! h
  simpa [Stencil.delayed,sum_comp,u'] using W.pred.back u' v h'

end World

namespace Deck.Optic.Repair
variable {W : World s C} {r : Radii} {K Cpt L : CochainComplex C ℤ}
  {D : Deck r W.cx K} {Q : D.Optic Cpt} {H : Head C}
  (S : Q.Repair L H)

/-- Stencil realizing the patched map on meromorphic cochains.
This is where we use locality of the correction. -/
structure Mirror (f : W.F.complex ⟶ Cpt) (k : ℕ) where
  u n : Stencil W.sys k n (S.cx.X n)
  loc n : (f ≫ S.patch).f n = (u n).face W.F
  w : ∀ i, (W.x i).pt ⟶ H.val i
  first : (f ≫ S.patch).f 1 = W.q.f 1 ≫ S.tap w 1
  reads : Q.Reads f W.q
  empty : IsZero (W.x 0).pt

namespace Mirror
variable {S} {f : W.F.complex ⟶ Cpt} {k : ℕ} (m : S.Mirror f k)

@[instance_reducible]
def cast : S.Casting (k+1) where
  slow := W.pred.via _ _ m.loc
  w := m.w
  one := W.pred.back _ _ ((m.loc 1).symm.trans m.first)
  high i := by
    rw [W.pred.via_f]
    apply W.back
    rw [← m.loc,S.patch_high m.reads,S.tap_high]
  empty := m.empty

lemma slow (i) :
    m.cast.slow.f i =
    ∑ j, s.spot W.line W.x k i j ≫ (m.u i).entry j := rfl

end Mirror
end Deck.Optic.Repair

/-- Gain bounds throughout a fixed recurrence and its germ transfer.
All scans are constructed in the execution category. -/
structure Scope (r : Radii) (W G : World s C) where
  tr : Transfer W.sys G.sys
  route : tr.Route W.line G.line
  sums : Sums (fun i => (route.lane i).A)
  high i : SharedCat.IdemSplit ((route.term W.x sums G.x i).tail r.ν)
  clear : ∃ S o, route.Clear s S o ∧ o + 7*P.T ≤ r.o
  base : P.T = r.T
  shrink :
    (tr.star _).Exact (tr.star _) (W.sys.arr (P.cellShrink (Nat.zero_le 1) 1 first).le)

namespace Scope
variable {r : Radii} {W G : World s C} (Z : Scope r W G)

@[instance_reducible]
def gear : Gear r W.X G.X W.x G.x where
  lane := Z.route.lane
  a := Z.sums
  high := Z.high
  gain i := by
    obtain ⟨_,_,h,e⟩ := Z.clear
    rw [W.realizes.blocks,← Z.base]
    exact (h.delta ..).relax e le_rfl le_rfl
  link i := by
    rw [W.realizes.blocks,G.realizes.blocks]
    exact Scan.term_link _ _ _ _ (Z.route.blocks s) i

abbrev D := Z.gear.deck
abbrev deckScan := Z.D.s
abbrev scan k n i := Z.tr.star (P.cell k n i)

lemma read_gain (n i) :
    (Z.scan 1 n i).Gain (Z.deckScan n) (W.read n i) r.o 0 (4*r.T) := by
  obtain ⟨_,_,h,e⟩ := Z.clear
  rw [← Z.base]
  exact (h.read ..).relax e le_rfl le_rfl

lemma read_link (n i) :
    (Z.scan 1 n i).Link (Z.deckScan n) (W.read n i) (G.read n i) :=
  Z.route.read ..

lemma read_exact :
    (Z.scan 1 1 first).Exact (Z.deckScan 1) (W.read 1 first) := by
  obtain ⟨_,_,h,_⟩ := Z.clear
  intro o
  rw [W.read_one]
  exact Z.shrink.comp_gain ((h.give 1 first o).comp_exact (Scan.strict_inr ..).exact)

def run (n i) : (Z.scan 1 n i).A ⟶ Z.D.A n :=
  (Z.scan 1 n i).matrix (Z.deckScan n) (W.read n i) r.o

lemma flight (n i) :
    (Z.scan 1 n i).Flight (Z.deckScan n).toTrim (Z.run n i) 0 (4*r.T) :=
  (Z.read_gain n i).flight

@[reassoc]
lemma on_mer (n i) :
    (Z.scan 1 n i).p ≫ Z.run n i =
      W.read n i ≫ (Z.deckScan n).p ≫ (Z.deckScan n).tail r.o :=
  (Z.read_gain ..).matrix

@[reassoc]
lemma start (n i) :
    (Z.scan 1 n i).tail r.z ≫ Z.run n i = Z.run n i := by
  have m : (Z.deckScan n).From r.o (Z.run n i) := Scan.matrix_from ..
  rw [← m.tail,(Z.flight ..).tail (by radii r)]

@[reassoc]
lemma on_germ (n i) :
    (Z.scan 1 n i).germ.j ≫ Z.run n i = G.read n i ≫ (Z.deckScan n).germ.j :=
  (Z.read_gain ..).matrix_germ (Z.read_link ..)

@[reassoc]
lemma at_zone (n i) :
    W.zone 1 n i ≫ (Z.scan 1 n i).p ≫ Z.run n i =
      (Z.scan 1 n i).p ≫ Z.run n i := by rw [on_mer, W.zone_read_assoc]

end Scope
namespace Trim.Flight
variable {C : Type*} [Category C] [Preadditive C] {A B : C} {S : Trim A} {T : Trim B}
  {f : A ⟶ B}

@[reassoc]
lemma tight (h : S.Flight T f 0 0) (a) :
    S.tail a ≫ f = f ≫ T.tail a := by
  have k := (h.high (S.tail_from a)).tail
  rw [assoc,add_zero,h.tail (by simp)] at k
  exact k.symm

end Trim.Flight

namespace Scope
variable {r : Radii} {W G : World s C} (Z : Scope r W G)

@[reassoc]
lemma run_single {a} (ha : r.o ≤ a) :
    (Z.scan 1 1 first).p ≫ (Z.scan 1 1 first).tail a ≫ Z.run 1 first =
    W.read 1 first ≫ (Z.deckScan 1).p ≫ (Z.deckScan 1).tail a := by
  rw [show _ ≫ Z.run _ _ = Z.run _ _ ≫ _ from (Z.read_exact r.o).flight.tight a,
    on_mer_assoc, (Z.deckScan _).tail_tail ha]

/-- Tier-1 probe of the compact objects, from frequency z onward. -/
structure Probe (Cpt : CochainComplex C ℤ) where
  z (n i) : Cpt.X n ⟶ (Z.scan 1 n i).A
  f : W.F.complex ⟶ Cpt
  g : G.F.complex ⟶ Cpt
  mer n i : f.f n ≫ z n i =
    W.eye 1 n i ≫ (Z.scan 1 n i).p ≫ (Z.scan 1 n i).tail r.z
  germ n i : g.f n ≫ z n i =
    G.eye 1 n i ≫ (Z.scan 1 n i).germ.j

namespace Probe

variable {Z} {Cpt : CochainComplex C ℤ} (B : Z.Probe Cpt)

attribute [reassoc] mer germ

def optic : Z.D.Optic Cpt where
  ray t n := ∑ i, B.z n i ≫ (Z.scan 1 n i).tail t ≫ Z.run n i
  ray_from t n := by
    rw [Trim.From,sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (((Z.flight _ _ |>.high ((Z.scan _ _ _).tail_from t)).pre _).mono (by simp)).tail
  ray_below h n := by
    rw [Trim.Below, ← Finset.sum_sub_distrib, sum_comp]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← comp_sub, ← sub_comp]
    exact (((Z.flight ..).low ((Z.scan _ _ _).band_below h)).pre _).tail

lemma ray (t n) :
    B.optic.ray t n = ∑ i, B.z n i ≫ (Z.scan 1 n i).tail t ≫ Z.run n i := rfl

lemma part (t u n) :
    B.optic.part t u n = ∑ i, B.z n i ≫ (Z.scan 1 n i).band t u ≫ Z.run n i := by
  simp [Deck.Optic.part,ray,Trim.band,Finset.sum_sub_distrib]

@[reassoc]
lemma f_ray {t} (h : r.z ≤ t) (n) :
    B.f.f n ≫ B.optic.ray t n =
    ∑ i, W.eye 1 n i ≫ (Z.scan 1 n i).p ≫ (Z.scan 1 n i).tail t ≫ Z.run n i := by
  simp [ray,comp_sum,B.mer_assoc,Trim.tail_tail_assoc _ h]

lemma reads : B.optic.Reads B.f W.q := by
  intro n
  rw [f_ray _ le_rfl,W.q_f]
  simp [Z.start,Z.on_mer,sum_comp]

lemma links : B.optic.Links B.g G.q := by
  intro t n
  rw [G.q_f]
  simp [ray,comp_sum,sum_comp,B.germ_assoc,Z.on_germ]

lemma one :
    B.f.f 1 ≫ B.optic.ray r.ν 1 =
      W.q.f 1 ≫ (Z.deckScan 1).p ≫ (Z.deckScan 1).tail r.ν := by
  rw [B.f_ray (by radii r),W.q_f]
  simp only [Fintype.sum_unique]
  rw [show (default : Center 1) = first by rfl,Z.run_single (by radii r), ← assoc (W.eye ..)]

/-- First-coordinate test for building a Mirror. -/
lemma first {L : CochainComplex C ℤ} {H : Head C}
    (S : B.optic.Repair L H) (w : ∀ i, (W.x i).pt ⟶ H.val i)
    (h : B.f.f 1 ≫ S.low.f 1 ≫ S.col.v.f 1 = W.q.f 1 ≫ w 1) :
    (B.f ≫ S.patch).f 1 = W.q.f 1 ≫ S.tap w 1 := by
  change B.f.f 1 ≫ S.patch.f 1 = _
  apply S.hom_ext
  · rw [assoc,S.patch_fst,h,assoc,S.tap_fst]
  · rw [assoc,assoc,S.tap_toA,Deck.Optic.Repair.toA,reassoc_of% S.patch_one, Deck.Optic.aim_ι]
    exact B.one

end Probe
end Scope

end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
