module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wisp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze.Skein
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Tremolo

/-!
# The contact

Realize y and its arch difference and detect compactness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze

open _root_.CategoryTheory CategoryTheory Limits Category
open SharedCat P3.Raw P3.Paired Landing Shore Sound Soundings Rec Splice

set_option maxHeartbeats 30000

variable (B : Basin) (p : Nat.Primes)
variable {Y : Primary} {m : Marking Y}
  (t : m.Contact (Sheet.base B.toContext) (B.rock_valid B.bow))

local notation "Q" => Frac.functor (some p.val)
local notation "T" => Reflex.Torch B.toContext p

lemma summon : ∃ a, (B.flareKnot p).frac.Lash
    (coral p ((B.lane m.E 1).Γ 0 0)).frac (B.wan t) a :=
  Knot.draw _ _ (coral_tie ..) (B.potent_wan t)

def yarn : (Q).obj T ⟶ (Q).obj ((B.lane m.E 1).floe p 0 0) :=
  (summon B p t).choose

lemma lash_yarn : (B.flareKnot p).frac.Lash
    (coral p ((B.lane m.E 1).Γ 0 0)).frac (B.wan t) (yarn B p t) :=
  (summon B p t).choose_spec

/-- arch y − λ in E (arithmetic). -/
abbrev stripe :=
  (B.swipe t ≫ (fog B.R).map (B.laneCoeff m.ι 1).betti) ≫
    ((banks (B.lane m.E)).sum 1).inr

local notation "X" => B.pair m.E
local notation "V" => veil X p

abbrev brim : (Q).obj T ⟶ (Q).obj ((V).R 1) :=
  B.dye p t ≫ (Q).map ((B.veilInc p m).f 1)

/-- arch y − λ in E. -/
abbrev silk : (Q).obj T ⟶ (Q).obj ((V).complex.X 1) :=
  brim B p t ≫ (Q).map biprod.inr

lemma lash_silk :
    (B.flareKnot p).frac.Lash ((soundboard p X).term 1).frac (stripe B t) (silk B p t) :=
  ((B.lash_dye p t).comp ((coral_map p (B.laneCoeff m.ι 1).betti).post Q)).comp
    (((soundboard p X).spread 1).inr.post Q)

lemma brim_eq :
    brim B p t = yarn B p t ≫ (Q).map ((surfaced B.R p).map ((B.lane m.E 1).β 0 0)) -
      (Q).map (B.wickTip p m) := by
  rw [B.wickTip_eq]
  exact ((B.lash_dye p t).comp ((coral_map p (B.laneCoeff m.ι 1).betti).post Q)).settle
    (((lash_yarn B p t).comp ((coral_map p _).post Q)).sub ((B.lash_send p (B.penline m)).post Q))
    (B.cohere t)

lemma silk_bleu :
    B.bleu p t ≫ (Q).map (((air _).map (B.veilInc p m)).f 0) = silk B p t := by
  erw [Basin.bleu, assoc, ← (Q).map_comp, air_map,
    BinSum.inr_map (airFrame _ 0), (Q).map_comp, ← assoc]
  rfl

variable (s : Soundings) (S : Finset Nat.Primes)

/-- The compact arithmetic differential test at these caps. -/
def Short : Prop :=
  ∃ (u : ℝ) (z : B.taper ⟶ (waves (B.lane m.E) u (s.pin S)).term (1+1)), z.Potent ∧
    z ≫ inc (B.lane m.E) u (s.pin S) (1+1) =
      stripe B t ≫ dB (X).blocks 1

variable {s S}

lemma Short.emblem (h : Short B t s S) :
    ∃ (u : ℝ) (z : (Q).obj T ⟶ (Q).obj (floes X p (s.pin S) u (1+1)).pt),
      z ≫ (Q).map (emblem X p (s.pin S) u (1+1)) =
        silk B p t ≫ (Q).map ((V).complex.d 1 (1+1)) := by
  obtain ⟨u, z, hz, e⟩ := h
  obtain ⟨a, ha⟩ := (B.flareKnot p).draw ((pages p X u (s.pin S)).term (1+1))
    (reefSlots_tie ..) hz
  exact ⟨u, a, (ha.comp ((lash_emblem p X _ u (1+1)).post Q)).settle
    ((lash_silk B p t).comp ((lash_dB p X 1).post Q)) e⟩

open Preadditive

variable {Ω : Finset Nat.Primes} (g : Guarded Ω) (e : Entry Ω m.E)
local notation "A" => B.enter g e
local notation "Z" => Lines.plumb (zone A p)

abbrev yarnG : (Q).obj T ⟶ (Q).obj ((Z).G.X 0) :=
  yarn B p t ≫ (Q).map (strand A p)

lemma silk_arch :
    silk B p t = yarnG B p t g e ≫ (Q).map ((Z).arch.f 0) -
      (Q).map (Y := (Z).B.X 0) (B.wisp p m) := by
  erw [silk, brim_eq, yarnG, assoc (yarn B p t), ← (Q).map_comp, strand_arch,
    sub_comp, assoc (yarn B p t), ← (Q).map_comp, ← (Q).map_comp]
  rfl

private lemma compact_aux {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {X₀ Y W H : C}
    {x : F.obj W ⟶ F.obj X₀} {b : W ⟶ Y}
    {a : X₀ ⟶ Y} {d : Y ⟶ H}
    {y : F.obj W ⟶ F.obj Y}
    (eq : y = x ≫ F.map a - F.map b)
    (zero : b ≫ d = 0) :
    y ≫ F.map d = x ≫ F.map a ≫ F.map d := by
  rw [eq, sub_comp, ← F.map_comp b, zero, F.map_zero, sub_zero, assoc]

lemma Short.corner (h : Short B t s S) (k : S ⊆ Ω)
    (zero : B.wisp p m ≫ (V).complex.d 1 (1+1) = 0)
    {v : Ω} (E : Wedge v (zone A p))
    (q : Ω) (hq : (E.c q).lan = s.shallows S (unfurl A) p q.val) :
    yarnG B p t g e ≫ (Q).map ((Z).G.d 0 1) ≫ (Q).map ((E.corner q).f 1) = 0 := by
  obtain ⟨u,z,hz⟩ := h.emblem B p t
  refine pulled_short A p s k u E Q _ z ?_ q hq
  exact hz.trans (compact_aux Q (silk_arch B p t g e) zero)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze
