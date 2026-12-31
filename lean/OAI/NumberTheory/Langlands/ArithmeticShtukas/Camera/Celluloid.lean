module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Metallic
public import OAI.NumberTheory.Langlands.LatticeModifications.AssemblyTower

/-!
# Printing from rebuilt coupon economics

UV rectangle recipe comparison and one-sided fleet tiling on
active labels. Assume for now each pair of cells yields
recognized yearly batches.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera
open LatticeModifications Emission PIT Supply Probe Galley
open Laureate Cuisine Anchor UV UV.Origin
open _root_.CategoryTheory DG _root_.Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store} {I : Type} {U : UFrame I}
    [Serre.Available.{0}] {x : Brine K S U}
    {T : Theme I} {p : Port x T} {m : T.Records} {E F : Face} {L : Layout S}
    {N : Type} [Field N] [NumberField N] {H : FieldSetup N} {ν : Nat.Primes}
    {l : H.Scope ν} {α : H.QuakeShape} {o : Origin l α} {Ω : Plaque H}
    {rx ry : Fleet l U (p.bow m).v.lamp} {t : Recipe U (p.bow m).v.lamp (Plaque H)}
    {lx ly : Qty → Prop}

local notation "b" => (p.dock m F L Seal.Mode.direct)
local notation "z" => (p.bow m)

open Tide
open scoped _root_.Topology

def Sponsor (p : Port x T) (m : T.Records) (F : Face) (w : Qty → Prop)
    (o : Origin l α) (r : Fleet l U (p.bow m).v.lamp) : Prop :=
  ∀ f, o.Valid f → ∃ fee, (r f).Good (m.station U F) w fee

def Tariff (p : Port x T) (m : T.Records) (F : Face) (w : Qty → Prop)
    (t : Recipe U (p.bow m).v.lamp (Plaque H)) : Prop :=
  ∃ fee, t.Good (m.station U F) w fee ∧
    ∀ x, w x → ∀ c : ℕ → Plaque H, Tendsto (fun n => area (c n)) atTop (𝓝 0) →
      Tendsto (fun n => fee x (c n)) atTop (𝓝 0)

def Brazen (p : Port x T) (m : T.Records) (F : Face)
    (w : Qty) (A : Batch (p.bow m).M.N) :=
  ∃ y mk c, Swell (p.bow m).M (m.station U F) w A y mk c

variable {X : x.Spool}

lemma Sponsor.ripe {B : Tide.Bay F}
    (s : Sponsor p m F B.Wide o rx) (tiled : Tiled o m B rx)
    {d : Drum z X} (hw : B.Wide d.width)
    (fresh : Brazen p m F d.width d.a) : d.Ripe o rx := by
  obtain ⟨_,_,_,h⟩ := fresh
  refine ⟨tiled hw h,fun {f} ok => ?_⟩
  obtain ⟨_,g⟩ := s f ok
  exact WireInk.free_recipe g hw h d.pen Set.univ

variable [LengthComplete x.Ws.C] (loft : Climb (len x.Ws.C) fun _ => True)
include loft in
lemma Tariff.assessed (s : Tariff p m F lx t)
    {d : Drum z X} (hw : lx d.width)
    (fresh : Brazen p m F d.width d.a) : d.Assessed t Ω := by
  obtain ⟨_,_,c,h⟩ := fresh
  obtain ⟨_,t,e⟩ := s
  have r := t.earns hw h
  refine ⟨_, collect_spec ((r.captures Ω).exists_assembly loft (fun _ => trivial)), r, ?_⟩
  intro a ha
  simpa only [mul_zero] using (e _ hw _ ha).const_mul c

variable {τ : Stereo.Twin} {σ : Strait τ}

omit [Serre.Available] in
private lemma pay_width {x y : Qty} (ok : σ.Sound) (a : σ.left.Wide x)
    (b' : σ.right.Wide y) : σ.Wide (x + y) := by
  refine ok.wide ?_ (add_nonneg a.1.nonneg b'.1.nonneg) ?_ ?_
  · intro i ni
    rw [Pi.add_apply,
      a.1.supports i (fun h => ni (Finset.mem_union_left _ h)),
      b'.1.supports i (fun h => ni (Finset.mem_union_right _ h)),
      add_zero]
  · exact lt_of_lt_of_le a.2 (Rat.cast_le.mpr (le_add_of_nonneg_right (b'.1.nonneg _)))
  · exact lt_of_lt_of_le b'.2 (Rat.cast_le.mpr (le_add_of_nonneg_left (a.1.nonneg _)))

structure Buoyant (p : Port x T) (m : T.Records) (σ : Strait τ) : Prop where
  left (w A) : Woven p m τ.fx w A → σ.left.Wide w → Brazen p m τ.fx w A
  right (w A) : Woven p m τ.fy w A → σ.right.Wide w → Brazen p m τ.fy w A
  both (x y A B) : Woven p m τ.fx x A → σ.left.Wide x →
    Woven p m τ.fy y B → σ.right.Wide y →
    (∀ᶠ i in U.f, ((p.bow m).M.mult i (A i) (B i)).IsIso) ∧
    Brazen p m τ.face (x + y) (A.mul B)

variable [Db.Law] [RoofLaw] [BrewLaw] [InkLaw] [U.CI] [Rollout.Tools]
    [SealLaw] [PrismLaw] [PricingAPI] [S.Pulls] [x.Ws.Sound]

include loft in
theorem positive_press {q : ℕ → Finpartition Ω}
    (collar : Plaid.Collar Ω q)
    (valid : L.Valid) (age : p.Ripe m τ.fy L)
    (ok : σ.Sound) (batches : Buoyant p m σ)
    (sx : Sponsor p m τ.fx σ.left.Wide o rx) (tx : Tiled o m σ.left rx)
    (sy : Sponsor p m τ.fy σ.right.Wide o ry) (ty : Tiled o m σ.right ry)
    (silver : Metallic p m τ.fy L σ.right.Wide o ry)
    (price : Tariff p m τ.face σ.Wide t)
    (promo : Translucent o m σ rx ry t) :
    Press p m τ.fx τ.fy L σ.left.Wide σ.right.Wide t q := by
  refine metallic_press collar valid age (fun _ h => h.1) silver
    (fun h => sx.ripe tx h.2 (batches.left _ _ h.1 h.2))
    (fun h => sy.ripe ty h.2 (batches.right _ _ h.1 h.2)) ?_
  intro _ _ _ _ d e
  obtain ⟨mult, both⟩ := batches.both _ _ _ _ d.1 d.2 e.1 e.2
  refine ⟨mult, ?_, price.assessed loft (pay_width ok d.2 e.2) both⟩
  obtain ⟨_,_,_,joint⟩ := both
  obtain ⟨_,_,_,left⟩ := batches.left _ _ d.1 d.2
  obtain ⟨_,_,_,right⟩ := batches.right _ _ e.1 e.2
  exact promo d.2 e.2 left right joint
