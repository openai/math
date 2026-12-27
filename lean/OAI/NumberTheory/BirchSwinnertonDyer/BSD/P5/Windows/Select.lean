module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Bearings
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Cabins
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Freight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.RankApproxBan
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Express
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Collect


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open scoped ENNReal

namespace BSD.P5.Windows

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol

open P3 Jensen Germ Paired P4.Relative

/-! ### Merging coarse and fine constants -/

namespace Tariff

private structure Above (d e : Tariff) : Prop where
  c : e.c ≤ d.c
  ε : d.ε ≤ e.ε
  P : ∀ x, e.P x ≤ d.P x

private lemma merge (d e : Tariff) : ∃ D, Above D d ∧ Above D e := by
  refine ⟨⟨max d.c e.c, d.c_pos.trans_le (le_max_left ..),
    min d.ε e.ε, lt_min d.ε_pos e.ε_pos, d.P + e.P⟩,?_,?_⟩
  · exact ⟨le_max_left .., min_le_left .., fun _ =>
      le_add_of_nonneg_right (e.P.nonneg _)⟩
  · exact ⟨le_max_right .., min_le_right .., fun _ =>
      le_add_of_nonneg_left (d.P.nonneg _)⟩

private lemma Above.transfer
    {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    {d e : Tariff} {a T N : ℝ} {p : Loft} {X : C} {f : ℂ → (X ⟶ X)}
    (hle : Above d e) (hT : 0 ≤ T) (hN : 0 ≤ N)
    (h : Seal a e T N p f) : Seal a d T N p f where
  plane z t ht := by
    refine (h.plane z t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    have : e.G p z ≤ d.G p z := add_le_add le_rfl (hle.P _)
    have := e.G_at_least_zero p z
    have := d.G_at_least_zero p z
    have := p.nonneg
    have := hle.ε
    have := hle.c
    unfold plane
    gcongr
  lit z t ht hz := by
    refine (h.lit z t ht (hz.imp_left fun h' => (hle.P _).trans h')).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have := hle.ε
    unfold lit
    gcongr

end Tariff

/-! ### Recipe for the choice of models -/

variable {P : Probe.{0}} [P.Saturated]

section

variable {I : Type*} {T N : I → ℝ} {X : I → EntCat (Ban ℂ P)}
  {W b : ∀ i, X i ⟶ X i} {B : ℝ}

def Coach.cabin (h : Coach Ban.rank T N W)
    (i : I) (b : X i ⟶ X i) (m : Mask b (W i)) : Cabin P where
  X := X i
  W := W i
  b := b
  mask := m
  K := h.K i
  timely := h.timely i
  nonneg := h.nonneg i
  poly := by
    obtain ⟨M,_,hR⟩ := h.fares.caliber.rank
    refine ⟨Growth.const (Real.exp (M * pace (T i + N i))) *
      (1 + Growth.id), fun _ x hx => ?_⟩
    simpa [max_eq_right hx] using hR i x hx

/-- Witness for the fine branch after specializing Itinerary. -/
structure Fixture (T N : I → ℝ) {X : I → EntCat (Ban ℂ P)}
    (W b : ∀ i, X i ⟶ X i) (B : ℝ) where
  t₀ : ℝ
  g (i : Low T N B t₀) : Grow (X i.1)
  premium : Premium Ban.rank (fun i => T i.1) (fun i => N i.1)
    (fun i => (g i).enlarge (W i.1))
  b' (i : Low T N B t₀) : (g i).Y ⟶ (g i).Y
  widen (i : Low T N B t₀) : Widen (g i) (b i.1) (b' i)

namespace Fixture

variable (u : Fixture T N W b B) (h : Coach Ban.rank T N W)
  (m : ∀ i, Mask (b i) (W i))

/-- Fine presentation on the low slice, using the prescribed extension. -/
def wide (i : Low T N B u.t₀) : Cabin P :=
  u.premium.toCoach.cabin i (u.b' i) ((u.widen i).mask (m i.1))

def Uses (i : I) (p : Loft) : Prop :=
  u.t₀ ≤ T i ∧ N i < (⌊B * T i⌋ : ℤ) ∧ p = .ground

abbrev slot {i : I} {p : Loft} (e : u.Uses i p) : Low T N B u.t₀ :=
  ⟨i, e.1, e.2.1.le.trans (Int.floor_le _)⟩

open scoped Classical in
/-- Choice at any index: widen at ground before the cutoff (for
sufficiently large horizons), otherwise use the original. -/
def pick (i : I) (p : Loft) : Cabin P :=
  if e : u.Uses i p then u.wide m (u.slot e) else h.cabin i (b i) (m i)

lemma compares (i : I) (p : Loft) (j : Precision.Index) (D : Disk) :
    SameDefect ((O j D).map ((u.pick h m i p).pivot p))
      ((diskRealization j D).map (𝟙 _ + b i ≫ W i)) := by
  unfold pick
  by_cases e : u.Uses i p
  · rw [_root_.dite_eq_left e]
    let k := u.slot e
    exact ((u.wide m k).compare p j D).trans ((u.widen k).defect _ (W i))
  · rw [_root_.dite_eq_right e]
    exact (h.cabin i (b i) (m i)).compare p j D

end Fixture

lemma Coach.picking (h : Coach Ban.rank T N W) (f : Freight T N W)
    (m : ∀ i, Mask (b i) (W i)) {a : ℝ} (ha : 0 < a) :
    ∃ B ≥ 1, ∀ u : Fixture T N W b B, ∃ d : Tariff, ∃ t ≥ u.t₀,
      ∀ i, t ≤ T i → ∀ p,
        let c := u.pick h m i p
        Seal a d (T i) (N i) p (packed c.W c.K p) := by
  obtain ⟨B,hB,d,t₁,hd⟩ := h.collect (f.rectangle h) ha
  refine ⟨B,hB,fun u => ?_⟩
  obtain ⟨f,t₂,hf⟩ := u.premium.collect Ban.shrinkRank_id_le ha
  obtain ⟨D,hd',hf'⟩ := Tariff.merge d f
  refine ⟨D,max u.t₀ (max t₁ t₂),le_max_left ..,fun i hi p => ?_⟩
  obtain ⟨ht₀,ht⟩ := max_le_iff.mp hi
  obtain ⟨ht₁,ht₂⟩ := max_le_iff.mp ht
  have hT := zero_le_one.trans (h.horizon i)
  have hN := h.degree i
  unfold Fixture.pick
  by_cases e : u.Uses i p
  · have := e.2.2
    subst p
    rw [_root_.dite_eq_left e]
    exact hf'.transfer hT hN (hf (u.slot e) ht₂)
  · rw [_root_.dite_eq_right e]
    refine hd'.transfer hT hN (hd i ht₁ p (fun hp => ?_))
    exact le_of_not_gt (fun hg => e ⟨ht₀,hg.trans (Int.sub_one_lt_floor _),hp⟩)

end

/-! ### Results on a family of long recurrences -/

/-- Indexed family with idempotents. -/
structure Caravan (P : Probe.{0}) [P.Saturated] (I : Type*) where
  T : I → ℝ
  Q : I → Pair (EntCat (Ban ℂ P)) ℤ
  b (i) : Q i ⟶ Q i
  idem (i) : b i ≫ b i = b i

namespace Caravan

variable {I : Type*} (F : Caravan P I)

abbrev horizon : I × ℤ → ℝ := fun i => F.T i.1
abbrev degree : I × ℤ → ℝ := fun i => |(i.2:ℝ)|
abbrev W (i : I × ℤ) := (F.Q i.1).blocks.p i.2 - 𝟙 _
abbrev β (i : I × ℤ) := (F.b i.1).f i.2

abbrev Ticket : Prop :=
  Itinerary Ban.rank F.horizon degree F.W F.β ∧ Freight F.horizon degree F.W

/-- Given coarse data, choose B. Then for every fixture for B
(premium data and extension) we have: uniform timing and threshold;
for large horizons, reports for our prescribed pivots. -/
theorem recipe (h : Coach Ban.rank F.horizon degree F.W)
    (f : Freight F.horizon degree F.W)
    (m : ∀ i, Mask (F.β i) (F.W i)) {a : ℝ} (ha : 0 < a) :
    ∃ B ≥ 1, ∀ u : Fixture F.horizon degree F.W F.β B, ∃ τ : Timing, ∃ t ≥ u.t₀,
      ∀ i, t ≤ F.T i →
        Report a τ (F.T i) (F.b i) (F.idem i)
          (fun n => (u.pick h m (i,n) .ground).pivot .ground) := by
  obtain ⟨B,hB,main⟩ := h.picking f m (show 0 < a+1 by positivity)
  refine ⟨B,hB,fun u => ?_⟩
  obtain ⟨d,t,ht,hd⟩ := main u
  obtain ⟨s⟩ := Sextant.available d
  refine ⟨s.timing a, max t s.start, ht.trans (le_max_left ..), fun i hi => ?_⟩
  obtain ⟨hit,his⟩ := max_le_iff.mp hi
  refine s.report his (F.idem i) (F := fun p n => (u.pick h m (i,n) p).pivot p) ?_ ?_
  · intro p
    constructor
    · intro n
      rw [Cabin.pivot, add_sub_cancel_left]
      exact Cabin.restricted_nuc ..
    · intro n
      simp only [Cabin.pivot, Functor.map_add, CategoryTheory.Functor.map_id,
        add_sub_cancel_left]
      exact Cabin.restricted_seal _ _ (hd (i,n) hit p)
  · intro p j D n
    rw [Pair.mask_p]
    exact u.compares h m (i,n) p j D


/-- Both estimates on the potential. -/
theorem estimates (ticket : F.Ticket) {a : ℝ} (ha : 0 < a) :
    ∃ τ : Timing, ∃ t, ∀ i, t ≤ F.T i →
      ∀ φ, Plots default (F.b i) φ →
        ∃ μ, Measured a τ (F.T i) φ μ := by
  obtain ⟨h⟩ := ticket.1.coach
  obtain ⟨B,_,main⟩ := F.recipe h ticket.2 ticket.1.mask ha
  obtain ⟨t₀,g,b',⟨p⟩,e⟩ := ticket.1.install B
  obtain ⟨τ,t,_,ht⟩ := main ⟨t₀,g,p,b',e⟩
  exact ⟨τ,t,fun i hi _ hφ => ⟨_,((ht i hi).original hφ).2⟩⟩

end Caravan

end BSD.P5.Windows

end OAI.NumberTheory.BirchSwinnertonDyer
