module

public import OAI.NumberTheory.Langlands.BlochKato.Positive.Growth.Results
import OAI.NumberTheory.Langlands.BlochKato.Positive.Growth.Parts
public import OAI.NumberTheory.Langlands.BlochKato.Positive.Growth.Primitives
import OAI.NumberTheory.Langlands.BlochKato.Positive.Growth.TraceData.Threshold
import OAI.NumberTheory.Langlands.FiniteTranslates.TranslatesBasic

/-!
# Growth from characters and prime inputs
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Positive.Growth
open FRep Filter

variable [PeriodRings] [GeoAPI] {p : ℕ} [Fact p.Prime]

local notation "k" => QpBar p
local notation "G" => AbsGal ℚ

variable {X : FRep (QpBar p) G} {P : Set ℝ} {f g : G → QpBar p}

theorem mem_weights {w : ℝ} :
    w ∈ weights X ↔ ∃ i : Irr k G, i ∈ X.factors ∧ w = i.out.arithWeight := by
  constructor
  · rintro ⟨Y, h, q, rfl⟩
    have e : Y.Iso (Y.irr h).out := Y.out_cl.symm
    exact ⟨_, (irr_mem_factors X h).mpr q, by rw [arithWeight, arithWeight, e.ht, e.dim]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, i.simple_out, (mem_factors ..).mp hi, rfl⟩

def In (P : Set ℝ) (i : Irr k G) : Prop :=
  i.out.Geometric ∧ (i.out.arithWeight : ℝ) ∈ P

theorem in_iff (geo : X.Geometric) :
    Supports (In (p := p) P) X ↔ weights X ⊆ P := by
  constructor
  · intro h w hw
    obtain ⟨i, hi, rfl⟩ := mem_weights.mp hw
    exact (h i hi).2
  · intro h i hi
    exact ⟨geo.of_subquotient ((mem_factors ..).mp hi), h (mem_weights.mpr ⟨i, hi, rfl⟩)⟩

theorem part_piece (fin : FiniteTranslates f) (geo : (translateRep fin).Geometric)
    (pce : Part (In (p := p) P) f g) : Piece P f g := by
  have geometric (u) (hu : u ∈ translateSpan f) (k' : FiniteTranslates u) :
      (translateRep k').Geometric := by
    obtain ⟨_, q⟩ := subquotient_on_span fin hu
    exact geo.of_subquotient q
  have gg := geometric g ((pce.characterization _).mp (mem_translateSpan _)).1 pce.finite
  refine ⟨?_, pce.invariant, pce.finite, pce.semisimple, gg,
    (in_iff gg).mp pce.supports, fun u => ?_⟩
  · obtain ⟨s, c, hs, eq⟩ := pce.expansion
    exact ⟨s, inferInstance, (fun i => i.1.out), (fun i => c i),
      fun i => ⟨i.1.simple_out, hs _ i.2⟩, fun x => (eq x).trans (s.sum_attach _).symm⟩
  · rw [pce.characterization]
    exact and_congr_right fun h => exists_congr fun k' => in_iff (geometric u h k')

omit [GeoAPI] in
theorem unique_split {w : ℝ} {g₁ g₂ l₁ l₂ : G → k}
    (h : IsSplit f w g₁ l₁) (h' : IsSplit f w g₂ l₂) : (g₁, l₁) = (g₂, l₂) := by
  have gm : g₂ ∈ translateSpan g₁ := by
    rw [h.top_part.characterization, ← h'.top_part.characterization]
    exact mem_translateSpan _
  have lm : l₂ ∈ translateSpan l₁ := by
    rw [h.lower_part.characterization, ← h'.lower_part.characterization]
    exact mem_translateSpan _
  have e : g₁ - g₂ = l₂ - l₁ := by
    rw [sub_eq_sub_iff_add_eq_add, ← h.eq, add_comm, ← h'.eq]
  have z := Submodule.disjoint_def.mp h.disjoint _
    (Submodule.sub_mem _ (mem_translateSpan _) gm)
    (by rw [e]; exact Submodule.sub_mem _ lm (mem_translateSpan _))
  rw [sub_eq_zero.mp z, sub_eq_zero.mp (e.symm.trans z)]

omit [GeoAPI] in
theorem independent_of_geometric (fin : FiniteTranslates f)
    (geo : (translateRep fin).Geometric) : Independent f := by
  let X := translateRep fin
  filter_upwards [geo.finitelyRamified] with v hv x hx
  let a := AbsGal.aFrob v.Comp
  have e := hv (x * a⁻¹) ((AbsGal.mem_inertia ..).mpr (by simp [hx, a]))
  have e' : X.ρ (v.loc.galMap x) = X.ρ v.aFrob := by
    change (X.loc v).ρ x = (X.loc v).ρ a
    rw [← show x * a⁻¹ * a = x from by simp, map_mul, e, one_mul]
  rw [← fin.ev_one_ρ_vec, ← fin.ev_one_ρ_vec v.aFrob, e']

/-- Inputs to chain together with characters. -/
public structure Inputs (p : ℕ) [Fact p.Prime] : Prop where
  matches_weight : ∀ X : FRep (QpBar p) G, X.Geometric → WeightsMatch X
  descent : ∀ {f : G → QpBar p} (h : FiniteTranslates f), (translateRep h).IsContinuous →
    ∃ K : IntermediateField ℚ_[p] (QpBar p), FiniteDimensional ℚ_[p] K ∧ ∀ x, f x ∈ K
  data : ∀ s : Finset (Irr (QpBar p) G), (∀ i ∈ s, i.out.Geometric) →
    ∃ (ι : QpBar p ≃+* ℂ) (T : TraceData ι s),
      (∀ i, T.weight i = i.val.out.arithWeight / 2) ∧ (∀ i, T.f i = i.val.out.aFrobTrace)

public theorem assemble [WeightFiltrationTheory] (input : Inputs p)
    (hf : GeoClass f) : Result f := by
  obtain ⟨fin, geo, ss, s, c, hs, eq⟩ := characters hf
  obtain ⟨t, d, ht, hd, h⟩ := Expansion.trim fin ⟨s, c, fun i hi => (hs i hi).1, eq⟩
  have mem (w : ℝ) : w ∈ weights (translateRep fin) ↔
      ∃ i : Irr k G, i ∈ t ∧ w = i.out.arithWeight := by simp only [mem_weights, ht]
  have g (i) (hi : i ∈ t) : i.out.Geometric :=
    geo.of_subquotient ((mem_factors ..).mp ((ht i).mp hi))
  refine ⟨fin, input.descent _ geo.isContinuous, independent_of_geometric _ geo,
    geo, ss, ?_, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨_, q⟩ := subquotient_on_span fin hu
    exact ⟨_, geo.of_subquotient q⟩
  · intro S δ γ a hδ hγ
    obtain ⟨ι, T, wt, tr⟩ := input.data t g
    have eq' (v : FinPlace ℚ) : f v.aFrob = ∑ i : t, d i * T.f i v := by
      simp_rw [tr]
      exact (h _).trans (t.sum_attach _).symm
    rw [T.admissible_iff (fun i => d i) hδ hγ (fun i => hd i i.2) eq']
    simp only [wt, div_le_iff₀' (zero_lt_two' ℝ), upperBounds, Set.mem_ofPred_eq, mem]
    exact ⟨fun p _ ⟨i, hi, e⟩ => e ▸ p ⟨i, hi⟩, fun p i => p ⟨i, i.2, rfl⟩⟩
  · intro ne
    obtain ⟨j, hj⟩ := factors_nonempty fin ne
    obtain ⟨i, hi, max⟩ := t.exists_max_image (fun i => (i.out.arithWeight : ℝ))
      ⟨j, (ht j).mpr hj⟩
    have m := (mem _).mpr ⟨i, hi, rfl⟩
    obtain ⟨W, e⟩ := (input.matches_weight _ geo).integral _ m
    refine ⟨W, ?_⟩
    rw [← e]
    refine ⟨m, fun w mw => ?_⟩
    obtain ⟨x, hx, rfl⟩ := (mem _).mp mw
    exact max x hx
  · intro w hw
    have ex : Expansion (fun i => In {w} i ∨ In (Set.Iio w) i) f := by
      refine ⟨t, d, ?_, h⟩
      intro i hi
      rcases (hw ((mem _).mpr ⟨i, hi, rfl⟩)).eq_or_lt with e | e
      · exact .inl ⟨g i hi, e⟩
      · exact .inr ⟨g i hi, e⟩
    obtain ⟨a, b, pa, pb, e, j, dis⟩ := ex.split (fun _ x y => (ne_of_lt y.2) x.2)
    have split : IsSplit f w a b :=
      ⟨part_piece _ geo pa, part_piece _ geo pb, e, j, dis⟩
    exact ⟨(a, b), split, fun _ s => unique_split s split⟩

end OAI.NumberTheory.Langlands.BlochKato.Positive.Growth
