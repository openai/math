module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Reciprocal
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.DiskRecentering
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Cost
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Sparse

/-!
# Reaching through inversion

Reciprocal chart on the base, price and transport.
Compare Gaussian transport in PeriodBounds.ReturnBounds.DiskRecentering.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodBounds ReturnBounds
open scoped nonZeroDivisors

variable {ι : Type} [Fintype ι]

@[expose] public def blue : ℂ := 2*Complex.I

@[expose] public def Signs {ι : Type} (c : ι → ℂ) : Prop := ∀ i, c i = 1 ∨ c i = -1

open Arith

public lemma cost_blue : Cost 2 2 blue := by
  have h := (Cost.one.add Cost.one).mul Cost.I
  norm_num at h
  exact h

public lemma cost_sign {c : ℂ} (h : c = 1 ∨ c = -1) : Cost 1 0 c := by
  rcases h with rfl|rfl
  exacts [Cost.one,Cost.one.neg]

@[expose] public def inversionLoss (n : ℕ) : ℝ := 1+n*5

variable {E : IntermediateField ℚ ℂ}

private lemma flip_cost
    {c d : ι → E} (hc : Signs (algebraMap E ℂ ∘ c))
    (hd : ∀ i, algebraMap E ℂ (d i) = blue)
    {L : Type} [Field L] [NumberField L] [Algebra E L]
    {x y : ι → L} (h : Flip (algebraMap E L ∘ c) (algebraMap E L ∘ d) x y)
    {H : ℝ} (b : 1 + affineHeight y ≤ H) :
    1 + affineHeight x ≤ inversionLoss (Fintype.card ι) * H := by
  have big : 1 ≤ H := (le_add_of_nonneg_right (affineHeight_nonneg _)).trans b
  rw [inversionLoss,add_mul,one_mul,mul_assoc]
  refine add_le_add big ((affineHeight_le_sum _).trans ?_)
  suffices ∀ i, height (x i) ≤ 5*H by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => this i)
  intro i
  rw [h.symm.formula i]
  apply (height_add_le ..).trans
  simp only [Function.comp_apply,height_inv,height_map]
  have sub := height_sub_le (y i) (algebraMap E L (d i))
  rw [height_map,← height_map (algebraMap E ℂ) (d i),hd] at sub
  have zero : height (c i) ≤ 0 := by
    rw [← height_map (algebraMap E ℂ)]
    exact (cost_sign (hc i)).height
  linarith only [sub,b,big,zero,height_le_affineHeight (Set.finite_range y) i,
    cost_blue.height, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

variable {T S : Type} [CommRing T] [CommRing S] [Algebra E T] [Algebra E S]
    [Algebra T S] [IsScalarTower E T S]

private lemma onto (M : Submonoid T) [IsLocalization M S]
    (s : Sample E S) :
    Function.Surjective (s.point.comp (IsScalarTower.toAlgHom E T S)) := by
  intro z
  obtain ⟨x,rfl⟩ := s.onto z
  obtain ⟨⟨a,b⟩,eq⟩ := IsLocalization.surj M x
  let f := s.point.comp (IsScalarTower.toAlgHom E T S)
  have ne : f b ≠ 0 := ((IsLocalization.map_units S b).map s.point).ne_zero
  have e : s.point x * f b = f a := by
    change _ * s.point (algebraMap T S b) = _
    rw [← map_mul,eq]
    rfl
  change s.point x ∈ f.range
  rw [← mul_inv_cancel_right₀ ne (s.point x),e]
  exact f.range.mul_mem ⟨a,rfl⟩ (f.range.inv_mem_of_algebraic
    (x:=⟨f b,b,rfl⟩) ((Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) _).tower_top ..))

private def pit (c : ι → E) (x : ι → T) := ∏ i, (x i - algebraMap E T (c i))

private lemma pull_request {c d : ι → E} {x : ι → T} {y : ι → S}
    [IsLocalization.Away (pit c x) S]
    (f : Flip (algebraMap E S ∘ c) (algebraMap E S ∘ d)
      (algebraMap T S ∘ x) y)
    {U V : Set (ι → ℂ)}
    (pull : ∀ a b, Flip (algebraMap E ℂ ∘ c) (algebraMap E ℂ ∘ d) a b →
      b ∈ V → a ∈ U)
    {B : Set (T →+* ℂ)}
    (req : Requests U x (algebraMap E ℂ) B) :
    Requests V y (algebraMap E ℂ) ((fun u => u.comp (algebraMap T S)) ⁻¹' B) := by
  intro v hv vb
  have map (t : S →+* ℂ) (ht : t.comp (algebraMap E S) = algebraMap E ℂ) :
      Flip (algebraMap E ℂ ∘ c) (algebraMap E ℂ ∘ d)
        ((t.comp (algebraMap T S)) ∘ x) (t ∘ y) := by rw [← ht]; exact f.map t
  obtain ⟨u,hb,hu,eq⟩ := req (v.comp (algebraMap T S))
    (by rw [RingHom.comp_assoc,← IsScalarTower.algebraMap_eq,hv])
    (pull _ _ (map v hv) vb)
  have lift : IsUnit (u (pit c x)) := by
    rw [pit,map_prod]
    exact IsUnit.prod_univ_iff.mpr fun i => by
      rw [map_sub]
      change IsUnit ((u ∘ x) i - (u.comp (algebraMap E T)) _)
      rw [eq,hu]
      exact (map v hv).unit i
  let w : S →+* ℂ := IsLocalization.Away.lift _ lift
  have e : w.comp (algebraMap T S) = u := RingHom.ext (IsLocalization.Away.lift_eq _ lift)
  have hw : w.comp (algebraMap E S) = algebraMap E ℂ := by
    rw [IsScalarTower.algebraMap_eq E T S,← RingHom.comp_assoc,e,hu]
  refine ⟨w, Set.mem_preimage.mpr (show w.comp _ ∈ B from e.symm ▸ hb),hw,(map w hw).unique ?_⟩
  rw [e,eq]
  exact map v hv

private lemma pit_safe [IsDomain T] (c : ι → E) {x : ι → T}
    (hx : 0 < sheetDegree E x) : Submonoid.powers (pit c x) ≤ T⁰ := by
  have ind : AlgebraicIndependent E x := injective_sheetDegree hx
  refine Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr fun e => ?_))
  exact (ind.transcendental i) (e.symm ▸ isAlgebraic_algebraMap _)

private lemma inverted (S : Type) [CommRing S] [Algebra E S]
    [Algebra T S] [IsScalarTower E T S]
    (c d : ι → E) (x : ι → T) [IsLocalization.Away (pit c x) S] :
    ∃ y, Flip (algebraMap E S ∘ c) (algebraMap E S ∘ d) (algebraMap T S ∘ x) y := by
  have h := IsLocalization.Away.algebraMap_isUnit (S:=S) (pit c x)
  rw [pit,map_prod] at h
  have units (i) : IsUnit ((algebraMap T S ∘ x) i - (algebraMap E S ∘ c) i) := by
    have g := IsUnit.prod_univ_iff.mp h i
    rw [map_sub] at g
    rw [IsScalarTower.algebraMap_eq E T S]
    exact g
  exact ⟨fun i => ↑((units i).unit⁻¹) + (algebraMap E S ∘ d) i, fun i => by
    rw [add_sub_cancel_right]; exact (units i).unit.mul_inv⟩

public lemma blue_reaches {c : ι → ℂ} (hc : Signs c)
    {U V : Set (ι → ℂ)}
    (pull : ∀ a b, Flip c (fun _ => blue) a b → b ∈ V → a ∈ U)
    {H ρ : ℝ} (r : Reaches V H ρ) :
    Reaches U (inversionLoss (Fintype.card ι) * H) ρ := by
  intro E _ hi T _ _ _ _ x deg g ne
  let C (i) : E := ⟨c i,by rcases hc i with e|e <;> simp [e]⟩
  let D (_ : ι) : E := ⟨blue,E.mul_mem (by simp) hi⟩
  let S := Localization.Away (pit C x)
  have p := pit_safe C deg
  have : IsDomain S := IsLocalization.isDomain_localization p
  have : Algebra.FiniteType E S := .trans (S:=T) inferInstance inferInstance
  obtain ⟨y,f⟩ := inverted S C D x
  have same := f.same_localized _ p deg
  obtain ⟨s,hg,b,count⟩ := r E hi S y (same ▸ deg) (algebraMap T S g)
    ((map_ne_zero_iff _ (IsLocalization.injective S p)).mpr ne)
  let t : Sample E T :=
    { L := s.L
      point := s.point.comp (IsScalarTower.toAlgHom E T S)
      onto := onto (Submonoid.powers (pit C x)) s }
  refine ⟨t,hg,?_,fun _ req => ?_⟩
  · refine flip_cost (c:=C) (d:=D) hc (fun _ => rfl) ?_ b
    have e : s.point.toRingHom.comp (algebraMap E S) = algebraMap E t.L :=
      RingHom.ext s.point.commutes
    rw [← e]
    exact f.map s.point.toRingHom
  · rw [same]
    have w := count _ (pull_request f pull req)
    exact w

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
