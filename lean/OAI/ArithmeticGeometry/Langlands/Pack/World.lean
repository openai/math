module

public import OAI.ArithmeticGeometry.Langlands.Pack.Ground
public import OAI.ArithmeticGeometry.Langlands.Pack.RankLaw
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import OAI.ArithmeticGeometry.Langlands.Pack.Sim.Realize
import OAI.ArithmeticGeometry.Langlands.Pack.Sim.Shift
import OAI.ArithmeticGeometry.Langlands.Pack.PowerSum.PowerGrowth
import OAI.ArithmeticGeometry.Langlands.Pack.Locale

/-!
# Reduction to a function field

Given a transcendental value, obtain a "world" where it becomes
the variable X and all values lie in one finite extension of the
rational function field. We package the relevant transfer, finite
simulation, and power compression properties.
-/

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack
open Filter Sim

variable {K : Type} [NontriviallyNormedField K]

@[expose] public section

/-- Function-field arithmetic world. -/
structure World (b : PhaseBase K) (s : Seq K)
    (C : Type) [Field C] {E : Type} [Field E] [CharZero E]
    [Algebra C E] [Algebra (RatFunc C) E] (t : Seq E) : Prop where
  hit : ∃ p j, 0 < j ∧ t p j = algebraMap (RatFunc C) E RatFunc.X
  rank : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ T in atTop, RankMove C t T δ ε
  sim : ∃ R : K → E → Prop, Simulates b C R ∧ ∀ p j, 0 < j → R (s p j) (t p j)
  compress : ∀ p (G : ℕ → Submodule ℚ E), Monotone G → 1 ∈ G 0 →
    (∀ j : ℕ, 0 < j → ∀ n x, x ∈ G n → t p j * x ∈ G (n+1)) →
    ∃ d, ∀ j : ℕ, 0 < j → ∀ m : ℕ, t p j ^ m ∈ G d

/-- A function-field arithmetic world in finite degree. -/
def HasWorld (b : PhaseBase K) (s : Seq K) : Prop :=
  ∃ (C E : Type) (_ : Field C) (_ : Field E) (_ : CharZero C) (_ : CharZero E)
    (_ : Algebra C E) (_ : Algebra (RatFunc C) E)
    (_ : IsScalarTower C (RatFunc C) E) (t : Seq E),
      FiniteDimensional (RatFunc C) E ∧ World b s C t
end

namespace World
variable {F : Type} [Field F]

open IntermediateField in
theorem constants {L : Type} [Field L] [Algebra L F] {x : F}
    (tr : Transcendental L x) :
    ∃ C : IntermediateField L F,
      Transcendental C x ∧ Algebra.IsAlgebraic (adjoin C ({x} : Set F)) F := by
  have single : AlgebraicIndepOn L id ({x} : Set F) :=
    (algebraicIndependent_singleton_iff (⟨x,rfl⟩ : ({x} : Set F))).mpr tr
  obtain ⟨t,sub,h⟩ := exists_isTranscendenceBasis_superset single
  let s := {i : t | i.val ≠ x}
  let S := Subtype.val '' s
  have hx : x ∈ t := sub rfl
  refine ⟨adjoin L S,?_,?_⟩
  · apply transcendental_adjoin_iff.mpr
    exact h.1.transcendental_adjoin (show (⟨x,hx⟩ : t) ∉ s from fun g ↦ g rfl)
  · let v : t → F := Subtype.val
    have eq : S ∪ {x} = Set.range v := by
      ext a
      constructor
      · rintro (⟨i,_,rfl⟩|e)
        · exact ⟨i,rfl⟩
        · exact ⟨⟨x,hx⟩,(show a = x from e).symm⟩
      · rintro ⟨i,rfl⟩
        by_cases e : v i = x
        · exact Or.inr e
        · exact Or.inl ⟨i,e,rfl⟩
    change Algebra.IsAlgebraic ((adjoin (adjoin L S) ({x} : Set F)).restrictScalars L) F
    rw [adjoin_adjoin_left,eq]
    exact h.isAlgebraic_field

variable {C : Type} [Field C] [Algebra C F]

theorem rational_axis {x : F} (tr : Transcendental C x)
    (alg : Algebra.IsAlgebraic (IntermediateField.adjoin C ({x} : Set F)) F) :
    ∃ (_ : Algebra (RatFunc C) F) (_ : IsScalarTower C (RatFunc C) F),
      Algebra.IsAlgebraic (RatFunc C) F ∧
      algebraMap (RatFunc C) F RatFunc.X = x := by
  let g := RatFunc.algEquivOfTranscendental x tr
  let f := (IntermediateField.val _).comp g.toAlgHom
  let := f.toRingHom.toAlgebra
  have tow : IsScalarTower C (RatFunc C) F :=
    IsScalarTower.of_algebraMap_eq (fun z ↦ (f.commutes z).symm)
  refine ⟨inferInstance,tow,?_,?_⟩
  · exact (Algebra.isAlgebraic_ringHom_iff_of_comp_eq g (RingEquiv.refl F)
      (by ext; rfl)).mp alg
  · exact RatFunc.algEquivOfTranscendental_X x tr

theorem outside {L : Type} [Field L] [Algebra L F]
    (E : IntermediateField L F) {x : F} (hx : x ∉ E) :
    LinearIndependent E (plus (fun _ : Unit ↦ 1) id x) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fintype.sum_sum_type] at hc
  let a := c (.inl ())
  let b := c (.inr ())
  have e : (a:F) + (b:F)*x = 0 := by simpa [plus,Algebra.smul_def,a,b] using hc
  have bz : (b:F) = 0 := by
    by_contra ne
    have xe : x = -(a : F) / b := (eq_div_iff ne).mpr (by linear_combination e)
    exact hx (xe ▸ E.div_mem (E.neg_mem a.property) b.property)
  rw [bz,zero_mul,add_zero] at e
  rintro (⟨⟩|⟨⟩)
  · exact Subtype.ext e
  · exact Subtype.ext bz

theorem trap {L : Type} [Field L] [Algebra L F]
    (E : IntermediateField L F) {t : Seq F} {T δ : ℝ}
    (move : RankMove E t T δ (1/2)) (tp : 0 ≤ T) (dp : 0 ≤ δ)
    (band : ∀ q ∈ source T, t q 1 ∈ E) :
    ∀ p j, InRange T p j → t p j ∈ E := by
  intro p j hj
  by_contra ne
  let w : Unit → F := fun _ ↦ 1
  have cheap (q) (qs : q ∈ source T) :
      price E (plus w id (t q 1)) ≤ Fintype.card Unit := by
    apply le_trans _ (price_card E w)
    apply price_le
    rintro (i|i)
    · exact Submodule.subset_span ⟨i,rfl⟩
    · exact Submodule.smul_mem _ (⟨_,band q qs⟩ : E) (Submodule.subset_span ⟨i,rfl⟩)
  have h := move p j hj w id (outside E ne) ∅ (by rw [mass_empty]; positivity)
    (fun q qs _ ↦ (cheap q qs).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)))
  norm_num at h

variable [CharZero K] [CharZero F] [CharZero C] [Algebra (RatFunc C) F]
    [IsScalarTower C (RatFunc C) F]
    {b : PhaseBase K} {s : Seq K} {d : ℤ}

omit [CharZero K] [CharZero F] in
theorem generate (f : K →+* F) (sim : Simulates b C (fun z y ↦ f z = y))
    (alg : Algebra.IsAlgebraic (RatFunc C) F) (transfer : Transfer (twisted d s)) :
    ∃ E : IntermediateField (RatFunc C) F,
      FiniteDimensional (RatFunc C) E ∧ ∀ p j, 0 < j → f (s p j) ∈ E := by
  obtain ⟨δ,dp,move⟩ := transfer.move (ε := (1/2)/3) (by norm_num)
  obtain ⟨T₀,start⟩ := eventually_atTop.mp (move.and (eventually_gt_atTop 0))
  let w (p : ↥(band 0 T₀)) := f (s p 1)
  let E := IntermediateField.adjoin (RatFunc C) (Set.range w)
  have fd : FiniteDimensional (RatFunc C) E := IntermediateField.finiteDimensional_adjoin
    (fun y _ ↦ (alg.1 y).isIntegral)
  refine ⟨E,fd,propagate (start T₀ le_rfl).2 (fun p j ↦ f (s p j) ∈ E)
    (fun p hp ↦ IntermediateField.subset_adjoin _ _ ⟨⟨p,hp⟩,rfl⟩) ?_⟩
  intro T ht
  obtain ⟨m,tp⟩ := start T ht
  have : IsScalarTower C E F := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  exact trap E (m.map tp.le dp (by norm_num) f sim.ascend) tp.le (by positivity)

theorem construct (f : K →+* F) (sim : Simulates b C (fun z y ↦ f z = y))
    (alg : Algebra.IsAlgebraic (RatFunc C) F)
    (transfer : Transfer (twisted d s)) (ps : PowerSum s)
    (hit : ∃ p j, 0 < j ∧ f (s p j) = algebraMap (RatFunc C) F RatFunc.X) :
    HasWorld b s := by
  obtain ⟨E,fd,mem⟩ := generate f sim alg transfer
  let t (p : Nat.Primes) (j : ℕ) : E :=
    if h : 0 < j then ⟨_,mem p j h⟩ else 0
  have rel p j (jp : 0 < j) : f (s p j) = t p j := by simp [t,jp]
  have simE : Simulates b C (fun z (y : E) ↦ f z = y) := by
    let g : E →ₐ[C] F := { E.val.toRingHom with commutes' := fun _ ↦ rfl }
    exact sim.restrict g (fun e ↦ e)
  refine ⟨C,E,_,_,inferInstance,inferInstance,_,_,inferInstance,t,fd,
    ⟨?_,?_,⟨_,simE,rel⟩,?_⟩⟩
  · obtain ⟨p,j,jp,e⟩ := hit
    exact ⟨p,j,jp,Subtype.ext ((rel p j jp).symm.trans e)⟩
  · intro ε ep
    obtain ⟨δ,dp,move⟩ := transfer.move (show 0 < ε/3 from by positivity)
    refine ⟨δ/2,by positivity,?_⟩
    filter_upwards [move,eventually_ge_atTop 0] with T m tp
    apply RankMove.untwist (d := d)
    apply m.rank tp dp ep simE
    intro p j jp
    unfold twisted
    change f _ = E.val (((((p:ℕ):E) ^ j) ^ d) * t p j)
    rw [map_mul,map_mul,map_zpow₀,map_zpow₀,map_pow,map_pow,map_natCast,map_natCast,rel p j jp]
    rfl
  · intro p G mono one raise
    let g : K →ₐ[ℚ] F := { f with commutes' := map_ratCast f }
    let e : E →ₐ[ℚ] F :=
      { E.val.toRingHom with commutes' := map_ratCast E.val }
    let H n := ((G n).map e.toLinearMap).comap g.toLinearMap
    have hm : Monotone H :=
      fun _ _ le ↦ Submodule.comap_mono (Submodule.map_mono (mono le))
    have ho : 1 ∈ H 0 :=
      ⟨_,one, (map_one e).trans (map_one g).symm⟩
    have hr (j) (jp : 0 < j) : ∀ n x, x ∈ H n → s p j * x ∈ H (n+1) := by
      rintro n x ⟨y,hy,eq⟩
      refine ⟨_,raise j jp _ _ hy,?_⟩
      change e y = f x at eq
      change e (t p j * y) = f (s p j * x)
      rw [map_mul,map_mul,eq,rel p j jp]
      rfl
    obtain ⟨k,hk⟩ := ps.bounded p H hm ho hr
    refine ⟨k,fun j jp n ↦ ?_⟩
    obtain ⟨y,hy,eq⟩ := hk j jp n
    change e y = f _ at eq
    rw [map_pow, show f (s p j) = e (t p j) from rel p j jp, ← map_pow] at eq
    exact e.injective eq ▸ hy

end World

/-- If a value is transcendental, obtain a finite-degree function-field world. -/
public theorem world_of_transcendental [CharZero K] [Ground K]
    {b : PhaseBase K} {s : Seq K} {d : ℤ}
    (hb : GoodPhase b) (ps : PowerSum s) (transfer : Transfer (twisted d s))
    (p : Nat.Primes) (j : ℕ) (jp : 0 < j) (hx : Transcendental ℚ (s p j)) :
    HasWorld b s := by
  obtain ⟨_,F,_,M,tr⟩ := preserve_transcendental _ hx
  let := M.char_zero
  obtain ⟨C,tr',alg⟩ := World.constants tr
  obtain ⟨_,_,alg',eq⟩ := World.rational_axis tr' alg
  exact World.construct M.incl ((M.simulates hb).ascend (C := C)) alg' transfer ps
    ⟨p,j,jp,eq.symm⟩

end OAI.ArithmeticGeometry.Langlands.Pack
