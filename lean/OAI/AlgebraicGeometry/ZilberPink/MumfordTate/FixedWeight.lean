module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.StableLineTest
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Comparison
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.TensorPower

/-! # Stable spaces (Plücker trick)

Following Chevalley.Line, OAI.NumberTheory.Transcendence.PeriodRelations.Tester.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

open TPower OAI.NumberTheory.Transcendence.PeriodRelations.Orbit Function

variable {I : Type} [DecidableEq I] [Fintype I]
local notation "O" => ℤ_[2]

def Still {R : Type} [CommRing R] (S : Summand I) (A : Matrix I I R) : Prop :=
  ∀ ⦃x⦄, x ∈ S.over R → A *ᵥ x ∈ S.over R

lemma Still.map {R T : Type} [CommRing R] [CommRing T]
    {S : Summand I} {A} (h : Still S A) (f : R →+* T) :
    Still S (A.map f) := by
  change S.over T ≤ (S.over T).comap (A.map f).mulVecLin
  conv => lhs; rw [S.over_eq_span]
  rw [Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  have a := S.map_mem_over f (h (S.col_mem_over i))
  have c : f ∘ (post S R).col i = (post S T).col i := funext fun _ => map_intCast f _
  change (A.map f) *ᵥ (post S T).col i ∈ S.over T
  rw [← c]
  exact Set.mem_of_eq_of_mem (funext fun k => (f.map_mulVec _ _ k).symm) a

section
variable {n : Type} [DecidableEq n] [Fintype n]
    {e : TensorExpr} (S : Summand (e.idx n))

def chart : (tensorPowerExpr e S.s.card).idx n ≃ (S.s → e.idx n) :=
  (route n e _).trans (S.s.equivFin.symm.arrowCongr (Equiv.refl _))

lemma chart_eval {K : Type} [Field K] (g : GL n K) :
    ((tensorPowerExpr e S.s.card).eval g).val =
      (tmat S.s (e.eval g).val).submatrix (chart S) (chart S) := by
  rw [eval_tensorPowerExpr]
  ext
  simp only [submatrix_apply,tmat_apply]
  exact (Equiv.prod_comp S.s.equivFin _).symm

lemma chart_wt (d i) :
    wt (tensorPowerExpr e S.s.card) d i = ∑ j, wt e d (chart S i j) := by
  rw [wt_tensorPowerExpr]
  exact (Equiv.sum_comp S.s.equivFin _).symm

def plume : (tensorPowerExpr e S.s.card).idx n → ℤ :=
  wedge S.incl.col ∘ chart S

lemma cast_plume {K : Type} [Field K] :
    Int.cast ∘ plume S = wedge (post S K).col ∘ chart S :=
  congrArg (· ∘ chart S) (wedge_map S.incl.col (Int.castRingHom K)).symm

lemma post_wedge_ne (S : Summand I) {K : Type} [Field K] : wedge (post S K).col ≠ 0 :=
  wedge_ne_zero (mulVec_injective_iff.mp (post_injective S K))

lemma plume_ne {K : Type} [Field K] : (Int.cast ∘ plume S : _ → K) ≠ 0 := by
  rw [cast_plume]
  exact fun h => post_wedge_ne S ((chart S).surjective.injective_comp_right h)

lemma still_iff {K : Type} [Field K] (g : GL n K) :
    Still S (e.eval g).val ↔
      ∃ c : K, ((tensorPowerExpr e S.s.card).eval g).val *ᵥ (Int.cast ∘ plume S) =
        c • (Int.cast ∘ plume S) := by
  rw [chart_eval, cast_plume, submatrix_mulVec_equiv, comp_assoc, Equiv.self_comp_symm,
      comp_id]
  rw [Still, S.over_eq_span, ← tmat_wedge_mem_iff (Units.isUnit _) (post_wedge_ne S),
      Submodule.mem_span_singleton]
  refine exists_congr fun _ => eq_comm.trans ?_
  exact (chart S).surjective.injective_comp_right.eq_iff.symm

end

variable {T : Type*} [Monoid T] {ρ : T →* GL I O} {v : I → ℤ}

def Whole (ρ : T →* GL I O) (v : I → ℤ) : Prop :=
  ∀ t, (ρ t).val *ᵥ (Int.cast ∘ v) = Int.cast ∘ v

abbrev Wake (ρ : T →* GL I O) (v : I → ℤ) (S : Summand I) (d : ℕ) : Prop :=
  OrbitSpan (fun t => (ρ t).val *ᵥ (Int.cast ∘ v)) S d

lemma Wake.still {S d} (h : Wake ρ v S d) (t) : Still S (ρ t).val :=
  fun _ hx => h.stable S (ρ t).val (fun i => by
    simpa [mulVec_mulVec] using h.mem (t * i)) hx

lemma Wake.over_int {S d} (h : Wake ρ v S d) : v ∈ S.over ℤ := by
  rw [← S.map_mem_over_iff (Int.castRingHom O) Int.cast_injective]
  simpa using h.mem 1

variable {i : FI} {X : AffineSystem i} {Z : Hall} {f : Pass Z X.H} {e : TensorExpr}

local notation "up" => GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2])

variable {s : X.H.Mark}

def Shining (X : AffineSystem i) (f : Pass Z X.H) (e : TensorExpr) (s : X.H.Mark) : Prop :=
  ∀ r ≤ Fintype.card (e.idx X.n), Bright X f (tensorPowerExpr e r) s

lemma Shining.still (b : Shining X f e s) (S)
    (h : ∀ t, Still S (gammaOn X f e t).val) (g) (hg : g ∈ (X.V.fiber s).mt) :
    Still S (e.eval g).val := by
  rw [still_iff]
  refine b _ S.s.card_le_univ (plume S) (fun t => ?_) g hg
  rw [gammaOn, MonoidHom.comp_apply, TensorExpr.map_eval, ← still_iff,
      ← TensorExpr.map_eval]
  exact (h t).map _

lemma up_action (A : GL I O) (v : I → ℤ) :
    (up A).val *ᵥ (Int.cast ∘ v) =
      (algebraMap O ℚ_[2]) ∘ (A.val *ᵥ (Int.cast ∘ v)) := by
  have e : (Int.cast ∘ v : _ → ℚ_[2]) = (algebraMap O ℚ_[2]) ∘ (Int.cast ∘ v) :=
    funext fun _ => (map_intCast ..).symm
  rw [e]
  exact (funext ((algebraMap O ℚ_[2]).map_mulVec _ _)).symm

lemma Bright.fixed (b : Bright X f (e.plus .one) s) {v}
    (h : Whole (gammaOn X f e) v) : FixesTensor (X.V.fiber s).mt e v := by
  let w : e.idx X.n ⊕ Unit → ℤ := Sum.elim v 1
  have ww (R : Type) [CommRing R] :
      Int.cast ∘ w = (Sum.elim (Int.cast ∘ v) 1 : _ → R) := by
    ext (_ | _) <;> simp [w]
  have l : StableLine X f (e.plus .one) w := by
    intro t
    refine ⟨1,?_⟩
    rw [one_smul]
    have p : (gammaOn X f (e.plus .one) t).val *ᵥ (Int.cast ∘ w) = Int.cast ∘ w := by
      rw [gammaOn, MonoidHom.comp_apply, TensorExpr.eval_plus, ww]
      have a := h t
      rw [gammaOn, MonoidHom.comp_apply] at a
      rw [TensorExpr.eval_one, glSum_val, fromBlocks_mulVec_sumElim, a]
      simp
    rw [up_action,p]
    exact funext fun _ => map_intCast ..
  intro g hg
  obtain ⟨c,q⟩ := b _ l g hg
  rw [TensorExpr.eval_plus, TensorExpr.eval_one, ww, glSum_val, fromBlocks_mulVec_sumElim] at q
  have eq : 1 = c := by simpa using congrFun q (.inr ())
  rw [← eq, one_smul] at q
  ext j; simpa using congrFun q (.inl j)

lemma Shining.full (b : Shining X f e s) (k : Bright X f (e.plus .one) s)
    (win : ∀ v, FixesTensor (X.V.fiber s).mt e v → Whole (gammaOn X f e) v) :
    InvariantComparison (X.V.fiber s).mt e (gammaOn X f e) where
  fixed v := ⟨win v, k.fixed⟩
  orbit _ S _ h g hg := b.still S (Wake.still h) g hg
    (S.map_mem_over (Int.castRingHom ℂ) (Wake.over_int h))

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
