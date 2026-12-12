module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Height.CurveEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Press
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.RadiusLifting

/-!
Improved radius for high levels, measured in the *base* variable despite
large root mesh, using PuiseuxBounds lifting.
Includes adaptations, especially PuiseuxBounds.Stock/Stores.lift.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Port

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open scoped TensorProduct

variable {E : IntermediateField ℚ ℂ} {P : Plane E}
  {p : Port P} {d : ℕ+} {G : Type} [Group G] {F : Torsor P.A G}

open HodgeBounds.PuiseuxBounds LaurentSeries HahnSeries Real Arith HodgeBounds.CompositeHeights

variable (p) in
def Shelter (σ : E →+* qbar) (r : Airy qbar) : Prop :=
  ∀ (v : Town) (x y), ‖x‖ < exp (-r v) → ‖y‖ < exp (-r v) →
    exp (-r v) ≤ ‖p.A.value (v.cHom.comp σ) x (p.c + y)‖

variable (p d F) in
structure LocalRadiusBounds (σ : E →+* qbar) (a : Airy qbar) : Prop where
  safe : p.Shelter σ a
  row (v : Town) (h : completedAt v.base) (unit : ‖h‖ ≤ 1) (φ : p.T d F →+* _)
    (j : Row (v.cHom.comp σ) h φ) : FloatsAll φ (a v / d.val)

variable {σ : E →+* qbar} {r a : Airy qbar}

lemma Shelter.mono (s : p.Shelter σ r) (le : ∀ v, r v ≤ a v) : p.Shelter σ a := by
  intro v x y hx hy
  have e := exp_le_exp.mpr (neg_le_neg (le v))
  exact e.trans (s _ _ _ (hx.trans_le e) (hy.trans_le e))

lemma root_lt {K : Type*} [NormedField K] (x : K) (d : ℕ+) (a : ℝ) :
    ‖x‖ < exp (-(a / d.val)) ↔ ‖x ^ (d:ℕ)‖ < exp (-a) := by
  rw [norm_pow, ← pow_lt_pow_iff_left₀ (norm_nonneg _) (exp_pos _).le d.pos.ne',
    ← exp_nat_mul, mul_neg, mul_div_cancel₀]
  positivity

variable [FiniteDimensional ℚ E] [Finite G]

lemma Shelter.raft (s : p.Shelter σ r) (c : p.Cap d F)
    (v : Town) (h : completedAt v.base) (unit : ‖h‖ ≤ 1) :
    ∃ φ : p.T d F →+* _, Row (v.cHom.comp σ) h φ ∧
      FloatsAll φ (r v / d.val + 2 * levy v (Nat.card G).factorial) := by
  apply c.raft
  intro x hx
  have y := (root_lt ..).mp hx
  exact norm_pos_iff.mp ((exp_pos _).trans_le (s v _ _
    ((norm_mul_le ..).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) unit).trans_lt y)) y))

variable {G₀ : Type} [Group G₀] [Finite G₀] {L : Torsor P.A G₀}

def overhead (N₀ N : ℕ) (v : Town) :=
  N₀ * (2 * levy v N₀.factorial + 2 * levy v N)

lemma overhead_nn (N₀ N : ℕ) (v : Town) : 0 ≤ overhead N₀ N v :=
  mul_nonneg (by positivity) (add_nonneg (by have := levy_nn v N₀.factorial; positivity)
    (by have := levy_nn v N; positivity))

lemma Shelter.lift (s : p.Shelter σ r)
    (low : Reduces 2 F L) (he : p.cusp → Nat.card G ∣ d.val)
    (pay : ∀ v, r v + overhead (Nat.card G₀) (Nat.card G) v ≤ a v) :
    p.LocalRadiusBounds d F σ a := by
  have le (v) : r v ≤ a v := (le_add_of_nonneg_right (overhead_nn ..)).trans (pay v)
  obtain ⟨f,surj,ker,⟨ρ⟩⟩ := low
  obtain ⟨d₀,h₀,dle,n,dd⟩ :
      ∃ d₀ : ℕ+, (p.cusp → Nat.card G₀ ∣ d₀.val) ∧ d₀.val ≤ Nat.card G₀ ∧
        ∃ n : ℕ+, d.val = d₀.val*n.val := by
    by_cases h : p.cusp
    · obtain ⟨n,e⟩ := dvd_trans (show Nat.card G₀ ∣ Nat.card G from ⟨_,sizes f surj⟩) (he h)
      exact ⟨⟨_,Nat.card_pos⟩,fun _ => dvd_refl _, le_rfl,⟨_,Nat.pos_of_mul_pos_left (e ▸ d.pos)⟩,e⟩
    exact ⟨1,fun k => (h k).elim,Nat.card_pos,d,(one_mul _).symm⟩

  obtain ⟨c⟩ := p.capExists d F he
  obtain ⟨c₀⟩ := p.capExists d₀ L h₀
  refine ⟨s.mono le, fun v h unit φ j => ?_⟩
  obtain ⟨_,j',fl⟩ := s.raft c v h unit
  have coarse := floats_all j' j fl
  by_cases fin : v.base = none
  · apply coarse.mono
    rw [levy_arch (Nat.factorial_pos _) fin,mul_zero,add_zero]
    exact div_le_div_of_nonneg_right (le v) (by positivity)
  have := completedAt.isUltrametricDist fin
  obtain ⟨ψ,k,lo⟩ := s.raft c₀ v h unit
  have eq := k.map (expand n).toRingHom
  have ux : (expand n) (rootX (K := completedAt v.base)) ^ d₀.val = rootX ^ d.val := by
    rw [dd,mul_comm,pow_mul]
    simp [rootX,single_pow]
  rw [show (expand n).toRingHom.comp (C.comp (v.cHom.comp σ)) = C.comp (v.cHom.comp σ) from
    RingHom.ext fun z => expand_C ..,map_mul,map_pow] at eq
  rw [show (expand n).toRingHom (C h) = _ from expand_C ..,
    show (expand n).toRingHom rootX ^ d₀.val = _ from ux] at eq
  have := plainCountable P
  apply floats_row j
  refine (floatsAll_lift (A := ψ.comp (p.take d₀ L)) (n := n) ker ρ
    ?_ (fun _ => lo _) (fun _ => coarse _)).mono ?_
  · exact RingHom.congr_fun (j.same eq ux.symm)
  · have kn := levy_fin (n := Nat.card f.ker) Nat.card_pos fin
    rw [← Emb.norm_cHom,map_natCast] at kn
    rw [sub_eq_add_neg,←mul_neg,←kn,dd,Nat.cast_mul,← div_div]
    gcongr
    rw [add_assoc,le_div_iff₀' (by positivity),mul_add,mul_div_cancel₀ _ (by positivity)]
    apply le_trans _ (pay v)
    rw [overhead,sizes f surj,levy_mul v Nat.card_pos Nat.card_pos]
    have := levy_nn v (Nat.card G₀)
    have := levy_nn v (Nat.card f.ker)
    have := levy_nn v (Nat.card G₀).factorial
    gcongr
    exact le_add_of_nonneg_left (levy_nn ..)

end OAI.AlgebraicGeometry.ZilberPink.Transport.Port
