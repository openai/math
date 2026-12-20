module
public import OAI.NumberTheory.EllipticRank.Apex.Burke.Coupon
public import OAI.NumberTheory.RankCircuits.Bose.Model

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open MvPolynomial
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor ScoreSector Chip Bose Bose.Device

variable {S σ K I : Type} [Fintype σ] [Field K]
variable {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}

structure Gas (S σ : Type) where
  row : Pair S
  facets : σ → Finset (Pair S)
  core : S

namespace Gas
variable (g : Gas S σ)

abbrev Fac := (s : σ) → g.facets s → ℕ
abbrev Index (I : Type) := (σ →₀ ℕ) × g.Fac × I

/-- Exponents for all facet taps combined. -/
def flow (a : g.Fac) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun s => ∑ i, a s i)

variable (K)

/-- Reader: coefficient at each monomial, with score equal to negative row score
times total degree. -/
abbrev out : Reader S K (MvPolynomial σ K) :=
  atom g.row.site (linear (fun _ => -g.row.score)) (fun e => lcoeff K e)

/-- Facet legs supplying taps of variables. -/
abbrev facet : Device S (MvPolynomial σ K) :=
  pi fun s => bundle (g.facets s) (X s)

variable {K}

/-- Gas tensor with polynomials and scores on center leg. Multiply
with facet monomial, read coefficient; cf. `scene_val`. -/
abbrev scene (p : I → MvPolynomial σ K) (b : I → ℝ) : Device S K :=
  read (g.out K) ((g.facet K).prod (atom g.core b p))

variable (K)

/-- Monomials at center. -/
abbrev steam (a : I → σ →₀ ℕ) (b : I → ℝ) : Device S K :=
  g.scene (fun i => monomial (a i) 1) b

variable {K}

lemma flow_at (a : g.Fac) (s : σ) : g.flow a s = ∑ i, a s i := rfl

lemma facet_val (a : g.Fac) :
    (g.facet K).val a = monomial (g.flow a) 1 := by
  rw [monomial_eq,map_one,one_mul,Finsupp.prod_fintype _ _ (by simp)]
  exact Finset.prod_congr rfl (fun s _ => bundle_val_pow ..)

lemma scene_val (p : I → MvPolynomial σ K) (b : I → ℝ) (x : g.Index I) :
    (g.scene p b).val x =
      (monomial (g.flow x.2.1) 1 * p x.2.2).coeff x.1 := by
  rw [←facet_val]; rfl

lemma steam_val (a : I → σ →₀ ℕ) (b : I → ℝ) (x : g.Index I) :
    (g.steam K a b).val x =
      if g.flow x.2.1 + a x.2.2 = x.1 then 1 else 0 := by
  unfold steam
  rw [scene_val,MvPolynomial.monomial_mul_monomial,one_mul,coeff_monomial]

variable (K)

lemma flow_score (w : Weight σ) :
    (g.facet K).loc.IsScore (fun x => -(w (g.flow x) : ℝ)) := by
  have expand (x : g.Fac) :
      -(w (g.flow x) : ℝ) = ∑ s, ∑ i, -(w (Finsupp.single s (x s i)) : ℝ) := by
    have eq : g.flow x = ∑ s, ∑ i, Finsupp.single s (x s i) := by
      ext s
      rw [flow_at,Finsupp.finsetSum_apply,Finset.sum_eq_single s]
      · simp [Finsupp.finsetSum_apply]
      · intro t _ ne; simp [Finsupp.finsetSum_apply,ne]
      · simp
    simp [eq]
  simp_rw [expand]
  have slot (s : σ) :
      (bundle (g.facets s) (X s : MvPolynomial σ K)).loc.IsScore
        (fun y => ∑ i, -(w (Finsupp.single s (y i)) : ℝ)) :=
    Layout.IsScore.pi (fun i : g.facets s =>
      Layout.isScore_atom i.val.site (fun n => -(w (Finsupp.single s n) : ℝ)))
  exact Layout.IsScore.pi slot

variable {K}

/-- Degenerate to lead monomials without increasing price. Keeps a face
of support: reader weight minus facet and column (lead) weights
is nonnegative, keep where zero. This weight is itself a score
by additivity. -/
theorem lead (P : Price W v)
    (a : I → σ →₀ ℕ) (p : I → MvPolynomial σ K) (b : I → ℝ)
    (w : Weight σ) (h : ∀ i, Lead w (p i) (a i)) :
    (g.steam K a b).price P ≤ (g.scene p b).price P := by
  let d (x : g.Index I) := (w x.1 : ℝ) + (-(w (g.flow x.2.1) : ℝ) + -(w (a x.2.2) : ℝ))
  have score : (g.scene p b).loc.IsScore d :=
    (Layout.isScore_atom g.row.site (fun x => (w x : ℝ))).prod
      ((g.flow_score K w).prod (Layout.isScore_atom g.core (fun i => -(w (a i) : ℝ))))
  have eq (x : g.Index I) :
      d x = w x.1 - (w (g.flow x.2.1 + a x.2.2) : ℝ) := by
    dsimp [d]
    rw [map_add,Int.cast_add]; ring
  have leader (x : g.Index I) := (Lead.mon w (g.flow x.2.1)).mul (h x.2.2)
  unfold Device.price
  refine P.sector_le_deg_zero score _ ?_ ?_ ?_
  · intro x low
    rw [scene_val]
    rw [eq,sub_neg,Int.cast_lt] at low
    exact (leader x).vanish _ (ne_of_apply_ne w low.ne) low.le
  · intro x zero
    rw [eq,sub_eq_zero,Int.cast_inj] at zero
    rw [steam_val,scene_val,(leader x).coeff_match zero.le,coeff_monomial]
  · intro x nz
    rw [steam_val] at nz
    have eqx := of_not_not (fun h => nz (ite_eq_right h))
    rw [eq,eqx,sub_self]

end Gas
end OAI.NumberTheory.EllipticRank.Apex
