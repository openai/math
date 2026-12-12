module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.NegativeCycles

/-!
# Finite punctures

Cluster limits of the sheets and negative cycles. The limiting
product identity counts the sheets at each limiting root. Phase
asymptotic from polynomial multiplicity, applied to f-b and f'.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

namespace Clean.Data

variable (D : Data)

open Filter
open scoped _root_.Topology
open Polynomial

lemma isRoot (b t : ℂ) : (D.p b).IsRoot t ↔ D.f t = b := by rw [IsRoot, eval_p, sub_eq_zero]

lemma derivative_ne (b : ℂ) : derivative (D.p b) ≠ 0 :=
  derivative_ne_zero.mpr (by rw [D.degree]; exact D.pos.ne')

lemma prod_sheets (s) : D.p (coord s) = ∏ i, (X - C (D.T (D.g.sheetLift i s))) := by
  have e : Finset.univ.val.map (fun i => D.T (D.g.sheetLift i s)) = (D.p (coord s)).roots := by
    apply Multiset.eq_of_le_of_card_le
    · apply (Multiset.le_iff_subset (Finset.univ.nodup.map (D.distinct s))).mpr
      intro t h
      obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp h
      exact (mem_roots (D.monic _).ne_zero).mpr ((D.isRoot _ _).mpr (D.f_sheetLift i s))
    · exact (card_roots' _).trans (by simp [D.degree, I])
  exact ((IsAlgClosed.splits _).eq_prod_roots_of_monic (D.monic _)).trans
    (by rw [← e, Multiset.map_map]; rfl)

/-- The r enumerate the preimages of b with multiplicity. -/
def Roots (b : ℂ) (r : D.I → ℂ) := (D.p b).roots = Finset.univ.val.map r

section

variable {D} {b : ℂ} {r : D.I → ℂ} (h : D.Roots b r)

include h

lemma Roots.iff (t : ℂ) : D.f t = b ↔ ∃ i, r i = t := by
  rw [← D.isRoot, ← mem_roots (D.monic _).ne_zero, h, Multiset.mem_map]
  simp

lemma Roots.root (i) : D.f (r i) = b := (h.iff _).mpr ⟨i,rfl⟩

lemma Roots.card (t : ℂ) :
    Set.ncard {i | r i = t} = (D.p b).rootMultiplicity t := by
  classical
  rw [← count_roots, h, Multiset.count_map]
  have p : {i | r i = t} = (Finset.univ.filter (fun i => t = r i) : Set D.I) := by
    ext; simp [eq_comm]
  rw [p, Set.ncard_coe_finset]
  rfl

lemma Roots.size (i) : D.cycleLength r i = (D.p b).rootMultiplicity (r i) := h.card _

end

lemma limits {a : ℂ → D.H.Mark} {b : ℂ} (ha : ∀ᶠ z in high, ContinuousAt a z)
    (hx : Tendsto (fun z => coord (a z)) high (𝓝 b)) :
    ∃ r, D.Roots b r ∧ ∀ i, Tendsto (fun z => D.T (D.g.sheetLift i (a z))) high (𝓝 (r i)) := by
  have l (i) : ∃ y, Tendsto (fun z => D.T (D.g.sheetLift i (a z))) high (𝓝 y) := by
    have p : Tendsto (fun z => (D.p 0).eval (D.T (D.g.sheetLift i (a z)))) high (𝓝 b) := by
      simpa only [eval_p, sub_zero, f_sheetLift]
    obtain ⟨y,_,t⟩ := cluster _ (by rw [D.degree]; exact D.pos) _
      (ha.mono fun _ h => (D.cont_T.comp (D.g.sheetLift i).continuous).continuousAt.comp h) p
    exact ⟨y,t⟩
  choose r t using l
  have e : D.p b = ∏ i, (X - C (r i)) := by
    apply Polynomial.funext
    intro u
    rw [eval_p, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    refine tendsto_nhds_unique_of_eventuallyEq (hx.const_sub (D.f u))
      (tendsto_finsetProd _ (fun i _ => (t i).const_sub u))
      (Eventually.of_forall (fun z => ?_))
    dsimp only
    rw [← eval_p, D.prod_sheets, eval_prod]
    simp
  refine ⟨r, ?_,t⟩
  rw [Roots, e]
  exact (by
    nth_rw 1 [← roots_multiset_prod_X_sub_C (Finset.univ.val.map r)]
    rw [Multiset.map_map]; rfl)

def Bad (b : ℂ) := b = 0 ∨ b = D.c

lemma apart (m) (b) (h : D.Bad b) : D.f (D.T m) ≠ b := by
  rcases h with rfl | rfl
  · exact (D.ft_good _).1
  · exact (D.ft_good _).2

lemma pair (b) (h : D.Bad b) :
    ∃ c : ℂ, b ≠ c ∧ ∀ t : ℂ, t * (t - D.c) = (t - b) * (t - c) := by
  have n : (D.c : ℂ) ≠ 0 := by exact_mod_cast D.c_neg.ne
  rcases h with rfl | rfl
  · exact ⟨_,Ne.symm n,fun _ => by ring⟩
  · exact ⟨_,n,fun _ => by ring⟩

private lemma cancel_pow (n : ℕ) (k t g h c : ℂ)
    (u : t^(n+1)*g ≠ 0) (v : t^n*h ≠ 0) :
    (k * ((t^(n+1)*g) * c) / (t^n*h))^(n+1) / (t^(n+1)*g)
      = (k*c)^(n+1) * g^n / h^(n+1) := by
  have hn := (mul_ne_zero_iff.mp v).2
  rw [div_pow, div_div,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero _ v) u) (pow_ne_zero _ hn)]
  ring

private lemma deflate (p : ℂ[X]) (hp : p ≠ 0) (r : ℂ) :
    ∃ g : ℂ[X], g.eval r ≠ 0 ∧
      ∀ t, p.eval t = (t-r)^p.rootMultiplicity r * g.eval t := by
  obtain ⟨g,e,h⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp r
  refine ⟨g, fun z => h (dvd_iff_isRoot.mpr z), fun t => ?_⟩
  nth_rw 1 [e]
  simp

lemma finite_ratio (b : ℂ) (bad : D.Bad b) (r : ℂ) (hr : D.f r = b)
    (m : ℂ → D.J.Mark) (ht : Tendsto (fun z => D.T (m z)) high (𝓝 r)) :
    Steady (fun z => D.w (m z) ^ (2*(D.p b).rootMultiplicity r) /
      (D.f (D.T (m z)) - b)) := by
  obtain ⟨c,ne,fact⟩ := D.pair b bad
  have rt := (D.isRoot _ _).mpr hr
  obtain ⟨g,ng,u⟩ := deflate _ (D.monic b).ne_zero r
  obtain ⟨h,nh,v⟩ := deflate _ (D.derivative_ne b) r
  have pos := (rootMultiplicity_pos (D.monic _).ne_zero).mpr rt
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [e] at u ⊢
  rw [derivative_rootMultiplicity_of_root rt, e, Nat.succ_sub_one] at v
  simp only [eval_p] at u
  simp only [eval_derivative_p] at v
  have hf : Tendsto (fun z => D.f (D.T (m z))) high (𝓝 b) := by
    rw [← hr]
    exact (ht.pow _).mul (ht.sub_const _)
  have l := (((hf.sub_const c).const_mul D.k).pow (n+1)).mul
    (((g.continuous.tendsto _).comp ht).pow n)
  refine ⟨_,div_ne_zero (mul_ne_zero (pow_ne_zero _
    (mul_ne_zero D.k_ne (sub_ne_zero.mpr ne))) (pow_ne_zero _ ng)) (pow_ne_zero _ nh),
    (l.div (((h.continuous.tendsto _).comp ht).pow (n+1)) (pow_ne_zero _ nh)).congr
      (fun z => ?_)⟩
  symm
  rw [pow_mul, root_formula, fact (D.f _), u, v]
  exact cancel_pow _ _ _ _ _ _ (by rw [← u]; exact sub_ne_zero.mpr (D.apart _ _ bad))
    (by rw [← v]; exact D.slope_ne _)

lemma finite_packet (a) (M) (ha : Meridian D.U.toArithmeticSystem a M)
    (b : ℂ) (bad : D.Bad b) (hx : Tendsto (fun z => coord (a z)) high (𝓝 b))
    (step : Steady (fun z => (coord (a z) - b) / q z)) :
    ∃ r, D.Roots b r ∧ D.Negative M r := by
  obtain ⟨r,roots,ht⟩ := D.limits ha.cont hx
  refine ⟨r,roots,D.negative M a ha id 0 r ht (fun i => ?_)⟩
  rw [roots.size]
  have l := D.finite_ratio b bad _ (roots.root i) _ (ht i)
  refine (l.mul step).congr (Eventually.of_forall (fun z => ?_))
  dsimp only
  rw [wave, pow_zero, div_one, ← f_sheetLift D i, ← mul_div_assoc,
    div_mul_cancel₀ _ (sub_ne_zero.mpr (D.apart _ _ bad))]

end Clean.Data
end OAI.AlgebraicGeometry.ZilberPink.Coefficients
