module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Covariance
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OpenPortWind

/-!
# Endpoint retracts that keep the whole residual

The Rope syntax only requires a row-column relation against the
active projector. For analytic applications we keep whole residuals:
the endpoint lanes are summands of the star lines, cutting by an
idempotent presenting the same quotient as the whole residual.

Consequences include splitting on full lines.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Rope.Lines

open CategoryTheory Limits Preadditive BSD.P3.Paired

variable {P : Config}
variable {C : Type*} [Category* C] [Preadditive C]
  {X : Sys P C} {R : ℤ → C}

structure Full (L : Lines X R) : Prop where
  total (n) : ∑ i, L.take n i ≫ L.give n i = 𝟙 _
  off {n i j} (ne : i ≠ j) : L.give n i ≫ L.take n j = 0
  diag (n i) : L.give n i ≫ L.take n i ≫ X.residual 0 n i = X.residual 0 n i

attribute [reassoc] Full.off Full.diag

variable {L : Lines X R} {n : ℤ}

namespace Full

variable (h : L.Full)
include h

lemma fits : L.Fits where
  diag n i := h.diag_assoc ..
  off ne := by rw [h.off_assoc ne, zero_comp]

lemma zero (hn : n ≤ 0) : IsZero (R n) := by
  let := Center.isEmpty n hn
  rw [IsZero.iff_id_eq_zero]
  rw [← h.total n]
  simp

lemma map {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive] :
    (L.map F).Full where
  total n := by
    simpa only [F.map_sum,F.map_comp,F.map_id] using! congrArg F.map (h.total n)
  off ne := by simpa only [F.map_comp,F.map_zero] using! congrArg F.map (h.off ne)
  diag n i := by
    simpa only [F.map_comp,X.map_residual] using! congrArg F.map (h.diag n i)

end Full

/-! ## Splitting on full lines -/

private lemma splitting_sum {ι : Type*} [Fintype ι]
    (S : ShortComplex C) (T : ι → ShortComplex C)
    (a : ∀ i, S ⟶ T i) (b : ∀ i, T i ⟶ S)
    (h₁ : ∑ i, (a i).τ₁ ≫ (b i).τ₁ = 𝟙 _)
    (h₂ : ∑ i, (a i).τ₂ ≫ (b i).τ₂ = 𝟙 _)
    (h₃ : ∑ i, (a i).τ₃ ≫ (b i).τ₃ = 𝟙 _)
    (hs : ∀ i, Nonempty (T i).Splitting) :
    Nonempty S.Splitting := by
  let t (i) := Classical.choice (hs i)
  exact ⟨{
    r := ∑ i, (a i).τ₂ ≫ (t i).r ≫ (b i).τ₁
    s := ∑ i, (a i).τ₃ ≫ (t i).s ≫ (b i).τ₂
    f_r := by
      rw [comp_sum, ← h₁]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← (a i).comm₁₂_assoc, (t i).f_r_assoc]
    s_g := by
      rw [sum_comp, ← h₃]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Category.assoc,Category.assoc,(b i).comm₂₃,(t i).s_g_assoc]
    id := by
      rw [sum_comp,comp_sum, ← Finset.sum_add_distrib, ← h₂]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Category.assoc,Category.assoc,(b i).comm₁₂, ← (a i).comm₂₃_assoc,
        ← comp_add, ← Category.assoc (t i).r, ← Category.assoc (T i).g,
        ← add_comp,(t i).id,Category.id_comp]
  }⟩

lemma Full.splitting
    {Y Z : Sys P C} {S T : ℤ → C} {M : Lines Y S} {N : Lines Z T}
    (hL : L.Full) (hM : M.Full) (hN : N.Full)
    {f : X ⟶ Y} {g : Y ⟶ Z} {a : ∀ n, R n ⟶ S n} {b : ∀ n, S n ⟶ T n}
    (ha : L.Inter M f a) (hb : M.Inter N g b) (n : ℤ)
    (hs : ∀ i, ∃ h, Nonempty (ShortComplex.mk
      (f.app (P.cell 0 n i)) (g.app (P.cell 0 n i)) h).Splitting) :
    ∃ h, Nonempty (ShortComplex.mk (a n) (b n) h).Splitting := by
  choose h ht using hs
  have e : a n ≫ b n = 0 := by
    rw [← Category.id_comp (a n), ← hL.total n]
    simp only [sum_comp,Category.assoc,ha.give_assoc,hb.give, reassoc_of% h, zero_comp,
      comp_zero,Finset.sum_const_zero]
  exact ⟨e,splitting_sum _ (fun i => .mk _ _ (h i))
    (fun i => ShortComplex.homMk _ _ _ (ha.take n i) (hb.take n i))
    (fun i => ShortComplex.homMk _ _ _ (ha.give n i) (hb.give n i))
    (hL.total n) (hM.total n) (hN.total n) ht⟩

end BSD.P4.Rope.Lines

/-!
# Endpoint propagation estimates

`Crew` hypothesis for controlled lanes of the polynomial-moment
system; deduce uniform estimates on all perturbation blocks from
sailing at a fixed horizon.
-/

namespace BSD.P4

open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol P3.Paired

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
  [Linear ℝ C] [CostLinear ℝ C]

variable {I : Type}

namespace Rope

lemma center_cost {u : I → ℝ} {n : I → ℤ}
    (hn : Poly u (fun i => n i)) :
    Moderate u (fun i => Nat.card (Center (n i))) := by
  simpa only [Nat.card_eq_fintype_card,Center.card] using (nat_cost hn).moderate

namespace Lines

variable {P : I → Config}
  {X : ∀ i, Sys (P i) (PMCat C)}
  {R : I → ℤ → PMCat C}

/-- Controlled family of endpoint coordinates (at one lane per member). -/
structure Crew (u v : I → ℝ) (n : I → ℤ) (L : ∀ i, Lines (X i) (R i)) : Prop where
  format : Format u (fun i => (R i (n i)).seq.toShape)
  forward {J : Type} (r : J → I) (x : ∀ j, Center (n (r j))) :
    Ticks (u ∘ r) (v ∘ r) 0 0 (fun j => ((L (r j)).give _ (x j)).mat)
  backward {J : Type} (r : J → I) (x : ∀ j, Center (n (r j))) :
    Ticks (u ∘ r) (v ∘ r) 0 0 (fun j => ((L (r j)).take _ (x j)).mat)

namespace Crew

variable {u v : I → ℝ} {n : I → ℤ} {L : ∀ i, Lines (X i) (R i)}

/-- Perturbation estimate, given the same estimate on the whole-star blocks.
`t` often fixed but the lemma allows varying it directly. -/
lemma perturbation (t : I → Tag) {a b : I → ℝ}
    (h : Crew u v n L) (h' : Crew u v (fun i => (t i).dst (n i)) L)
    (hn : Poly u (fun i => n i)) (ha : Poly u a) (hb : Poly u b)
    (hab : ∀ i, a i ≤ b i)
    (hk : ExpLin v (fun i => Real.exp (-a i)))
    {s : ∀ i, Script (P i)}
    (hs : ∀ {J : Type} (r : J → I) (x : ∀ j, Center (n (r j)))
        (y : ∀ j, Center ((t (r j)).dst (n (r j)))),
      Ticks (u ∘ r) (v ∘ r) (a ∘ r) (b ∘ r)
        (fun j => ((X (r j)).run ((s (r j)).delta _ _) (x j) (y j)).mat)) :
    Ticks u v a b (fun i => (((s i).perturbation (L i)).get (t i) (n i)).mat) := by
  simp only [Script.perturbation_get, ← Fintype.sum_prod_type', MatSystem.mat_sum]
  apply DRuns.sum h.format h'.format ha hb hab
  · simpa using (center_cost hn).mul (center_cost (dst_cost hn t))
  let J := Σ i, Center (n i) × Center ((t i).dst (n i))
  let r : J → I := Sigma.fst
  exact (h.backward r (fun j => j.2.1)).pre ((hs r _ _).post
    (h'.forward r (fun j => j.2.2)) (hk.comp r))

end Crew
end Lines
end Rope

namespace Pond.Sails
open Rope P3.Stars

variable {ι : Type} [DecidableEq ι] {p : Aster ι Unit → Prop} {N : Type} {W : N → Window}
  {u v : I → ℝ} {X : I → Pond p W (PMCat C)}
  {P : Config} {r : Renaming (short P) p} {B : Bridge P r W}
  {R : I → ℤ → PMCat C}
  {L : ∀ i, Lines (B.sys (X i)) (R i)}
  {n : I → ℤ}

/-- Perturbation estimate at a fixed configuration. -/
lemma perturbation (h : Pond.Sails (pmSys C) u v X)
    (hv : Poly u v) (hB : B.Quality)
    {s : Rope.Script P} (hs : s.Quality)
    (t : I → Tag) (hn : Poly u (fun i => n i))
    (hc : Lines.Crew u v n L) (hc' : Lines.Crew u v (fun i => (t i).dst (n i)) L) :
    Ticks u v (fun _ => 5) (fun _ => 10*P.T)
      (fun i => ((s.perturbation (L i)).get (t i) (n i)).mat) :=
  hc.perturbation t hc' hn (.const ..) (.const ..)
    (fun _ => by linarith [P.large]) (.const ..)
    (fun f x y => (h.reindex f).delta (hv.comp f) hB hs (hn.comp f) (t ∘ f) x y)

end Pond.Sails
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
