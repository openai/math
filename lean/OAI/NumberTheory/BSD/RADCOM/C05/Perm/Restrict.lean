module

public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Dispersion
public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.WidthMean
public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.RestrictSigns

/-!
# Restricting separating permutations

`GoodWidth.restrict`: Restrict the positions via two embeddings, compatible
with the sector permutations (positive sectors). A small fixed fraction
of positions can be dropped while retaining width and dispersion estimates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PermObj
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

open Sheet PermCharge
open scoped BigOperators

variable {C : Sheet} [C.Length] [C.Complete]
variable {ι I : Type*} [Finite ι] [Fintype I] [DecidableEq I]
variable {J : Type*} [Fintype J] [DecidableEq J]
variable (P : PermObj C ι I) (τ : ι → Equiv.Perm J) (l r : J ↪ I)

theorem dispersion_restrict_le
    (h : ∀ s, 0 < (P.X.part s).rk → ∀ j, P.π s (l j) = r (τ s j)) :
    (PermObj.mk P.X τ P.F).dispersion ≤ 16 * P.dispersion := by
  rw [dispersion]
  apply Finset.expect_le Finset.univ_nonempty
  intro z _
  change P.X.dispSign P.F (fun s => parity (τ s) z) ^ 2 ≤ _
  have e := P.parity_sq_le (extend l r z)
  rwa [P.X.dispSign_congr P.F (b := fun s => parity (τ s) z)
    (fun s hs => parity_extend l r (h s hs) z)] at e

variable (n : ℕ)

/-- Loss bounded in terms of fraction omitted. -/
theorem pooledWidth_le_restrict
    (h : ∀ s, 0 < (P.X.part s).rk → ∀ j, P.π s (l j) = r (τ s j))
    {L : ℝ} (hx : InCap (-L) L P.F) :
    P.pooledWidth n ≤ (PermObj.mk P.X τ P.F).pooledWidth n +
      2 * L * Real.sqrt (n * ((Fintype.card I : ℝ) - Fintype.card J) / Fintype.card I)
        * P.X.total.rk := by
  let keep := Finset.univ.map l
  let err (z : Fin n → Signs I) (s) := partialPooled (P.π s) keepᶜ z
  let rest (y : Fin n → Signs J) := P.X.width P.F (fun s => pooled (τ s) y)
  have cle : Fintype.card J ≤ Fintype.card I := Fintype.card_le_of_embedding l
  have c : ((keepᶜ).card : ℝ) = (Fintype.card I : ℝ) - Fintype.card J := by
    rw [Finset.card_compl, show keep.card = Fintype.card J by simp [keep], Nat.cast_sub cle]
  let t := Real.sqrt (Fintype.card J) / Real.sqrt (Fintype.card I)
  have t1 : |t| ≤ 1 := by
    unfold t
    rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (Real.sqrt_le_sqrt (by exact_mod_cast cle)) (by positivity)
  calc
    _ ≤ 𝔼 z : Fin n → Signs I, (rest (fun i => restrict l r (z i)) +
        P.X.width P.F (err z)) := by
      refine Finset.expect_le_expect fun z _ => ?_
      let u (s) := pooled (τ s) (fun i => restrict l r (z i))
      have he : P.X.width P.F (fun s => pooled (P.π s) z) =
          P.X.width P.F (t • u + err z) := by
        refine P.X.width_congr P.F fun s hs => ?_
        exact (partialPooled_add_compl (P.π s) keep z).symm.trans
          (congrArg₂ (· + ·) (partialPooled_restrict l r (h s hs) z) rfl)
      rw [he]
      refine (P.X.width_add_le ..).trans (add_le_add ?_ le_rfl)
      rw [P.X.width_smul]
      exact mul_le_of_le_one_left (P.X.width_nonneg ..) t1
    _ ≤ _ := by
      rw [Finset.expect_add_distrib, expect_restricts l r rest]
      refine add_le_add (le_refl _) (P.X.expect_width_le hx _ fun i => ?_)
      rw [← c]
      exact (expect_partialPooled_sq (P.π i) _).le

private theorem loss_bound {K γ n a b : ℝ} (hK : 0 < K) (hg : 0 ≤ γ)
    (hn : 0 ≤ n) (ha : 0 ≤ a) (h : (1 - (γ / (4 * K)) ^ 2) * a ≤ b) :
    2 * (K * Real.sqrt n) * Real.sqrt (n * (a - b) / a) ≤ γ / 2 * n := by
  have e : Real.sqrt ((a - b) / a) ≤ γ / (4 * K) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rcases ha.eq_or_lt with ha | ha
    · rw [← ha, div_zero]; positivity
    · rw [div_le_iff₀ ha]; linarith
  rw [mul_div_assoc, Real.sqrt_mul hn]
  calc
    _ ≤ 2 * (K * Real.sqrt n) * (Real.sqrt n * (γ / (4 * K))) := by gcongr
    _ = γ / 2 * n := by field_simp; rw [Real.sq_sqrt hn]; ring

variable {P n} {K γ : ℝ}

theorem GoodWidth.restrict (hp : P.GoodWidth K γ n)
    (hK : 0 < K) (hg : 0 ≤ γ)
    (h : ∀ s, 0 < (P.X.part s).rk → ∀ j, P.π s (l j) = r (τ s j))
    (card : (1 - (γ / (4 * K)) ^ 2) * Fintype.card I ≤ (Fintype.card J : ℝ)) :
    (PermObj.mk P.X τ P.F).GoodWidth (4 * K) (γ / 2) n where
  pos := hp.pos
  simple := hp.simple
  bound := by
    have he : K * Real.sqrt n ≤ 4 * K * Real.sqrt n :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact hp.bound.mono (neg_le_neg he) he
  dispersion_le := calc
    _ ≤ 16 * P.dispersion := P.dispersion_restrict_le τ l r h
    _ ≤ 16 * (K ^ 2 * P.X.total.rk) :=
      mul_le_mul_of_nonneg_left hp.dispersion_le (by norm_num)
    _ = (4 * K) ^ 2 * P.X.total.rk := by ring
  width_ge := by
    change γ / 2 * n * P.X.total.rk ≤ _
    have hb := loss_bound hK hg (Nat.cast_nonneg n) (by positivity) card
    linarith [mul_le_mul_of_nonneg_right hb hp.pos.le,
      hp.width_ge.trans (P.pooledWidth_le_restrict τ l r n h hp.bound)]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem event_restrict (h : ∀ s, 0 < (P.X.part s).rk → ∀ j, P.π s (l j) = r (τ s j))
    (i j : J) :
    (PermObj.mk P.X τ P.F).event i j = P.event (l i) (r j) :=
  P.X.diagInd_congr fun s hs => by
    change τ s i = j ↔ P.π s (l i) = r j
    rw [h s hs, r.injective.eq_iff]

end OAI.NumberTheory.BSD.RADCOM.PermObj
