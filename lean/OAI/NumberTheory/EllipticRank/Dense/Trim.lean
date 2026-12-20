module
public import OAI.NumberTheory.EllipticRank.Dense.Rig
public import OAI.NumberTheory.RankCircuits.NSA.Pouch

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense
set_option synthInstance.maxSize 4096

variable {g G : Scale} {k : ℕˢ}

namespace Rigging

lemma log_nmod (h : g.Mod k) : g.Mod (hlog k) := by
  have : 0 ≤ hlog k ∧ hlog k ≤ k := by
    standardize
    cases k
    · simp
    exact ⟨Real.log_nonneg (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) ‹ℕ›]),
      Real.log_le_self (by positivity)⟩
  trop

open Runner

/-- Scalar/branch descent path budget by Pocket. -/
lemma polar [g.Pocket] (s : g ≤ G) (m : g.Mod k) : Polar.Ready G k where
  mod := by trop
  cost := by
    have := Scale.small_hFin m
    apply g.pocket_fun; rw [hcard_hFin]; apply log_nmod
    unfold Polar.samples; push_cast; trop

/-- Matrix descent path budget by Pocket. -/
lemma runner [g.Pocket] (s : g ≤ G) (m : g.Mod k) : Runner.Ready G k where
  mod := by trop
  cost := by
    have m0 : g.Mod (steps k) ∧ g.Mod (width k) ∧ g.Mod (shots k) := by
      unfold steps budget shots width Runner.base; push_cast; trop
    have := Scale.small_hFin m0.1
    apply g.pocket_fun
    rw [log_card_fun,hcard_hFin]
    have := Scale.small_hFin m0.2.1
    have := Scale.small_hFin m0.2.2
    have q : g.Mod (hlog (hcard (HFin (shots k) ×ᵢ HFin (width k)))) :=
      log_nmod Scale.Small.mod
    trop
end Rigging

namespace Params

variable (z : Params)

lemma depth_bound :
    (z.depth:ℝˢ) * hlog 2 ≤ hlog (hcard z.L) + hlog z.k.dg := by
  zstd z
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Arch _),
    show Fintype.card (Arch _) = _ from NumberField.Embeddings.card _ _]
  have cp : 0 < Nat.card L := Nat.card_pos
  have fp : 0 < Module.finrank ℚ fld.K := Module.finrank_pos
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  exact_mod_cast Nat.pow_log_le_self 2 (by positivity)

lemma windup (l : hlog z.k.dg ≤ (k:ℝˢ) * hlog 2) :
    ∃ f : z.Ribbon, f.Fit k := by
  change ∃ f : z.Ribbon, (∀ ⦃i j⦄, f i = f j → i = j) ∧ ∀ σ, f σ < _
  zstd z with l; push_cast at *
  have fp : 0 < Module.finrank ℚ fld.K := Module.finrank_pos
  rw [← Real.log_pow] at l
  have g := (Real.log_le_log_iff (by positivity) (by positivity)).mp l
  let e := Fintype.equivFin (fld.K ≃ₐ[ℚ] fld.K)
  refine ⟨fun σ => (e σ).val, fun _ _ h => e.injective (Fin.ext h), fun σ =>
    (e σ).isLt.trans_le ?_⟩
  rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
  exact_mod_cast g

lemma notch_span {W : ℕˢ} (p : 0 < (W:ℝˢ))
    (h : hlog z.n + hlog 2 + hlog W ≤ (k:ℝˢ)*hlog 2) :
    logUnit z.n * W ≤ 2 ^ k := by
  have np : (0:ℝˢ) < z.n := by trop
  have l := ScaleSeq.hlog_two
  standardize with p h np l; push_cast at *
  rw [← Real.log_pow,← Real.log_mul np.ne' (by norm_num),← Real.log_mul (by positivity) p.ne',
    Real.log_le_log_iff (by positivity) (by positivity)] at h
  have lp : 0 < Real.log 2 := by linarith [l.1]
  have f := Nat.floor_le (div_nonneg np.le lp.le)
  rw [← Nat.cast_le (α:=ℝ)]
  rw [Nat.cast_mul,Nat.cast_pow]
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_right (f.trans ?_) p.le) h
  rw [div_le_iff₀ lp,mul_assoc]
  exact le_mul_of_one_le_right np.le (by linarith [l.1])

/-- Guard count bound. -/
lemma guardTrim {n : ℕˢ} (p : g.Mod k) (m : g.Mod n) (d : g.Mod z.depth) (w : g.Mod z.ports) :
    g.Small (z.Guards k n) := by
  have := Scale.small_hFin p
  have := Scale.small_hFin w
  have := Scale.small_hFin (show g.Mod (n^2+1:ℕˢ) by push_cast; trop)
  have : g.Small z.paddles :=
    ⟨inferInstance,by rw [card_paddles]; push_cast; trop⟩
  infer_instance

end Params
end OAI.NumberTheory.RankCircuits.Square
