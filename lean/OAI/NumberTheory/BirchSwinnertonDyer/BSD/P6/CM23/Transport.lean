module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23.Twin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.CM23.CM23
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Reduction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.BridgeAI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Clock

/-!
Export of the pair-of-curves theorem to the spec.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23

open Common Cubic _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
open BSDSpec.Elliptic Comparator.Elliptic
open scoped Classical Real

open Night CRep in
private theorem killed {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (two : ∀ x : (ec W).Sha, 2 • x = 0)
    (c : Cochain W) (h : IsSha W c) :
    ∃ x, ∀ σ, c σ + c σ = act ℚ σ x - x := by
  -- As Night.code (not exposed).
  let z : (grp W).galPts.Z1 :=
    Z1.mk _ (h.continuous.comp (here W)).continuous (fun σ τ => by
      rw [Function.comp_apply, h.cocycle, map_add, ← here_act]; rfl)
  have hz (σ) : z σ = here W (c σ) := rfl
  let b : (ec W).Sha := ⟨_,(mem_iff hz).mpr h⟩
  have twice : H1.mk z + H1.mk z = 0 :=
    congrArg Subtype.val (show b+b = 0 by simpa only [two_smul ℕ] using two b)
  have neg (σ) : (-z) σ = here W (-c σ) := by rw [Z1.neg_apply, hz, map_neg]
  obtain ⟨x,gx⟩ := (mk_eq hz (g := -c) neg).mp (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left twice)
  exact ⟨x,fun σ => by simpa using gx σ⟩

private theorem info {d : ℕ} [NeZero d] {S : Finset Nat.Primes} (s : Pattern d S)
    {x} (e : (E d).period = x) :
    BSDSpec.CM23.Data d x := by
  have q : BSDSpec.CM23.W d = W d := by ext <;> simp [BSDSpec.CM23.W]
  have m := minimal d s.sf
  constructor <;> rw [q]
  · infer_instance
  · exact m
  · exact (torsCount _).trans (tors_count s.sf)
  · exact fun p => (component m p).2.trans (s.tam p)
  · intro y; rw [period_iff m, ← e]

private theorem facts (d : ℕ) [NeZero d] :
    BSDSpec.CM23.LFunction (W d) (E d).entireL :=
  ⟨(E d).entireL_differentiable, fun _ h =>
   ((E d).entireL_eq_L h).trans (LSeries_eq _ h).symm⟩

theorem transport
    (r : Y.rank = 0) (n : Nat.card Y.Sha = 16)
    (m : Nat.card X.Sha = 1)
    (o : analyticOrderAt Y.entireL 1 = 0)
    (v : analyticOrderAt X.entireL 1 = 2 ∧
      iteratedDeriv 2 X.entireL 1 / 2 = X.period * X.regulator) :
    BSDSpec.CM23.Result := by
  let g : Fin 2 → MW (W 34) := ![BSDSpec.CM23.P, BSDSpec.CM23.Q]
  have b : IsBasis (W 34) g := by
    have hg : mw (W 34) ∘ g = pq := by funext i; fin_cases i <;> rfl
    rw [isBasis_iff,hg]
    exact basis.1
  have d : BSDSpec.CM23.D = X.regulator := regulator_eq (W 34) g b
  have bd : 4 < X.regulator := reg_e.symm ▸ basis.2
  have c : X.period = BSDSpec.CM23.constant := period_e
  refine
    { e := info shape_e c
      t := info shape_t (by rw [← c]; exact period_t)
      basis := b
      rank_zero := (Nat.card_congr (mw (W 4658)).toEquiv).trans (group_t r)
      sha_e := (Nat.card_congr (shaEquiv (W 34))).trans m
      sha_t := (Nat.card_congr (shaEquiv (W 4658))).trans n
      killed := killed (W := W 4658) (t_killed r n)
      bound := d.symm ▸ bd
      values := ⟨X.entireL,Y.entireL,facts 34, facts 4658,v.1,o,?_,?_⟩ }
  · rw [d, ← div_div, v.2, ← c, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (by linarith))]
  · rw [← c, center_t, period_t, Complex.ofReal_div]; field_simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23
