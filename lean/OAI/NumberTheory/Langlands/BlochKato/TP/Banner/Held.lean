module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flutter
public import OAI.NumberTheory.Langlands.BlochKato.TP.Tray
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Batch

/-!
# Batched discrepancy control

The note (song) on the real side, and its approximation at large amplitude,
remain closely aligned when transferred on batches: even for stages
varying with the zoom index.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner

open Filter Scale
open scoped NNReal ENNReal

set_option autoImplicit false

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

variable {E : Point} (U : Zoom E) (I : Batch)

variable {X : Type} [AddCommGroup X] [Module E.R X]
variable {Y : ℕ → Type} [∀ j, AddCommGroup (Y j)] [∀ j, Module E.R (Y j)]
variable {A : ACloud E X} {B : ∀ j, ACloud E (Y j)}
variable {f : ∀ j : ℕ, ℕ → X →ₗ[E.R] Y j} {k : ℕ → ℕ}
variable {r : HR} {x : U.Obj (fun n => I n → X)}
variable {y : U.Obj (fun n => I n → Y (k n))}

private lemma fee_to_ice (hk : QP' (fun n => (2:ℝ)^(k n)))
    (hx : x ∈ U.ice (tray I fun _ => A) r)
    (C : ℕ) (e : ℕ → ℕ) (t : HR) (he : uf.cls (fun n => (e n:ℝ)) = t)
    (h : ∀ᶠ ω in U.env, ∀ i (s : ℝ≥0) (H : ℝ), 2 ≤ H →
      (B (k (U.idx ω))).fee (U.rep y ω i)
        (e (U.idx ω) * (((2^k (U.idx ω) * H)^C).toNNReal * s)) ≤
      A.fee (U.rep x ω i) s + .ofReal (1/H)) :
    y ∈ U.ice (tray I fun n => B (k n)) (t * r) := by
  let H (n) := (2:ℝ) + Fintype.card (I n)
  have hH (n) : 2 ≤ H n := le_add_of_nonneg_right (by positivity)
  let p (n) := (2^k n * H n)^C
  have hp (n) : 0 < p n := by unfold p H; positivity
  have qp : QP' p := by
    have b := QP'.mul hk (show QP' H from QP'.add (qp_std _) I.small)
    unfold QP'
    rw [show uf.cls p = uf.cls (fun n => (2:ℝ)^k n * H n) ^ C by ultra; simp [p]]
    exact QP.pow b C
  obtain ⟨a,ha,qa,v⟩ := hx
  have pos : 0 < uf.cls p := by ultra; exact Eventually.of_forall hp
  refine ⟨uf.cls p * a, mul_pos pos ha, QP.mul qp qa, ?_⟩
  have eq : uf.cls (fun n => e n * (p n * (a*r).rep n)) = uf.cls p * a * (t*r) := by
    rw [show uf.cls p * a * (t*r) = t * (uf.cls p * (a*r)) by ring, ← he]
    generalize a*r = b
    ultra
    simp
  refine U.reflect_floe _ eq ?_
  filter_upwards [h, (U.mem_floe _).mp v] with ω w u
  let n := U.idx ω
  apply (ACloud.pi_fee ..).trans
  rw [tsum_fintype]
  refine le_trans (Finset.sum_le_card_nsmul _ _ (.ofReal (1/H n)) (fun i _ => ?_)) ?_
  · specialize w i ((a*r).rep (U.idx ω)).toNNReal _ (hH n)
    rw [A.fee_free (u i), zero_add] at w
    rw [Real.toNNReal_mul (by positivity), Real.toNNReal_mul (hp n).le,
      Real.toNNReal_natCast]
    exact w
  · rw [Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change (Fintype.card (I n) : ℝ) * (1/H n) ≤ 1
    rw [← mul_div_assoc, mul_one, div_le_one (by unfold H; positivity)]
    exact le_add_of_nonneg_left (by norm_num)

lemma Flutter.batch (ok : Flutter A B f) (hk : QP' (fun n => (2:ℝ)^(k n)))
    {d : ℕ → ℕ} {z : HZ} (hd : uf.cls (fun n => (d n:ℤ)) = z)
    (pos : ∀ᶠ n in uf.f, 0 < d n)
    (hx : x ∈ U.ice (tray I fun _ => A) r) :
    U.lin (fun n => LinearMap.piMap fun _ : I n => f (k n) (d n)) x ∈
      U.ice (tray I fun n => B (k n)) (z.intReal * r) := by
  obtain ⟨C,g⟩ := ok
  refine fee_to_ice U I hk hx C d _ (by rw [← hd]; ultra; simp) ?_
  filter_upwards [U.eventually pos,
    U.rep_lin (fun n => LinearMap.piMap fun _ : I n => f (k n) (d n)) x] with ω h u
  rw [u]
  exact fun i s H hH => (g _ H hH s _ _ h).1

lemma Flutter.discrepancy (ok : Flutter A B f) (hk : QP' (fun n => (2:ℝ)^(k n)))
    {d : ℕ → ℕ} {z : HZ} (hd : uf.cls (fun n => (d n:ℤ)) = z)
    (pos : ∀ᶠ n in uf.f, 0 < d n)
    (hx : x ∈ U.ice (tray I fun _ => A) r)
    (hy : ∀ᶠ ω in U.env, ∀ i, ∃ p,
      U.rep y ω i = (song A B f (k (U.idx ω)) ⟨U.rep x ω i, p⟩).val) :
    y ∈ U.ice (tray I fun n => B (k n)) r ∧
      U.hz _ z y - U.lin (fun n => LinearMap.piMap fun _ : I n => f (k n) (d n)) x ∈
        U.ice (tray I fun n => B (k n)) r := by
  have t := ok.often
  obtain ⟨C,g⟩ := ok
  rw [← one_mul r]
  constructor <;> refine fee_to_ice U I hk hx C (fun _ => 1) _ (by ultra; simp) ?_
  · filter_upwards [hy] with ω u
    intro i s H hH
    obtain ⟨p,v⟩ := u i
    rw [v, Nat.cast_one, one_mul]
    exact (homogenize_tracks (t _) ⟨_,p⟩ _ _ (g _ H hH) s).1
  · let F (n) := LinearMap.piMap fun _ : I n => f (k n) (d n)
    filter_upwards [hy, U.eventually pos,
      U.rep_sub (U.hz _ z y) (U.lin F x), U.rep_lin F x, U.rep_hz hd y] with ω u h a b c
    intro i s H hH
    obtain ⟨p,v⟩ := u i
    rw [a,b,c, Pi.sub_apply, Pi.smul_apply, v, natCast_zsmul, Nat.cast_one, one_mul]
    exact (homogenize_tracks (t _) ⟨_,p⟩ _ _ (g _ H hH) s).2 _ h

end OAI.NumberTheory.Langlands.BlochKato.TP.Banner
