module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.APIDay
public import OAI.NumberTheory.Langlands.BlochKato.TP.Braid.Braid
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Tableau
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Gauge
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.RadiusBall

/-!
# Rinsing away a smudge by lowering the modulus

Suppose d•x has a small lift y modulo mg, so y = d•x + mg•z.
Since d*dg divides mg, this makes y a d-multiple of x' for some x' congruent
to x modulo dg. Thus x has a lift of the desired radius modulo dg.

At Zoom this means an error small after multiplying by some denominator
is genuinely small modulo dg. We lose a quasipolynomial factor, folded
into exp(n/10).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

open Scale Studio Filter

private lemma rinse_finite {E : Point} {T : BellTower E} {A : ProLattice E T.Full} {low}
    (h : T.Rungs A low) {l m d : ℕ} [NeZero l] [NeZero m] (dv : l ∣ m)
    (f : d*l ∣ m) {s r : ℝ} (hs : 1 ≤ s) (hr : 1 ≤ r) (hs' : s ≤ d*r)
    {x} (hx : d • x ∈ low m s) :
    T.red dv x ∈ low l (A.C*r) := by
  obtain ⟨x, rfl⟩ := h.onto m x
  rw [← h.image m hs] at hx
  obtain ⟨y, hy, e⟩ := hx
  obtain ⟨z, hz⟩ := (h.ker m (y - d • x)).mp (by rw [map_sub, map_nsmul, e, sub_self])
  have hd : 0 < d := Nat.pos_of_dvd_of_pos ((dvd_mul_right d l).trans f) (NeZero.pos _)
  obtain ⟨k, hk⟩ := f
  let x' := l • k • z + x
  have eq : d • x' = y := by
    dsimp [x']
    rw [smul_add, ← mul_smul, ← mul_smul, ← hk, ← hz, sub_add_cancel]
  have eq' : T.proj l x' = T.proj l x := by
    dsimp [x']
    rw [map_add, (h.ker l _).mpr ⟨_,rfl⟩, zero_add]
  rw [T.red_proj, ← eq']
  exact h.proj l (one_le_mul_of_one_le_of_one_le (by exact_mod_cast (one_le_two.trans A.two_le)) hr)
    (A.div hr hd (eq.symm ▸ A.mono hs hs' hy))

lemma dg_divides (n : ℕ) : dg n ∣ mg n := dvd_pow_self _ (by simp)

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

def rinse (D : Cadre K) (n : ℕ) :
    D.M (dark n) →ₗ[D.E.R] D.M (Coef.pair (dg n)) :=
  D.map (bellPair (dg_divides n))

lemma rinse_proj (D : Cadre K) (n) (d) (x) :
    rinse D n (((D.tower d).proj (mg n) x).val) = ((D.tower d).proj (dg n) x).val :=
  congrArg Subtype.val ((D.tower d).red_proj (dg_divides n) x)

theorem rinse_low {A : Aura K} (B : Braid A.D A.dye)
    {I : ℕ → Type} {f : ∀ n, I n → Paint K} (x : A.T.Obj (A.etch f))
    (r : ℕ → ℝ) (hr : ∀ n, 1 ≤ r n)
    (hx : A.T.Smudge (A.etching f) (uf.cls r) x) :
    ∀ᶠ ω in A.T.env, let n := A.T.idx ω
      ∀ i, rinse A.D n (A.T.rep x ω i).val ∈
        A.dye.low (dg n) (f n i).1 (r n * Real.exp (n/10)) := by
  obtain ⟨d, hd, s, c, hs, -, hc, h, hx⟩ := hx
  obtain ⟨d, rfl, -⟩ := hd.exists_nat
  have hdiv : ∀ᶠ n in uf.f, d n * dg n ∣ mg n := by
    have := (hd.mul den_D).dvd_M
    have e : _ = uf.cls (fun n => ((d n * dg n : ℕ) : ℤ)) :=
      show (uf.cls (fun n => (d n : ℤ))) * D = _ by unfold D; ultra; simp
    rw [e] at this
    exact ((cls_dvd _ _).mp this).mono fun _ => Int.ofNat_dvd.mp
  let a := fun n : ℕ => Real.exp ((n:ℝ)/10) / B.C
  have hC : 1 ≤ (B.C : ℝ) := by exact_mod_cast (one_le_two.trans B.two_le)
  have hca : c ≤ uf.cls a := by
    unfold a
    growth +allPairs [hc, hC, huge_N]
  have ha : ∀ᶠ n in uf.f, 1 ≤ a n := by
    unfold a
    growth [hC, huge_N]
  have h0 : 1 ≤ uf.cls r := by ultra; exact Eventually.of_forall hr
  have hsr : ∀ᶠ n in uf.f, s n ≤ d n * (r n * a n) := by
    have h₁ := h.trans (mul_le_mul_of_nonneg_right hca (zero_le_one.trans (hd.raise h0)))
    rw [mul_comm, mul_assoc] at h₁
    ultra at h₁
    simpa using h₁
  rw [A.T.mem_set] at hx
  filter_upwards [hx, A.T.rep_hz (d := fun n => (d n : ℤ)) rfl x, A.T.eventually hs,
    A.T.eventually hsr, A.T.eventually ha, A.T.eventually hdiv]
    with ω hx e hs hsr ha hdiv
  rw [e, natCast_zsmul] at hx
  intro n i
  let v := (f n i).1
  have ee : r n * Real.exp (n/10) = (B.bass v).C * (r n * a n) := by
    rw [B.bass_C, mul_left_comm]
    unfold a
    rw [mul_div_cancel₀ _ (by positivity)]
  rw [ee]
  exact rinse_finite (B.bass_ok v) (dg_divides n) hdiv hs
    (one_le_mul_of_one_le_of_one_le (hr n) ha) hsr (x := A.T.rep x ω i) (hx i)

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
