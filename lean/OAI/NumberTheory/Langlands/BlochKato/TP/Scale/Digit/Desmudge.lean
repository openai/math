module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BellTower.Rungs
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Gauge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Modulus

/-!
# Remove denominators upon reduction to a smaller modulus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Digit

open Amp Filter

/-- Finite descent. Divide after lifting, changing only within the
kernel of the smaller projection. -/
lemma drop {E : Point} {T : BellTower E}
    {A : ProLattice E T.Full} {low : ∀ m [NeZero m], ℝ → Set (T.V m)}
    (ok : T.Rungs A low) {C : ℝ} (hC : ↑A.C ≤ C)
    {m M d : ℕ} [NeZero m] [NeZero M]
    (hd : 0 < d) (h : d * m ∣ M)
    {r s : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hle : s ≤ d * r)
    {x : T.V M} (hx : d • x ∈ low M s) :
    T.red (dvd_of_mul_left_dvd h) x ∈ low m (C * r) := by
  obtain ⟨y, rfl⟩ := ok.onto M x
  rw [← ok.image _ hs] at hx
  obtain ⟨p, hp, he⟩ := hx
  obtain ⟨z, hz⟩ := (ok.ker M (p - d • y)).mp (by simp [he])
  obtain ⟨k, hk⟩ := h
  let w := y + m • (k • z)
  have hw : d • w = p := by
    simp only [w, smul_add, ← mul_smul, ← mul_assoc, ← hk, ← hz]
    abel
  have hw' := A.div hr hd (hw.symm ▸ A.mono hs hle hp)
  have hkr : 1 ≤ (A.C : ℝ) * r :=
    one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast (by decide : 1 ≤ 2).trans A.two_le) hr
  have hc := mul_le_mul_of_nonneg_right hC (zero_le_one.trans hr)
  rw [T.red_proj, ← ok.image _ (hkr.trans hc)]
  refine ⟨w, A.mono hkr hc hw', ?_⟩
  unfold w
  rw [map_add, (ok.ker m _).mpr ⟨_, rfl⟩, add_zero]

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]
variable {src : ℕ → Point} {κ : ℕ → Cardinal.{0}} {Z : Transfer src κ}
variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module (src n).R (V n)]

/-- Transfer a finite descent criterion (e.g., `drop` on each component).
Typically R is the preimage of some low predicate modulo m. -/
theorem desmudge {P R : ∀ n, ℝ → Set (V n)} {C : ℝ} (hC : 1 ≤ C)
    {m : ℕ → ℕ} (hm : Headroom m)
    (h : ∀ᶠ n in uf.f, ∀ (d : ℕ), 0 < d → d * m n ∣ mg n →
      ∀ r s : ℝ, 1 ≤ r → 1 ≤ s → s ≤ d * r →
        ∀ x, d • x ∈ P n s → x ∈ R n (C * r))
    {r : HR} (hr : 1 ≤ r) {v : Z.Obj V} (hv : Z.Smudge P r v) :
    Z.Low R r v := by
  obtain ⟨a, ha, s, c, hs, hc, hc', hs', hx⟩ := hv
  -- choose a fresh radius ≥1 summing a baseline r with the allowance c*r.
  let t := (1+c)*r
  have ht : 1 ≤ t :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hc) hr
  have ht' : ∀ᶠ n in uf.f, 1 ≤ t.rep n := by ultra at ht; exact ht
  refine ⟨fun n => C * t.rep n, uf.std C * (1+c),
    ht'.mono fun _ => one_le_mul_of_one_le_of_one_le hC, ?_,
    (qp_std _).mul (qp_one.add hc'), ?_, ?_⟩
  · have : 0 ≤ uf.std C := by ultra; simp [zero_le_one.trans hC]
    positivity
  · rw [mul_assoc]
    change _ ≤ uf.std C * t
    ultra
    simp
  let d := fun n => (a.rep n).toNat
  have ha' : ∀ᶠ n in uf.f, 0 < a.rep n := by
    have := ha.pos
    ultra at this
    exact this
  have hd : uf.cls (fun n => (d n : ℤ)) = a := by
    ultra
    exact ha'.mono fun _ e => Int.toNat_of_nonneg e.le
  have hd' : ∀ᶠ n in uf.f, 0 < d n := ha'.mono fun n h => by unfold d; omega
  have hst : ∀ᶠ n in uf.f, s n ≤ d n * t.rep n := by
    have e : uf.cls s ≤ a.intReal * t := calc
      _ ≤ c * (a.intReal * r) := hs'
      _ ≤ (1+c) * (a.intReal * r) := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) (zero_le_one.trans (ha.raise hr))
      _ = _ := mul_left_comm ..
    rw [← hd] at e
    ultra at e
    simpa using e
  rw [Z.mem_set] at hx ⊢
  filter_upwards [Z.eventually h, Z.eventually (hm d (hd.symm ▸ ha)),
    Z.eventually hd', Z.eventually ht', Z.eventually hs, Z.eventually hst,
    Z.rep_hz hd v, hx] with ω hω dvd dpos htω hsω hstω e hωx
  rw [e, natCast_zsmul] at hωx
  exact hω _ dpos dvd _ _ htω hsω hstω _ hωx

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Digit
