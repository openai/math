module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Coords
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Category

/-!
# Tapes for counting objects
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Filter Topology

namespace Count

variable {σ : Scale}

structure Packet (σ : Scale) where
  word : ℕ → Type
  [grp (n : ℕ) : AddCommGroup (word n)]
  idx : Type
  [fin : Fintype idx]
  radix : ℕ → ℕ
  radix_pos : ∀ n, 0 < radix n
  equiv : ∀ n, Nonempty (word n ≃+ (idx → ZMod (radix n)))
  width : ℝ
  width_nonneg : 0 ≤ width
  limit : Tendsto (fun n => Real.log (radix n) / σ.k n) σ.f (𝓝 width)

attribute [instance] Packet.grp Packet.fin

namespace Packet

variable (g : Packet σ) (c : Coords σ)

instance (n) : NeZero (g.radix n) := ⟨(g.radix_pos n).ne'⟩

instance (n) : Finite (g.word n) :=
  Finite.of_equiv _ (g.equiv n).some.symm.toEquiv

lemma card_word (n) : Nat.card (g.word n) = g.radix n ^ Fintype.card g.idx := by
  classical
  rw [Nat.card_congr (g.equiv n).some.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
    ZMod.card]

lemma rate_tape : rate σ (fun n => Nat.card (c n → g.word n)) =
    ENNReal.ofReal (c.volume * Fintype.card g.idx * g.width) := by
  apply rate_of_tendsto
  apply ((c.tendsto.mul_const _).mul g.limit).congr
  intro n
  rw [Nat.card_fun, card_word, Nat.card_eq_fintype_card, Nat.cast_pow, Nat.cast_pow, Real.log_pow,
    Real.log_pow]
  change _ = (c.card n : ℝ) * _ / _
  have hk := σ.k_pos n
  have hs := σ.s_pos n
  field_simp

lemma thin : Thin σ (fun n => c n → g.word n) := by
  let i : Index := ⟨fun n => c n × g.idx⟩
  refine ⟨i, fun n _ => g.radix n, ?_, fun n _ => (g.radix_pos n).ne', ?_⟩
  · have h := c.small.mul_const (Fintype.card g.idx : ℝ)
    rw [zero_mul] at h
    apply h.congr
    intro n
    simp only [Index.card, i, Fintype.card_prod, Nat.cast_mul]
    ring
  · intro n
    let e := (g.equiv n).some
    exact ⟨{
      toFun := fun x a => e (x a.1) a.2
      invFun := fun y j => e.symm (fun t => y (j,t))
      left_inv := fun x => funext fun j => e.symm_apply_apply (x j)
      right_inv := fun y => funext fun ⟨j,t⟩ => congrFun (e.apply_symm_apply (fun z => y (j,z))) t
      map_add' := fun x y => funext fun a => congrFun (map_add e (x a.1) (y a.1)) _
    }⟩

def tape : CountCat σ where
  val n := c n → g.word n
  thin := g.thin c
  bounded := by rw [rate_tape]; exact ENNReal.ofReal_ne_top

lemma weight_tape : (g.tape c).weight =
    ENNReal.ofReal (c.volume * Fintype.card g.idx * g.width) :=
  g.rate_tape c

end Packet

/-- Modulus ceiling exp(k w), also used when w ≤ 0. -/
def modulus (k : ℕ) (w : ℝ) := ⌈Real.exp (k*w)⌉₊

instance (k : ℕ) (w : ℝ) : NeZero (modulus k w) := by
  unfold modulus; constructor; positivity

theorem modulus_of_nonpos (k) {w} (h : w ≤ 0) : modulus k w = 1 := by
  apply Nat.le_antisymm _ (NeZero.pos (modulus k w))
  simpa [modulus, Real.exp_le_one_iff] using
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) k) h

theorem modulus_posPart (k) (w) : modulus k w⁺ = modulus k w := by
  rcases le_total 0 w with h | h
  · rw [posPart_of_nonneg h]
  · rw [modulus_of_nonpos k h, posPart_of_nonpos h, modulus_of_nonpos k le_rfl]

theorem rad_le_modulus (σ : Scale) (w : ℝ) (n : ℕ) :
    σ.rad n w ≤ modulus (σ.k n) w :=
  Nat.le_ceil _

theorem modulus_le (σ : Scale) {w : ℝ} (hw : 0 ≤ w) (n : ℕ) :
    (modulus (σ.k n) w : ℝ) ≤ 2 * σ.rad n w := by
  have : 1 ≤ σ.rad n w := (σ.rad_zero n).symm.trans_le (σ.rad_mono n hw)
  exact (Nat.ceil_lt_add_one (σ.rad_pos n w).le).le.trans (by linarith)

theorem limit_modulus (σ : Scale) (w : ℝ) :
    Tendsto (fun n => Real.log (modulus (σ.k n) w) / σ.k n) σ.f (𝓝 w⁺) := by
  have h := ((tendsto_const_nhds (x := Real.log 2)).div_atTop σ.k_real).add_const w⁺
  rw [zero_add] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
  · intro n
    rw [le_div_iff₀ (show 0 < (σ.k n : ℝ) by exact_mod_cast σ.k_pos n), mul_comm, ← modulus_posPart]
    exact (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (NeZero.pos _))).mpr (rad_le_modulus ..)
  · intro n
    have hh := Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos _)) (modulus_le σ (posPart_nonneg w) n)
    rw [Real.log_mul (by norm_num) (σ.rad_pos ..).ne', Scale.rad, Real.log_exp,
      modulus_posPart] at hh
    have hk : 0 < (σ.k n : ℝ) := by exact_mod_cast σ.k_pos n
    rw [div_le_iff₀ hk, add_mul, div_mul_cancel₀ _ hk.ne', mul_comm w⁺]
    exact hh

abbrev Digit (k : ℕ) (w : ℝ) := ZMod (modulus k w)

def digitPacket (σ : Scale) (m : Type) [Fintype m] (w : ℝ) : Packet σ where
  word n := m → Digit (σ.k n) w
  idx := m
  radix n := modulus (σ.k n) w
  radix_pos _ := NeZero.pos _
  equiv _ := ⟨AddEquiv.refl _⟩
  width := w⁺
  width_nonneg := posPart_nonneg _
  limit := limit_modulus ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count
