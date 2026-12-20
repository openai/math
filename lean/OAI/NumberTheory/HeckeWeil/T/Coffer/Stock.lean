module

public import OAI.NumberTheory.HeckeWeil.T.Coffer.Cash
public import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.FiniteGeneration
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Duality

/-!
# Stock up

Through batching, we cash a finite alphabet of bonds:
words become liquid, at per-copy mass and overhead losses
as small as desired, with payouts from a finitely generated
inventory. Then take the nonnegative weight cut.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

open Tensor TensorPrice
open scoped Classical
open Filter Multiplicative

/-- A payout token: length, object and weight. -/
abbrev Token (K S : Type) [Field K] :=
  (Multiplicative ℕ × Obj K S) × Multiplicative ℤ

variable {K S : Type} [Field K] {I : Type*}

/-- Issue a token. -/
abbrev issue (n : ℕ) (x : Obj K S) (j : ℤ) : Token K S :=
  ((ofAdd n, x), ofAdd j)

/-- Tokens meeting the price cut; only unit object at zero length. -/
def Policy.bank (P : Policy K S I) (b : I → ℝ) : Submonoid (Token K S) where
  carrier := {t | P.within (fun i => toAdd t.1.1 * b i) t.1.2 (toAdd t.2) ∧
    (toAdd t.1.1 = 0 → t.1.2 = 1)}
  one_mem' := by
    refine ⟨fun i => ?_, fun _ => rfl⟩
    change P.price i 1 + _ ≤ _
    simp
  mul_mem' := by
    rintro ⟨⟨n, x⟩, j⟩ ⟨⟨m, y⟩, k⟩ ⟨h, hx⟩ ⟨g, hy⟩
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, Int.cast_add, Nat.cast_add]
      linarith only [h i, g i, (P.price i).mul_le x y]
    · change toAdd (n * m) = 0 → x * y = 1
      rw [toAdd_mul]
      intro e
      rcases Nat.add_eq_zero_iff.mp e with ⟨a, b⟩
      exact (congrArg₂ (· * ·) (hx a) (hy b)).trans (one_mul _)

/-- Payouts from an inventory, at a given length. -/
def issues (M : Submonoid (Token K S)) (n : ℕ) : Accept K S :=
  fun x j => issue n x j ∈ M

variable [NumberField K] [Ports K]

private def reserve (P : Policy K S I) (b : I → ℝ)
    (s : Set (Token K S)) : Submonoid (Token K S) :=
  Submonoid.closure (s ∩ P.bank b)

private def Cashable (P : Policy K S I) (b : I → ℝ) (a δ : ℝ)
    (t : Multiplicative ℕ × Obj K S) (s : Set (Token K S)) (c : ℝ) : Prop :=
  let n := toAdd t.1
  Liquid t.2 (n * a + (n * δ + c)) (n * δ + c) (issues (reserve P b s) n)

private lemma batch (P : Policy K S I) (b : I → ℝ) (a δ : ℝ) :
    Batch (Cashable P b a δ) where
  mono h hs le := by
    unfold Cashable at *
    exact h.mono (by gcongr) (by gcongr)
      (fun _ _ hx => Submonoid.closure_mono (Set.inter_subset_inter_left _ hs) hx)
  one := by
    simp only [Cashable, Prod.snd_one, Prod.fst_one, toAdd_one, Nat.cast_zero,
      zero_mul, add_zero]
    exact Liquid.one (Submonoid.one_mem _)
  mul hx hy := by
    simp only [Cashable, Prod.snd_mul, Prod.fst_mul, toAdd_mul, Nat.cast_add,
      add_mul] at *
    rw [add_add_add_comm (_ * δ), add_add_add_comm (_ * a)]
    exact hx.mul hy (fun _ _ _ _ hr hs _ => Submonoid.mul_mem _ hr hs)

variable {P : Policy K S I} {b : I → ℝ} {a δ : ℝ}

private lemma cash {n : ℕ} {x : Obj K S} {e c : ℝ}
    (hn : 0 < n)
    (h : Liquid x (n * a + e) e (P.within (fun i => n * b i)))
    (le : e ≤ n * δ + c) :
    ∃ s, s.Finite ∧ Cashable P b a δ (ofAdd n, x) s c := by
  have key : ∀ᶠ s : Finset (Token K S) in atTop,
      Liquid x (n * a + e) e (issues (reserve P b s) n) := by
    apply h.finite_mono
    intro y j _ hy
    filter_upwards [eventually_finset_mem_atTop (issue n y j)] with s hs
    exact Submonoid.subset_closure ⟨hs, hy, fun z => (hn.ne' z).elim⟩
  obtain ⟨s, hs⟩ := key.exists
  exact ⟨s, s.finite_toSet, hs.mono (add_le_add_right le _) le (fun _ _ => id)⟩

/-- Uniform inventory funding words at the stated liquidity, up to
a per-unit charge δ and a constant charge. -/
theorem stock [Finite S] {A : Alpha K S} (hf : A.Finite)
    (hb : ∀ n x, (n, x) ∈ A → Bond P x (n * a) (fun i => n * b i))
    (hd : 0 < δ) :
    ∃ M : Submonoid (Token K S), M.FG ∧ M ≤ P.bank b ∧
      ∃ c : ℝ, ∀ n, ∀ x ∈ Words A n,
        Liquid x (n * a + (n * δ + c)) (n * δ + c) (issues M n) := by
  refine (fun H => ?_) ((batch P b a δ).uniformly
    (Alpha.generators_finite hf) ?_ ?_)
  · obtain ⟨s, fs, c, g⟩ := H
    refine ⟨reserve P b s, ?_,
      Submonoid.closure_le.mpr Set.inter_subset_right,
      c, fun n x hx => g (ofAdd n, x) (words_iff.mp hx)⟩
    have f := fs.inter_of_left (P.bank b)
    exact ⟨f.toFinset, by rw [f.coe_toFinset]; rfl⟩
  · rintro _ ⟨⟨n, x⟩, ⟨hx, hn⟩, rfl⟩
    obtain ⟨c, h⟩ := (hb n x hx).liquid
    obtain ⟨s, fs, g⟩ := cash (δ := δ) (c := c) hn h
      (le_add_of_nonneg_left (by positivity))
    exact ⟨s, fs, c, g⟩
  · rintro _ ⟨⟨n, x⟩, ⟨hx, hn⟩, rfl⟩
    change 0 < n at hn
    obtain ⟨m, hm, h⟩ := (hb n x hx).liquid_pow
      (by positivity : (0 : ℝ) < n * δ)
    simp only [← mul_assoc (m : ℝ), ← Nat.cast_mul] at h
    obtain ⟨s, fs, g⟩ := cash (δ := δ) (c := 0) (Nat.mul_pos hm hn) h
      (by rw [Nat.cast_mul, add_zero]; exact le_of_eq (by ring))
    refine ⟨s, fs, m, hm, ?_⟩
    have eq : (ofAdd n, x) ^ m = (ofAdd (m * n), x ^ m) :=
      Prod.ext (ofAdd_nsmul m n).symm rfl
    rw [eq]
    exact g

omit [NumberField K] [Ports K] in
/-- Nonnegative-weight payouts from the stock have a uniform finite
alphabet at the target prices. -/
theorem withdraw {M : Submonoid (Token K S)}
    (fg : M.FG) (ok : M ≤ P.bank b) :
    ∃ B : Alpha K S, B.Finite ∧
      (∀ n x, (n, x) ∈ B → ∀ i, P.price i x ≤ n * b i) ∧
      ∀ n x j, issues M n x j → 0 ≤ j → x ∈ Words B n := by
  let w : Token K S →* _ := MonoidHom.snd _ _
  obtain ⟨s, hs⟩ := fg_cut w fg
  let B : Alpha K S := (fun t => (toAdd t.1.1, t.1.2)) '' (s : Set (Token K S))
  have good (t) (ht : t ∈ (s : Set (Token K S))) :
      t ∈ P.bank b ∧ 0 ≤ toAdd t.2 := by
    have h : t ∈ cut w M := by rw [← hs]; exact Submonoid.subset_closure ht
    exact ⟨ok h.1, h.2⟩
  refine ⟨B, s.finite_toSet.image _, ?_, ?_⟩
  · rintro n x ⟨t, ht, e⟩ i
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨⟨h, _⟩, pos⟩ := good t ht
    refine le_trans ?_ (h i)
    exact le_add_of_nonneg_right (mul_nonneg (P.nonneg _) (by exact_mod_cast pos))
  · have all (t) (ht : t ∈ cut w M) : t.1.2 ∈ Words B (toAdd t.1.1) := by
      rw [← hs] at ht
      induction ht using Submonoid.closure_induction with
      | mem t ht =>
        rcases Nat.eq_zero_or_pos (toAdd t.1.1) with hz | hp
        · rw [(good t ht).1.2 hz, hz]; exact word_one
        · exact word_single ⟨t, ht, rfl⟩ hp
      | one => exact word_one
      | mul _ _ _ _ h k => exact word_mul h k
    exact fun n x j h hj => all (issue n x j) ⟨h, hj⟩

/-- Cash a funded ticket using a single finite alphabet (uniform as
power varies), with small overhead rate. -/
theorem redeem [Finite S] {A : Alpha K S} (hf : A.Finite)
    (hb : ∀ n x, (n, x) ∈ A → Bond P x (n * a) (fun i => n * b i))
    (r : Raw K S) {c ε : ℝ} (hc : 0 < c) (he : 0 < ε)
    (room : a + ε / 2 + c + 2 * bits r.X ≤ 0) :
    ∃ B : Alpha K S, B.Finite ∧
      (∀ n x, (n, x) ∈ B → ∀ i, P.price i x ≤ n * b i) ∧
      ∀ᶠ n in atTop,
        DualBound (Words A n) (c * n) (ε / 2 * n) (r.obj ^ n) →
        DualBound (Words B n) (c * n) (ε * n) (r.obj ^ n) := by
  have hd : 0 < ε / 8 := by positivity
  obtain ⟨M, fg, ok, d, stock⟩ := stock hf hb hd
  obtain ⟨B, fb, cheap, bank⟩ := withdraw fg ok
  refine ⟨B, fb, cheap, ?_⟩
  have large (x : ℝ) : ∀ᶠ n : ℕ in atTop, x < n * (ε / 8) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hd).eventually (eventually_gt_atTop _)
  filter_upwards [large (-d), large (d + bits (Till K))] with n h1 h2
  let := Fintype.ofFinite r.X
  rw [← r.power_obj]
  intro t
  apply Tests.ticket (L := r.lay.pow n) (t := tpow r.val n)
  rw [show ε * n = ε / 2 * n + ε / 2 * n by ring]
  refine (t _ _ _ rfl).trans (fun w hw => ?_)
  have g := stock n _ hw (r.lay.pow n) w rfl
  refine (g.exit (by linarith only [h1])
    (mul_nonneg hc.le (Nat.cast_nonneg n)) ?_
    (fun y j hy _ hj => bank n y j hy hj)).mono
    Set.Subset.rfl le_rfl ?_
  · rw [bits_fun, Nat.card_fin]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) room,
      h2, bits_nonneg (Till K)]
  · linarith only [h2, bits_nonneg (Till K)]

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid
