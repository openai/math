module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Front
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Wave
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Join

/-!
# Charging the increment of a prefix against an old detector

In one lane, with the coordinates of the difference in an integral basis,
suppose we have observed a number of low p-adic digits on each coordinate.
Model these prefixes by panels at very high depth T. The **remaining**
length of an old condition J (given those panels) is used as a potential.

On incrementing the prefix on one coordinate, we want to save the drop in
potential. We can, as long as imposing just the next panel digit through
*copy distance* (depth z ≤ T) reduces the potential by at least as much
as imposing it all the way through T. This follows here from a mod-p bound
on J using the depth z.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands.Prefix

open H Ink Twist NumberField

section Mat

variable (p : Nat.Primes) {K : Type} [Field K] [NumberField K] {I : Type}
  (b : Module.Basis I ℤ (𝓞 K))

omit [NumberField K] in
def row (i : I) (k : ℕ) : DRow p (𝓞 K) :=
  DRow.linear k (coeff b i)

omit [NumberField K] in
lemma read (i : I) (k : ℕ) (x : 𝓞 K) :
    (row p b i k).read x = b.repr x i := coeff_inc b i x

variable (T : ℝ) (n : I → ℕ)

def etch : Etch p (𝓞 K) where
  ι := I
  finite := Module.Finite.finite_basis b
  row i := row p b i (n i)
  threshold _ _ := T

def mat : Submodule (Ink p) (Twist (Ink p) K) :=
  ⨅ i, Submodule.comap (coeff b i) (panel p (n i) T)

lemma kernel (q : Plane) : (etch p b T n).kernel q = mat p b T n := by
  simp only [etch, Tests.kernel, row, DRow.ker_linear]
  rfl

omit [NumberField K] in
lemma mem_mat {x : Twist (Ink p) K} :
    x ∈ mat p b T n ↔ ∀ i, coeff b i x ∈ panel p (n i) T := by
  simp [mat]

omit [NumberField K] in
lemma mat_zero : mat p b T 0 = ⊤ := by simp [mat]

lemma mat_const (k : ℕ) : mat p b T (fun _ => k) = twPanel p K k T := by
  ext
  simp only [mem_mat, Ink.mem_panel, mem_twPanel b]

variable {p b T n} {z : ℝ} {J : Submodule (Ink p) (Twist (Ink p) K)}

omit [NumberField K]

/-- Mod-p depth test implies the scalar annihilator of the condition mod p. -/
def Covers (J : Submodule (Ink p) (Twist (Ink p) K)) (z : ℝ) : Prop :=
  ∀ x ∈ panel p 1 z, ∃ y : Ink p, (p : Ink p) ∣ x - y ∧ ∀ w, y • w ∈ J

private lemma cancel (k : ℕ) {x : Ink p} (h : (p : Ink p)^k * x ∈ panel p (k+1) z) :
    x ∈ panel p 1 z := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [pow_succ', mul_assoc, p_mul_mem_panel_iff] at h; exact ih h

private lemma split (hz : z ≤ T) {k : ℕ} {x : Ink p}
    (h : x ∈ panel p k T) (h' : x ∈ panel p (k+1) z)
    (hc : Covers J z) :
    ∃ y : Ink p, x-y ∈ panel p (k+1) T ∧ ∀ w, y • w ∈ J := by
  rw [panel_pair, mem_pair] at h
  obtain ⟨a, ha⟩ := h
  have ea : x - (p : Ink p)^k * a ∈ panel p (k+1) T := by
    obtain ⟨_, ha⟩ := ha
    rw [ha]
    exact Ideal.mul_mem_right _ _ shade_mem_panel
  have an := sub_mem h' (panel_mono le_rfl hz ea)
  rw [sub_sub_cancel] at an
  obtain ⟨y, ⟨b, hb⟩, hy⟩ := hc a (cancel k an)
  refine ⟨(p : Ink p)^k * y, ?_, fun w => by rw [mul_smul]; exact J.smul_mem _ (hy w)⟩
  rw [panel_pair, mem_pair]
  refine ⟨b, ?_⟩
  convert ha using 1
  rw [pow_succ, mul_assoc, ← hb, mul_sub]
  abel

def Step (n : I → ℕ) (j : I) (n' : I → ℕ) : Prop :=
  n' j = n j + 1 ∧ ∀ i, i ≠ j → n' i = n i

variable {j : I} {n' : I → ℕ}

lemma split_vec (s : Step n j n') (hz : z ≤ T) (hc : Covers J z) :
    mat p b T n ⊓ Submodule.comap (coeff b j) (panel p (n j + 1) z) ≤
      mat p b T n' ⊔ J := by
  rintro x ⟨hx, hx'⟩
  have hx := (mem_mat p b T n).mp hx
  obtain ⟨y, hy, h⟩ := split hz (hx j) hx' hc
  refine Submodule.mem_sup.mpr ⟨_, ?_, _, h (inc _ (b j)), sub_add_cancel x _⟩
  rw [mem_mat]
  intro i
  rw [map_sub, map_smul, coeff_inc]
  classical
  by_cases e : i = j
  · subst i; simpa [s.1] using hy
  simpa [Finsupp.single_apply, Ne.symm e, s.2 i e] using hx i

lemma coordinate (hz : z ≤ T) :
    len (mat p b T n) (Submodule.comap (coeff b j) (panel p (n j + 1) z)) ≤ z⁺ := by
  rw [← len_map]
  have thin := thin_panel p (n j + 1) z
  have eq : len (panel p (n j) z) (panel p (n j + 1) z) = z⁺ := by
    have h := len_top_add thin (panel_mono (Nat.le_succ _) le_rfl)
    rw [len_panel, len_panel, Nat.cast_add, Nat.cast_one] at h
    linarith
  rw [← eq]
  refine len_mono thin ?_ le_rfl
  rintro _ ⟨x, hx, rfl⟩
  exact panel_mono le_rfl hz ((mem_mat p b T n).mp hx j)

/-- The next coordinate digit can be charged against the drop in
remaining length of the old condition. -/
lemma deduct (s : Step n j n') (hz : z ≤ T) (h : Thin J) (hc : Covers J z) :
    len (mat p b T n ⊓ J) ((row p b j (n j + 1)).ker z) ≤
      z⁺ + len (mat p b T n') J - len (mat p b T n) J := by
  have thin := (thin_panel p (n j + 1) z).comap (coeff b j)
  rw [row, DRow.ker_linear, le_sub_iff_add_le', len_inf_add _ h thin, inf_comm,
    ← len_inf_add _ thin h]
  refine add_le_add (coordinate hz) ((len_mono h (split_vec s hz hc) le_rfl).trans_eq ?_)
  exact len_sup_right _ _

end Mat

/-! ## Digit letters -/

open MeasureTheory Filter

variable (p : Nat.Primes)

/-- The actual digit in position k (starting at 0). -/
def digit (k : ℕ) (x : ℤ) : ℤ := (x / p.val^k) % p.val

lemma digit_mem (k : ℕ) (x : ℤ) : digit p k x ∈ Set.Ico 0 (p:ℤ) := by
  have hp : 0 < (p:ℤ) := by exact_mod_cast p.2.pos
  exact ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩

lemma emod_next (k : ℕ) (x : ℤ) :
    x % p.val^(k+1) = x % p.val^k + p.val^k * digit p k x := by
  have h := Int.emod_add_mul_ediv (x / p.val^k) p
  rw [Int.ediv_ediv_of_nonneg (by positivity), ← pow_succ] at h
  unfold digit
  have h₂ := Int.emod_add_mul_ediv x (p.val^(k+1))
  rw [pow_succ] at h h₂ ⊢
  linear_combination h₂ - Int.emod_add_mul_ediv x (p.val^k) - (p.val:ℤ)^k * h

lemma congr_digit (k : ℕ) {x y : ℤ}
    (h : (x : ZMod (p.val^(k+1))) = y) : digit p k x = digit p k y := by
  rw [ZMod.intCast_eq_intCast_iff', Nat.cast_pow] at h
  have h' := congrArg (· % (p.val:ℤ)^k) h
  simp only [Int.emod_emod_of_dvd _ (pow_dvd_pow _ (Nat.le_succ k))] at h'
  rw [emod_next, emod_next, h', add_right_inj] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (by exact_mod_cast p.2.ne_zero)) h

lemma decode (k : ℕ) (x : ℤ) :
    x % p.val^k = ∑ d ∈ Finset.range k, p.val^d * digit p d x := by
  induction k <;> simp_all [Finset.sum_range_succ, emod_next]

variable {K : Type} [Field K] [NumberField K] [Places K]
  {I A : Type} (b : Module.Basis I ℤ (𝓞 K))

omit [NumberField K] [Places K] in
/-- Revealed letter (prime p, coordinate j, depth k of a lane). -/
def letter (x : A → 𝓞 K) (j : I) (k : ℕ) : A → ℤ :=
  fun a => digit p k (b.repr (x a) j)

variable {e : Axis} {X : Stock K A} {x : A → 𝓞 K}

lemma entropy_letter (e : Axis) (X : Stock K A) (x : A → 𝓞 K) (j : I) (k : ℕ) :
    (X.map (letter p b x j k)).entropy e.val ≤ Real.log p := by
  let r := Finset.Ico 0 (p:ℤ)
  apply ((X.map _).entropy_le_of_values r.finite_toSet _ e.val).trans
  · simp [r, Int.card_Ico, e.prop]
  rw [Stock.values_map]
  rintro _ ⟨_, _, rfl⟩
  exact Finset.mem_Ico.mpr (digit_mem ..)

/-- Known prefix of a lane (previous letters held genuinely ahead). -/
def Opened (e : Axis) (X : Stock K A) (x : A → 𝓞 K) (n : I → ℕ) : Prop :=
  ∀ j k, k < n j → (X.map (letter p b x j k)).Also e.val

variable {p b} {j : I} {n n' : I → ℕ}

lemma Opened.persist (h : Opened p b e X x n) (W) :
    Opened p b e (X.adjoin W) x n := by
  intro j k hk
  obtain ⟨r, a⟩ := h j k hk
  refine ⟨r, fun s => (a s).mono ?_⟩
  change X.state.eval s ≤ (X.adjoin _).state.eval s
  rw [Stock.eval_adjoin]
  exact Multiset.le_add_right ..

lemma Opened.next (h : Opened p b e X x n) (s : Step n j n') :
    Opened p b e (X.adjoin {Obs.record e.val.place (letter p b x j (n j))}) x n' := by
  intro i k hk
  by_cases eq : i = j
  · subst i
    rw [s.1, Nat.lt_succ_iff] at hk
    rcases hk.eq_or_lt with rfl|hk
    · exact X.also_record ..
    exact h.persist _ _ _ hk
  rw [s.2 i eq] at hk
  exact h.persist _ _ _ hk

lemma Opened.free {k : ℕ} (h : Opened p b e X x (fun _ => k)) :
    (X.map (Front.residue b (p.val^k) ∘ x)).entropy e.val = 0 := by
  let := Module.Finite.finite_basis b
  let := Fintype.ofFinite I
  apply X.free_tuple
  intro i
  have h := X.free_tuple (fun a (j : Fin k) => letter p b x i j a) e.val
    (fun j => Stock.entropy_zero_of_also _ (h i j j.2))
  refine le_antisymm ((X.entropy_mono ?_ _).trans_eq h) (Stock.entropy_nonneg ..)
  intro a _ a' _ eq
  simp only [Function.comp_apply, Front.residue, ZMod.intCast_eq_intCast_iff',
    Nat.cast_pow, decode]
  exact Finset.sum_congr rfl fun j hj => congrArg (_ * ·) (congrFun eq ⟨j, Finset.mem_range.mp hj⟩)

variable {v : FPlace K} {P : Page}

lemma Opened.pass (h : Opened v.p b e X x n) {q : Plane}
    (hq : 0 < horizontal e q) (T : ℝ) :
    (etch v.p b T n).Pass P q ((X.mic v).comp x) := by
  obtain ⟨B, m⟩ : ∃ B : Band, q ∈ B.cell e :=
    ⟨⟨horizontal e q / 2, horizontal e q + 1, by linarith, by linarith⟩,
      Band.mem_cell.mpr ⟨by dsimp; linarith, by dsimp; linarith⟩⟩
  intro i
  apply BandAlg.GDepth.of m
  change I at i
  dsimp only [etch]
  rw [Listener.comp_font, funext (read v.p b i (n i))]
  let y a := b.repr (x a) i
  let d a := y a / (v.p:ℤ)^(n i)
  have eq : y = (∑ k ∈ Finset.range (n i), (v.p:ℤ)^k • letter v.p b x i k) +
      (v.p:ℤ)^(n i) • d := by
    ext a
    simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      decode, letter, d] using
      (Int.emod_add_mul_ediv (y a) ((v.p:ℤ)^(n i))).symm
  rw [← (X.mic v).readZ_eq y, eq, map_add, map_add, map_sum, map_sum, Finset.sum_eq_zero,
    zero_add, map_zsmul, map_zsmul, zsmul_eq_mul]
  · rw [Font.Depth.iff_panel, Int.cast_pow, Int.cast_natCast]
    exact Ideal.mul_mem_right _ _ pow_mem_panelOn
  · intro k hk
    have hh := (h i k (Finset.mem_range.mp hk)).page P
    rw [map_zsmul, map_zsmul, hh.readZ B.pos (fun _ g => (Band.mem_cell.mp g).1.le), smul_zero]

lemma through_letter (b : Module.Basis I ℤ (𝓞 K)) (v : FPlace K)
    (X : Stock K A) (x : A → 𝓞 K) (j : I) (k : ℕ)
    (P : Page) (s : Shell v.p) (u : Base)
    {g : Plane → ℝ} (hi : Integrable g s.μ)
    (hg : ∀ q, ∃ o : Etch v.p (𝓞 K), o.Pass P q ((X.mic v).comp x) ∧
      len (o.kernel q) ((row v.p b j (k+1)).ker (pitch u q)) ≤ g q) :
    X.through (some (.full v)) {Obs.record u.place (letter v.p b x j k)} ≤
      ∫ q, g q ∂s.μ := by
  let r (a : A) : ZMod (v.p.val^(k+1)) := b.repr (x a) j
  refine le_trans (b := X.through (some (.full v)) {Obs.record u.place r}) ?_ ?_
  · refine le_of_tendsto_of_tendsto' (X.tendsto_through ..) (X.tendsto_through ..)
      (fun _ => sub_le_sub_right ?_ _)
    simp only [Config.pull_singleton, Obs.pull_record, Config.plus_singleton]
    exact Config.price_det _ _ _ (fun _ _ => congr_digit _ k)
  rw [← (X.range _ _).eq, Config.reel_record, Reel.pull_record]
  have fee := Detector.fee (f := id) (c := 0)
    (Detector.int (k+1) P s u (b.coord j).toAddMonoidHom _ rfl (read v.p b j (k+1)))
    (fun _ => (continuous_pitch u).continuousOn.lowerSemicontinuousOn)
    (X.good (.full v)) ((X.held v).comp x) hi
  rw [Zoom.play_record, add_zero] at fee
  refine fee (.of_forall fun q => ?_)
  rw [Tests.kernel_single]
  exact hg q

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands.Prefix
