module
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Bounds
import OAI.NumberTheory.HeckeWeil.EN.Tiny

/-!
# Tape carries
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Tape

open OAI.NumberTheory.HeckeWeil Ent Filter Real Topology

lemma Growth.log_le {f : ℕ → ℝ} {a ε : ℝ} (h : Growth f a)
    (hf : ∀ i, 0 < f i) (hε : 0 < ε) :
    ∀ᶠ i in limFilter, log (f i) / n i ≤ a + ε := by
  filter_upwards [h _ hε] with i hi
  rwa [div_le_iff₀ (n_pos_real i), mul_comm, log_le_iff_le_exp (hf i)]

lemma Modulus.width_le {N : Modulus} {a : ℝ} (h : Growth (fun i => N.val i) a) :
    N.width ≤ a :=
  le_of_forall_pos_le_add fun _ hε =>
    le_of_tendsto N.tendsto_width (h.log_le N.pos_real hε)


lemma Growth.exists_modulus {f : ℕ → ℝ} {a : ℝ} (h : Growth f a) (ha : 0 ≤ a) :
    ∃ N : Modulus, N.width ≤ a ∧ ∀ i, f i < N.val i := by
  let c i := Max.max (f i) 0 + 1
  let val i := ⌈c i⌉₊
  have hc i : 0 < c i := add_pos_of_nonneg_of_pos (le_max_right ..) one_pos
  have hp i : 0 < val i := Nat.ceil_pos.mpr (hc i)
  have hg : Growth (fun i => val i) a :=
    (((h.max ((Growth.const 0).mono ha)).add ((Growth.const 1).mono ha)).add
      ((Growth.const 1).mono ha)).of_le
      (.of_forall fun i => (Nat.ceil_lt_add_one (hc i).le).le)
  refine ⟨⟨val, hp, _, hg.log_le (fun i => Nat.cast_pos.mpr (hp i)) one_pos⟩,
    Modulus.width_le hg, fun i => ?_⟩
  exact ((le_max_left ..).trans_lt (lt_add_one _)).trans_le (Nat.le_ceil (c i))

variable {M : WeightPlan}
variable {F : Type} [Field F] [NumberField F] {d : Dim M}
variable {P Q : Reg M.scale}
/-- Data carried from words whose encoding vanishes. -/
lemma tiny_of_carry (N : Modulus) {g : Value P Q}
    (x : ∀ i : ℕ, P i → Vec F d i)
    {f : ℕ → ℝ} (hf : Growth f N.width)
    (hb : ∀ᶠ i in limFilter, ∀ a, mag (x i a) ≤ f i)
    (hz : ∀ i a, encode F d N i (x i a) = 0)
    (t : ∀ i, Vec F d i → Q i) (he : ∀ i a, t i (x i a) = g i a) : Tiny g := by
  choose y hy using fun i a => encode_ker N (hz i a)
  have hh := ((hf.mul N.growth_inv (fun _ => by positivity)).const_mul
    (Tile.cd_pos F).le).mul_const (show (0:ℝ) ≤ 2 by norm_num)
  rw [add_neg_cancel] at hh
  obtain ⟨N', hw, hlt⟩ := hh.exists_modulus le_rfl
  have hr : (label F d N').rate = 0 := by
    rw [rate_label, hw.antisymm N'.width_nonneg, mul_zero]
  refine Tiny.of_factor hr (fun i a => encode F d N' i (y i a))
    (fun i b => t i (N.val i • read b)) ?_
  change ∀ᶠ i in limFilter, ∀ a,
    t i (N.val i • read (encode F d N' i (y i a))) = g i a
  filter_upwards [hb] with i hi
  intro a
  rw [read_encode_of_mag, ← hy, he]
  refine lt_of_le_of_lt ?_ ((lt_div_iff₀ (by norm_num)).mpr (hlt i))
  apply mul_le_mul_of_nonneg_left _ (Tile.cd_pos F).le
  rw [← div_eq_mul_inv, le_div_iff₀ (N.pos_real i), mul_comm, ← mag_nsmul, ← hy]
  exact hi a


variable {K : Type} [Field K] [NumberField K] {e : Dim M}
variable {J : Type} [Field J] [NumberField J] {r : Dim M}

/-- Defect of additivity is tiny with no bounds on the operator. -/
lemma Op.quasi (A : Op F d K e) (N N' : Modulus) : Quasi (A.eval N N') := by
  have hg := N.growth.const_mul (Tile.cd_pos F).le
  unfold Quasi
  refine tiny_of_carry N
    (fun _ z => read (z.1 + z.2) - read z.1 - read z.2)
    ((hg.add hg).add hg) (.of_forall ?_) ?_
    (fun i v => encode K e N' i (A i v)) ?_
  · exact fun i z => (mag_sub_le ..).trans (add_le_add
      ((mag_sub_le ..).trans (add_le_add (mag_read _) (mag_read _))) (mag_read _))
  · simp [encode_read]
  · intro i z
    simp only [map_sub]
    rfl

lemma quasi_digit (N : Modulus) (p : Nat.Primes) (u : ℝ) :
    Quasi (digit F d N p u) := Op.quasi _ _ _

lemma Op.Bound.tiny_comp {A : Op F d K e} {a : ℝ} (h : A.Bound a)
    (B : Op K e J r) {N N' : Modulus} (hw : N.width + a ≤ N'.width)
    (N'' : Modulus) :
    Tiny (B.eval N' N'' ∘ₑ A.eval N N' - (B.comp A).eval N N'') := by
  obtain ⟨c,hc,hg,hb⟩ := h.exists_growth
  have hA := ((N.growth.const_mul (Tile.cd_pos F).le).mul hg hc).mono hw
  refine tiny_of_carry N'
    (fun i z => read (A.eval N N' i z) - A i (read z))
    ((N'.growth.const_mul (Tile.cd_pos K).le).add hA) ?_ ?_
    (fun i v => encode J r N'' i (B i v)) ?_
  · filter_upwards [hb] with i hi
    intro z
    refine (mag_sub_le ..).trans (add_le_add (mag_read _) ((hi _).trans ?_))
    rw [mul_comm _ (c i)]
    exact mul_le_mul_of_nonneg_left (mag_read _) (hc i)
  · intro i z
    rw [map_sub, encode_read]
    exact sub_self _
  · intro i z
    rw [map_sub, map_sub]
    rfl


lemma Op.tiny_reduce_comp (A : Op F d K e) (B : Op K e J r)
    {N' N'' : Modulus} (h : ∀ᶠ i in limFilter, N''.val i ∣ N'.val i)
    (N : Modulus) :
    Tiny (RHom.val (B.reduce N' N'') ∘ₑ A.eval N N' - (B.comp A).eval N N'') := by
  refine Tiny.of_ae_zero (h.mono ?_)
  intro i hi
  funext z
  change B.reduce N' N'' i (encode _ _ _ _ _) - _ = 0
  rw [Op.reduce_encode B hi]
  exact sub_self _

lemma onto_eval_id {N N' : Modulus} (h : N'.width ≤ N.width) :
    Onto ((Op.id F d).eval N N') := by
  let A := Op.id F d
  refine ⟨Op.quasi _ _ _, A.eval N' N, ?_⟩
  rw [← Op.eval_id N']
  exact (Op.id_bound (F := F) (d := d)).tiny_comp A ((add_zero _).le.trans h) N'

lemma mono_eval_id {N N' : Modulus} (h : N.width ≤ N'.width) :
    MonoMap ((Op.id F d).eval N N') := by
  let A := Op.id F d
  refine ⟨Op.quasi _ _ _, A.eval N' N, ?_⟩
  rw [← Op.eval_id N]
  exact (Op.id_bound (F := F) (d := d)).tiny_comp A ((add_zero _).le.trans h) N

end OAI.NumberTheory.BSD.RADCOM.Tape
