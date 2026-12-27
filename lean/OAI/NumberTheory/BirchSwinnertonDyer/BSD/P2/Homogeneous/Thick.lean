module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Homogeneous.Lab.Bank

/-!
# Thick samples
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Homogeneous

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat SharedCat Filter Real
open scoped NNReal Classical

/-- Parameters of a rate experiment; ρ are the widths in units of pencil powers. -/
structure Recipe {ι : Type} (P : ι → Pencil) where
  F : Level
  ρ : ι → ℝ
  p : Pole
  e : Term (Marker P)
  t : ℝ

def power (ι : Type) := Nat.card ι + 1

namespace Recipe

variable {ι : Type} {P : ι → Pencil}

def deg (R : Recipe P) (K : ℝ≥0) (i) := ⌊K * R.ρ i⌋₊

variable [Finite ι]

/-- A plentiful sample, at rate ≥ ℓ (dividing by scale^(arity+1)),
with slack ε. We allow a slightly smaller scale k for the *budget*
(pole); mass and degree still at K. -/
def Sample (R : Recipe P) (K : ℝ≥0) (ℓ ε : ℝ) : Prop :=
  ∃ k ∈ Set.Icc (K * (1-ε)) (K : ℝ), ∃ Y : Finset (Sec P),
    (K : ℝ) ^ power ι * ℓ ≤ log Y.card ∧
    ∀ y ∈ Y, Bill (mark R.F) R.e (R.deg K,K,k • R.p) (K*ε) (K*(R.t-ε)) y

def Thick (R : Recipe P) (r : ℝ) : Prop :=
  ∀ ℓ, 0 < ℓ → ℓ < r → ∀ ε : ℝ, 0 < ε → ∃ᶠ K in atTop, R.Sample K ℓ ε

def Full (R : Recipe P) (r : ℝ) : Prop :=
  ∀ ℓ, 0 < ℓ → ℓ < r → ∀ ε : ℝ, 0 < ε → ∀ᶠ K in atTop, R.Sample K ℓ ε

end Recipe

namespace Lab

variable {ι : Type} {P : ι → Pencil}

def factor (L : Lab P) := (L.C.F.degree * L.C.c) / L.r ^ power ι

lemma factor_pos (L : Lab P) : 0 < L.factor :=
  div_pos L.C.factor_pos (pow_pos L.pos _)

lemma scale_s (L : Lab P) (n) :
    (L.C.scale ι).s n = (L.K n : ℝ) ^ power ι * L.factor := by
  rw [Canvas.scale_s,show (L.K n : ℝ) = _ * L.r from rfl,mul_pow,factor,power]
  field_simp [L.pos.ne']

lemma top (L : Lab P) : Tendsto L.K L.C.u.f atTop :=
  tendsto_atTop.mpr (fun K ↦ L.K_top.eventually (eventually_ge_atTop (K : ℝ)))

structure Matches (L : Lab P) (R : Recipe P) : Prop where
  F : R.F = L.C.F
  deg n : R.deg (L.K n) = L.deg n
  pole : L.r • R.p = L.p
  ready : ∀ m ∈ R.e.vars, m.AtLevel L.C.F

lemma Matches.poleK {L : Lab P} {R : Recipe P} (h : Matches L R) (n) :
    (L.K n : ℝ) • R.p = (n.factorial : ℝ) • L.p := by
  rw [← h.pole,smul_smul]
  rfl

variable [Fintype ι] [DecidableEq ι]

def rate (L : Lab P) (R : Recipe P) :=
  size ((R.e.eval L.sensor).level R.t) * L.factor

variable [∀ i, (P i).IsArith] {L : Lab P} {R : Recipe P} {r : ℝ}

omit [Fintype ι] [DecidableEq ι] [∀ i, (P i).IsArith] in
private lemma ratio (L : Lab P) {ℓ c : ℝ} {n} :
    (L.K n : ℝ) ^ power ι * ℓ ≤ c ↔ ℓ / L.factor ≤ c / (L.C.scale ι).s n := by
  rw [div_le_div_iff₀ L.factor_pos ((L.C.scale _).s_pos _),L.scale_s,
    ← mul_assoc,mul_le_mul_iff_left₀ L.factor_pos,mul_comm]

lemma thick (h : Matches L R) (hr : r ≤ L.rate R) : R.Thick r := by
  intro ℓ _ hlt ε hε
  obtain ⟨I,x,hx,hc⟩ := exists_charge ((R.e.eval L.sensor).level R.t)
  obtain ⟨x,hb,rfl⟩ := Canvas.read_surj L.valid x
  obtain ⟨g,hg,hz⟩ := pairs_center (extract (q:=fun n ↦ (L.K n : ℝ) • R.p) (b:=fun _ ↦ 0)
    (c:=0) (fun n ↦ by rw [h.poleK]) h.ready (sub_lt_self _ hε) hb hx)
  let y := center g x
  rw [Canvas.charge_read L.valid hb,cost_eq_of_sub (cost_sub_center hg x),cost] at hc
  have tt := tendsto_rate_real (hc.symm ▸ ENNReal.ofReal_ne_top : Count.rate (L.C.scale ι)
    (fun n ↦ (Set.range (y n)).ncard) ≠ ⊤)
  rw [hc,ENNReal.toReal_ofReal (size_nonneg _)] at tt
  have high := tt.eventually (le_mem_nhds ((div_lt_iff₀ L.factor_pos).mpr (hlt.trans_le hr)))
  refine L.top.frequently (Eventually.frequently ?_)
  filter_upwards [hz,high] with n hz high
  have kp := L.K_pos n
  let yr := Set.finite_range (y n)
  refine ⟨L.K n,⟨by nlinarith,le_rfl⟩,yr.toFinset.image (L.unpacked n),?_,?_⟩
  · rw [Finset.card_image_of_injective _ (Canvas.inflate_injective ..),
      ← Set.ncard_eq_toFinset_card _ yr,L.ratio]
    exact high
  · simp only [Finset.mem_image,Set.Finite.mem_toFinset,Set.mem_range]
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    rw [h.F,h.deg]
    exact (hz i).mono (by positivity) le_rfl

private lemma diagonal {f : Filter ℕ} (hf : f ≤ atTop)
    (W : ℕ → ℝ → Prop) (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in f, W n ε) :
    ∃ w : ℕ → ℝ, (∀ᶠ n in f, W n (w n)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in f, w n ≤ ε := by
  let S n := {ε : ℝ | 0 < ε ∧ W n ε}
  choose! w hw hw' using fun n (h : (S n).Nonempty) ↦ exists_lt_of_csInf_lt h
    (show sInf (S n) < sInf (S n) + 1/(n+1 : ℝ) from lt_add_of_pos_right _ (by positivity))
  refine ⟨w,(h 1 zero_lt_one).mono (fun n hn ↦ (hw n ⟨1,zero_lt_one,hn⟩).2),fun ε he ↦ ?_⟩
  filter_upwards [h _ (half_pos he),
    ((tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hf).eventually
      (ge_mem_nhds (half_pos he)))] with n h ht
  have hm : ε/2 ∈ S n := ⟨half_pos he,h⟩
  exact (hw' n ⟨_,hm⟩).le.trans ((add_le_add (csInf_le ⟨0,fun _ h ↦ h.1.le⟩ hm) ht).trans
    (add_halves ε).le)

lemma of_full (h : Matches L R) (hr : R.Full r) : r ≤ L.rate R := by
  by_contra! bad
  obtain ⟨ℓ,hgt,hlt⟩ := exists_between bad
  have hn : 0 ≤ L.rate R := mul_nonneg (size_nonneg _) L.factor_pos.le
  obtain ⟨w,hw,little⟩ := diagonal L.C.u.toFilter_le (fun n ↦ R.Sample (L.K n) ℓ)
    (fun ε hε ↦ L.top.eventually (hr ℓ (hn.trans_lt hgt) hlt ε hε))
  unfold Recipe.Sample at hw
  obtain ⟨k,hk⟩ := hw.choice
  obtain ⟨Y,hY⟩ := (hk.mono (fun n hk ↦ hk.2)).choice
  have hf : L.Fair (fun n ↦ k n • R.p) (fun n ↦ (L.K n : ℝ)*w n) := by
    refine ⟨L.r • (|R.p| + Pole.H),smul_nonneg L.pos.le
      (add_nonneg (abs_nonneg _) Pole.H_nonneg),fun ε he ↦ ?_⟩
    filter_upwards [hk,little ε he] with n hk hw
    rw [smul_add,← h.poleK,smul_comm ε,smul_smul (n.factorial : ℝ),
      ← show (L.K n : ℝ) = _ * L.r from rfl,smul_smul,smul_add,← add_assoc]
    have kp := (L.K_pos n).le
    refine add_le_add ?_ (smul_le_smul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw kp) Pole.H_nonneg)
    rw [← sub_le_iff_le_add',← sub_smul,← neg_sub (L.K n : ℝ),neg_smul,← smul_neg]
    exact (smul_le_smul_of_nonneg_left (neg_le_abs R.p) (sub_nonneg.mpr hk.1.2)).trans
      (smul_le_smul_of_nonneg_right (by nlinarith [hk.1.1]) (abs_nonneg _))
  let I : Index := ⟨fun n ↦ Y n⟩
  let s : rows (P := P) I := fun _ j ↦ j.val
  have hi := limit (t:=R.t) (s:=s) (fun z hz ↦ by
      filter_upwards [hY,little _ (sub_pos.mpr hz)] with n hy hw j
      rw [← h.F,← h.deg]
      exact (hy.2 _ j.prop).mono le_rfl (mul_le_mul_of_nonneg_left (by linarith) (L.K_pos n).le))
    hf h.ready
  have ne := (hi.trans_lt ENNReal.ofReal_lt_top).ne
  have lo : ℓ / L.factor ≤ (cost (L.C.scale ι) s).toReal := by
    refine ge_of_tendsto (tendsto_rate_real ne) ?_
    filter_upwards [hY] with n hy
    have eq : Set.range (s n) = Y n := Subtype.range_val
    rw [eq,Set.ncard_coe_finset, ← L.ratio]
    exact hy.1
  exact hgt.not_ge ((div_le_iff₀ L.factor_pos).mp (lo.trans ((ENNReal.toReal_mono
    ENNReal.ofReal_ne_top hi).trans (ENNReal.toReal_ofReal (size_nonneg _)).le)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Homogeneous.Lab
