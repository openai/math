module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DiskBasic
public import OAI.Analysis.AsymptoticField.StandardScale.Param
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.TransferOfMeridianPolynomials
import OAI.Analysis.AsymptoticField.Derivative


open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace HarmonicTransfer.Meridian.Disk

open Analysis.AsymptoticField
open scoped FastNormed FastCol FastAv

variable [Scale]

/-! ### Compact test sets and persistence -/

lemma disk_rad {x} : x ∈ disk ↔ rad x ≤ 1 := by
  rw [← sq_le_sq₀ (rad_nonneg _) zero_le_one, sq_rad, one_pow]
  rfl

lemma convex_disk : Convex 𝓡 disk := by
  intro x hx y hy a b ha hb h
  refine disk_rad.mpr ((rad_add_le ..).trans ?_)
  rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb, ← h]
  exact add_le_add (mul_le_of_le_one_right ha (disk_rad.mp hx))
    (mul_le_of_le_one_right hb (disk_rad.mp hy))

lemma disk_compact : ACompact disk := by
  have hi := aCompact_Icc limited_zero limited_one
  have e : disk = (fun p : 𝓡 × 𝓡 => p.1 • circ p.2) '' (Icc 0 1 ×ˢ Icc 0 1) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨t, ht, e⟩ := polar x
      exact ⟨(rad x, t), ⟨⟨rad_nonneg x, disk_rad.mp hx⟩, ht⟩, e⟩
    · rintro _ ⟨⟨r, _⟩, ⟨⟨hr, hr'⟩, _⟩, rfl⟩
      simpa [disk_rad, rad_smul, abs_of_nonneg hr, rad_circ]
  rw [e]
  exact (hi.prod hi).image (by disk_av)

abbrev Case (k : ℕ) := 𝓡 × Plane × (Fin k → Plane)

def tests (k : ℕ) : Set (Case k) :=
  Icc 0 1 ×ˢ disk ×ˢ {d | cmag d ≤ 1}

lemma tests_compact (k : ℕ) : ACompact (tests k) :=
  (aCompact_Icc limited_zero limited_one).prod (disk_compact.prod (aCompact_cmag limited_one))

def probe (f : 𝓡 → Plane → 𝓡) {k} (p : Case k) :=
  cds univ (List.ofFn p.2.2) (f p.1) p.2.1

/-- Small spatial derivatives through five in unit directions on the disk. -/
def Mild (f : 𝓡 → Plane → 𝓡) (ε : 𝓡) :=
  ∀ k ≤ 5, ∀ p ∈ tests k, |probe f p| ≤ ε

namespace Mild

variable {f g : 𝓡 → Plane → 𝓡} {ε : 𝓡}

lemma bound (h : Mild f ε) {t} (ht : t ∈ Icc 0 1) {x} (hx : x ∈ disk)
    (ds : List Plane) (hk : ds.length ≤ 5) (hd : ∀ d ∈ ds, cmag d ≤ 1) :
    |cds univ ds (f t) x| ≤ ε := by
  have hu : cmag ds.get ≤ 1 := by
    rcases cmag_pi_cases ds.get with h | ⟨i, h⟩
    · rw [h, cmag_zero]; exact zero_le_one
    rw [h]; exact hd _ (List.get_mem ..)
  simpa [probe] using h _ hk (t, x, ds.get) ⟨ht, hx, hu⟩

lemma congr (h : Mild f ε)
    (e : ∀ t ∈ Icc 0 1, ∀ x ∈ disk, f t =ᶠ[𝓝 x] g t) :
    Mild g ε := by
  intro k hk p hp
  unfold probe
  rw [← cds_congr_nhds (e _ hp.1 _ hp.2.1)]
  exact h k hk p hp

lemma add (hf : Av2 f) (hg : Av2 g)
    (h₁ : Mild f (ε / 2)) (h₂ : Mild g (ε / 2)) :
    Mild (fun t x => f t x + g t x) ε := by
  intro k hk p hp
  have ht := slim hp.1
  have hx := disk_lim hp.2.1
  unfold probe
  rw [((hf.right ht).reg hx).cdr.cds_add ((hg.right ht).reg hx).cdr]
  exact (abs_add_le ..).trans ((add_le_add (h₁ k hk p hp) (h₂ k hk p hp)).trans_eq (add_halves _))

end Mild

lemma mild_eventually {α : Type} {l : Filter α} {ε : 𝓡} {F : α → 𝓡 → Plane → 𝓡}
    (h : ∀ k ≤ 5, ∀ᶠ a in l, ∀ p ∈ tests k, |probe (F a) p| ≤ ε) :
    ∀ᶠ a in l, Mild (F a) ε :=
  (eventually_all_finite (finite_Iic 5)).mpr h

variable {X X₀ : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model X (fun _ => X₀)] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [ModelNorm X (fun _ => X₀)] [FiniteDimensional ℝ X₀]
  {Y Y₀ : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [Model Y (fun _ => Y₀)] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
  [ModelNorm Y (fun _ => Y₀)] [FiniteDimensional ℝ Y₀]
  {Z Z₀ : Type} [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
  [Model Z (fun _ => Z₀)] [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
  [ModelNorm Z (fun _ => Z₀)] [FiniteDimensional ℝ Z₀]

lemma av_cds {k} {f : X → Plane → 𝓡} (hf : Av2 f)
    {d : X → Fin k → Plane} (hd : ∀ i, AvReg (fun x => d x i)) :
    Av2 (fun x => cds univ (List.ofFn (d x)) (f x)) := by
  induction k with
  | zero => simpa [cds_nil]
  | succ _ ih =>
    have := ih (d := fun x i => d x i.succ) (fun i => hd i.succ)
    simp only [List.ofFn_succ, cds_cons]
    exact avReg_dirDerivWithin
      (this.comp (AvReg.id.fst.fst.prod AvReg.id.snd)) AvReg.id.snd ((hd 0).comp AvReg.id.fst)

lemma av_probe (k : ℕ) {F : X → 𝓡 → Plane → 𝓡}
    (hf : Av2 (fun u : X × 𝓡 => F u.1 u.2)) :
    Av2 (fun x (p : Case k) => probe (F x) p) := by
  have h : Av2 (fun q : X × Case k => F q.1 q.2.1) :=
    hf.comp ((AvReg.id.fst.fst.prod AvReg.id.fst.snd.fst).prod AvReg.id.snd)
  exact (av_cds h (d := fun q => q.2.2.2) (by intro; disk_av)).comp
    (AvReg.id.prod AvReg.id.snd.snd.fst)

omit [FiniteDimensional ℝ X₀] in
lemma persist {F : X → Y → Z} (hf : Av2 F) {x} (hx : Limited x)
    {K} (hK : ACompact K) {ε : 𝓡} (hε : Fat ε)
    (h : ∀ y ∈ K, cmag (F x y) ≤ ε / 2) :
    ∀ᶠ u in aNhd x, ∀ y ∈ K, cmag (F u y) < ε := by
  apply hK.uniform_aNhd
  intro y hy
  have ht := (hf (hx.prod (hK.limited hy))).tendsto
  have he := hε.div fat_two
  let r := residue (ε / 2) / 2
  have hr : 0 < r := half_pos he.residue_pos
  have hl : fixed r < ε / 2 :=
    lt_of_residue_lt (limited_fixed _) he.limited (by simpa [r] using half_lt_self he.residue_pos)
  filter_upwards [ht (cmag_mem_aNhd _ hr)] with ⟨u, z⟩ hz
  change cmag (F u z - F x y) < fixed r at hz
  change cmag (F u z) < ε
  rw [← sub_add_cancel (F u z) (F x y)]
  exact (cmag_add_le ..).trans_lt ((add_lt_add_of_lt_of_le (hz.trans hl) (h y hy)).trans_eq
    (add_halves _))

omit [FiniteDimensional ℝ X₀] in
lemma persist_abs {F : X → Y → 𝓡} (hf : Av2 F) {x} (hx : Limited x)
    {K} (hK : ACompact K) {ε : 𝓡} (hε : Fat ε)
    (h : ∀ y ∈ K, |F x y| ≤ ε / 2) :
    ∀ᶠ u in aNhd x, ∀ y ∈ K, |F u y| ≤ ε := by
  simp_rw [← cmag_real] at h ⊢
  exact (persist hf hx hK hε h).mono fun _ hg y hy => (hg y hy).le

lemma mild_persist {F : X → 𝓡 → Plane → 𝓡} (hf : Av2 (fun u : X × 𝓡 => F u.1 u.2))
    {x} (hx : Limited x) {ε : 𝓡} (hε : Fat ε) (h : Mild (F x) (ε / 2)) :
    ∀ᶠ u in aNhd x, Mild (F u) ε := by
  apply mild_eventually
  intro k hk
  exact persist_abs (av_probe k hf) hx (tests_compact k) hε (h k hk)

omit [FiniteDimensional ℝ X₀] in
lemma av_interval {f : 𝓡 → X} (hf : AvReg f) {a b : 𝓡} (ha : Limited a) (hb : Limited b) :
    NearlyInternalOn f (uIcc a b) :=
  hf.regOn.ni.mono fun _ => ha.uIcc hb

/-! ### One-dimensional kernel

On [-4, 4], use consecutive powers of 16−x², normalized to mass one.
The second moment is 16/(2n+3), by integration by parts.
-/

namespace Kernel

attribute [local fun_prop] AvReg.ci

variable {f g : 𝓡 → 𝓡}

def box : Set 𝓡 := uIcc (-4) 4

lemma box_order : (-4 : 𝓡) ≤ 4 := by norm_num

lemma compact : ACompact box := aCompact_uIcc (by ptrop) (by ptrop)

omit [FiniteDimensional ℝ X₀] in
lemma integ {f : 𝓡 → X} (hf : AvReg f) : NearlyInternalOn f box :=
  av_interval hf (by ptrop) (by ptrop)

lemma integ_mul (hf : AvReg f) (c : 𝓡) :
    NearlyInternalOn (fun x => c * f x) box :=
  (NearlyInternalOn.const c).mul (integ hf)

lemma intervalIntegral_mul (hf : AvReg f) (c : 𝓡) :
    intervalIntegral (-4) 4 (fun x => c * f x) = c * intervalIntegral (-4) 4 f :=
  intervalIntegral_smul (integ hf) c

lemma ftc (hf : AvReg f) (d : ∀ x, Limited x → deriv f x = g x) :
    intervalIntegral (-4) 4 g = f 4 - f (-4) :=
  intervalIntegral_eq_sub (integ hf) fun x hx => by
    have hl := compact.limited hx
    rw [← d x hl]
    exact (hf.reg hl).diff.hasDerivAt.hasDerivWithinAt

lemma mono (hf : NearlyInternalOn f box) (hg : NearlyInternalOn g box) (h : ∀ x ∈ box, f x ≤ g x) :
    intervalIntegral (-4) 4 f ≤ intervalIntegral (-4) 4 g := by
  rw [box, uIcc_of_le box_order] at *
  exact intervalIntegral_mono box_order hf hg h

variable (n : ℕ)

def raw (n : ℕ) (x : 𝓡) := (16 - x ^ 2) ^ n
def mass (n : ℕ) := intervalIntegral (-4) 4 (raw n)
def pulse (n : ℕ) (x : 𝓡) := (mass n)⁻¹ * raw n x

@[fun_prop] lemma av_raw : AvReg (raw n) := by unfold raw; disk_av

lemma raw_nonneg {x} (hx : x ∈ box) : 0 ≤ raw n x := by
  rw [box, uIcc_of_le box_order] at hx
  exact pow_nonneg (sub_nonneg.mpr ((sq_le_sq.mpr (by
    simpa using abs_le.mpr hx) : x ^ 2 ≤ 4 ^ 2).trans_eq (by norm_num))) _

lemma mass_fat : Fat (mass n) := by
  have av : AvReg (fun y => intervalIntegral (-4) y (raw n)) := by disk_av
  refine fat_one.mono (av.limited (by ptrop)) ?_
  calc
    _ ≤ intervalIntegral (-4) 4 (fun x => 1 - 3 * x ^ 2 * (1 / 24)) := by
      rw [ftc (f := fun x => x - x ^ 3 * (1 / 24)) (by disk_av)]
      · norm_num
      · intros; disk_cd; simp
    _ ≤ _ := mono (integ (by disk_av)) (integ (av_raw n)) fun x hx => by
      rcases le_total (x ^ 2) 8 with h | h
      · exact (show _ ≤ (1 : 𝓡) from sub_le_self _ (by positivity)).trans
          (one_le_pow₀ (by linarith))
      · exact le_trans (by linarith) (raw_nonneg n hx)

@[fun_prop] lemma av_pulse : AvReg (pulse n) :=
  (AvReg.const (mass_fat n).inv.limited).mul (av_raw n)

lemma mass_pulse : intervalIntegral (-4) 4 (pulse n) = 1 :=
  (intervalIntegral_mul (av_raw n) _).trans (inv_mul_cancel₀ (mass_fat n).ne)

/-- Integration by parts using x (16−x²) times the kernel. -/
lemma centered_moment :
    intervalIntegral (-4) 4 (fun x => pulse n x * (16 - (2 * n + 3) * x ^ 2)) = 0 := by
  have := (mass_fat n).inv.limited
  rw [ftc (f := fun x => (mass n)⁻¹ * x * raw (n + 1) x) (by disk_av)]
  · norm_num [raw, pow_succ]
  · intros; unfold pulse raw; disk_cd; simp; ring

def mean (n : ℕ) (f : 𝓡 → 𝓡) := intervalIntegral (-4) 4 fun x => pulse n x * f x

/-- Integrate a quadratic majorant (convenient writing it centered). -/
lemma mean_le (hf : AvReg f) {ε : 𝓡}
    (h : ∀ x ∈ box, |f x| ≤ ε - (ε / 32) * (16 - (2 * n + 3) * x ^ 2)) :
    |mean n f| ≤ ε := by
  have hp := av_pulse n
  have hw : AvReg (fun x => pulse n x * (16 - (2 * n + 3) * x ^ 2)) := by disk_av
  have hm := integ (hp.mul hf)
  rw [← cmag_real]
  refine (NearlyInternalOn.cmag_intervalIntegral_le_intervalIntegral
    (by rwa [← uIcc_of_le box_order]) box_order).trans ?_
  refine (mono (ni_cmag.after hm) ((integ_mul hp ε).sub (integ_mul hw (ε / 32))) ?_).trans ?_
  · intro x hx
    have hz : 0 ≤ pulse n x := mul_nonneg (mass_fat n).inv.pos.le (raw_nonneg n hx)
    rw [cmag_real, abs_mul, abs_of_nonneg hz]
    exact (mul_le_mul_of_nonneg_left (h x hx) hz).trans_eq (by ring)
  · rw [intervalIntegral_sub (integ_mul hp _)
      (integ_mul hw _), intervalIntegral_mul hp, intervalIntegral_mul hw,
      centered_moment, mass_pulse, mul_one, mul_zero, sub_zero]

lemma eventually_mul {C a : 𝓡} (hC : Fat C) (ha : Fat a) :
    ∀ᶠ n : ℕ in atTop, C ≤ (2 * n + 3) * a := by
  obtain ⟨r, -, hr⟩ := (hC.div ha).limited.bound
  rw [cmag_real, abs_of_pos (hC.div ha).pos] at hr
  obtain ⟨N, hN⟩ := exists_nat_gt r
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [← div_le_iff₀ ha.pos]
  calc
    _ ≤ (n : 𝓡) := hr.le.trans (by
      simpa using fixed_le.mpr (hN.le.trans (Nat.cast_le.mpr hn)))
    _ ≤ _ := le_add_of_le_of_nonneg
      (le_mul_of_one_le_left (by positivity) (by norm_num)) (by norm_num)

/-- Concentration is uniform over a compact family of functions. -/
lemma concentration {F : X → 𝓡 → 𝓡} (hf : Av2 F)
    {K} (hK : ACompact K) (hz : ∀ x ∈ K, F x 0 = 0) {ε : 𝓡} (hε : Fat ε) :
    ∀ᶠ n in atTop, ∀ x ∈ K, |mean n (F x)| ≤ ε := by
  obtain ⟨C, hC, hbound⟩ := (hK.prod compact).bound hf
  have ha : Av2 (fun y x => F x y) := by disk_av
  have he := hε.div fat_two
  obtain ⟨r, hr, h⟩ := (aNhd_basis _).mem_iff.mp (persist_abs ha limited_zero hK he
    (fun x hx => by rw [hz x hx, abs_zero]; exact (he.div fat_two).pos.le))
  have hm : Fat (ε / 32) := hε.div (by convert fat_two.pow 5; norm_num)
  have hr' := fat_fixed hr
  filter_upwards [eventually_mul (fat_fixed hC) (hm.mul (hr'.pow 2))] with n hn x hx
  refine mean_le n (hf.right (hK.limited hx)) fun y hy => ?_
  rw [show ε - (ε / 32) * (16 - (2 * n + 3) * y ^ 2) =
    ε / 2 + (2 * n + 3) * ((ε / 32) * y ^ 2) by ring]
  rcases lt_or_ge (cmag (y - 0)) (fixed r) with hy' | hy'
  · exact le_add_of_le_of_nonneg (h hy' x hx)
      (mul_nonneg (by positivity) (mul_nonneg hm.pos.le (sq_nonneg y)))
  · rw [sub_zero, cmag_real] at hy'
    have hxy : cmag (F x y) < fixed C := hbound (x, y) ⟨hx, hy⟩
    rw [← cmag_real]
    refine le_add_of_nonneg_of_le he.pos.le ((hxy.le.trans hn).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hm.pos.le) (by positivity)))
    simpa using pow_le_pow_left₀ hr'.pos.le hy' 2

lemma diff_mean {F : X → 𝓡 → 𝓡} (hf : Av2 F) {x} (hx : Limited x) (ds : List X) :
    cds univ ds (fun z => mean n (F z)) x =
      mean n (fun y => cds univ ds (fun z => F z y) x) := by
  have h : Av2 (fun z y => pulse n y * F z y) := by disk_av
  unfold mean
  have h4 : Limited (4 : 𝓡) := by ptrop
  rw [cds_intervalIntegral_const_av h4.neg h4 (fun y hy => h (hx.prod (compact.limited hy)))]
  exact intervalIntegral_congr fun y
    hy => ((hf.left (compact.limited hy)).reg hx).cdr.cds_const_mul _ ds

/-- If the input vanishes at zero (in the integration variable),
all test derivatives after integration become small. -/
lemma mild_mean {H : 𝓡 → 𝓡 → Plane → 𝓡}
    (hf : Av2 (fun p : 𝓡 × 𝓡 => H p.1 p.2))
    (hz : ∀ t, H 0 t = fun _ => 0) {ε} (hε : Fat ε) :
    ∀ᶠ n in atTop, Mild (fun t x => mean n (fun y => H y t x)) ε := by
  apply mild_eventually
  intro k _
  have hav : Av2 (fun p : Case k => fun y => probe (H y) p) :=
    (av_probe k hf).comp (AvReg.id.snd.prod AvReg.id.fst)
  have h0 (p : Case k) (_ : p ∈ tests k) : probe (H 0) p = 0 := by
    rw [probe, hz]
    exact cds_zero _
  filter_upwards [concentration hav (tests_compact k) h0 hε] with n h p hp
  have ht := slim hp.1
  have ha : Av2 (fun z y => H y p.1 z) :=
    hf.comp ((AvReg.id.snd.prod (AvReg.const ht)).prod AvReg.id.fst)
  rw [probe, diff_mean n ha (disk_lim hp.2.1)]
  exact h p hp

/-! ### Convolution -/

def mask (x : 𝓡) := cstep (4 - x ^ 2)

@[fun_prop] lemma mask_av : AvReg mask := by unfold mask; disk_av

lemma mask_zero {x : 𝓡} (hx : 2 ≤ |x|) : mask x = 0 :=
  cstep_zero_of_nonpos (sub_nonpos.mpr (le_trans (by norm_num)
    (sq_le_sq.mpr (by simpa using hx) : 2 ^ 2 ≤ x ^ 2)))

lemma mask_one {x : 𝓡} (hx : |x| ≤ 3 / 2) : mask x = 1 :=
  cstep_one_of_one_le (le_sub_comm.mp ((sq_le_sq.mpr (hx.trans (le_abs_self _))).trans
    (by norm_num)))

/-- Polynomial convolution, using a cutoff which is 1 on [-3/2, 3/2]. -/
def smoothOp (n : ℕ) (f : 𝓡 → 𝓡) (x : 𝓡) :=
  intervalIntegral (-4) 4 fun y => pulse n (y - x) * (mask y * f y)

@[fun_prop] lemma smooth_av {F : X → 𝓡 → 𝓡} {g : X → 𝓡} (hf : AvReg (Function.uncurry F))
    (hg : AvReg g) : AvReg (fun x => smoothOp n (F x) (g x)) := by
  unfold smoothOp
  disk_av

private lemma edge_shift {F : 𝓡 → 𝓡} (hf : AvReg F)
    (hz : ∀ x, 2 ≤ |x| → F x = 0) {p} (hl : Limited p) (hp : |p| ≤ 2) :
    intervalIntegral (-4) 4 (fun x => F (p + x)) = intervalIntegral (-4) 4 F := by
  let a := p + -4
  let b := p + 4
  have h : Limited (4 : 𝓡) := by ptrop
  have ha : Limited a := hl.add h.neg
  have hb : Limited b := hl.add h
  have he : intervalIntegral (-4) 4 (fun x => F (p + x)) = intervalIntegral a b F := by
    simpa [a, b] using (intervalIntegral_affine (c := p) (a := -4) (b := 4) (d := 1) (f := F)
      (by simpa [a, b] using av_interval hf ha hb))
  obtain ⟨lo, hi⟩ := abs_le.mp hp
  have hlo : intervalIntegral (-4) a F = 0 := by
    have e : EqOn F (fun _ => 0) (uIcc (-4) a) := fun x hx =>
      hz x (le_trans (le_neg.mpr (hx.2.trans (max_le (by norm_num)
        ((add_le_add_left hi _).trans (by norm_num))))) (neg_le_abs x))
    simp [intervalIntegral_congr e]
  have hhi : intervalIntegral b 4 F = 0 := by
    have e : EqOn F (fun _ => 0) (uIcc b 4) := fun x hx =>
      hz x ((le_trans (le_min (le_trans (by norm_num) (add_le_add_left lo _))
        (by norm_num)) hx.1).trans (le_abs_self x))
    simp [intervalIntegral_congr e]
  rw [he, ← intervalIntegral_add_adjacent (av_interval hf h.neg hb) (av_interval hf hb h),
    hhi, add_zero, ← intervalIntegral_add_adjacent (av_interval hf h.neg ha) (av_interval hf ha hb),
    hlo, zero_add]

/-- Rewrite the discrepancy as a kernel average, with integrand
vanishing at zero by design. This identity holds in the region
of interest, by translation (the cutoff ensures boundaries never
matter). -/
private lemma err_smooth (hf : AvReg f)
    {x} (hx : Limited x) (h : |x| ≤ 3 / 2) (c : 𝓡) :
    c * (smoothOp n f x - f x) =
      mean n (fun y => c * (mask (x + y) * f (x + y) - mask x * f x)) := by
  have ha : AvReg (fun y => pulse n (y - x) * (mask y * f y)) := by disk_av
  have hb : AvReg (fun y => pulse n y * (mask (x + y) * f (x + y))) := by disk_av
  have hp := av_pulse n
  have hc : AvReg (fun y => f x * pulse n y) := by disk_av
  unfold smoothOp mean
  rw [mask_one h, one_mul, ← edge_shift ha (fun y hy => by rw [mask_zero hy]; simp)
    hx (h.trans (by norm_num))]
  simp_rw [add_sub_cancel_left]
  conv_lhs =>
    rhs; rhs
    rw [← mul_one (f x), ← mass_pulse n, ← intervalIntegral_mul hp]
  rw [← intervalIntegral_sub (integ hb) (integ hc), ← intervalIntegral_mul (hb.sub hc)]
  exact intervalIntegral_congr fun y _ => by ring

variable {F C : 𝓡 → Plane → 𝓡}

/-- One-coordinate smoothing. Here `g` also depends on parameters
(time and position); `F` is where we evaluate. -/
lemma mild_smooth {g : 𝓡 × Plane → 𝓡 → 𝓡} (hg : Av2 g) (hc : Av2 C)
    (hf : Av2 F) (hi : ∀ t ∈ Icc 0 1, ∀ x ∈ disk, |F t x| ≤ 1)
    {ε} (hε : Fat ε) :
    ∀ᶠ n in atTop,
      let e := fun t x => C t x * (smoothOp n (g (t, x)) (F t x) - g (t, x) (F t x))
      Av2 e ∧ Mild e ε := by
  let H y t x :=
    C t x * (mask (F t x + y) * g (t, x) (F t x + y) - mask (F t x) * g (t, x) (F t x))
  have hav : Av2 (fun p : 𝓡 × 𝓡 => H p.1 p.2) := by unfold H; disk_av
  have hz : ∀ t, H 0 t = fun _ => 0 := by intro t; ext; simp [H]
  filter_upwards [mild_mean hav hz hε] with n h
  dsimp only
  refine ⟨by disk_av, ?_⟩
  refine h.congr fun t ht x hx => ?_
  have hi' : |F t x| < 3 / 2 := (hi t ht x hx).trans_lt (by norm_num)
  have hl := ((hf.right (slim ht)).reg (disk_lim hx)).diff.continuousAt.abs
  filter_upwards [Asymptotic.Limited.loc (disk_lim hx), hl.eventually (gt_mem_nhds hi')] with z hz hz'
  exact (err_smooth n (hg.right ((slim ht).prod hz)) (hf.lim (slim ht) hz) hz'.le _).symm

/-! ### Two passes -/

/-- End-stage approximation in either branch of the Hermite recursion.
Smooth first in the first coordinate, then in the second. -/
def leaf (n : ℕ × ℕ) (g : Plane → 𝓡) (x : Plane) :=
  smoothOp n.2 (fun z => smoothOp n.1 (fun a => g (a, z)) x.1) x.2

lemma leaf_av {g : X → Plane → 𝓡} (hg : Av2 g) (n) :
    Av2 (fun t => leaf n (g t)) := by unfold leaf; disk_av

lemma intervalIntegral_poly {f : 𝓡 → Plane → 𝓡} (hf : Av2 f) {d : ℕ}
    (h : ∀ y, Limited y → IsPoly d (f y)) :
    IsPoly d (fun x => intervalIntegral (-4) 4 fun y => f y x) := by
  have hp := avReg_extractPoly d hf
  refine ⟨intervalIntegral (-4) 4 (fun t => extractPoly d (f t)), funext fun x => ?_⟩
  let ℓ : PolyB d 𝓡 →ₗ[𝓡] 𝓡 :=
    ⟨⟨fun p => p.eval x, fun _ _ => PolyB.eval_add ..⟩,
      fun _ _ => PolyB.eval_smul ..⟩
  refine (intervalIntegral_clm (integ hp) ℓ.toContinuousLinearMap).symm.trans
    (intervalIntegral_congr ?_)
  exact fun y hy => (h y (compact.limited hy)).eval_extract x

lemma leaf_poly {g : Plane → 𝓡} (hg : AvReg g) (n) :
    IsPoly (2 * n.2 + 4 * n.1) (leaf n g) := by
  apply intervalIntegral_poly (by disk_av)
  intro y hy
  apply IsPoly.mul
  · exact .const_mul _ (.pow (.sub (.const _) (.pow (.sub (.const _) .snd) 2)) _)
  apply IsPoly.const_mul
  apply intervalIntegral_poly (by disk_av)
  intro z hz
  exact IsPoly.mul (d := 0)
    (.const_mul _ (.pow (.sub (.const _) (.pow (.sub (.const _) .fst) 2)) _))
    (.const _)

lemma leaf_mild {g : 𝓡 → Plane → 𝓡} (hg : Av2 g) (hc : Av2 C)
    {G : 𝓡 → Plane → Plane} (hf : Av2 G)
    (hi : ∀ t ∈ Icc 0 1, ∀ x ∈ disk, G t x ∈ disk)
    {ε} (hε : Fat ε) :
    ∀ᶠ n in atTop.curry atTop, Mild (fun t x =>
      C t x * (leaf n (g t) (G t x) - g t (G t x))) ε := by
  have he := hε.div fat_two
  have hb t ht x hx := disk_bound (hi t ht x hx)
  have hx : Av2 (fun t x => (G t x).1) := hf.fst
  have hy : Av2 (fun t x => (G t x).2) := hf.snd
  simp_rw [cmag_prod, cmag_real, max_le_iff] at hb
  have h₁ : Av2 (fun z : 𝓡 × Plane => fun a => g z.1 (a, (G z.1 z.2).2)) := by disk_av
  rw [eventually_curry_iff]
  filter_upwards [mild_smooth h₁ hc hx (fun t ht x hx => (hb t ht x hx).1) he]
    with n hn
  have h₂ : Av2 (fun p : 𝓡 × Plane => fun z =>
    smoothOp n (fun a => g p.1 (a, z)) (G p.1 p.2).1) := by disk_av
  filter_upwards [mild_smooth h₂ hc hy (fun t ht x hx => (hb t ht x hx).2) he]
    with m hm
  refine (Mild.add hm.1 hn.1 hm.2 hn.2).congr fun _ _ _ _ =>
    Eventually.of_forall fun y => ?_
  simp [leaf, ← mul_add]

end Kernel
end HarmonicTransfer.Meridian.Disk

end

end OAI.MathematicalPhysics.NavierStokes
