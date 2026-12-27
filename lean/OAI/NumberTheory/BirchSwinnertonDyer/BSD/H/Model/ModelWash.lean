module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Job
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Cell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Twist.Raise
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Nib
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model
open Ink NumberField P2 Count Filter Set

variable {p : Nat.Primes} {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

section rows

variable (c : Twist (Ink p) K) (k : ℕ)

/-- The additive reading before descent. -/
def washRead (i : Idx K) : 𝓞 K →+ Ink p where
  toFun x := Twist.coeff (RingOfIntegers.basis K) i (c * Twist.inc _ x)
  map_zero' := by rw [map_zero,mul_zero,map_zero]
  map_add' _ _ := by rw [map_add,mul_add,map_add]

lemma washRead_dvd (i : Idx K) (x) (h : stamp K ((p:ℕ)^k) x = 0) :
    (p : Ink p)^k ∣ washRead c i x := by
  obtain ⟨y,rfl⟩ := (stamp_eq_zero ..).mp h
  rw [map_nsmul,nsmul_eq_mul,Nat.cast_pow]
  exact dvd_mul_right ..

def washRow (i : Idx K) : DRow p (Letter K ((p:ℕ)^k)) :=
  DRow.descend k (washRead c i) (stamp K _) (readLetter K _) (stamp_readLetter K _) (washRead_dvd c k i)

@[simp] lemma washRow_k (i : Idx K) : (washRow c k i).k = k := rfl

lemma washRow_read (i : Idx K) (x) :
    (p : Ink p)^k ∣ (washRow c k i).read (stamp K _ x) -
      Twist.coeff (RingOfIntegers.basis K) i (c * Twist.inc _ x) :=
  DRow.descend_dvd k (washRead c i) (stamp K ((p:ℕ)^k)) (readLetter K _) (stamp_readLetter K _)
    (washRead_dvd c k i) x

private lemma row_ext {D : Type} [AddCommGroup D] (r s : DRow p D)
    (h : r.k = s.k) (he : r.read = s.read) : r = s := by cases r; cases s; simp_all

lemma washRow_phi (j : ℤ) (i : Idx K) :
    washRow (Twist.phi j c) k i = (washRow c k i).twist j := by
  refine row_ext _ _ rfl (funext fun x => ?_)
  let y := readLetter K _ x
  change Twist.coeff _ i (Twist.phi j c * Twist.inc _ y) =
    Font.phi j (Twist.coeff _ i (c * Twist.inc _ y))
  rw [← Twist.coeff_phi, map_mul (Twist.phi j), Twist.phi_inc]

variable (I : Type) [Finite I]

def washSlot (i : I) (s : Idx K) : DRow p (Letters K I ((p:ℕ)^k)) :=
  (washRow c k s).comp (Pi.evalAddMonoidHom _ i)

omit [Finite I] in
lemma washSlot_phi (j : ℤ) (i : I) (s : Idx K) :
    washSlot (Twist.phi j c) k I i s = (washSlot c k I i s).twist j := by
  rw [washSlot,washRow_phi]
  rfl

def washTests {T : Type*} (t : T → ℝ) : Tests p (Letters K I ((p:ℕ)^k)) T :=
  ⟨I × Idx K,fun is => washSlot c k I is.1 is.2,fun _ => t⟩

/-- The same tests moved to the standard belt (positive side). -/
def wet (B : FreqBox) (t : ℝ → ℝ) : Tests p (Letters K I ((p:ℕ)^k)) ℝ where
  ι := (jumps p B) × I × Idx K
  row is := (washSlot c k I is.2.1 is.2.2).twist (-is.1.1)
  threshold is r := t (stretch p is.1.1 * r) / stretch p is.1.1

lemma washSlot_fits (i : I) (s : Idx K) (x : Work (Ink p) K I) :
    (washSlot c k I i s).Fits (Work.encode _ _ _ _ x)
      (Twist.coeff (RingOfIntegers.basis K) s (c * x i)) := by
  induction x using Work.induction with
  | start x =>
    rw [Work.encode_enter]
    exact ((DRow.fits_inc (washSlot c k I i s) (record K I _ x)).iff).mpr (washRow_read c k s (x i))
  | add x y h g =>
    rw [map_add, Pi.add_apply,mul_add,map_add]
    exact h.add g
  | smul a x h =>
    rw [map_smul, Pi.smul_apply, mul_smul_comm, map_smul]
    exact h.smul a

end rows

/-- Complement condition. -/
def Fills (a c : Twist (Ink p) K) (d : ℝ) (k : ℕ) : Prop :=
  algebraMap _ _ (shade p d) ∣ (p : Twist (Ink p) K)^k - a*c

namespace Fills
variable {a c : Twist (Ink p) K} {d : ℝ} {k : ℕ}

omit [NumberField K] in
lemma mono (h : Fills a c d k) {e} (he : e ≤ d) : Fills a c e k :=
  dvd_trans (map_dvd _ (shade_dvd _ he)) h

omit [NumberField K] in
lemma phi (h : Fills a c d k) (j : ℤ) :
    Fills (Twist.phi j a) (Twist.phi j c) (stretch p j * d) k := by
  have h' := map_dvd (Twist.phi j) h
  rwa [Twist.phi_left, phi_shade,map_sub,map_pow,map_natCast,map_mul] at h'

omit [NumberField K] [NumberField L] in
lemma raise (h : Fills a c d k) (f : K →+* L) :
    Fills (Twist.raise _ f a) (Twist.raise _ f c) d k := by
  have h' := map_dvd (Twist.raise _ f) h
  rwa [AlgHom.commutes,map_sub,map_pow,map_natCast,map_mul] at h'

lemma test (h : Fills a c d k) (x : Twist (Ink p) K) :
    x ∈ slab p a d ↔ c*x ∈ panelOn p _ k d := by
  rw [mem_slab, mem_panelOn']
  simp only [Algebra.smul_def]
  let s := (p : Twist (Ink p) K)^k
  let b := algebraMap (Ink p) (Twist (Ink p) K) (shade p d)
  constructor
  · rintro ⟨y,z,rfl⟩
    refine ⟨y,?_⟩
    rw [show c*(a*y+b*z)-s*y = b*(c*z) - (s-a*c)*y by ring]
    exact dvd_sub (dvd_mul_right ..) (dvd_mul_of_dvd_left h _)
  · rintro ⟨y,hx⟩
    have hm : b ∣ x - a*y := by
      apply (Twist.shade_dvd_pow_mul (k := k)).mp
      rw [show s*(x-a*y) = (s-a*c)*x+a*(c*x-s*y) by ring]
      exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right hx _)
    obtain ⟨z,hz⟩ := hm
    exact ⟨y,z,sub_eq_iff_eq_add'.mp hz⟩

lemma test_rows (h : Fills a c d k) {I : Type} [Finite I] (x : Work (Ink p) K I) (i : I) :
    x i ∈ slab p a d ↔
      ∀ s, Work.encode (Ink p) K I _ x ∈ (washSlot c k I i s).ker d := by
  rw [h.test, Twist.mem_panel (RingOfIntegers.basis K)]
  exact forall_congr' fun s => (washSlot_fits c k I i s x).mem_ker.symm

end Fills

def maxDip (p : Nat.Primes) (q k : ℕ) : ℝ :=
  ((k : ℝ) - q + 1) * Real.log p

structure Wash (p : Nat.Primes) (K : Type) [Field K] where
  gen : ℤ → Twist (Ink p) K
  phi (j : ℤ) : Twist.phi (-j) (gen 0) = gen j
  has (q k : ℕ) : ∃ c, Fills (gen 0 ^ q) c (maxDip p q k) k

namespace Wash

def basic (τ : K →+* CPlus p) : Wash p K where
  gen j := beta j τ
  phi j := by rw [phi_beta]; simp
  has q k := exists_nib (j := 0) (σ := τ) (m := q) (k := k) (b := maxDip p q k)
    (by simp [maxDip])

def raise (W : Wash p K) (f : K →+* L) : Wash p L where
  gen j := Twist.raise _ f (W.gen j)
  phi j := by rw [← Twist.raise_phi, W.phi]
  has q k := by
    obtain ⟨c,hc⟩ := W.has q k
    exact ⟨_,by rw [← map_pow]; exact hc.raise f⟩

def chalk (W : Wash p K) (q k : ℕ) := (W.has q k).choose

omit [NumberField K] in
lemma chalk_fills (W : Wash p K) (q k : ℕ) :
    Fills (W.gen 0 ^ q) (W.chalk q k) (maxDip p q k) k := (W.has q k).choose_spec

lemma chalk_basic (τ : K →+* CPlus p) (q k : ℕ) :
    Nib 0 τ q (maxDip p q k) k ((basic τ).chalk q k) := chalk_fills (basic τ) q k

variable (W : Wash p K) (B : FreqBox) (q k : ℕ) (I : Type) [Finite I]

/-- One-box stencil at one stage. Its rows are those of `wet` with
`c=W.chalk q k`. Intervals are the translated slices. -/
def stencil : Job.Stencil p (Letters K I ((p:ℕ)^k)) where
  ι := (jumps p B) × I × Idx K
  row is := (washSlot (W.chalk q k) k I is.2.1 is.2.2).twist (-is.1.1)
  l is := B.a / stretch p is.1.1
  u is := B.b / stretch p is.1.1

open MeasureTheory

/-- Exact stabilization through a sequence of ramps supported on the band
and eventually equal to the prescribed linear profile on its interior. -/
lemma wet_stabilizes {ι : Type*} {l : Filter ι} {g : ι → ℝ → ℝ} {s t : ℝ}
    (off : ∀ R, ∀ r ∉ Ioo B.a B.b, g R r = 0)
    (interior : ∀ r ∈ Ioo B.a B.b, ∀ᶠ R in l, g R r = s * t * r) :
    ∀ᵐ r ∂ringMeasure p, ∀ᶠ R in l,
      (wet (W.chalk q k) k I B (g R)).kernel r = ((W.stencil B q k I).layer t).ker s r := by
  have : NullSingletonClass (Lam : Measure ℝ) := by rw [Lam_real]; infer_instance
  have : NullSingletonClass (ringMeasure p) := by unfold ringMeasure; infer_instance
  have hetk : ∀ᵐ r ∂ringMeasure p, ∀ j : jumps p B, stretch p j * r ≠ B.b := by
    refine eventually_all.mpr fun j => ?_
    have : ∀ᵐ r ∂ringMeasure p, r ≠ B.b / stretch p j := by rw [ae_iff]; simp
    exact this.mono fun r hr h => hr ((eq_div_iff (stretch_pos p _).ne').mpr ((mul_comm ..).trans h))
  filter_upwards [hetk] with r hr
  have hc : ∀ᶠ R in l, ∀ j : jumps p B,
      g R (stretch p j * r) / stretch p j =
        (slice p B j).indicator (fun r => s*r*t) r := by
    refine eventually_all.mpr fun j => ?_
    by_cases h : r ∈ slice p B j
    · have hb := (mem_slice p B).mp h
      filter_upwards [interior _ ⟨hb.1,lt_of_le_of_ne hb.2 (hr j)⟩] with R hR
      rw [hR,indicator_of_mem h, div_eq_iff (stretch_pos p _).ne']
      ring
    · exact Eventually.of_forall fun R => by
        rw [indicator_of_notMem h, off, zero_div]
        exact fun hx => h ((mem_slice p B).mpr (Ioo_subset_Ioc_self hx))
  filter_upwards [hc] with R hR
  refine iInf_congr fun is => ?_
  change DRow.ker _ (g R (stretch p is.1 * r) / stretch p is.1) = _
  rw [hR]
  rfl

variable {σ : Scale}

def pattern (c : Coords σ) (x : ℝ) : Job.Pattern p K c x :=
  fun n => W.stencil B (rounds σ B.h n) (rounds σ x n) (c n)

/-- Requested trace on digits at precision x. -/
def sketch (c : Coords σ) (x t : ℝ) : Trace p (digits K c p x) :=
  (W.pattern B c x).showAt t

lemma cap (c : Coords σ) (x t : ℝ) : (W.sketch B c x t).Cap t :=
  (W.pattern B c x).cap t

/-- Sufficient precision, duration t. -/
def high (p : Nat.Primes) (B : FreqBox) (t : ℝ) :=
  B.h + (B.b / Real.log p) * t

lemma dip_le {x t : ℝ} (hx : high p B t ≤ x) (n : ℕ) :
    σ.k n * t * B.b ≤ maxDip p (rounds σ B.h n) (rounds σ x n) := by
  have hp := Real.log_pos (p_one p)
  have hs := Radix.k_pos σ n
  have hb := B.pos
  rw [maxDip,← div_le_iff₀ hp]
  have hu : (rounds σ B.h n : ℝ) < σ.k n * B.h + 1 := Nat.ceil_lt_add_one (by positivity)
  have hl : (σ.k n : ℝ) * high p B t ≤ rounds σ x n :=
    (mul_le_mul_of_nonneg_left hx hs.le).trans (Nat.le_ceil _)
  unfold high at hl
  simp only [div_eq_mul_inv] at hl ⊢
  linarith

omit [NumberField K] in
private lemma translated {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hx : s*t*B.b ≤ maxDip p q k) {r : ℝ} {j} (hj : r ∈ slice p B j) :
    Fills (W.gen j ^ q) (Twist.phi (-j) (W.chalk q k)) (s*r*t) k := by
  rw [← W.phi, ← map_pow]
  apply ((W.chalk_fills q k).phi (-j)).mono
  rw [show stretch p (-j) = (stretch p j)⁻¹ from zpow_neg ..,
    le_inv_mul_iff₀ (stretch_pos p _)]
  refine le_trans ?_ hx
  rw [show stretch p j * (s*r*t) = s*t*(stretch p j*r) by ring]
  exact mul_le_mul_of_nonneg_left ((mem_slice p B).mp hj).2 (mul_nonneg hs ht)

def job (c : Coords σ) (t : ℝ) : Job p K c :=
  fun n r => Submodule.pi Set.univ fun _ =>
    (cellIdeal p σ W.gen t B n r).restrictScalars (Ink p)

omit [NumberField K] in
lemma mem_job {c : Coords σ} {t} {n} {r} {z : DeskCell p K c n} :
    z ∈ W.job B c t n r ↔ ∀ i, z i ∈ cellIdeal p σ W.gen t B n r := by
  simp [job, Submodule.mem_pi]

lemma presents (c : Coords σ) {x t} (ht : 0 ≤ t) (hx : high p B t ≤ x) :
    Job.Presents (W.job B c t) (W.sketch B c x t) := by
  refine Eventually.of_forall fun n r hr => ?_
  ext z
  let q := rounds σ B.h n
  let k := rounds σ x n
  have h {j : ℤ} (hj : r ∈ slice p B j) (i : c n) :
      z i ∈ cellIdeal p σ W.gen t B n r ↔
        ∀ s, printCell K c p x n z ∈
          ((washSlot (W.chalk q k) k (c n) i s).twist (-j)).ker (σ.k n*r*t) := by
    rw [cell_on _ _ _ _ _ hj]
    simp only [← washSlot_phi]
    exact (W.translated B q k (Nat.cast_nonneg _) ht (dip_le B hx n) hj).test_rows z i
  rw [Submodule.mem_comap, mem_job]
  change _ ∈ ((W.stencil B q k (c n)).layer t).ker _ _ ↔ _
  rw [Job.Stencil.mem_layer]
  constructor
  · intro hp i
    by_cases he : ∃ j, r ∈ slice p B j
    · obtain ⟨j,hj⟩ := he
      exact (h hj i).mpr fun s => hp (⟨j,jump_mem _ _ hr hj⟩,i,s) hj
    · rw [cell_off _ _ _ _ _ (not_exists.mp he)]
      exact Submodule.mem_top
  · rintro hz ⟨j,i,s⟩ hj
    exact (h (j := j) hj i).mp (hz i) s

lemma steep (c : Coords σ) :
    Job.Steep (W.job B c) B.h (B.b / Real.log p) :=
  Job.steep_pattern (div_nonneg B.b_pos.le (Real.log_pos (p_one p)).le) (W.pattern B c)
    fun ht hx => W.presents B c ht hx.le

end Wash
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model
