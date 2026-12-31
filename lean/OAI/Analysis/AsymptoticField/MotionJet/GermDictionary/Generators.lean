module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.Analysis.AsymptoticField.MotionJet.GermDictionary.Definition
import OAI.Analysis.AsymptoticField.Hahn
import OAI.Analysis.AsymptoticField.Glue
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
import OAI.Analysis.AsymptoticField.Vacuum
import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.ElemJet
import Mathlib.LinearAlgebra.Lagrange


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

noncomputable section

namespace MotionJet.GermDictionary
open Set Metric
open scoped FastCol
variable [Scale]

/-! ## Packing

A countable family of nearly internal linear maps. If every finite subsystem
admits lifts without increasing the bound, so does the whole system, even with
a linear selector. The selector need not be nearly internal. -/

section split

variable {X Y ι : Type} {X₀ Y₀ : ℕ → Type}
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Model X X₀] [ModelVectorSpace X X₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [Model Y Y₀] [ModelVectorSpace Y Y₀]
  [IsUltrametricDist X] [IsUltrametricDist Y]
  [Nonempty ι] [Countable ι]

private lemma section_exists (M : ι → X →ₗ[𝓡] Y) (h : ∀ i, NearlyInternal (M i))
    (finite : ∀ (y : ι → Y) (A : ℝ), (∀ i, ‖y i‖ ≤ A) → ∀ s : Finset ι,
      ∃ x, ‖x‖ ≤ A ∧ ∀ i ∈ s, M i x = y i) :
    ∃ L : (ι → Y) →ₗ[𝓡] X, ∀ y A, (∀ i, ‖y i‖ ≤ A) →
      ‖L y‖ ≤ A ∧ ∀ i, M i (L y) = y i := by
  let P := UltraGauge.uniform (LinearMap.id : (ι → Y) →ₗ[𝓡] _)
  let R : Submodule 𝓡 ((ι → Y) × X) := {
    carrier := {p | ∀ i, M i p.2 = p.1 i}
    zero_mem' := fun i => map_zero _
    add_mem' := fun {x y} hx hy i => (map_add _ _ _).trans (congrArg₂ _ (hx i) (hy i))
    smul_mem' := fun c _ hx i => (map_smul _ _ _).trans (congrArg (c • ·) (hx i)) }
  choose F hF using h
  -- Each matching constraint is closed for saturation. Get
  -- bounded solutions one request at a time...
  have iff (y : Y) i {x u} (hx : Represents x u) :
      M i u = y ↔ Represents (fun n => F i n (x n)) y := by
    have := hF i trivial hx
    exact ⟨fun e => e ▸ this, this.eq⟩
  have hc (y : Y) i := (nClosed_represents y).comp (F i)
  have single y A (hy : P.bound y A) : ∃ x, (y, x) ∈ R ∧ ‖x‖ ≤ A := by
    rcases hy.1.eq_or_lt with rfl | ha
    · exact ⟨0, fun i => (map_zero _).trans (norm_le_zero_iff.mp (hy.2 i)).symm, norm_zero.le⟩
    obtain ⟨x, hx⟩ := col_ball_compact (P := fun i x => M i x = y i)
      (fun _ => 0) (fun _ => A) (fun _ => ha)
      (fun i => ⟨_, hc _ i, fun _ _ => iff _ i⟩) (by
        intro s
        obtain ⟨x, hx, e⟩ := finite _ _ hy.2 s
        exact ⟨x, fun i hi => ⟨by simpa using hx, e i hi⟩⟩)
    exact ⟨x, fun i => (hx i).2, by simpa using (hx Classical.ofNonempty).1⟩
  -- ...and then split using spherical completeness of the kernel.
  have hr : P.Liftable R :=
    ⟨spherical_of_nClosed (.forall_countable (hc 0))
        (fun _ _ hx => forall_congr' (fun i => iff 0 i hx)),
      fun y _ _ => single y⟩
  obtain ⟨L, hL⟩ := P.split hr
  refine ⟨L, fun y A hy => ?_⟩
  have hb : P.bound y A := ⟨(norm_nonneg _).trans (hy Classical.ofNonempty), hy⟩
  obtain ⟨_, hx, -⟩ := single _ _ hb
  exact ⟨(hL hx).2 _ hb, (hL hx).1⟩

abbrev Tape (I : ℕ → Type) [∀ i, Fintype (I i)] := ColArray I (fun _ => ℝ)

variable [DecidableEq ι]

/-- Independence as witnessed by unit-price solutions of finite moment lists. -/
def FullRank (M : ι → Q →ₗ[𝓡] 𝓡) : Prop :=
  ∀ (s : Finset ι) (k : ι), ∃ x, ‖x‖ ≤ 1 ∧ ∀ i ∈ s, M i x = if k = i then 1 else 0

/-- Pack simultaneous solutions. Each entry of the input batch can request any
bounded moment vector; require only that the batch across requests is NI
per moment (i.e., a tape per moment), with common bound. -/
private lemma packing {M : ι → Q →ₗ[𝓡] 𝓡} (h : ∀ i, NearlyInternal (M i)) (hr : FullRank M)
    (I : ℕ → Type) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] :
    ∃ L : (ι → Tape I) →ₗ[𝓡] ColArray I Q₀, ∀ y A, (∀ i, ‖y i‖ ≤ A) →
      ‖L y‖ ≤ A ∧ ∀ i j, M i (cget (L y) j) = cget (y i) j := by
  -- Apply moments entrywise; crucially the batched operators are still NI.
  let f i (x : ColArray I Q₀) : Tape I := ColArray.ofFn fun j => M i (cget x j)
  have he i x j : cget (f i x) j = M i (cget x j) :=
    congrFun (ColArray.cget_ofFn ((h i).after (ColArray.ni x))) j
  let W i : ColArray I Q₀ →ₗ[𝓡] Tape I :=
    { toFun := f i
      map_add' x y := ColArray.ext fun j => by rw [cget_add, he, he, he, cget_add, map_add]
      map_smul' a x := ColArray.ext fun j => by
        rw [RingHom.id_apply, cget_smul, he, he, cget_smul, map_smul] }
  have ni i : NearlyInternal (f i) := ColArray.niOn_ofFn (by
    rw [univ_prod_univ]; exact (h i).after ni_cget)
  refine (section_exists W ni ?_).imp fun L hL y A hy =>
    ⟨(hL _ _ hy).1, fun i j => (he _ _ _).symm.trans (congrArg (cget · j) ((hL _ _ hy).2 i))⟩
  -- Finite lift by linear combination.
  intro y A hy s
  choose v hv hw using hr s
  obtain ⟨x, hx⟩ := ColArray.exists_of_ni (f := fun j => ∑ k ∈ s, (cget (y k) j : 𝓡) • v k)
    (NearlyInternalOn.sum fun _ _ => (ColArray.ni _).smul (by fun_prop))
  refine ⟨x, ColArray.norm_le_iff.mpr fun j => ?_, fun i hi => ColArray.ext fun j => ?_⟩
  · rw [hx]
    have ha := (norm_nonneg _).trans (hy Classical.ofNonempty)
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ha fun k _ => by
      rw [norm_smul]
      exact (mul_le_mul ((norm_cget_le ..).trans (hy k)) (hv _) (norm_nonneg _) ha).trans_eq
        (mul_one _)
  change cget (f i x) j = _
  rw [he, hx, map_sum]
  simp_rw [map_smul, fun k => hw k i hi, smul_eq_mul, mul_ite, mul_zero, mul_one]
  exact Finset.sum_ite_eq' _ _ _ |>.trans (ite_eq_left hi)

end split

/-! ## Moments

A selection of components of coordinate derivatives at zero. They control
all observations by Taylor expansion one axis at a time. -/

@[ext]
structure Index where
  i : Fin 3
  a : ℕ
  b : ℕ
  c : ℕ
  plane : i = 2 → c = 0
deriving DecidableEq

instance : Nonempty Index := ⟨⟨0, 0, 0, 0, fun _ => rfl⟩⟩

instance : Countable Index := Function.Injective.countable
  (f := fun n : Index => (n.i, n.a, n.b, n.c)) (by rintro ⟨⟩ ⟨⟩; simp)

abbrev axis (i : Fin 3) (n : ℕ) := List.replicate n (asymptoticUnitVec i)

def Index.word (n : Index) : List AsymptoticVector3 := axis 0 n.a ++ (axis 1 n.b ++ axis 2 n.c)

def obs (f : AsymptoticVector3 → AsymptoticVector3) (n : Index) : 𝓡 :=
  cds univ n.word (fun x => f x n.i) 0

lemma axis_mem (i n) : ∀ v ∈ axis i n, v ∈ closedBall 0 1 := by
  intro v hv
  rw [(List.mem_replicate.mp hv).2]
  exact asymptoticUnitVec_mem i

variable {f g : AsymptoticVector3 → AsymptoticVector3} {A A' : ℝ}

lemma Germ.obs_bound (hf : Germ f A) (n) : ‖obs f n‖ ≤ A := by
  apply ((hf.jetNorm _ zero_mem_B).apply n.i).bound
  simp only [Index.word, List.mem_append]
  rintro v (h | h | h) <;> exact axis_mem _ _ v h

lemma axis_extend (hf : Germ f A) (i) (vs : List AsymptoticVector3)
    (hv : ∀ v ∈ vs, v ∈ closedBall 0 1)
    {x : AsymptoticVector3} (hx : x ∈ B) {t : 𝓡} (ht : ‖t‖ < 1) (j)
    (he : ∀ n, cds univ (axis j n ++ vs) (fun x => f x i) x = 0) :
    cds univ vs (fun x => f x i) (x + t • asymptoticUnitVec j) = 0 := by
  have hm (s) (hs : s ∈ uIcc 0 t) := axis_step hx ((dc_norm_step hs).trans_lt ht) j
  simp_rw [axis, cds_append] at he
  exact ((hf.reg.apply i).cds_univ isOpen_ball vs).zero_taylor_open isOpen_ball ht hm
    (fun s hs n => (((hf.jetNorm _ (hm s hs)).apply i).cds _ hv).bound _ (axis_mem j n)) he

lemma Germ.zero_seen (hf : Germ f A) (he : ∀ n, obs f n = 0) : Seen f (fun _ => 0) := by
  intro x hx i hi
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have ht (j) : ‖x j‖ < 1 := (norm_le_pi_norm x j).trans_lt hx'
  have he' (c) (hc : i = 2 → c = 0) :
      cds univ (axis 2 c) (fun y => f y i)
        (0 + x 0 • asymptoticUnitVec 0 + x 1 • asymptoticUnitVec 1) = 0 := by
    refine axis_extend hf i _ (axis_mem 2 c) (axis_step zero_mem_B (ht 0) _) (ht 1) _ (fun b =>
      axis_extend hf i _ ?_ zero_mem_B (ht 0) _ (fun a => he ⟨i, a, b, c, hc⟩))
    intro v hv
    rcases List.mem_append.mp hv with h | h <;> exact axis_mem _ _ v h
  rw [show x = 0 + x 0 • asymptoticUnitVec 0 +
    x 1 • asymptoticUnitVec 1 + x 2 • asymptoticUnitVec 2 by
    simpa [Fin.sum_univ_three] using (sum_smul_asymptoticUnitVec x).symm]
  rcases hi with hi | hi
  · exact axis_extend hf i [] (by simp) (axis_step (axis_step zero_mem_B (ht 0) _) (ht 1) _)
      (ht 2) _ (fun n => by rw [List.append_nil]; exact he' n (fun h => (hi h).elim))
  · rw [hi, zero_smul, add_zero]
    exact he' 0 (fun _ => rfl)

lemma Germ.cdr_zero (hf : Germ f A) (i) : CDR (fun x => f x i) univ 0 :=
  ((hf.jetNorm _ zero_mem_B).apply i).reg.cdr

lemma Germ.obs_eq_seen (hf : Germ f A) (hg : Germ g A')
    (he : ∀ n, obs f n = obs g n) : Seen f g := by
  have h := (hf.sub hg).zero_seen (by
    intro n
    simp only [obs, Pi.sub_apply]
    rw [(hf.cdr_zero _).cds_sub (hg.cdr_zero _)]
    exact sub_eq_zero.mpr (he n))
  exact fun x hx i hi => sub_eq_zero.mp (h x hx i hi)

lemma ni_obs {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] {S : Set Z}
    {f : Z → AsymptoticVector3 → AsymptoticVector3} (hg : ∀ z ∈ S, Germ (f z) A)
    (hi : NearlyInternalOn (Function.uncurry f) (S ×ˢ B)) (n) :
    NearlyInternalOn (fun z => obs (f z) n) S := by
  have h := (hi.apply n.i).cds_cjet_right
    (f := fun z x => f z x n.i) (fun z hz => (hg z hz).reg.apply _)
    (closedBall_mem_nhds _ one_pos) thick_B
    (fun z hz x hx => ((hg z hz).jetNorm x hx).apply _) n.word
  exact h.comp (NearlyInternalOn.id.prod (.const 0)) (fun _ hz => ⟨hz, zero_mem_B⟩)

lemma disc_obs {f : 𝓡 → AsymptoticVector3 → AsymptoticVector3} (hg : ∀ z, ‖z‖ < 1 → RegularOn (f z) B)
    (hd : ∀ x ∈ B, Disc (fun z => f z x)) (n) : Disc (fun z => obs (f z) n) := by
  exact Disc.cds_univ isOpen_ball (fun z hz => (hg z hz).apply n.i)
    (fun x hx => (hd x hx).apply n.i) n.word zero_mem_B

/-! ## From full rank to lifting -/

namespace Engine.Spec

variable {e : Engine} (h : e.Spec)
include h

/-- Moment applied to the linearized displacement. -/
def moment (h : e.Spec) (n : Index) : Q →ₗ[𝓡] 𝓡 where
  toFun q := obs (e.output q) n
  map_add' q q' := by
    rw [h.output_add]
    exact ((h.output_germ q).cdr_zero n.i).cds_add ((h.output_germ q').cdr_zero _) _
  map_smul' c q := by
    rw [h.output_smul]
    exact ((h.output_germ q).cdr_zero n.i).cds_const_smul c _

lemma ni_moment (n) : NearlyInternal (h.moment n) :=
  niOn_of_cover (fun k : ℕ => OpenRep.ball 0 (k : ℝ)) (iUnion_ball_nat _).ge (fun _ =>
    ni_obs (fun q hq => (h.output_germ q).mono (mem_ball_zero_iff.mp hq.2).le)
      (h.output_ni.mono (subset_univ _)) n)

lemma good_of_fullRank (hr : FullRank h.moment) : Good e := by
  refine ⟨h, ?_⟩
  intro I _ _
  obtain ⟨L, hL⟩ := packing h.ni_moment hr I
  let read (f : Ultra I → AsymptoticVector3 → AsymptoticVector3)
    (n) : Tape I := ColArray.ofFn fun j => obs (f j) n
  have eval {f A} (hg : Family f A) n j : cget (read f n) j = obs (f j) n :=
    congrFun (ColArray.cget_ofFn (ni_obs (fun z _ => hg.germ z) hg.ni n)) j
  have bd {f A} (hg : Family f A) n : ‖read f n‖ ≤ A :=
    ColArray.norm_le_iff.mpr fun j => by rw [eval hg]; exact (hg.germ _).obs_bound _
  refine ⟨fun f => L (read f), fun hg => (hL _ _ (bd hg)).1, ?_, ?_⟩
  · intro f A hg j
    apply (h.output_germ _).obs_eq_seen (hg.germ j)
    exact fun n => ((hL _ _ (bd hg)).2 n j).trans (eval hg n j)
  -- Each requested moment traces a disc, and at any parameter
  -- these moments are uniformly bounded. Transfer through `L`.
  intro f hg hd
  have motion n : Disc (fun z => read (f z) n) := by
    apply (disc_iff_family cgetL (fun _ _ => ColArray.norm_le_iff)).mpr
    intro j
    exact (disc_obs (fun z hz => ((hg z hz).choose_spec.germ j).reg) (hd j) n).congr
      fun z hz => (eval (hg z hz).choose_spec _ _).symm
  refine Disc.of_local_bound fun r hr => ?_
  obtain ⟨_, _, hb⟩ := Disc.uniform_bound motion (fun z hz => ⟨_, bd (hg z hz).choose_spec⟩) hr
  refine ⟨_, BDisc.dominated hb (zero_le_one (α := ℝ)) ?_⟩
  intro n y _ a b _ hb
  simp_rw [← map_smul, ← map_sum, one_mul]
  exact (hL _ _ (fun i => by rw [Finset.sum_apply]; exact hb i)).1

end Engine.Spec

/-! ## Compact whistles -/

namespace Whistle
open scoped Matrix

/-- The building block: for `b > 0`, at ordinary natural indices just `b⁻ᵏ`. -/
def tone (b : ℕ) (k : 𝓡) := cexp (|k| * fixed (Real.log (b : ℝ)⁻¹))

/-- Normalized frequency -/
def s (k : 𝓡) : AsymptoticVector3 := ![tone 3 k, tone 5 k, 1]

/-- Frequency -/
def l (k : 𝓡) : AsymptoticVector3 := tone 2 k • s k

/-- Vector potential direction -/
def u (k : 𝓡) : AsymptoticVector3 := ![tone 7 k, -1, 0]

/-- Projection associated to normalized frequency -/
public def p (k : 𝓡) : AsymptoticMatrix3 := Matrix.vecMulVec (asymptoticUnitVec 2) (s k)

abbrev clip := rCut (d := 3) 2 128

def heat (k : 𝓡) (x : AsymptoticVector3) := clip x * (l k ⬝ᵥ x)

def pipe (k : 𝓡) (x : AsymptoticVector3) := cexp (heat k x)

def pot (k : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 := pipe k x • u k

/-- The compact shear kick. -/
public def play (k : 𝓡) := ccurl univ (pot k)

variable {b : ℕ} (k : 𝓡)

lemma nonpos (hb : 0 < b) : |k| * fixed (Real.log (b : ℝ)⁻¹) ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) <| fixed_zero (F := ℝ) ▸
    fixed_le.mpr (Real.log_nonpos (by positivity)
      (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hb)))

lemma cheap (hb : 0 < b) : |tone b k| ≤ 1 := by
  rw [tone, abs_of_nonneg (cexp_nonneg _)]
  exact cexp_le_one (nonpos k hb)

lemma tune (hb : 0 < b) (n : ℕ) : tone b n = (b : 𝓡)⁻¹ ^ n := by
  rw [tone, abs_of_nonneg (Nat.cast_nonneg n), ← fixed_natCast (𝕜 := ℝ) n, ← fixed_mul,
    cexp_fixed, Real.exp_nat_mul, Real.exp_log (by positivity)]
  exact (map_pow fixedHom _ n).trans (congrArg _ ((fixed_inv _).trans
    (congrArg _ (fixed_natCast (𝕜 := ℝ) b))))

lemma ni_tone (hb : 0 < b) : NearlyInternal (tone b) :=
  (NearlyInternalOn.id.abs.mul (NearlyInternalOn.const _)).cexp (fun _ _ => .of_nonpos (nonpos _ hb))

lemma small_s (i) : |s k i| ≤ 1 := by
  fin_cases i
  · exact cheap _ (by decide)
  · exact cheap _ (by decide)
  · simp [s]

lemma small_l (i) : |l k i| ≤ 1 := by
  rw [l, Pi.smul_apply, smul_eq_mul, abs_mul]
  exact ProductBound.le_one (cheap _ (by decide)) (abs_nonneg _) (small_s _ _)

lemma little {x : AsymptoticVector3} (h : ∀ i, |x i| ≤ 1) : ‖x‖ ≤ 1 := by
  have := norm_mono (cmag_nonneg x) (cmag_le_iff_of_nonempty.mpr h)
  rwa [norm_one, norm_cmag] at this

lemma small_u : ‖u k‖ ≤ 1 := by
  apply little
  intro i
  fin_cases i
  · exact cheap _ (by decide)
  · simp [u]
  · simp [u]

lemma ni_s : NearlyInternal s := by
  apply NearlyInternalOn.pi
  intro i
  fin_cases i
  · exact ni_tone (by decide)
  · exact ni_tone (by decide)
  · exact NearlyInternalOn.const _

lemma ni_u : NearlyInternal u := by
  apply NearlyInternalOn.pi
  intro i
  fin_cases i
  · exact ni_tone (by decide)
  · exact NearlyInternalOn.const _
  · exact NearlyInternalOn.const _

lemma ni_l : NearlyInternal l := (ni_tone (by decide)).smul ni_s

public lemma ni_p : NearlyInternal p := (NearlyInternalOn.const _).vecMulVec ni_s

public lemma bounded (i j) : |p k i j| ≤ 1 := by
  rw [p, Matrix.vecMulVec_apply, abs_mul]
  exact ProductBound.le_one (by simp [asymptoticUnitVec, Pi.single_apply]; split <;> simp)
    (abs_nonneg _) (small_s ..)

lemma s_two : s k 2 = 1 := rfl

public lemma idem : p k * p k = p k := by
  rw [p, Matrix.vecMulVec_mul_vecMulVec, dotProduct_asymptoticUnitVec, s_two, one_smul]

public lemma trace : (p k).trace = 1 := by
  rw [p, Matrix.trace_vecMulVec, asymptoticUnitVec_dotProduct, s_two]

lemma proj (x : AsymptoticVector3) : p k *ᵥ x = (s k ⬝ᵥ x) • asymptoticUnitVec 2 := by
  rw [p, Matrix.vecMulVec_mulVec, op_smul_eq_smul]

variable {x : AsymptoticVector3}
open Filter
open scoped Topology

/-! Localize the exponent, so the exponential is well behaved. -/

lemma core (hx : x ∈ B) : clip x = 1 :=
  rCut_one_of_lt (norm_ofNat_col _) (mem_ball_zero_iff.mp hx)

lemma outside (hx : 1 / 8 ≤ cmag x) : heat k x = 0 := by
  have hlo := pow_le_pow_left₀ (by norm_num) (hx.trans (cmag_le_clen x)) 2
  rw [sq_clen] at hlo
  rw [heat, clip, rCut_zero (by linear_combination 128 * hlo), zero_mul]

lemma cool (x) : heat k x ≤ 1 := by
  obtain h | h := le_total (1 / 8) (cmag x)
  · rw [outside k h]
    exact zero_le_one
  have len (y : AsymptoticVector3) {r} (hy : cmag y ≤ r) : clen y ≤ 2 * r :=
    (clen_le_two_mul_cmag _).trans (by gcongr)
  have hd : l k ⬝ᵥ x ≤ 1 := calc
    _ ≤ clen (l k) * clen x := (le_abs_self _).trans (abs_dot_le_clen ..)
    _ ≤ (2 * 1) * (2 * (1 / 8)) := mul_le_mul
      (len _ (cmag_le_iff_of_nonempty.mpr (small_l k))) (len _ h) (clen_nonneg _) (by norm_num)
    _ ≤ _ := by norm_num
  exact (mul_le_of_le_one_right (show 0 ≤ clip x from cstep_nonneg _) hd).trans (cstep_le_one _)

lemma reg_pipe : RegularOn (pipe k) univ :=
  (show RegularOn (heat k) univ from (regular_rCut _ _).mul
    ((RegularOn.const _).dot RegularOn.id)).cexp
    fun x _ => ExpOK.one.mono (cool k x)

lemma reg_pot : RegularOn (pot k) univ := (reg_pipe k).smul (RegularOn.const _)

public lemma reg : RegularOn (play k) univ := (reg_pot k).ccurl_univ isOpen_univ

lemma ni_pot : NearlyInternal (fun z : AsymptoticVector3 × 𝓡 => pot z.2 z.1) :=
  NearlyInternalOn.smul
    (NearlyInternalOn.cexp
      (NearlyInternalOn.mul ((regular_rCut _ _).ni.after NearlyInternalOn.id.fst)
        ((ni_l.after NearlyInternalOn.id.snd).dot NearlyInternalOn.id.fst))
      (fun z _ => ExpOK.one.mono (cool z.2 z.1)))
    (ni_u.after NearlyInternalOn.id.snd)

lemma jetNorm_heat (x) : JetBound (closedBall 0 1) (heat k) x 1 := by
  rcases le_or_gt (cmag x) (1 / 8) with h | h
  · have hx : JetBound (closedBall 0 1) (fun y => y) x 1 :=
      JetBound.id (little fun i => ((abs_le_cmag x i).trans h).trans (by norm_num)) (by simp)
    have hc : JetBound (closedBall 0 1) clip x 1 := by
      simpa only [closedBall, dist_zero_right] using
        cjet_rCut (norm_ofNat_col 2).le (by positivity) (norm_ofNat_col 128) x
    refine (hc.mul ((JetBound.const _).dot hx)).mono ?_
    rw [one_mul, mul_one]
    exact little (small_l k)
  exact ((JetBound.const (0 : 𝓡)).mono (by simp)).congr
    ((continuous_cmag.continuousAt.eventually (lt_mem_nhds h)).mono fun _ hy => outside k hy.le)

lemma jetNorm_pot (x) : JetBound (closedBall 0 1) (pot k) x 1 := by
  refine (((jetNorm_heat k x).cexp (ExpOK.one.mono (cool k x)) le_rfl).smul
    (JetBound.const _)).mono ?_
  refine ProductBound.le_one ((norm_cexp_mono ExpOK.one (cool k x)).trans ?_)
    (norm_nonneg _) (small_u k)
  simpa [← cexp_fixed] using norm_fixed_le (Real.exp 1)

public lemma jetNorm (x) : JetBound (closedBall 0 1) (play k) x 1 :=
  ((jetNorm_pot k x).jacobianWithin_of_asymptoticUnitVec_mem asymptoticUnitVec_mem).axial

public lemma ni : NearlyInternal (fun z : AsymptoticVector3 × 𝓡 => play z.2 z.1) := by
  have h (v) : NearlyInternal
    (fun z : AsymptoticVector3 × 𝓡 => dirDerivWithin univ v (pot z.2) z.1) := by
    simpa only [univ_prod_univ, cds_singleton] using
      NearlyInternalOn.cds_cjet (g := fun x k => pot k x)
        (W := univ) (by rw [univ_prod_univ]; exact ni_pot)
        (fun k _ => reg_pot k) isOpen_univ (closedBall_mem_nhds _ one_pos)
        JetThick.univ (fun _ _ _ _ => jetNorm_pot ..) [v]
  apply NearlyInternalOn.pi
  intro i
  simp_rw [play, ccurl_apply]
  exact ((h _).apply _).sub ((h _).apply _)

public lemma divergence (x) : cdiv univ (play k) x = 0 :=
  (jetNorm_pot k x).reg.cdiv_ccurl

public lemma silent (hx : 1 / 4 ≤ cmag x) : play k x = 0 := by
  have h : 1 / 8 < cmag x := lt_of_lt_of_le (by norm_num) hx
  apply (ccurl_congr _).trans (ccurl_const _ (u k) _)
  filter_upwards [continuous_cmag.continuousAt.eventually (lt_mem_nhds h)] with y hy
  simp [pot, pipe, outside k hy.le]

/-! On the strict ball we have exact exponentials; compute all the moments. -/

lemma center (hx : x ∈ B) : pipe k x = cexp (l k ⬝ᵥ x) := by
  rw [pipe, heat, core hx, one_mul]

lemma word (hx : x ∈ B) (vs) :
    cds univ vs (pipe k) x = (vs.map (dotBiLinear (l k))).prod * pipe k x := by
  let L := dotBiLinear (l k)
  have he y (hy : y ∈ B) : pipe k y = cexp (L y) := center k hy
  have hok : ExpOK (L x) := ExpOK.one.mono (by
    simpa [L, heat, dotBiLinear_apply, core hx] using cool k x)
  rw [cds_congr_nhds ((isOpen_ball.eventually_mem hx).mono he),
    CDR.cds_comp_clm L (regularAt_cexp hok).cdr, cds_cexp univ_mem hok, ← he x hx]

lemma shot (hx : x ∈ B) : play k x = pipe k x • (l k ⨯₃ u k) := by
  have h j : dirDerivWithin univ (asymptoticUnitVec j) (pipe k) x = l k j * pipe k x := by
    simpa [cds_singleton, dotBiLinear_apply, dotProduct_asymptoticUnitVec] using word k hx
      [asymptoticUnitVec j]
  have jac : jacobianWithin univ (pot k) x = pipe k x • Matrix.vecMulVec (u k) (l k) := by
    ext i j
    unfold pot
    rw [jacobianWithin_apply, ((reg_pipe k).regAt univ_mem).cdr.dirDerivWithin_smul
      (RegularAt.const _).cdr,
      h, dirDerivWithin_const, smul_zero, add_zero, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ac_rfl
  rw [play, ccurl_eq_axial, jac, axial_linear.map_smul, axial_vecMulVec]

public lemma shear (hx : x ∈ B) :
    p k *ᵥ play k x = 0 ∧ play k (p k *ᵥ x) = play k x := by
  constructor
  · rw [proj, shot k hx, l, map_smul, LinearMap.smul_apply, dotProduct_smul,
      dotProduct_smul, dot_self_cross, smul_zero, smul_zero, zero_smul]
  rw [proj]
  have hp : (s k ⬝ᵥ x) • (asymptoticUnitVec 2 : AsymptoticVector3) ∈ B := by
    rw [B, mem_ball_zero_iff, norm_smul, norm_asymptoticUnitVec, mul_one]
    exact (norm_dotProduct_le _ _).trans_lt
      ((mul_le_of_le_one_left (norm_nonneg _) (little (small_s k))).trans_lt
        (mem_ball_zero_iff.mp hx))
  rw [shot k hp, shot k hx, center k hp, center k hx, l,
    smul_dotProduct, dotProduct_smul, dotProduct_asymptoticUnitVec, s_two,
    smul_eq_mul (s k ⬝ᵥ x), mul_one, smul_dotProduct]

lemma sound (n) :
    obs (play k) n = (l k ⨯₃ u k) n.i * (l k 0 ^ n.a * (l k 1 ^ n.b * l k 2 ^ n.c)) := by
  have e : (fun x => play k x n.i) =ᶠ[𝓝 0] (fun x => (l k ⨯₃ u k) n.i * pipe k x) := by
    filter_upwards [isOpen_ball.eventually_mem zero_mem_B] with x hx
    rw [shot k hx, mul_comm]; rfl
  rw [obs, cds_congr_nhds e, ((reg_pipe k).regAt univ_mem).cdr.cds_const_mul,
    word k zero_mem_B, center k zero_mem_B]
  simp [Index.word, axis, dotBiLinear_apply, dotProduct_asymptoticUnitVec]

/-! ## Prime-coded frequencies

Each moment is a signed sum over *pitches* with distinct rational frequencies.
There is always a lead pitch, unique even across moments. The condition
`Index.plane` matters precisely here.
-/

@[ext]
structure Pitch where
  a : ℕ
  b : ℕ
  c : ℕ
  w : ℕ
deriving DecidableEq

namespace Pitch

def code (p : Pitch) : ℕ := 2 ^ (p.a + p.b + p.c) * 3 ^ p.a * 5 ^ p.b * 7 ^ p.w

omit [Scale] in
private lemma factors (p : Pitch) : (code p).factorization =
    (p.a + p.b + p.c) • Finsupp.single 2 1 +
    p.a • Finsupp.single 3 1 + p.b • Finsupp.single 5 1 + p.w • Finsupp.single 7 1 := by
  simp (disch := first | positivity | decide) only [code, Nat.factorization_mul,
    Nat.factorization_pow, Nat.Prime.factorization]

omit [Scale] in
private lemma unique : Function.Injective code := by
  intro p q h
  have e := congrArg Nat.factorization h
  rw [factors, factors] at e
  have ha := DFunLike.congr_fun e 3
  have hb := DFunLike.congr_fun e 5
  have hc := DFunLike.congr_fun e 2
  have hw := DFunLike.congr_fun e 7
  simp at ha hb hc hw
  exact Pitch.ext ha hb (by omega) hw

def ratio (p : Pitch) : ℝ := (p.code : ℝ)⁻¹

omit [Scale] in
lemma apart : Function.Injective ratio :=
  fun _ _ h => unique (by simpa [ratio] using h)

lemma tune_word (p : Pitch) (n : ℕ) :
    fixed p.ratio ^ n = l n 0 ^ p.a * l n 1 ^ p.b * l n 2 ^ p.c * tone 7 n ^ p.w := by
  rw [ratio, fixed_inv, fixed_natCast, code]
  push_cast
  simp (disch := decide) [l, s, tune]
  ring

end Pitch

def lead (n : Index) : Pitch :=
  if n.i = 2 then ⟨n.a + 1, n.b, 0, 0⟩ else ⟨n.a, n.b, n.c + 1, n.i⟩

def extra (n : Index) : Pitch := ⟨n.a, n.b + 1, 0, 1⟩

omit [Scale] in
lemma lead_injective : Function.Injective lead := by
  intro n m h
  unfold lead at h
  split_ifs at h <;> simp at h
  · next hn hm =>
      exact Index.ext (hn.trans hm.symm) h.1 h.2 ((n.plane hn).trans (m.plane hm).symm)
  · exact Index.ext (Fin.ext h.2.2.2) h.1 h.2.1 h.2.2.1

omit [Scale] in
lemma extra_ne (n m) : extra n ≠ lead m := by
  unfold lead extra; split <;> simp

def mix (n : Index) (x y : 𝓡) : 𝓡 := if n.i = 2 then -x - y else x

lemma coded (n : Index) (j : ℕ) : obs (play j) n =
    mix n (fixed (lead n).ratio ^ j) (fixed (extra n).ratio ^ j) := by
  rw [sound, Pitch.tune_word, Pitch.tune_word]
  generalize hi : n.i = i
  fin_cases i
  · simp [mix, cross_apply, u, lead, hi]; ring
  · simp [mix, cross_apply, u, lead, hi]; ring
  · simp [mix, cross_apply, u, lead, hi, extra, n.plane hi]; ring

/-- **From whistles to a full dictionary.**
A discrete spectrum formula (`coded`, in this file) for moments of the whistles
lets us target any distinct lead pitch by interpolation. Thus any playback
device reaching the whistles at ordinary indices has full rank, as needed. -/
public theorem fills {e : Engine} (h : e.Spec)
    (hr : ∀ j : ℕ, ∃ q, ‖q‖ ≤ 1 ∧ e.output q = play j) : Good e := by
  refine h.good_of_fullRank fun s m => ?_
  -- Target the lead pitch for m among all pitches audible to our moment list.
  let t := s.image lead ∪ s.image extra
  let y (p : Pitch) : ℝ := if lead m = p then (if m.i = 2 then -1 else 1) else 0
  let P := Lagrange.interpolate t Pitch.ratio y
  let c j := fixed (P.coeff j)
  have listen p (hp : p ∈ t) :
      ∑ j ∈ P.support, c j * fixed p.ratio ^ j = fixed (y p) := by
    simpa only [Polynomial.eval₂_eq_sum, Polynomial.sum] using!
      (Polynomial.eval₂_at_apply (p := P) fixedHom p.ratio).trans
        (congrArg _ (Lagrange.eval_interpolate_at_node y Pitch.apart.injOn hp))
  -- Apply these coefficients to the whistles.
  choose q hq he using hr
  refine ⟨∑ j ∈ P.support, c j • q j, ?_, fun n hn => ?_⟩
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
    rw [norm_smul]
    exact ProductBound.le_one (norm_fixed_le _) (norm_nonneg _) (hq j)
  have em j : h.moment n (q j) = obs (play j) n := by rw [← he]; rfl
  rw [map_sum]
  simp_rw [map_smul, em, coded, smul_eq_mul]
  have lead_val := listen _ (Finset.mem_union_left _ (Finset.mem_image_of_mem lead hn))
  have extra_val := listen _ (Finset.mem_union_right _ (Finset.mem_image_of_mem extra hn))
  refine Eq.trans (b := mix n (fixed (y (lead n))) (fixed (y (extra n)))) ?_ ?_
  · by_cases hi : n.i = 2
    · simp [mix, hi, mul_sub, Finset.sum_sub_distrib, lead_val, extra_val]
    · simpa [mix, hi] using lead_val
  simp only [y, lead_injective.eq_iff, ite_eq_right (Ne.symm (extra_ne n m)), fixed_zero, mix]
  obtain rfl | hne := eq_or_ne m n
  · by_cases hi : m.i = 2 <;> simp [hi, fixed_neg]
  · simp [hne]

end Whistle
end MotionJet.GermDictionary

end

end OAI.Analysis.AsymptoticField
