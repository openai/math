module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Band.Problem.Tubes
import OAI.Analysis.AsymptoticField.HolomorphicStrips
import OAI.Analysis.AsymptoticField.Length
public import OAI.Analysis.AsymptoticField.ComplexVector
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization


open OAI.Analysis AsymptoticField SeparatedParameters
open scoped Hyperfinite MovingDomain
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.Vertical.Band

open PressureFeedback AsymptoticField Set PolarPhase MovingDomain NonlinearStack Principal
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise Principal.Fast

/-! ## Inversion and modulation -/

section

open Problem
variable [Scale]

/-- A small price offset suffices for composition into the character.
The offset's disk continuation still fits well inside an analytic disk. -/
private theorem wave_fare {f : 𝓡 → 𝓒} {y : 𝓒} {A}
    (hf : Fare (fun s => f s - y) A) (ha : A < 1) :
    Fare (fun s => AsymptoticField.wave (cre (f s))) 1 := by
  obtain ⟨c, hc, ch⟩ := MovingDomain.exists_dilator ha
  let g s := c * cre (f s - y)
  have hg : Fare g (‖c‖ * A) :=
    (LineExtensionBound.const _ c).mul
      (hf.clm_of cre fun z hz => (norm_cre_le z).trans hz)
  have nc := norm_pos_iff.mp (zero_lt_one.trans hc)
  have hw : Fare (fun s => AsymptoticField.wave (cre y + s • c⁻¹)) 1 :=
    MovingDomain.fare_of_cjet regular_wave isOpen_univ
      (fun _ _ => trivial) (fun _ _ => cjet_wave _) hc
      (show ‖c • c⁻¹‖ ≤ 1 by rw [smul_eq_mul, mul_inv_cancel₀ nc, norm_one])
  refine (hw.fare_comp hg.hol (fun z hz => ?_) (fun _ hx => hg.rarc_real hx)).congr
    (fun _ _ => ?_)
  · simpa using MovingDomain.disk_add_small MovingDomain.zero_mem_disk ((hg.norm_rarc hz).trans_lt ch)
  · simp only [g, map_sub, smul_eq_mul]
    rw [mul_comm c, mul_assoc, mul_inv_cancel₀ nc, mul_one, add_sub_cancel]

variable [par : Params] [Separated par]
  (r : Problem)

namespace Problem

-- Sufficient conditions for (real-parameter) composition into a new symbol.
private theorem transform (a) (T : 𝓒 → 𝓒) (B) (hb : 0 ≤ B)
    (ni : NearlyInternalOn (fun z => T (r.amp a z.1 z.2)) (r.I ×ˢ r.w.sky))
    (reg : ∀ ξ ∈ r.I, RegularOn (fun p => T (r.amp a ξ p)) r.w.sky)
    (jet : ∀ ξ ∈ r.I, ∀ p ∈ r.w.sky, JetBound {v | ‖r.Ledger.cap p.1 v‖ ≤ 1}
      (fun x => T (r.amp a ξ (p.1, x))) p.2 B)
    (time : ∀ ξ ∈ r.I, MovingDomain.Timely r.Ledger (fun p => T (r.amp a ξ p)) B) :
    ∃ u, ‖u‖ ≤ B ∧ ∀ ξ ∈ r.I, ∀ p ∈ r.w.sky, r.amp u ξ p = T (r.amp a ξ p) := by
  have fee ξ (hξ : ξ ∈ r.I) : MovingDomain.LineExtensionBound r.Ledger (fun p => T (r.amp a ξ p)) B :=
    LineExtensionBound.of_slice r.ok hb (reg ξ hξ).ni
      (fun t ht => (LineExtensionBound.slice_of_cjet r.ok ht hb
        ((reg ξ hξ).comp (.prod (.const t) .id) (fun _ hx => hx))
        (fun _ hx => jet ξ hξ _ hx)).filed) (time ξ hξ)
  have hu : r.IsAmp (fun ξ p => T (r.amp a ξ p)) := {
    ni := ni
    ledger := ⟨B, fee⟩
    cycle _ hξ _ hp i := congrArg _ ((r.isAmp a).cycle _ hξ _ hp i)
    gate _ hξ _ hp v hv := congrArg _ ((r.isAmp a).gate _ hξ _ hp v hv)
  }
  exact ⟨hu.pack, (r.norm_iff _ hb).mpr
    (fun ξ hξ => (fee ξ hξ).congr (fun _ hp => hu.amp_pack hξ hp)),
    fun _ hξ _ hp => hu.amp_pack hξ hp⟩

/-- Reciprocal closure at nondegenerate denominators stable on petite steps. -/
public theorem recip (a) (m : ℝ) (hm : 0 < m) (hn : ∀ y θ, m ≤ ‖r.R.eval y θ a‖)
    (h : ∀ ξ ∈ r.I, ∀ p ∈ r.w.sky, ∀ v, ‖r.Ledger.cap p.1 v‖ < 1 →
      ‖r.amp a ξ (p + (0, v))‖ ≤ ‖r.amp a ξ p‖) : Packet.Reciprocal a := by
  have low ξ (hξ : ξ ∈ r.I) p (hp : p ∈ r.w.sky) : m ≤ ‖r.amp a ξ p‖ := by
    rw [r.amp_eq hξ hp]; apply hn
  have ne ξ hξ p hp := norm_pos_iff.mp (hm.trans_le (low ξ hξ p hp))
  refine (?_ : _ → _) (r.transform a (·⁻¹) m⁻¹ (by positivity)
    ((r.isAmp a).ni.inv (fun _ hx => ne _ hx.1 _ hx.2))
    (fun ξ hξ => (r.reg a hξ).inv (ne ξ hξ)) ?_ ?_)
  · rintro ⟨u, -, hu⟩
    have id : a * u = 1 := r.amp_ext (fun ξ hξ p hp => by
      rw [r.amp_eq hξ hp, r.amp_eq hξ hp, map_mul, map_one, ← r.amp_eq, ← r.amp_eq,
        hu ξ hξ p hp, mul_inv_cancel₀ (ne ξ hξ p hp)])
    have e : (fun y θ => (r.R.eval y θ a)⁻¹) = fun y θ => r.R.eval y θ u := by
      funext y θ
      apply inv_eq_of_mul_eq_one_right
      rw [← map_mul, id, map_one]
    rw [Packet.Reciprocal, e]
    exact Realm.eval_mem u
  · intro ξ hξ p hp
    exact ((((r.isAmp a).filed hξ).local_jetNorm r.ok hp (norm_nonneg _) (h ξ hξ p hp)).inv
      (ne ξ hξ p hp) le_rfl).mono (inv_anti₀ hm (low ξ hξ p hp))
  · intro ξ hξ p hp v hv
    let f s := r.amp a ξ (p.1 + s * v, p.2)
    have hf : Fare f _ := (r.price a ξ hξ).time_fare r.ok hp hv
    have lower z (hz : z ∈ MovingDomain.disk) : m ≤ ‖MovingDomain.carc f z‖ := by
      have t := hn ⟨⟨ξ, _, hξ, hp.2.1⟩, p.1, v, z, hp.1, hv, hz⟩ p.2.2
      rw [r.eval] at t
      exact t
    exact (hf.chol.inv MovingDomain.isOpen_disk
      (fun z hz => norm_pos_iff.mp (hm.trans_le (lower z hz)))).cfare
      (fun _ hx => by rw [hf.carc_real hx])
      (fun z hz => by rw [norm_inv]; exact inv_anti₀ hm (lower z hz))

/-- Wave closure with phase of tiny time derivative. -/
public theorem wave (a b) (der : r.Deriv (r.amp a) (r.amp b))
    (h : ∀ ξ ∈ r.I, ∀ p ∈ r.w.sky, ∀ v, ‖r.Ledger.cap p.1 v‖ < 1 →
      ‖r.amp a ξ (p + (0, v)) - r.amp a ξ p‖ ≤ 1)
    (hb : ‖b‖ < 1) :
    ∃ u, ‖u‖ ≤ 1 ∧ ∀ ξ ∈ r.I, ∀ p ∈ r.w.sky, r.amp u ξ p =
      AsymptoticField.wave (cre (r.amp a ξ p)) := by
  refine r.transform a (fun z => AsymptoticField.wave (cre z)) 1 zero_le_one
    (regular_wave.ni.after (r.isAmp a).ni.cre) (fun _ hξ => regular_wave.after (r.reg a hξ).cre) ?_ ?_
  · intro ξ hξ p hp
    let y := r.amp a ξ p
    have q := ((r.price a ξ hξ).sub (.const _ y)).filed.local_jetNorm r.ok hp zero_le_one
      (h ξ hξ p hp)
    have j := (q.cre.wave le_rfl).mul (.const (AsymptoticField.wave (cre y)))
    simpa only [norm_wave, one_mul, ← wave_add, ← map_add, sub_add_cancel] using j
  · intro ξ hξ p hp v hv
    let g s := r.amp a ξ (s, p.2) - r.amp a ξ p
    have mem s (hs : s ∈ r.w.c.dom) : (s, p.2) ∈ r.w.sky := ⟨hs, hp.2⟩
    have ni : NearlyInternalOn g r.w.c.dom := ((r.reg a hξ).ni.holdRight hp.2).sub (.const _)
    have dg s (hs : s ∈ r.w.c.dom) : HasDerivAt g (r.amp b ξ (s, p.2)) s := by
      rw [← der ξ hξ _ (mem s hs)]
      exact (((r.isAmp a).filed hξ).hasDerivAt r.ok (mem s hs)).sub_const _
    apply wave_fare (y := r.amp a ξ p)
      (LineExtensionBound.fare_prim_width (f := fun s => r.amp b ξ (s, p.2))
        ((r.price b ξ hξ).time_fare r.ok hp hv) ni dg (r.rig.clock.sheet.ray hp.1 hv).stays)
    exact max_lt (by simp [g])
      ((mul_le_of_le_one_left (norm_nonneg _) ((r.rig.clock.norm_le hp.1 hv).trans
        (r.rig.span _ hp.1))).trans_lt hb)

end Problem

end

/-! ## The sector criterion -/

section

open Matrix
namespace Prism
variable [Scale]

local notation "ι" => algebraMap 𝓡 𝓒

variable {z : 𝓒} {p : AsymptoticVector3} {M : AsymptoticMatrix3}

def ray (z : 𝓒) (M : AsymptoticMatrix3) (p : AsymptoticVector3) := cVec p + z • cVec (M *ᵥ p)

lemma ray_norm (h : Geo.Mild M) (hz : z ∈ MovingDomain.disk) :
    ‖ray z M p‖ ≤ ‖p‖ := by
  refine um_add (norm_cVec p).le (um_smul_left (MovingDomain.norm_le_of_disk hz) ?_)
  rw [norm_cVec]
  exact (norm_mulVec_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) h.norm)

def Q (u : Vec 𝓒) := cre (u ⬝ᵥ u)

lemma Q_ray (he : cre z = 0) :
    Q (ray z M p) = clen p ^ 2 - (|cim z| * clen (M *ᵥ p)) ^ 2 := by
  simp only [Q, ray, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul,
    cVec_dot, smul_eq_mul, map_add, cre_mul, cim_mul, cre_ofReal, cim_ofReal,
    he, mul_pow, sq_abs, sq_clen]
  ring

/-- Noncollapse along the leading approximation at a pure imaginary offset.
Use a standard Euclidean test: bound disk radius by b < 1, operator
norm by a standard real slightly above one (here written ‖c‖).
The product a is still below one. -/
lemma Q_ray_lower (h : Geo.Mild M) (hz : z ∈ MovingDomain.disk) (he : cre z = 0) :
    0 ≤ Q (ray z M p) ∧ ‖p‖ ^ 2 ≤ ‖Q (ray z M p)‖ := by
  obtain ⟨b, hb, hz⟩ := ArcProof.disk_radius hz
  have hb0 : 0 ≤ fixed b := (cabs_nonneg _).trans hz
  have bp : 0 ≤ b := fixed_le.mp (by simpa using hb0)
  obtain ⟨c, hc, ch⟩ := MovingDomain.exists_dilator hb
  let a := ‖c‖ * b
  have ha : 0 < 1 - a ^ 2 := sub_pos.mpr (pow_lt_one₀ (mul_nonneg (norm_nonneg _) bp) ch (by decide))
  have lo : fixed (1 - a ^ 2) * clen p ^ 2 ≤ Q (ray z M p) := by
    rw [Q_ray he, fixed_sub, fixed_one, sub_mul, one_mul, sq a, fixed_mul, ← sq, ← mul_pow]
    apply sub_le_sub_left
    apply pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (clen_nonneg _))
    rw [show a = b * ‖c‖ from mul_comm .., fixed_mul, mul_assoc]
    exact mul_le_mul ((abs_cim_le_cabs _).trans hz) (h ‖c‖ hc p) (clen_nonneg _) hb0
  have nn : 0 ≤ fixed (1 - a ^ 2) * clen p ^ 2 :=
    mul_nonneg (by simpa using fixed_le.mpr ha.le) (sq_nonneg _)
  have n := norm_mono nn lo
  rw [norm_mul, norm_fixed ha.ne', one_mul, norm_pow, norm_clen] at n
  exact ⟨nn.trans lo, n⟩

/-- Stable Hermitian sector test at imaginary offsets. -/
lemma Q_near {u : Vec 𝓒} {d : ℝ}
    (h : Geo.Mild M) (hz : z ∈ MovingDomain.disk) (hd : d < 1)
    (he : ‖u - ray z M p‖ ≤ d * ‖p‖) :
    ‖u‖ ≤ ‖p‖ ∧ (cre z = 0 → 0 ≤ Q u ∧ ‖u‖ ^ 2 ≤ ‖Q u‖) := by
  let v := ray z M p
  have hv : ‖v‖ ≤ ‖p‖ := ray_norm h hz
  have hu : ‖u‖ ≤ ‖p‖ :=
    um_transfer hv he (mul_le_of_le_one_left (norm_nonneg _) hd.le)
  refine ⟨hu, fun cz => ?_⟩
  rcases (norm_nonneg p).eq_or_lt with hp | hp
  · simp [norm_le_zero_iff.mp (hu.trans hp.ge), Q]
  obtain ⟨pos, low⟩ : 0 ≤ Q v ∧ ‖p‖ ^ 2 ≤ ‖Q v‖ := Q_ray_lower h hz cz
  have tiny : ‖Q u - Q v‖ < ‖Q v‖ := by
    unfold Q
    rw [← map_sub, show u ⬝ᵥ u - v ⬝ᵥ v = (u + v) ⬝ᵥ (u - v) by
      rw [dotProduct_sub, add_dotProduct, add_dotProduct, dotProduct_comm v u]; abel]
    apply (norm_cre_le _).trans_lt
    apply (norm_dotProduct_ultra ..).trans_lt
    apply lt_of_lt_of_le _ low
    rw [sq]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
      (um_add hu hv)
      (he.trans_lt (mul_lt_of_lt_one_left hp hd)) (norm_nonneg _) hp
  rw [um_eq_of_near tiny]
  refine ⟨?_, (pow_le_pow_left₀ (norm_nonneg _) hu _).trans low⟩
  simpa using (col_lt pos ((norm_sub_rev ..).trans_lt tiny)).le

/-- Extend the real-vector test to complex vectors by polarization
and additivity of nonnegative terms without norm cancellation. -/
lemma gram {F : Principal.Mat 𝓒}
    (h : ∀ v, 0 ≤ Q (F *ᵥ cVec v) ∧ ‖F *ᵥ cVec v‖ ^ 2 ≤ ‖Q (F *ᵥ cVec v)‖) (a : Vec 𝓒) :
    0 ≤ cre (star a ⬝ᵥ ((Fᵀ * F) *ᵥ a)) ∧
      ‖F *ᵥ a‖ ^ 2 ≤ ‖cre (star a ⬝ᵥ ((Fᵀ * F) *ᵥ a))‖ := by
  obtain ⟨v, w, rfl⟩ : ∃ v w, a = cVec v + cI • cVec w := by
    refine ⟨fun i => cre (a i), fun i => cim (a i), funext fun i => ?_⟩
    simpa [cVec_apply, mul_comm _ cI] using (cre_add_cim (a i)).symm
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      star_add, star_cVec, star_smul, star_cI, star_cVec,
      mulVec_add, mulVec_add, mulVec_smul, mulVec_smul]
  have dec (x y : Vec 𝓒) : cre ((x + -cI • y) ⬝ᵥ (x + cI • y)) = Q x + Q y := by
    unfold Q
    rw [← map_add]
    congr 1
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
      dotProduct_comm y x, smul_eq_mul]
    linear_combination -(y ⬝ᵥ y) * cI_mul_cI
  rw [dec, norm_add_of_nonneg (h v).1 (h w).1]
  refine ⟨add_nonneg (h v).1 (h w).1, (pow_le_pow_left₀ (norm_nonneg _)
    (IsUltrametricDist.norm_add_le_max ..) 2).trans ?_⟩
  rw [norm_smul, norm_cI, one_mul]
  rcases max_choice ‖F *ᵥ cVec v‖ ‖F *ᵥ cVec w‖ with e | e <;> rw [e]
  · exact le_max_of_le_left (h v).2
  · exact le_max_of_le_right (h w).2

lemma sector_of_test {F : Principal.Mat 𝓒} (hd : F.det = 1)
    (h : ∀ v, 0 ≤ Q (F *ᵥ cVec v) ∧ ‖F *ᵥ cVec v‖ ^ 2 ≤ ‖Q (F *ᵥ cVec v)‖) :
    Sector F := by
  refine ⟨fun a => (gram h a).1, fun a => (gram h a).2, ?_⟩
  intro d hr k
  let a := F.adjugate *ᵥ k
  have e : F *ᵥ a = k := by rw [mulVec_mulVec, mul_adjugate, hd, one_smul, one_mulVec]
  have e' : Fᵀ *ᵥ k = d := by
    rw [mulVec_mulVec, ← transpose_mul, adjugate_mul, hd, one_smul, transpose_one, one_mulVec]
  have n := (gram h a).2
  rw [← mulVec_mulVec, e, e', star_dotProduct, hr, dotProduct_comm d a, ← e',
    dotProduct_mulVec, vecMul_transpose, e] at n
  exact n.trans ((norm_cre_le _).trans_eq (norm_star _))

lemma relative {A : AsymptoticMatrix3} {F : Principal.Mat 𝓒} (hd : A.det = 1)
    (h : ∀ v, ‖F *ᵥ cVec v‖ ≤ ‖A *ᵥ v‖) :
    ‖F * (cMat A).adjugate‖ ≤ 1 := by
  rw [← cMat_adj, norm_le_iff zero_le_one]
  intro i j
  apply (norm_le_pi_norm _ i).trans ((h (A.adjugate.col j)).trans ?_)
  change ‖(A * A.adjugate).col j‖ ≤ 1
  rw [mul_adjugate, hd, one_smul, pi_norm_le_iff_of_nonneg zero_le_one]
  intro k
  rw [col_apply, one_apply]
  split <;> simp

/-- First-order affine expansion across one temporal disk. -/
lemma disk_sector (F : 𝓒 → Principal.Mat 𝓒) (f : 𝓡 → AsymptoticMatrix3)
    (hol : ∀ i j, MovingDomain.Hol (fun w => F w i j) MovingDomain.disk)
    (real : ∀ x ∈ MovingDomain.slit, F x = cMat (f x))
    (hd : ∀ z ∈ MovingDomain.disk, (F z).det = 1)
    (sector : ∃ d < 1, Geo.Sector f d) (hz : z ∈ MovingDomain.disk) :
    ‖F z * (cMat (f 0)).adjugate‖ ≤ 1 ∧
      (cre z = 0 → Sector (F z)) := by
  have df : (f 0).det = 1 := by
    apply (ι).injective
    rw [← det_cMat, ← real 0 MovingDomain.zero_mem_slit, map_zero, map_one]
    exact hd 0 MovingDomain.zero_mem_disk
  obtain ⟨d, hδ, M, mild, fare⟩ := sector
  have approx (v : AsymptoticVector3) :
      let p := f 0 *ᵥ v
      ‖F z *ᵥ cVec v - ray z M p‖ ≤ d * ‖p‖ := by
    intro p
    let g (x : 𝓡) := f x *ᵥ v - (p + x • (M *ᵥ p))
    have gf : Fare g (d * ‖p‖) :=
      (fare.mulVec (.const _ p)).congr fun x _ => by
        beta_reduce
        rw [sub_mulVec, sub_mulVec, one_mulVec, smul_mulVec]
        unfold g p
        rw [mulVec_mulVec v (_ * _), Matrix.mul_assoc, nonsing_inv_mul _ (by simp [df]),
          mul_one, sub_add_eq_sub_sub]
    rw [pi_norm_le_iff_of_nonneg gf.nonneg]
    intro i
    have ho := MovingDomain.isOpen_disk
    have y : MovingDomain.Hol (fun w => (F w *ᵥ cVec v - ray w M p) i) MovingDomain.disk :=
      (Hol.sum ho (fun j => (hol i j).mul (.const (cVec v j) _) ho) Finset.univ).sub
        (.affine (cVec p i) (cVec (M *ᵥ p) i) MovingDomain.disk) ho
    have yr x (hx : x ∈ MovingDomain.slit) : (F x *ᵥ cVec v - ray x M p) i = ι (g x i) := by
      rw [real x hx]
      dsimp only [g, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [map_sub, map_add, map_mul, ← cVec_mulVec]
      rfl
    rw [← y.rarc_eq yr hz]
    exact (gf.apply i).norm_rarc hz
  have q v := Q_near mild hz hδ (approx v)
  exact ⟨relative df (fun v => (q v).1),
    fun h => sector_of_test (hd z hz) (fun v => (q v).2 h)⟩

section Recenter

lemma chord {t : 𝓡} (ht : t ∈ Icc (0 : 𝓡) 1) : cabs (t • z - cre z) ≤ cabs z := by
  have e : t • z - cre z = (t - 1) • (ι (cre z)) + t • (ι (cim z) * cI) := by
    rw [sub_smul, one_smul, sub_add_eq_add_sub, ← smul_add, cre_add_cim]
  rw [e]
  apply (cabs_add_le ..).trans
  rw [cabs_smul, cabs_ofReal, cabs_smul, cabs_mul, cabs_cI, mul_one, cabs_ofReal]
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (abs_cre_le_cabs z) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (abs_cim_le_cabs z) (abs_nonneg _))).trans ?_
  rw [← add_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2),
      abs_of_nonneg ht.1, sub_add_cancel, one_mul]

/-- Disk evaluations are consistent after shifting the real base.
Use uniqueness on a standard tube in the lens of overlap. -/
lemma recenter {F G : 𝓒 → 𝓒} (h : MovingDomain.Hol F MovingDomain.disk)
    (k : MovingDomain.Hol G MovingDomain.disk)
    (hz : z ∈ MovingDomain.disk)
    (real : ∀ x ∈ MovingDomain.slit, x - cre z ∈ MovingDomain.slit → F x = G (ι (x - cre z))) :
    F z = G (z - cre z) := by
  let D := (fun w : 𝓒 => w - cre z) ⁻¹' MovingDomain.disk
  have shift {w} : w ∈ D ↔ w - cre z ∈ MovingDomain.disk := mem_preimage
  have ho : IsOpen D := MovingDomain.isOpen_disk.preimage (continuous_id.sub continuous_const)
  have tube : ArcProof.Tube D z := by
    obtain ⟨a, ha, hz⟩ := ArcProof.disk_radius hz
    obtain ⟨b, ab, hb⟩ := exists_between ha
    refine ⟨b - a, sub_pos.mpr ab, fun t ht w hw => shift.mpr
      (ArcProof.disk_point hb ?_)⟩
    have ti : fixed t ∈ Icc (0 : 𝓡) 1 :=
      ⟨by simpa using fixed_le.mpr ht.1, by simpa using fixed_le.mpr ht.2⟩
    rw [add_sub_right_comm]
    simpa [fixed_sub] using
      (cabs_add_le ..).trans (add_le_add ((chord ti).trans hz) hw)
  have origin := ArcProof.tube_disk hz
  obtain ⟨a, ha, m⟩ := origin.inter tube
  refine ArcProof.unique_tube h
    (k.comp ((Hol.id _).sub (.const _ _) ho) MovingDomain.isOpen_disk ho
      (fun _ hw => shift.mp hw))
    MovingDomain.isOpen_disk ho ha ?_ origin tube (MovingDomain.cabs_lt_of_disk hz).le
  intro x hx
  have hx' : ι x ∈ MovingDomain.disk ∩ D := by
    simpa using m 0 ⟨le_rfl, zero_le_one⟩ (ι x) (by simpa)
  rw [← map_sub]
  exact real x (MovingDomain.ofReal_mem_disk.mp hx'.1)
    (MovingDomain.ofReal_mem_disk.mp (by rw [map_sub]; exact shift.mp hx'.2))

end Recenter
end Prism

namespace Problem

variable [Scale] [par : Params] [Separated par]
  (r : Problem)

/-- Sector criterion at one carrier. -/
public theorem sector (F : Principal.Mat r.R.A) (hd : F.det = 1)
    (y : r.Point) (θ) (f : 𝓡 → AsymptoticMatrix3)
    (real : ∀ t ∈ r.w.c.dom, ∀ i j, r.amp (F i j) y.ξ (t, y.x, θ) = f t i j)
    (h : ∀ t ∈ r.w.c.dom, ∀ v ∈ r.w.c.width t, ∃ d < 1,
      Geo.Sector (fun s => f (t + s * v)) d) :
    Sector (r.R.me y θ F) ∧
      ‖r.R.me y θ F * (cMat (f y.t)).adjugate‖ ≤ 1 := by
  let ok t := t ∈ r.w.c.dom ∧ y.v ∈ r.w.c.width t
  let G t z : Principal.Mat 𝓒 :=
    of fun i j => MovingDomain.carc (fun s => r.amp (F i j) y.ξ (t + s * y.v, y.x, θ)) z
  let point t (ht : ok t) z (hz : z ∈ MovingDomain.disk) :=
    { y with t, z, time := ht.1, width := ht.2, disk := hz }
  have eval t ht z hz : G t z = r.R.me (point t ht z hz) θ F :=
    Matrix.ext fun _ _ => (r.eval _ (point t ht z hz) θ).symm
  have fare t (ht : ok t) i j := r.fare (F i j) (point t ht y.z y.disk) θ
  have hol t (ht : ok t) i j : MovingDomain.Hol
    (fun z => G t z i j) MovingDomain.disk := (fare t ht i j).chol
  have clock : r.w.c.sheet.OK := r.ok.clock.sheet
  have slit_eq t (ht : ok t) s (hs : s ∈ MovingDomain.slit) :
      G t s = cMat (f (t + s * y.v)) :=
    Matrix.ext fun i j => ((fare t ht i j).carc_real hs).trans
      (real _ ((clock.ray ht.1 ht.2).stays _ hs) i j)
  have det t (ht : ok t) z (hz : z ∈ MovingDomain.disk) : (G t z).det = 1 := by
    rw [eval t ht z hz]
    change ((r.R.eval _ θ).mapMatrix F).det = _
    rw [← AlgHom.map_det, hd, map_one]
  have good t (ht : ok t) z (hz : z ∈ MovingDomain.disk) :=
    Prism.disk_sector (G t) (fun s => f (t + s * y.v)) (hol t ht) (slit_eq t ht)
      (det t ht) (h _ ht.1 _ ht.2) hz
  have base : ok y.t := ⟨y.time, y.width⟩
  -- Relative bound at this base; sector estimate at a shifted base.
  rw [← show G y.t y.z = _ from eval _ base _ y.disk]
  refine ⟨?_, by simpa using (good _ base _ y.disk).1⟩
  let a := cre y.z
  have ha : a ∈ MovingDomain.slit :=
    MovingDomain.ofReal_mem_disk.mp
      (MovingDomain.disk_down y.disk (by rw [cabs_ofReal]; exact abs_cre_le_cabs _))
  let t := y.t + a * y.v
  have ht : ok t := by
    obtain ⟨m, d⟩ := clock.move y.time y.width a ha
    exact ⟨m, d.ge y.width⟩
  have w : y.z - a ∈ MovingDomain.disk :=
    MovingDomain.disk_down y.disk
      (by simpa using Prism.chord (z := y.z) (t := 1) ⟨zero_le_one, le_rfl⟩)
  have matchG : G y.t y.z = G t (y.z - a) :=
    Matrix.ext fun i j => Prism.recenter (hol _ base i j) (hol t ht i j) y.disk
      (fun x hx hx' => by
        rw [slit_eq _ base _ hx, slit_eq _ ht _ hx',
          show t + (x - cre y.z) * y.v = y.t + x * y.v by unfold t a; ring])
  rw [matchG]
  exact (good _ ht _ w).2 (by simp [a])

end Problem

end

end PressureFeedback.Vertical.Band

end

end OAI.MathematicalPhysics.NavierStokes
