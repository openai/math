module

public import OAI.NumberTheory.EllipticRank.Shield.API
public import OAI.NumberTheory.RankCircuits.Torque.Probe.Shelter
public import OAI.NumberTheory.RankCircuits.Torque.Probe.Transmit

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth ScaleSeq Igneous Igneous.Freeze
open Square Square.Shield HX Pas Assembly
set_option synthInstance.maxSize 4096

namespace Prism.Rotor

/-- Lift to all lanes. -/
@[internal] def riseMatrix (z : Archive) (U : zMat z.Spect) : zMat z.main.L :=
  ★(Pas.strand _ U)

@[internal] def fan (z : Archive) (i : Line z.Spect) : Line z.main.L :=
  ★(fun u => i u.1)

lemma fan_apply (z : Archive) (i) (l) : fan z i l = i (ifst l) := by standardize; rfl

@[implicit_reducible] def laneIdx (z : Archive) : HIdx z.main.L :=
  letI := HIdx.classical (Rest z)
  (inferInstance : HIdx (z.Spect ×ᵢ Rest z))

attribute [local instance] laneIdx

variable (z : Archive)

lemma square_rise (U) : z.main.squareInt (riseMatrix z U) = mast z U := by standardize; rfl

lemma front_rise (U) : z.main.front (riseMatrix z U) = z.hawser.map U := by
  unfold Square.Params.front; rw [square_rise,mast_cast]

lemma rise_mul (U V) : riseMatrix z (U * V) = riseMatrix z U * riseMatrix z V := by
  unfold laneIdx
  standardize
  exact @Pas.strand_mul ..

lemma rise_mask (i) (b : Button) :
    riseMatrix z (zMask (select i b)) = zMask (select (fan z i) b) := by
  standardize
  classical
  ext ⟨s,x⟩ ⟨t,y⟩
  by_cases h : x=y <;> by_cases e : s=t <;> simp [Pas.strand_apply,h,e]

lemma rise_weight :
    riseMatrix z (weight • 1) = ((mahDenom span : ℕˢ) : ℤˢ) • 1 := by
  have e : (mahDenom span : ℤˢ) = weight := by standardize; simp [Pas.denom]
  rw [e]
  standardize
  classical
  ext ⟨s,x⟩ ⟨t,y⟩
  simp only [Pas.strand_apply,Matrix.smul_apply,Matrix.one_apply]
  by_cases h : x=y <;> by_cases e : s=t <;> simp [h,e]

lemma weight_posNat : 0 < mahDenom span := by
  standardize; exact Int.natAbs_pos.mpr (Pas.denom_pos _).ne'

lemma weight_ok (p) :
    z.main.fare p (Plates.hdigit p (mahDenom span)) ≺ₐ[z.main.sharp.v] 1 := by
  have a := z.main.mah_digit_le p span_pos
  have log : hlog span = hlog pencilWidthN + hlog pencilWidthN := by
    have h : 0 < (pencilWidthN : ℝˢ) := by trop
    standardize with h
    rw [Nat.cast_mul, Real.log_mul h.ne' h.ne']
  have n : 0 ≤ z.main.fare p (Plates.hdigit p (mahDenom span)) := by
    unfold Params.fare; push_cast; trop
  have size : z.main.logSize span ≺ₐ[z.main.sharp.v] 1 := by
    unfold Params.logSize; rw [log,pencilWidthN_cast]; trop
  trop only [size,n,a]

variable {z} {m : ℕˢ}

@[internal] def rankLine (D : Rotor z.Spect m) : Line z.Spect :=
  ★(fun i => (D.rail.index i).val)

lemma rankLine_apply D i : rankLine (z:=z) (m:=m) D i = hval (D.index i) := by standardize; rfl

lemma Valid.triangle {D : Rotor z.Spect m} {t}
    (h : D.Valid t) (w : D.Sized) :
    ∃ U N B : zMat z.Spect, D.encode * U = N ∧ N * B = weight • 1 ∧
      (let f := fan z (rankLine D); let V := riseMatrix z U;
        ★(∀ i j, V i j ≠ 0 → f i ≤ f j)) ∧
      (let f := fan z (rankLine D); let V := riseMatrix z N;
        ★(∀ i j, V i j ≠ 0 → f j ≤ f i)) := by
  have fit := h.fits w
  standardize with fit
  classical
  obtain ⟨U,N,B,f,g,k,j⟩ := D.rail.factor fit (r := fun _ => Route.natural)
    (fun _ _ => rfl)
  simp only [Rail.pos_natural] at g k
  refine ⟨_,_,_,f,j,?_,?_⟩
  · intro i j h
    exact g _ _ (by rw [strand_apply] at h; split at h; exact h; contradiction)
  · intro i j h
    exact (k _ _ (by rw [strand_apply] at h; split at h; exact h; contradiction)).2
