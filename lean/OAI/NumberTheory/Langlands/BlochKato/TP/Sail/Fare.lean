module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Sail.Dinghy
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Ground
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Encore
import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Film.Lit.Hyphen
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Fork
import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Regular.Origin
import OAI.NumberTheory.Langlands.BlochKato.TP.Shoal

/-!
# Fare for the selector cap

Paper 9 TP, AV Sail engine.
After paying the coupon we can just use the two seam shapes for cap gluing,
with middle shape the **triangle of doubled seams**.

Key to getting a single approximate cap which fits both shapes:
on the middle triangle itself we can interpolate between the two seams.
Splitting works **at** midpoint by through-limit Coast;
it isn't necessary to lose more width within each positive-band slice.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Sail

open Pad Light Y
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {χ : Rates K} {F G : Profile K} {p : Pole K} {r : ℝ}

def duo (F : Profile K) := (2 : ℝ≥0) • F

/-- Payment for splitting at *double* the seam levels. -/
structure Fare (χ : Rates K) (F G : Profile K) (p : Pole K) (r : ℝ) : Prop where
  left : Gentle F
  right : Gentle G
  dry : F ⊓ G = 0
  price : 0 ≤ p
  split : χ.catalog.PulseGuard (duo F, 0) (duo G, 0) (0, Pi.single false p) r

namespace Fare

section
omit [GalCompact K] [Stabilizers K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

lemma soft (hf : Gentle F) : Gentle (duo F) := hf.smul _

omit [Group K] in
lemma single (F : Profile K) : F ≤ duo F := by
  intro z
  rw [duo, Profile.smul_apply]
  exact le_mul_of_one_le_left (Profile.nonneg_apply ..) (by norm_num)

omit [Group K] in
private lemma dry_smul (h : F ⊓ G = 0) (t : ℝ≥0) :
    t • F ⊓ t • G = 0 := by
  ext
  rw [Profile.inf_apply, Profile.smul_apply, Profile.smul_apply,
    ← mul_min_of_nonneg _ _ t.coe_nonneg, ← Profile.inf_apply, h]
  simp

end

lemma buy {f : ℝ} (u : Peel.Coupon F G f) (χ : Rates K) :
    ∃ p r, Fare χ F G p r ∧ Peel.Stamp p f := by
  obtain ⟨y, hy, hs, hw⟩ := u.postmark
  have b : Pixel.PairBill (duo F).dual (duo G).dual y := by
    refine Peel.Coupon.trimShield hw ?_ ?_ <;> {
      rw [duo, Profile.dual_smul, smul_smul]
      intro z
      rw [Profile.smul_apply, Profile.smul_apply]
      exact mul_le_mul_of_nonneg_right (by norm_num) (Profile.nonneg_apply ..) }
  have hd : Pixel.Dry (duo F).dual (duo G).dual := by
    have dry : duo F ⊓ duo G = 0 := dry_smul u.dry _
    intro z h₁ h₂
    have h : 0 < ((duo F).dual ⊓ (duo G).dual) z := lt_min h₁ h₂
    simp [← Profile.dual_inf, dry] at h
  obtain ⟨r, hr⟩ := b.web Gentle.zero (soft u.left).dual (soft u.right).dual hd hy χ
  exact ⟨_, r, ⟨u.left, u.right, u.dry, (Pole.pin_nonneg _).mpr hy,
    by simpa using Rates.pulse_flip hr⟩, hs⟩

lemma collect [χ.Valid] {E : Point} {V : Type} [AddCommGroup V] [Module E.R V]
    {D : Type} [AddCommGroup D] {q : Film K E V D}
    (h : Fare χ F G p r) (l : q.Lit χ) {d} (hd : q.Wide r d) :
    q.w (d - q.x p) ≤ q.z (duo F) d ⊔ q.z (duo G) d := by
  simpa [Film.cut_x, l.z_zero] using
    l.guard h.split (soft h.left) (soft h.right) Gentle.zero hd.1 hd.2

/-- When you split at midpoint the two parts stay in the triangle:
on any triangle read, at least one part vanishes. -/
private lemma midpoint {E : Point} {V : Type} [AddCommGroup V] [Module E.R V]
    {X Y : ℝ → AddSubgroup V} (hx : E.Coast X) (hy : E.Coast Y)
    {v} (hv : v ∈ tri X Y 1) :
    ∃ w ∈ X (1/2), w ∈ tri X Y 1 ∧ v - w ∈ Y (1/2) := by
  obtain ⟨w, hw, y, hy', rfl⟩ := AddSubgroup.mem_sup.mp
    (hx.split hy (by norm_num : (1 : ℝ)/2 + 1/2 ≤ 1) hv)
  refine ⟨w, hw, mem_tri.mpr ⟨hx.anti (by norm_num) hw, ?_, ?_⟩, by simpa using hy'⟩
  · simpa using (Y 0).sub_mem (mem_tri.mp hv).2.1 (hy.anti (by norm_num) hy')
  · intro i j hi hj hij
    rcases le_total i (1/2) with h | h
    · exact AddSubgroup.mem_sup_left (hx.anti h hw)
    · have m := (mem_tri.mp hv).2.2 _ _ hi hj hij
      simpa using AddSubgroup.sub_mem _ m
        (AddSubgroup.mem_sup_right (hy.anti (by linarith) hy'))

variable {A : Chart (Pole K)} {w : Widths} {x y : ℕ}
variable {R : Type} [CommRing R] {B : Budget R (Cost (Pole K))}
variable {E : Point} [Module E.R R] [B.toSpectrum.Resonates E] [B.FiniteLength E]
variable {M : ℕ} {S : Profile K → Shape B ℝ}
variable {q : Film K E (Pulse B (J M)) (Cost (Pole K))}
variable (k : Encore χ A w B E M x y S q)

variable {d : Cost (Pole K)}

include k

open Shape

private lemma half (hf : Gentle F) {I : Band} (hi : I.Pos) :
    (S (duo F)).cone I d (1/2) = (S F).cone I d 1 := by
  obtain ⟨_, a⟩ := k.positive hi
  rw [← (k.sound (soft hf)).aura_add, ← (k.sound hf).aura_add]
  suffices auraRead B E I (S (duo F)) d (1/2) = auraRead B E I (S F) d 1 by
    exact congrArg Submodule.toAddSubgroup this
  rw [show (1:ℝ)/2 = ↑(1/2:ℝ≥0) by norm_num, a.z (soft hf), a.seam hf, duo, smul_smul]
  norm_num

variable [χ.Valid] [IsReduced R] [RadAPI]
variable {L : Lot (Pole K)} {D : Set (Cost (Pole K))}
variable (moor : Moor A w E L D (S (F + G))) (h : Fare χ F G p r)
include moor h

private lemma crossed :
    Crossed ((S (duo F)).triangle (S (duo G))) (S F) (S G)
      (rear L (S (F + G))) d := by
  have a := k.sound (soft h.left)
  have b := k.sound (soft h.right)
  have m := k.sound h.left
  have n := k.sound h.right
  refine ⟨(a.triangle moor.ex.radial b).toRegular, m.toRegular, n.toRegular,
    moor.rearSound.toRegular, ?_, ?_⟩
  · intro I _ hi
    rw [a.triangle_cone b, ← half k h.left hi, ← half k h.right hi]
    exact midpoint (a.coast_cone Track.id _ _) (b.coast_cone Track.id _ _)
  · intro I _ hi s hs
    obtain ⟨_, c⟩ := k.positive hi
    refine le_trans ?_ (moor.right hi d s)
    rw [← m.aura_add, ← n.aura_add, ← moor.sound.aura_add]
    let t : ℝ≥0 := ⟨s, hs.1.le⟩
    change auraRead B E I (S F) d t ⊓ auraRead B E I (S G) d t ≤
      auraRead B E I (S (F + G)) d t
    rw [c.z h.left, c.z h.right, c.z (h.left.add h.right), smul_add,
      c.lit.hyphen (h.left.smul _) (h.right.smul _) (dry_smul h.dry _)]

private lemma paid_ear {e} (he : e ≤ d - poi x p) (hd : q.Wide r d) :
    B.ear e ≤ ((S (duo F)).triangle (S (duo G))).sensor d 1 := by
  have a := k.sound (soft h.left)
  have b := k.sound (soft h.right)
  have ab := a.triangle moor.ex.radial b
  have f := flat_sound (S := ℝ) moor.ex.radial
  suffices (flat B ℝ).cone .unit e 0 ≤ ((S (duo F)).triangle (S (duo G))).cone .unit d 1 from
    Subring.closure_mono (fun _ hv => this hv)
  refine f.cone_le_of_pos ab.toRegular ?_
  intro I _ hi
  rw [← f.aura_add, ← ab.aura_add]
  change auraRead B E I (flat B ℝ) e 0 ≤ auraRead B E I _ d 1
  have screen := screen_aura moor.ex hi
  rw [screen.flat, screen.tri a b]
  refine (screen.mono he).trans ?_
  obtain ⟨z, c⟩ := k.positive hi
  have wide : z.Wide r d := by
    simpa only [Film.Wide, c.u, c.v, k.pulse.u, k.pulse.v] using hd
  have paid := h.collect c.lit wide
  rw [c.plain, c.x_eq, ← c.seam (soft h.left), ← c.seam (soft h.right)] at paid
  have m := c.valid (soft h.left)
  have n := c.valid (soft h.right)
  exact paid.trans (sup_le (m.inl n d 1) (m.inr n d 1))

open ED
open Cap hiding Cost

variable [NeZero M] [Algebra K0 R] [B.Scalar] [Quartic] [Package]

/-- One right cap for a selector, on a box wide enough after paying.
Here we assume the selector witness matches even through doubled seams;
such witnesses exist by the same paid split on the pulses themselves. -/
theorem raft {e ρ} {u v : Pulse B (J M)}
    (hρ : 0 < ρ) (hv : B.Gauge e ρ v) (he : e ≤ d - poi x p) (hd : q.Wide r d)
    (ha : u ∈ q.z (duo F) d) (hb : u - v ∈ q.z (duo G) d) :
    Rafted (rear L (S (F + G))) d ((10 * ρ / M)^2) u := by
  refine (crossed k moor h).raft hρ
    (he.trans (sub_le_self _ (poi_nonneg.mpr h.price))) (paid_ear k moor h he hd) hv ?_ ?_ ?_
  · rw [← (k.sound h.left).mem_slot]
    change u ∈ slotRead B E _ (S F) d 1
    rw [k.pulse.seam h.left]
    exact k.pulse.z_anti h.left (soft h.left) (single F) _ ha
  · have a := soft h.left
    have b := soft h.right
    rw [← ((k.sound a).triangle moor.ex.radial (k.sound b)).mem_slot]
    change u ∈ slotRead B E _ _ d 1
    rw [(screen_slot moor.ex _).tri (k.sound a) (k.sound b)]
    apply (k.pulse.valid a).inl (k.pulse.valid b) d 1
    rwa [k.pulse.seam a]
  · rw [← (k.sound h.right).mem_slot]
    change u - v ∈ slotRead B E _ _ d 1
    rw [k.pulse.seam h.right]
    exact k.pulse.z_anti h.right (soft h.right) (single G) _ hb

end Fare
end OAI.NumberTheory.Langlands.BlochKato.TP.Sail
