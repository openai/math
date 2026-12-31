module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Laws
import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Levels

/-!
# The quiet pulse inequalities
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Set Filter Scale Amp
open scoped NNReal ENNReal Topology

namespace Concerto

variable {E : Point} {C : Concerto E Amp.w} {P : Tactus C}
variable {T : Zoom E} {I : ℕ → Type} [∀ n, Finite (I n)]
variable {x y : ℕ} {S : Finset ℕ} {η : ℝ}
variable {j k : ℕ → ℕ} {e : ℕ → C.Edge x y}

def vol (r : ℕ → ℝ≥0) : HR := uf.cls fun n => (r n : ℝ)

lemma vol_nonneg (r) : 0 ≤ vol r :=
  (uf.cls_le (fun _ => (0:ℝ)) _).mpr (.of_forall fun _ => NNReal.coe_nonneg _)

lemma vol_mul (r s) : vol (fun n => r n * s n) = vol r * vol s :=
  (uf.cls_mul _ _).symm

lemma vol_div (r s) : vol (fun n => r n / s n) = vol r / vol s :=
  (uf.cls_div _ _).symm

lemma vol_qp (r) : QP (vol (fun _ => r)) :=
  qp_std _

namespace Track

theorem floe {X : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module E.R (X n)]
    (z : Track T I X) (A : ∀ n, ACloud E (X n)) (r : ℕ → ℝ≥0) :
    z.val ∈ T.floe (fun n => ACloud.pi (fun _ : I n => A n)) (vol r) ↔
      ∀ᶠ s in roll T I, z s ∈ (A s.n).ball (r s.n) := by
  rw [vol,T.floe_cls,T.mem_set]
  simp only [Real.toNNReal_coe, ACloud.pi_ball]
  exact z.test (fun s x => x ∈ (A s.n).ball (r s.n))

theorem low (v : C.PulseTrack T I x k) {r : ℕ → ℝ≥0}
    (h : ∀ᶠ s in roll T I, v s ∈ (C.voice x _).ball (r s.n)) :
    C.Low (vol r) v.val :=
  T.ice_of_floe _ ((v.floe (fun n => C.voice x (k n)) r).mpr h)

theorem bound (v : C.PulseTrack T I x k) (r : ℕ → ℝ≥0) {a : HR}
    (h : C.Low a v.val) (ha : ∀ t, QP t → t * a ≤ vol r) :
    ∀ᶠ s in roll T I, v s ∈ (C.voice x _).ball (r s.n) := by
  obtain ⟨t,_,qp,b⟩ := (T.mem_ice _).mp h
  exact (v.floe (fun n => C.voice x (k n)) r).mp (T.floe_mono _ (ha t qp) b)

theorem small (v : C.PulseTrack T I x k) {r : ℝ≥0} (r' : 0 < r)
    (h : C.Low pitch⁻¹ v.val) :
    ∀ᶠ s in roll T I, v s ∈ (C.voice x _).ball r := by
  refine v.bound (fun _ => r) h (fun t qp => ?_)
  change t * pitch⁻¹ ≤ uf.std (r : ℝ)
  have pos : 0 < (r : ℝ) := r'
  growth [qp_hush qp, hush_room, room_pitch, pitch_huge, pos]

end Track

namespace Low
variable {r r' : HR} {u v : C.Pulse T I x k}

theorem mono (h : C.Low r u) (le : r ≤ r') : C.Low r' u := T.ice_mono _ le h

theorem relax (h : C.Low hush u) : C.Low room u :=
  h.mono (by growth [hush_room, room_huge])

theorem sub (h : C.Low r u) (g : C.Low r v) : C.Low r (u-v) :=
  (T.ice _ _).sub_mem h g

theorem zero : C.Low r (0 : C.Pulse T I x k) :=
  (T.ice _ _).zero_mem

theorem cancel {a} (h : C.Low (vol (fun _ => a) * r) u) : C.Low r u :=
  T.ice_mul_le _ (vol_nonneg _) (vol_qp _) _ h

theorem shade (h : C.Low r u) {t : HR} (pos : 0 ≤ t) :
    C.Low (t*r) (C.shade t u) := by
  simpa only [abs_of_nonneg pos] using T.dose_ice _ t h

theorem unshade (h : C.Low r u) {t a : HR} (pos : 0 < t)
    (h' : C.Low (t*a) (C.shade t u)) : C.Low a u :=
  (T.dose_ice_iff _ pos.ne' (T.ice_tame _ _ h)).mp (by rw [abs_of_pos pos]; exact h')

theorem nsmul (h : C.Low r u) (b : ℕ) : C.Low r (b • u) :=
  (T.ice _ _).toAddSubmonoid.nsmul_mem h _

theorem unshade_nat (h : C.Low r u) {b : ℕ} (b' : 0 < b) :
    C.shade (b : HR)⁻¹ (b • u) = u := by
  have hu := T.ice_tame _ _ h
  have cast (n : ℕ) : T.dose (C.choir I x k) n u = n • u := by
    induction n with
    | zero => rw [Nat.cast_zero,T.zero_dose _ hu,zero_nsmul]
    | succ n ih =>
      rw [Nat.cast_succ,T.add_dose _ _ _ hu,ih,T.one_dose _ hu,succ_nsmul]
  rw [Concerto.shade,← cast, ← T.mul_dose _ _ _ hu,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr b'.ne'), T.one_dose _ hu]

end Low

namespace Cascade

variable {F : Cascade C T I} (g : F.Flowing P)
include g

namespace Flowing

variable {u u' : C.Pulse T I x k}
variable {v v' : C.Pulse T I y (C.later e k)}

theorem digit_zero (x : ℕ) (f : Fine k) : F.digit x k 0 = 0 :=
  (g.digit_zero_iff f Low.zero).mpr Low.zero

theorem digit_eq (f : Fine k) (hu : C.Low room u) (hu' : C.Low room u') :
    F.digit x k u = F.digit x k u' ↔ C.Low pitch⁻¹ (u-u') := by
  rw [← sub_eq_zero, ← g.digit_sub f hu hu', g.digit_zero_iff f (hu.sub hu')]

theorem cancel_pair (d : P.Drive e k) {b : ℕ} (b' : 0 < b)
    (hu : C.Low room u) (hv : C.Low room v)
    (h : F.Resonates e k (b • u) (b • v)) :
    F.Resonates e k u v := by
  have pos : 0 < (b : HR) := by exact_mod_cast b'
  have one : (b : HR)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast b')
  simpa only [hu.unshade_nat b',hv.unshade_nat b'] using
    g.tint d (hu.nsmul b) (hv.nsmul b) h (inv_pos.mpr pos) one

variable (p : P.Steady)
include p

theorem zero_pair (d : P.Drive e k) : F.Resonates e k 0 0 := by
  rw [Resonates, g.digit_zero _ d.fine, g.digit_zero _ (p.later_fine d)]
  exact g.zero d

theorem sub_pair (d : P.Drive e k)
    (hu : C.Low room u) (hv : C.Low room v)
    (hu' : C.Low room u') (hv' : C.Low room v')
    (h : F.Resonates e k u v) (h' : F.Resonates e k u' v') :
    F.Resonates e k (u-u') (v-v') := by
  rw [Resonates, g.digit_sub d.fine hu hu', g.digit_sub (p.later_fine d) hv hv']
  exact g.sub d h h'

theorem down_pair (d : P.Drive e k) (dj : P.Drive e j) (le : j ≤ᶠ[uf.f] k)
    (hu : C.Low room u) (hv : C.Low room v) (h : F.Resonates e k u v) :
    F.Resonates e j (C.stepDown x j k u) (C.stepDown y _ _ v) := by
  rw [Resonates, g.digit_down d.fine dj.fine le hu, g.digit_down
    (p.later_fine d) (p.later_fine dj) (p.later_le dj le) hv]
  exact g.descend dj d le h

/-- Positively delayed edge: any resonating digit forces
the same low radius through the edge (if above the ice kernel). -/
theorem press {a : C.Edge x y} (b : P.booster a)
    (d : P.Drive (fun _ => a) k)
    {v : C.Pulse T I y (C.later (fun _ => a) k)}
    (hu : C.Low room u) (hv : C.Low room v)
    (h : F.Resonates (fun _ => a) k u v)
    {r} (noise : pitch⁻¹ ≤ r) (lv : C.Low r v) :
    C.Low r u := by
  let t := pitch⁻¹ / r
  have ni := inv_pos.mpr pitch_pos
  have pos := ni.trans_le noise
  have tp : 0 < t := div_pos ni pos
  have one : t ≤ 1 := (div_le_one pos).mpr noise
  have tiny := mul_le_of_le_one_left room_pos.le one
  have eq : t*r = pitch⁻¹ := div_mul_cancel₀ _ pos.ne'
  have lead := g.tint d hu hv h tp one
  have kill : F.digit _ _ (C.shade t v) = 0 :=
    (g.digit_zero_iff (p.later_fine d) ((hv.shade tp.le).mono tiny)).mpr (eq ▸ lv.shade tp.le)
  rw [Resonates,kill] at lead
  apply hu.unshade tp
  rw [eq]
  exact (g.digit_zero_iff d.fine ((hu.shade tp.le).mono tiny)).mp (g.predict b d lead)

end Flowing
