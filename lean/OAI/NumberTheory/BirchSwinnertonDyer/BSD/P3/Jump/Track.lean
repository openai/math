module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Ampl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Window


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology Set _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump
open Marker Common.Hodge SharedCat

variable (p : Nat.Primes)

def N (n : ℕ) : ℕ := p ^ (2*n)
def heat (n : ℕ) : ℝ := p ^ n
def cool (n : ℕ) : ℝ := (heat p n)⁻¹

lemma N_pos (n) : 0 < N p n := pow_pos p.prop.pos _
lemma heat_pos (n) : 0 < heat p n := pow_pos (by exact_mod_cast p.prop.pos) _
lemma cool_pos (n) : 0 < cool p n := inv_pos.mpr (heat_pos p n)
lemma N_sq (n) : (N p n : ℝ) = heat p n ^ 2 := by simp [heat, N, mul_comm 2, pow_mul]
lemma N_cool (n) : (N p n : ℝ) * cool p n = heat p n := by
  rw [N_sq, sq, cool, mul_inv_cancel_right₀ (heat_pos p n).ne']


lemma N_lim : Tendsto (N p) atTop atTop := by
  have h := tendsto_pow_atTop_atTop_of_one_lt p.prop.one_lt
  refine tendsto_atTop_mono (fun n => ?_) h
  exact Nat.pow_le_pow_right p.prop.pos (by omega)
lemma heat_lim : Tendsto (heat p) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast p.prop.one_lt)
lemma heat_mono : Monotone (heat p) :=
  fun _ _ h => pow_le_pow_right₀ (by exact_mod_cast p.prop.one_lt.le) h
lemma cool_lim : Tendsto (cool p) atTop (𝓝 0) := (heat_lim p).inv_tendsto_atTop

variable {p}

/-- Either kind of variable on the secondary scale. -/
structure Track where
  fresh : Bool
  ori : Ori

def aux (u : Ori) : Track := ⟨true,u⟩
def orig (u : Ori) : Track := ⟨false,u⟩

namespace Track

variable (t : Track) (p : Nat.Primes)

def key := (t.fresh,t.ori.marker)

/-- Scaled aperture. -/
abbrev A := t.ori.aperture

/-- Secondary scale factor. -/
def scale (n : ℕ) : ℝ := if t.fresh then N p n else 1

lemma scale_pos (n) : 0 < t.scale p n := by
  unfold scale; split
  · exact_mod_cast N_pos p n
  · exact zero_lt_one


def blow (n : ℕ) (m : Marker) : Marker :=
  ⟨N p n * m.width, mul_pos (by exact_mod_cast N_pos p n) m.pos, m.tag⟩

/-- Termwise marker. -/
def atN (n : ℕ) : Ori :=
  ⟨if t.fresh then blow p n t.ori.marker else t.ori.marker, t.ori.rev⟩

lemma aperture (n) : (t.atN p n).aperture = t.scale p n * t.A := by
  cases h : t.fresh <;> simp [Ori.aperture, atN, blow, scale, h, A]

lemma blow_injective (n) : Function.Injective (blow p n) := by
  intro m m' h
  ext
  · exact mul_left_cancel₀ (show (N p n : ℚ) ≠ 0 by exact_mod_cast (N_pos p n).ne')
      (congrArg Marker.width h)
  · have := congrArg Marker.tag h; exact this

lemma blow_ne (m m') : ∀ᶠ n in atTop, blow p n m ≠ m' := by
  have h : Tendsto (fun n => (N p n : ℚ) * m.width) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (N_lim p)).atTop_mul_const m.pos
  filter_upwards [h.eventually (eventually_gt_atTop m'.width)] with n hn he using
    hn.ne' (congrArg Marker.width he)


lemma atN_sep {t t' : Track} (ne : t.key ≠ t'.key) :
    ∀ᶠ n in atTop, (t.atN p n).marker ≠ (t'.atN p n).marker := by
  obtain ⟨_ | _, u⟩ := t <;> obtain ⟨_ | _, u'⟩ := t'
  · exact Eventually.of_forall fun _ h => ne (Prod.ext rfl h)
  · exact (blow_ne p _ _).mono fun _ h => h.symm
  · exact blow_ne p _ _
  · exact Eventually.of_forall fun _ h => ne (Prod.ext rfl (blow_injective p _ h))

end Track

@[simp] lemma aux_key (u) : (aux u).key = (true, u.marker) := rfl
@[simp] lemma orig_key (u) : (orig u).key = (false, u.marker) := rfl
@[simp] lemma aux_A (u) : (aux u).A = u.aperture := rfl
@[simp] lemma orig_A (u) : (orig u).A = u.aperture := rfl
@[simp] lemma aux_scale (u n) : (aux u).scale p n = N p n := rfl
@[simp] lemma orig_scale (u n) : (orig u).scale p n = 1 := rfl
@[simp] lemma orig_atN (u n) : (orig u).atN p n = u := rfl

variable {ι κ : Type}
abbrev Tracks (ι : Type) := ι → Track

namespace Tracks

variable (a : Tracks ι)

def A : ι → ℝ := fun i => (a i).A

def atN (p : Nat.Primes) (n : ℕ) : ι → Ori :=
  fun i => (a i).atN p n

def Sep : Prop := Function.Injective fun i => (a i).key

lemma pos (i) : 0 < a.A i := (a i).ori.aperture_pos


lemma Sep.has {a : Tracks ι} [Finite ι] (ha : a.Sep) (p : Nat.Primes) :
    ∀ᶠ n in atTop, Independent (a.atN p n) := by
  have : ∀ᶠ n in atTop, ∀ i j, i ≠ j → (a.atN p n i).marker ≠ (a.atN p n j).marker := by
    simp only [eventually_all]
    intro i j
    by_cases h : i = j
    · simp [h]
    · simp only [Ne, h, not_false_eq_true, forall_const]
      exact Track.atN_sep p (ha.ne h)
  exact this.mono fun _ h => fun _ _ he => by_contradiction fun ne => h _ _ ne he

end Tracks

/-- Varying region for a valuation challenge. -/
abbrev Zone (p : Nat.Primes) (ι : Type) := ℕ → Set (ι → Cp p)

namespace Window

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    (W : Window p C)

/-- The secondary window object. -/
abbrev room := amp.obj W.V

variable [Finite ι] [Finite κ]

/-- Tropical tube (single challenge). -/
def cloud (a : Tracks ι) (U : Zone p ι) (b : ℝ) : Subobject W.room :=
  amp.cut fun n => W.tube (a.atN p n) {(U n, heat p n * b)}

lemma cloud_mono {a : Tracks ι} (ha : a.Sep) {U U' : Zone p ι} {b b'}
    (h : ∀ᶠ n in atTop, U' n ⊆ U n) (hb : b' ≤ b) :
    W.cloud a U b ≤ W.cloud a U' b' := by
  apply amp.cut_le
  filter_upwards [h, ha.has p] with n hu ha
  refine W.tube_mono ha ?_
  simpa [Prod.le_def] using And.intro hu (mul_le_mul_of_nonneg_left hb (heat_pos p n).le)


lemma cloud_congr (a : Tracks ι) {U U' : Zone p ι} (h : U =ᶠ[atTop] U') (b) :
    W.cloud a U b = W.cloud a U' b :=
  amp.cut_congr (h.mono fun _ e => by dsimp; rw [e])

lemma cloud_extend {a : Tracks ι} {a' : Tracks κ} (ha : a'.Sep)
    (e : ι → κ) (he : Function.Injective e) (hae : a = a' ∘ e)
    {U : Zone p ι} {U' : Zone p κ}
    (h : ∀ᶠ n in atTop, ∀ x, x ∈ U' n ↔ x ∘ e ∈ U n ∧ ∀ j ∉ range e, ‖x j‖ ≤ 1)
    (b) :
    W.cloud a U b = W.cloud a' U' b := by
  subst a
  apply amp.cut_congr
  filter_upwards [h, ha.has p] with n hu ha'
  have hext := W.tube_extend _ ha' e he {(U n, heat p n * b)}
  rw [image_singleton,Challenge.extend, ← show U' n = _ from Set.ext hu] at hext
  exact hext.symm

lemma cloud_reindex {a : Tracks ι} {a' : Tracks κ} (ha : a'.Sep)
    (e : ι ≃ κ) (hae : a = a' ∘ e) {U : Zone p ι} {U' : Zone p κ}
    (h : ∀ᶠ n in atTop, ∀ x, x ∈ U' n ↔ x ∘ e ∈ U n) (b) :
    W.cloud a U b = W.cloud a' U' b :=
  W.cloud_extend ha e e.injective hae (by simpa [e.surjective.range_eq] using h) b

end Window
end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
