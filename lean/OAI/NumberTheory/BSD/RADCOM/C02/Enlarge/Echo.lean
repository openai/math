module
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Paste
public import OAI.NumberTheory.BSD.RADCOM.C02.Sound
import OAI.NumberTheory.HeckeWeil.AR.Busemann

/-!
# Pairing and ray uniformity
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Enlarge

open OAI.NumberTheory.HeckeWeil G AR C02 Mark Web Lat Loose Filter
open scoped Classical Topology

section Quotient

variable {X : Type*} [Cat X]

/-- Difference quotient tested at y, relative to x. -/
def deltaQ (t : ℝ) (p x y : X) :=
  (dist p x ^ 2 - dist p y ^ 2) / (2*t)

open OAI.NumberTheory.Transcendence.Schanuel.CAT in
lemma deltaQ_bound {t : ℝ} (ht : 0 < t) (p q x y : X) :
    |deltaQ t p x y - deltaQ t q x y| ≤ dist p q * dist x y / t := by
  have h := abs_cross_le p q y x
  have e : deltaQ t p x y - deltaQ t q x y =
      OAI.NumberTheory.Transcendence.Schanuel.CAT.cross p q y x / t := by
    unfold deltaQ OAI.NumberTheory.Transcendence.Schanuel.CAT.cross; ring
  rw [e, abs_div, abs_of_pos ht, dist_comm x y]
  exact div_le_div_of_nonneg_right h ht.le

variable {p : ℝ → X} (hp : IsRay p) (pz : p 0 = 0)

include hp pz

lemma rayPair_heading (x : X) : rayPair (heading p) x = rayPair p x := by
  symm
  apply Tendsto.limUnder_eq
  refine (tendsto_rayPair (heading p) x).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [heading_apply hp pz ht]

lemma deltaQ_tendsto (x : X) :
    Tendsto (fun t => deltaQ t (p t) 0 x) atTop (𝓝 (rayPair p x)) := by
  rw [← rayPair_heading hp pz]
  refine (tendsto_rayPair (heading p) x).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [heading_apply hp pz ht]; rfl

lemma deltaQ_change (x y : X) :
    Tendsto (fun t => deltaQ t (p t) x y) atTop (𝓝 (rayPair p y - rayPair p x)) :=
  ((deltaQ_tendsto hp pz y).sub (deltaQ_tendsto hp pz x)).congr
    (by intro t; unfold deltaQ; ring)

lemma polar_tendsto (x : X) :
    Tendsto (fun t => pair (p t) x / t) atTop (𝓝 (rayPair p x)) := by
  rw [← rayPair_heading hp pz]
  refine (tendsto_pair_apply (heading p) x).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [heading_apply hp pz ht]

lemma rayPair_close (x y : X) : |rayPair p x - rayPair p y| ≤ size (p 1) * dist x y := by
  have h := abs_rayPair_sub (heading p) x y
  rwa [rayPair_heading hp pz, rayPair_heading hp pz, heading_apply hp pz zero_le_one] at h

lemma rayPair_view {Y : Type*} [Cat Y] {f : Y → X} (hf : Isometry f) (z : ℝ → Y) (x : Y)
    {C : ℝ} (h : ∀ t, 0 ≤ t → dist (f (z t)) (p t) ≤ C) :
    rayPair z x = rayPair p (f x) - rayPair p (f 0) := by
  apply Tendsto.limUnder_eq
  refine (deltaQ_change hp pz (f 0) (f x)).congr_dist ?_
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    ((tendsto_const_nhds (x := C * dist (f 0) (f x))).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [dist_comm, Real.dist_eq, size, ← hf.dist_eq (z t), ← hf.dist_eq (z t)]
  exact (deltaQ_bound ht _ _ _ _).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (h t ht.le) dist_nonneg) ht.le)

end Quotient

variable {F : Frame} {σ : Type*}

lemma rayPair_act {W : Web F} [Lat W] {A B : F} (g : A ⟶ᵍ B) (p : ℝ → W A) (x : W A) :
    rayPair (fun t => g ▷ᵍ p t) (g ▷ᵍ x) = rayPair p x := by
  simp only [rayPair, dist_act, size_act]

section Sound
variable {W : σ → Web F} [∀ i, Lat (W i)] {A B : F}

lemma sound_zero (W : σ → Web F) [∀ i, Lat (W i)] (A : F) :
    Sound (fun i (_ : ℝ) => (0 : W i A)) := by
  simpa using Sound.scalar W A 0

lemma rayPair_ten [∀ i, TrivialCenter (W i)] {p : ∀ i, ℝ → W i A} {q : ∀ i, ℝ → W i B}
    (hp : Sound p) (hq : Sound q) (i) (x : W i A) (y : W i B) :
    rayPair (fun t => p i t ⊗ᵍ q i t) (x ⊗ᵍ y) =
      rayPair (p i) x + rayPair (q i) y +
        len (p i 1) * len y + len (q i 1) * len x := by
  have h := hp.ten hq
  apply tendsto_nhds_unique_of_eventuallyEq (polar_tendsto (h.ray i) (h.zero i) _)
    ((((polar_tendsto (hp.ray i) (hp.zero i) _).add
      (polar_tendsto (hq.ray i) (hq.zero i) _)).add_const _).add_const _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [pair_ten_left_dev (center_dev _) (center_dev _),
    hp.len_apply i ht.le, hq.len_apply i ht.le]
  field_simp

lemma rayPair_zero_left {X : Type*} [Cat X] (x : X) : rayPair (fun _ => 0) x = 0 := by
  apply Tendsto.limUnder_eq
  exact tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop zero_lt_two)

lemma rayPair_zero_right {X : Type*} [Cat X] (p : ℝ → X) : rayPair p 0 = 0 := by
  apply Tendsto.limUnder_eq
  simp [size]

end Sound

lemma sound_raw {τ : Type} {W : σ → Web (Mark.frame F τ)} [∀ i, Lat (W i)] {A : F}
    {p : ∀ i, ℝ → base (W i) A} (h : Sound p) :
    Sound (fun i t => raw (p i t)) := h

lemma sound_pad {τ : Type} {W : σ → Web (Mark.frame F τ)} [∀ i, Lat (W i)] {A : F}
    {p : ∀ i, ℝ → base (W i) A} (L : Layout τ) (h : Sound p) :
    Sound (fun i t => pad L (p i t)) := by
  simp only [pad_eq, paste_eq]
  exact Sound.act _ (Sound.act _ ((sound_raw h).ten (sound_zero ..)))

namespace TestDiff
variable {Δ : (σ → ℝ) →ₗ[ℝ] ℝ}

lemma kills [Nonempty σ] (h : TestDiff Δ) (f : σ → ℝ) (hf : ∀ i j, f i = f j) :
    Δ f = 0 :=
  let ⟨i⟩ := ‹Nonempty σ›
  (congrArg Δ (funext (fun j => hf j i))).trans (h.const _)

lemma same [Nonempty σ] (h : TestDiff Δ) {f g : σ → ℝ}
    (e : ∀ i j, f i - g i = f j - g j) : Δ f = Δ g := by
  rw [← sub_eq_zero, ← map_sub]
  exact h.kills _ e

/-- Passing an upper bound by approximation, using |Δ f| ≤ 2‖f‖. -/
lemma pass_le (h : TestDiff Δ) (f : σ → ℝ) (r C : ℝ)
    (approx : ∀ ε : ℝ, 0 < ε →
      ∃ g : σ → ℝ, Δ g ≤ r ∧ ∀ i, |f i - g i| ≤ ε*C) :
    Δ f ≤ r := by
  have t : Tendsto (fun ε => r + 2*(ε*C)) (𝓝[>] 0) (𝓝 r) := by
    have s : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using ((s.mul_const C).const_mul 2).const_add r
  refine ge_of_tendsto t ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨g,hg,e⟩ := approx ε hε
  have w := (abs_le.mp (h.bound (f := f-g) e)).2
  rw [map_sub] at w
  linarith

end TestDiff
end OAI.NumberTheory.BSD.RADCOM.Enlarge
