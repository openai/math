module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Resonance.Hear

/-!
# The Kummer charts force simultaneous primitivity
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Resonance

open Common Orbit.Sieve Duplex Cant Patch Tune
open Nat (Primes)

open scoped West
local notation "Γ" => GalAbs ℚ

variable {p : Primes} {n : ℕ}
local notation "L" => rayField p
local notation "Q" => ZMod (p.val ^ n)
local notation "q" => (p.val ^ n : ℕ)
local notation "Δ" => GLabel p
local notation "X" => Skin p n
local notation "Z" => ℤ_[p]
local notation "J" => refE.cofShape
variable {hp : p.val ≠ 2} {χ : Ch p} (A : Aria hp χ)
local notation "Vq" => J → Q
local notation "S₂" => ({(Subtype.mk 2 Nat.prime_two), p} : Finset Primes)
local notation "Ω" => A.D.space Q

/-! ## Producing solutions from singular classes -/

lemma gauge_ok : Calibrates p A.o :=
  ⟨(gChar_eq_one _).mp (A.o.kills gChar), A.rot⟩

/-- Gauge Kummer coordinate for this aria. -/
def vol (g : Γ) : X →+ Q :=
  tone hp (gauge_ok A) g

lemma vol_smul (g : Γ) (z : Z) (x : X) :
    vol A g (z • x) = red p n z * vol A g x :=
  ZMod.map_smul (vol A g) (red p n z) x

lemma vol_mul (g h : Γ) (x : X) :
    vol A (g * h) x = vol A g x + kappa p n g * vol A h (wake g⁻¹ x) :=
  tone_mul hp _ g h x

lemma vol_beam (x : X) :
    Beam (fun g => vol A g x) (notch hp gIU x) :=
  tone_beam hp _ x

/-- Use the coordinate on x and its conjugate to produce the
finite cocycle (when x is in the part). -/
private def songLine (x : X) (g : Γ) : Vq :=
  key A (vol A g x) (vol A g (flip x))

private lemma front (x : X) (g : Γ) :
    high A (songLine A x g) = vol A g x := high_key ..

private lemma back (x : X) (g : Γ) :
    low A (songLine A x g) = vol A g (flip x) := low_key ..

private lemma songLaw {x : X} (h : Part hp χ x) : Law A.ρ (songLine A x) := by
  have pos g (hg : g ∈ gSub) t :
      songLine A x (g * t) = songLine A x g + act (A.ρ g) (songLine A x t) := by
    apply hi_lo A
    · rw [map_add, high_g A hg, front, front, front, back, vol_mul,
        wake_beta hp (gSub.inv_mem hg), h, beta_inverse hg, inv_inv,
        map_sub, vol_smul, vol_smul]
    · rw [map_add, low_g A hg, back, back, back, front, vol_mul,
        wake_beta hp (gSub.inv_mem hg), Part.back _ _ h, beta_inverse hg, inv_inv,
        map_add, vol_smul, vol_smul]
  have arch t :
      songLine A x (qbarConj * t) =
        songLine A x qbarConj + act (A.ρ qbarConj) (songLine A x t) := by
    apply hi_lo A
    · rw [map_add, high_c, front, front, back, vol_mul, inv_qbarConj, kappa_star, neg_one_mul]
    · rw [map_add, low_c, back, back, front, vol_mul, inv_qbarConj, kappa_star, neg_one_mul]
      rw [show wake qbarConj (flip x) = _ from flip_flip _]
  intro g t
  rcases gSub_cases g with hg | hg
  · exact pos _ hg t
  · rw [show g = qbarConj * (qbarConj * g) by rw [← mul_assoc, qbarConj_mul_qbarConj, one_mul],
      mul_assoc qbarConj _ t, arch, pos _ hg t, arch (qbarConj * g),
      act_add, map_mul A.ρ qbarConj (qbarConj * g),
      mul_act, add_assoc]

private lemma song_rel {x : X} (h : Part hp χ x) (hx : x ∈ V L q) :
    Relative S₂ A.ρ (songLine A x) where
  law := songLaw A h
  continuous :=
    (((tone_lc hp (gauge_ok A) x).prodMk (tone_lc hp _ (flip x))).comp
      (fun s => key A s.1 s.2)).continuous
  quiet r hr g hg := by
    obtain ⟨h2, rp⟩ := (omitted _).mp hr
    have s := shell_V (n := n) hp
    have hz (y : X) (hy : y ∈ V L q) : vol A g y = 0 :=
      (vol_beam A y).quiet (s.stable.mask_mem _ _ _ hy) h2 rp hg
    apply hi_lo A
    · rw [map_zero, front, hz _ hx]
    · rw [map_zero, back, hz _ (s.reflect hx)]
  arch := by
    apply hi_lo A
    · rw [map_zero, front]
      exact tone_arch ..
    · rw [map_zero, back]
      exact tone_arch ..

/-- Since `songLine` hears the notch and this acts by a unit,
all projected singular classes are obtained by `hear`. -/
theorem hear_onto {b : Δ} (hb : Anchors p b) (hon : On b χ) :
    LinearMap.range (hear A) = upper n hp χ := by
  apply le_antisymm
  · rintro _ ⟨s, rfl⟩
    exact into A hb hon s
  · intro x hx
    obtain ⟨hx, h⟩ := (upper_iff _ _).mp hx
    apply volume_unit (H := (LinearMap.range (hear A)).toAddSubgroup)
      (trem_unit hp gN_gIU hon.1)
    rw [← part_notch h gN_gIU]
    let s : Ω := ⟨_, (model_finite A _).mpr (song_rel A h hx)⟩
    refine ⟨s, (heard A s).unique ?_⟩
    exact (vol_beam A x).congr fun g _ => (front A x g).symm

/-! ## The second column and desmoothing exactly -/

/-- The second column. -/
def strain : A.D.space Z :=
  ⟨_, (A.model.rel _).mpr A.zRel⟩

/-- Second column reduced. -/
def strainCut : Ω :=
  A.D.relay (down n) (strain A)

lemma strain_high (g : Γ) :
    high A (sample A (strainCut A) g) = red p n (A.Y Z (A.z g)).re :=
  high_down A _

private lemma vol_cl (g : Γ) (x : Lˣ) (d : Δ) :
    vol A g (sweep hp d (cl q x)) =
      red p n (A.o.k p g ((spin hp).symm d x)) := by
  rw [sweep_cl]
  exact tone_cl hp (gauge_ok A) g _

private lemma re_part (a : Z) (w : O p) :
    ((1 + gI) * (a • w)).re = w.re * a - w.im * a := by
  simp
  ring

private lemma re_sum (f : Δ → O p) :
    (∑ d, f d).re = ∑ d, (f d).re :=
  map_sum (QuadraticAlgebra.reₗ _ _) f Finset.univ

/-- The Kummer image of the second column is exactly the projected y,
times the tame order / smoothing knot. -/
theorem loud {u : Gauss ℤ} (hu : Quarter p u) (hχ : χ.1 gIU ≠ 1) :
    (knot u : Z) • hear A (strainCut A) =
      (Duplex.order p : Z) • voice hp χ (cl q (rayOrigin hu hp)) := by
  obtain ⟨r, _, hr, h⟩ := A.pitch hu
  apply peel hp hχ hu (show Steps u χ r from hr)
  rw [← map_smul]
  apply (heard A _).unique
  refine (vol_beam A _).congr fun g _ => ?_
  rw [sample_smul, map_smul (high A), strain_high, smul_eq_mul, ← map_mul,
    ← smul_eq_mul r, ← QuadraticAlgebra.re_smul, h,
    voice_apply, smul_smul, mul_comm _ (gain hp), gain_mul, one_smul,
    theta_real hu, map_sum, Finset.mul_sum, re_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_sub, vol_smul, vol_smul, vol_cl, re_part, map_sub, map_mul, map_mul]
  rfl

/-! ## Kummer charts -/

/-- Both columns together. -/
def pair : Fin 2 → A.D.space Z :=
  ![rod A, strain A]

lemma pair_credit : A.D.Credit (fun j => (pair A j).val) A.h := by
  convert A.credit using 1
  funext j
  fin_cases j <;> rfl

lemma pair_le (H : Submodule Z Ω) :
    cols A.D (pair A) n ≤ H ↔ rodCut A ∈ H ∧ strainCut A ∈ H := by
  rw [cols, Submodule.map_le_iff_le_comap, Fintype.range_linearCombination, Submodule.span_le]
  constructor
  · intro h
    exact ⟨h ⟨0, rfl⟩, h ⟨1, rfl⟩⟩
  · rintro ⟨h0, h1⟩ _ ⟨i, rfl⟩
    fin_cases i
    · exact h0
    · exact h1

variable {u : Gauss ℤ}

/-- Exact preimage of the projected orbit span. -/
lemma pair_rel (hu : Quarter p u) (hχ : χ.1 gIU ≠ 1) :
    (ringUnit n hp hu χ).comap (hear A) = cols A.D (pair A) n := by
  have hi : ringUnit n hp hu χ = (cols A.D (pair A) n).map (hear A) := by
    refine eq_of_forall_ge_iff fun H => ?_
    rw [Submodule.map_le_iff_le_comap, pair_le, Submodule.mem_comap, Submodule.mem_comap,
      rod_kills, and_iff_right (H.zero_mem)]
    exact ringUnit_test hp hu χ _ (loud A hu hχ) H
  rw [hi, Submodule.comap_map_eq]
  apply sup_eq_left.mpr
  intro s hs
  obtain ⟨z, rfl⟩ := via_rod A s hs
  exact Submodule.smul_mem _ z ((pair_le A _).mp le_rfl).1

/-- Kummer chart at a selected character, all levels including n=0. -/
def chart (hu : Quarter p u) {b : Δ} (hb : Anchors p b) (hon : On b χ)
    (m : ℕ) : Chart A.D (pair A) m where
  «X» := Skin p m
  V := upper m hp χ
  U := lowerUnit m hp χ
  «J» := ringUnit m hp hu χ
  s := hear A
  onto := hear_onto A hb hon
  rels := pair_rel A hu hon.1
  units := by
    filter_upwards [decay_upper hp χ m] with _ e
    intro h
    have el : (hear A).comp (A.D.relay (drop h)) = (decay h).comp (hear A) :=
      LinearMap.ext (hear_drop A h)
    rw [el, LinearMap.range_comp, hear_onto A hb hon]
    exact e h

lemma chart_rule (hu : Quarter p u) {b : Δ} (hb : Anchors p b) (hon : On b χ) :
    Rule (logIndex hp hu χ) (classIndex hp χ) (A.D.volume ≠ ⊥ ∧ IsUnit A.h) := by
  refine rule ?_ (pair_credit A) (chart A hu hb hon)
  have card := (A.Y Z).finrank_eq
  rw [Module.finrank_pi] at card
  have size : Fintype.card J = 2 :=
    card.trans (QuadraticAlgebra.finrank_eq_two _ _)
  rw [Fintype.card_fin]
  have h := A.model.size
  rwa [size] at h

/-- Simultaneous determinant test at augmentation, odd p. -/
theorem pressure (hp : p.val ≠ 2) : Pressure hp := by
  intro b hb A
  obtain ⟨u, hu⟩ := quarter_exists hp
  have := finite_ch hp
  let := Fintype.ofFinite (Choir b)
  obtain ⟨c, pos, balance⟩ := score hp hu hb
  exact force (fun i : Choir b => chart_rule (A i) hu hb i.2) c pos balance

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Resonance
