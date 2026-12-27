module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Resonance.Depth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Character

/-!
# Character decomposition of the masked part
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Resonance

open Common Orbit.Sieve Duplex
open Nat (Primes)

section

/-! ## Simultaneous projection as a product decomposition -/

variable {X I : Type} [AddCommGroup X] [Fintype I]

/-- For a shell H we decompose P(H) into the pieces E(i)(H). -/
structure Octave (P : AddMonoid.End X) (E : I → AddMonoid.End X) (H : AddSubgroup X) : Prop where
  inside : H.map P ≤ H
  sum_id (x : X) (hx : x ∈ H.map P) : ∑ i, E i x = x
  piece (i) : H.map (E i) ≤ H.map P
  fix_piece (i) {x} (hx : x ∈ H.map (E i)) : E i x = x
  disjoint (i j) (h : i ≠ j) {x} (hx : x ∈ H.map (E j)) : E i x = 0

namespace Octave
variable {P : AddMonoid.End X} {E : I → AddMonoid.End X} {H K : AddSubgroup X}

/-- Coordinates identify P(H) with the product. -/
def equiv (h : Octave P E H) :
    H.map P ≃ ((i : I) → H.map (E i)) where
  toFun x i := ⟨E i x, H.mem_map_of_mem _ (h.inside x.2)⟩
  invFun y := ⟨∑ i, (y i).val, (H.map P).sum_mem fun i _ => h.piece i (y i).2⟩
  left_inv x := Subtype.ext (h.sum_id x x.2)
  right_inv y := by
    funext i
    apply Subtype.ext
    change E i (∑ j, (y j).val) = _
    rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), h.fix_piece i (y i).2]
    exact fun j _ hj => h.disjoint i j hj.symm (y j).2

theorem count (h : Octave P E H) :
    Nat.card (H.map P) = ∏ i, Nat.card (H.map (E i)) := by
  rw [Nat.card_congr h.equiv, Nat.card_pi]

private lemma mult (f : AddMonoid.End X) (hle : H ≤ K) :
    Nat.card (H.map f) * (H.map f).relIndex (K.map f) = Nat.card (K.map f) := by
  simpa only [AddSubgroup.relIndex_bot_left] using
    AddSubgroup.relIndex_mul_relIndex ⊥ (H.map f) _ bot_le (AddSubgroup.map_mono hle)

theorem prod_index [Finite K] (h : Octave P E H) (k : Octave P E K) (hle : H ≤ K) :
    ∏ i, (H.map (E i)).relIndex (K.map (E i)) = (H.map P).relIndex (K.map P) := by
  have : Finite H := Finite.of_injective _ (AddSubgroup.inclusion_injective hle)
  have := finite_map H P
  apply mul_left_cancel₀ (Nat.card_pos (α := H.map P)).ne'
  rw [mult P hle, h.count, k.count, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => mult (E i) hle

end Octave

end

open scoped West

variable {p : Primes} {n : ℕ}
local notation "Δ" => GLabel p
local notation "X" => Skin p n
local notation "Z" => ℤ_[p]

section

/-! ## Character projectors -/

/-- Values of the character. -/
def song (χ : Ch p) : Δ →* O p :=
  (Units.coeHom _).comp χ.1

lemma song_star (χ : Ch p) (d : Δ) :
    song χ (star d) = star (song χ d) :=
  congrArg Units.val (ch_star χ d)

variable (hp : p.val ≠ 2)

/-- Reciprocal of |Δ|. -/
def gain (hp : p.val ≠ 2) : Z :=
  ((isUnit_card_label p hp).unit⁻¹).val

lemma gain_mul : gain hp * Duplex.order p = 1 :=
  Units.inv_mul (isUnit_card_label p hp).unit

variable (χ : Ch p)

/-- $d(x+i\bar x)=χ(d)^{-1}(x+i\bar x)$, real coordinate. -/
def Part (x : X) : Prop :=
  ∀ d : Δ, sweep hp d x =
    (song χ d⁻¹).re • x - (song χ d⁻¹).im • flip x

lemma Part.back {x : X} (h : Part hp χ x) (d : Δ) :
    sweep hp d (flip x) =
      (song χ d⁻¹).re • flip x + (song χ d⁻¹).im • x := by
  rw [sweep_flip, h, map_sub, volume_map, volume_map, flip_flip, ← star_inv, song_star]
  simp

/-- Isotypic projector in $\{x+i\bar x\}$. -/
def voice : AddMonoid.End X where
  toFun x := gain hp • ∑ d : Δ,
    ((song χ d).re • sweep hp d x -
      (song χ d).im • sweep hp d (flip x))
  map_zero' := by simp
  map_add' x y := by
    simp only [map_add, smul_add, add_sub_add_comm, Finset.sum_add_distrib]

lemma voice_apply (x : X) :
    voice hp χ x = gain hp • ∑ d : Δ,
      ((song χ d).re • sweep hp d x -
        (song χ d).im • sweep hp d (flip x)) := rfl

lemma voice_back (x : X) :
    flip (voice hp χ x) = gain hp • ∑ d : Δ,
      ((song χ d).re • sweep hp d (flip x) +
        (song χ d).im • sweep hp d x) := by
  rw [voice_apply, volume_map, map_sum]
  congr 1
  refine Fintype.sum_equiv Equiv.Perm.star _ _ fun d => ?_
  change _ = (song χ (star d)).re • _ + (song χ (star d)).im • _
  rw [map_sub, volume_map, volume_map, flip_sweep, flip_sweep, flip_flip, song_star]
  simp [sub_eq_add_neg]

lemma volume_end (f : AddMonoid.End X) (z : Z) (x : X) : f (z • x) = z • f x :=
  volume_map _ _ _

lemma part_voice (x : X) : Part hp χ (voice hp χ x) := by
  intro d
  rw [voice_back, voice_apply, volume_end, map_sum,
    smul_comm (song χ d⁻¹).re, smul_comm (song χ d⁻¹).im, ← smul_sub]
  congr 1
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine (Fintype.sum_equiv (Equiv.mulLeft d⁻¹) _ _ ?_).symm
  intro e
  dsimp only [Equiv.coe_mulLeft]
  rw [map_sub, volume_end, volume_end, ← acts_mul, ← acts_mul, mul_inv_cancel_left,
    map_mul]
  simp
  module

lemma voice_shift (x : X) (e : Δ) :
    voice hp χ (sweep hp e x) = gain hp • ∑ d : Δ,
      (((song χ d * song χ e⁻¹).re • sweep hp d x) -
        (song χ d * star (song χ e⁻¹)).im • sweep hp d (flip x)) := by
  rw [voice_apply, flip_sweep]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 1
  · refine (Fintype.sum_equiv (Equiv.mulRight e⁻¹) _ _ ?_).symm
    intro d
    dsimp only [Equiv.coe_mulRight]
    rw [← acts_mul, inv_mul_cancel_right, map_mul]
  · refine (Fintype.sum_equiv (Equiv.mulRight (star e)⁻¹) _ _ ?_).symm
    intro d
    dsimp only [Equiv.coe_mulRight]
    rw [← acts_mul, inv_mul_cancel_right, map_mul, ← star_inv, song_star]

lemma voice_shift_real {x : X} (hx : flip x = x) (e : Δ) :
    voice hp χ (sweep hp e x) =
      ((song χ e⁻¹).re + (song χ e⁻¹).im) • voice hp χ x := by
  rw [voice_shift, voice_apply, hx, smul_comm _ (gain hp)]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp
  module

lemma voice_kill (x : X) {e : Δ} (h : χ.1 e = 1) :
    voice hp χ (delta (sweep hp) e x) = 0 := by
  have t : song χ e⁻¹ = 1 := by
    change (χ.1 _).val = _
    rw [map_inv, h, inv_one]
    rfl
  rw [delta_apply, map_sub, voice_shift, t, voice_apply]
  simp

end

section

/-! ## Projector orthogonality -/

private def catchRe (x y : X) : O p →+ X where
  toFun z := z.re • x - z.im • y
  map_zero' := by simp
  map_add' := by simp [add_smul, add_sub_add_comm]

variable (hp : p.val ≠ 2)

private lemma catchRe_order (x y : X) :
    gain hp • catchRe x y (Duplex.order p) = x := by
  change _ • ((Duplex.order p : O p).re • x - _ • y) = _
  rw [QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast, zero_smul, sub_zero,
    smul_smul, gain_mul, one_smul]

private lemma cross (χ ψ : Ch p) {x : X} (h : Part hp ψ x) :
    voice hp χ x =
      gain hp • catchRe x (flip x) (∑ d, song (χ / ψ) d) := by
  rw [voice_apply, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  have hs : song (χ / ψ) d = song χ d * song ψ d⁻¹ := by
    change (χ.1 d / ψ.1 d).val = (χ.1 d).val * (ψ.1 d⁻¹).val
    rw [map_inv, div_eq_mul_inv]
    rfl
  rw [hs, h, Part.back hp ψ h]
  simp [catchRe]
  module

lemma voice_fix (χ : Ch p) {x : X} (h : Part hp χ x) : voice hp χ x = x := by
  rw [cross hp χ χ h, div_self']
  simp only [show ∀ d : Δ, song 1 d = 1 from fun _ => rfl, Finset.sum_const,
    Finset.card_univ, nsmul_one, ← Nat.card_eq_fintype_card]
  exact catchRe_order hp x _

lemma voice_zero {χ ψ : Ch p} (hne : χ ≠ ψ) {x : X} (h : Part hp ψ x) :
    voice hp χ x = 0 := by
  have he : ∑ d, song (χ / ψ) d = 0 := sum_d _ (div_ne_one.mpr hne)
  rw [cross hp χ ψ h, he, map_zero, smul_zero]

lemma voice_all [Fintype (Ch p)] (x : X) :
    ∑ χ, voice hp χ x = x := by
  simp only [voice_apply, ← Finset.smul_sum]
  change gain hp • (∑ χ, ∑ d, catchRe (sweep hp d x) (sweep hp d (flip x)) (song χ d)) = x
  rw [Finset.sum_comm]
  simp only [← map_sum]
  rw [Fintype.sum_eq_single 1]
  · simp only [map_one, Finset.sum_const, Finset.card_univ, nsmul_one, card_ch hp]
    exact catchRe_order hp x _
  · intro d hd
    rw [show ∑ χ, song χ d = 0 from sum_ch hp hd, map_zero]

end

/-! ## Shell splitting -/

/-- Eigenvalue of $2-d-d^{-1}$ on the component when d has norm one. -/
def trem (χ : Ch p) (d : Δ) : Z :=
  (song χ d - 1).norm

lemma song_inv (χ : Ch p) {d : Δ} (hd : gN d = 1) :
    song χ d⁻¹ = star (song χ d) := by
  rw [← song_star, inv_eq_of_mul_eq_one_right (norm_one.mp hd)]

lemma trem_eq (χ : Ch p) {d : Δ} (hd : gN d = 1) :
    trem χ d = 2 - (song χ d).re - (song χ d).re := by
  have he : algebraMap Z (O p) (trem χ d) =
      1 + 1 - song χ d - song χ d⁻¹ := by
    rw [trem, gN_in, star_sub, star_one, ← song_inv χ hd, sub_mul, mul_sub,
      ← map_mul, mul_inv_cancel, map_one]
    ring
  rw [song_inv χ hd] at he
  simpa [one_add_one_eq_two] using congrArg QuadraticAlgebra.re he

lemma trem_unit (hp : p.val ≠ 2) {χ : Ch p} {d : Δ} (hd : gN d = 1) (hn : χ.1 d ≠ 1) :
    IsUnit (trem χ d) :=
  (ch_apart hp χ hd hn).map QuadraticAlgebra.norm

variable {hp : p.val ≠ 2} {χ : Ch p}

lemma part_notch {x : X} (h : Part hp χ x) {d : Δ} (hd : gN d = 1) :
    notch hp d x = trem χ d • x := by
  rw [notch_apply, h d, h d⁻¹, inv_inv, song_inv χ hd, trem_eq χ hd]
  simp
  module

lemma volume_unit {H : AddSubgroup X} {x : X} {z : Z} (hu : IsUnit z)
    (hz : z • x ∈ H) : x ∈ H := by
  obtain ⟨u, hu⟩ := hu.exists_left_inv
  simpa only [smul_smul, hu, one_smul] using volume_mem u hz

/-- Every selected component of a stable subgroup lives in its mask. -/
lemma part_mask {H : AddSubgroup X} (hs : Stable (sweep hp) H) {x : X}
    (h : Part hp χ x) (hx : x ∈ H)
    {b : Δ} (hb : gN b = 1) (hon : On b χ) :
    x ∈ H.map (mask (sweep hp) gIU b) := by
  apply volume_unit ((trem_unit hp hb hon.2).mul (trem_unit hp gN_gIU hon.1))
  rw [← smul_smul, ← part_notch h gN_gIU, ← volume_end, ← part_notch h hb]
  rw [notch, mask_apply, notch, mask_apply, delta_delta _ gIU⁻¹ b]
  exact H.mem_map_of_mem _ (hs.delta_mem _ _ (hs.delta_mem _ _ hx))

lemma part_mask_top {x : X} (h : Part hp χ x)
    {b : Δ} (hb : gN b = 1) (hon : On b χ) :
    ∃ y, mask (sweep hp) gIU b y = x := by
  obtain ⟨y, _, hy⟩ := part_mask (H := ⊤) (fun _ _ _ => trivial) h trivial hb hon
  exact ⟨_, hy⟩

lemma Shell.contains {H : AddSubgroup X} (hs : Shell hp H) (χ : Ch p) :
    H.map (voice hp χ) ≤ H := by
  rintro _ ⟨x, hx, rfl⟩
  change voice hp χ x ∈ H
  rw [voice_apply]
  exact volume_mem _ (H.sum_mem fun d _ => H.sub_mem
    (volume_mem _ (hs.stable _ _ hx))
    (volume_mem _ (hs.stable _ _ (hs.reflect hx))))

/-- Selected components. -/
abbrev Choir (b : Δ) := {χ // On b χ}

/-- The simultaneous Kummer count decomposes over precisely the selected components. -/
theorem Shell.octave {H : AddSubgroup X} (hs : Shell hp H)
    {b : Δ} (hb : gN b = 1) [Fintype (Choir b)] :
    Octave (mask (sweep hp) gIU b) (fun i : Choir b => voice hp i.1) H where
  inside := by
    rintro _ ⟨x, hx, rfl⟩
    exact hs.stable.mask_mem _ _ _ hx
  sum_id x hx := by
    have := finite_ch hp
    let := Fintype.ofFinite (Ch p)
    refine Eq.trans ?_ (voice_all hp x)
    refine Fintype.sum_of_injective _ Subtype.val_injective _ _ ?_ (fun _ => rfl)
    intro χ h
    obtain ⟨y, _, rfl⟩ := hx
    change voice hp χ (mask (sweep hp) gIU b y) = 0
    rw [mask_apply]
    by_cases ha : χ.1 gIU = 1
    · exact voice_kill hp χ _ ha
    by_cases hc : χ.1 b = 1
    · rw [delta_delta]
      exact voice_kill hp χ _ hc
    exact False.elim (h ⟨⟨χ, ha, hc⟩, rfl⟩)
  piece i := by
    rintro _ ⟨x, hx, rfl⟩
    exact part_mask hs.stable (part_voice hp i.1 _)
      (hs.contains i.1 ⟨x, hx, rfl⟩) hb i.2
  fix_piece i := by
    rintro _ ⟨x, _, rfl⟩
    exact voice_fix _ _ (part_voice hp i.1 x)
  disjoint i j hij := by
    rintro _ ⟨x, _, rfl⟩
    exact voice_zero hp (fun h => hij (Subtype.ext h)) (part_voice hp j.1 x)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Resonance
