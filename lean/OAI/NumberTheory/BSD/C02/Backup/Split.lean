module

public import OAI.NumberTheory.HeckeWeil.AR.Busemann
public import OAI.NumberTheory.HeckeWeil.AR.WBT
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02.Backup

open HeckeWeil.AR Filter
open scoped Topology

/-- Binary sum and grading with cost descent and upper and lower witnesses. -/
structure Split (X Y Z : Type*) [WBT X] [WBT Y] [WBT Z] where
  add : X → Y → Z
  first : Z → X
  last : Z → Y
  p : ℝ
  q : ℝ
  hp : 0 ≤ p
  hq : 0 ≤ q
  one : p + q = 1
  zero : add 0 0 = 0
  mono {x x' y y'} : x ≤ x' → y ≤ y' → add x y ≤ add x' y'
  dist_sq_add x y x' y' :
    dist (add x y) (add x' y') ^ 2 = p * dist x x' ^ 2 + q * dist y y' ^ 2
  dist_sq_ge x y z :
    p * dist x (first z) ^ 2 + q * dist y (last z) ^ 2 ≤ dist (add x y) z ^ 2
  upper z : ∃ y, z ≤ add (first z) y
  lower z : ∃ x, add x (last z) ≤ z

namespace Split
variable {X Y Z : Type*} [WBT X] [WBT Y] [WBT Z] (s : Split X Y Z)

def gain (x : X) (y : Y) (z : Z) : ℝ :=
  pair (s.add x y) z - (s.p * pair x (s.first z) + s.q * pair y (s.last z))

lemma size_sq_add (x : X) (y : Y) :
    size (s.add x y) ^ 2 = s.p * size x ^ 2 + s.q * size y ^ 2 := by
  simpa only [s.zero, dist_origin] using s.dist_sq_add x y 0 0

lemma pair_add (x : X) (y : Y) (x' : X) (y' : Y) :
    pair (s.add x y) (s.add x' y') = s.p * pair x x' + s.q * pair y y' := by
  rw [pair_eq, s.size_sq_add, s.size_sq_add, s.dist_sq_add, pair_eq, pair_eq]
  ring

lemma size_sq_ge (z : Z) :
    s.p * size (s.first z) ^ 2 + s.q * size (s.last z) ^ 2 ≤ size z ^ 2 := by
  simpa only [s.zero, dist_origin_left] using s.dist_sq_ge 0 0 z

lemma gain_le (x : X) (y : Y) (z : Z) :
    s.gain x y z ≤ size z ^ 2 / 2 := by
  rw [gain, pair_eq, s.size_sq_add, pair_eq, pair_eq]
  cash [s.hp, s.hq, s.dist_sq_ge x y z]

lemma gain_anti_left {x x' : X} (hx : x ≤ x') (y : Y) (z : Z) :
    s.gain x' y z ≤ s.gain x y z := by
  obtain ⟨y', hz⟩ := s.upper z
  have e := pair_mono_diff (s.mono hx (le_refl y)) hz
  rw [s.pair_add, s.pair_add] at e
  unfold gain
  cash

lemma gain_mono_right (x : X) {y y' : Y} (hy : y ≤ y') (z : Z) :
    s.gain x y z ≤ s.gain x y' z := by
  obtain ⟨x', hz⟩ := s.lower z
  have e := pair_mono_diff (s.mono (le_refl x) hy) hz
  rw [s.pair_add, s.pair_add] at e
  unfold gain
  cash

lemma gain_nonneg {x : X} {y : Y} (hx : x ≤ 0) (hy : 0 ≤ y) (z : Z) :
    0 ≤ s.gain x y z := calc
  0 = s.gain 0 0 z := by simp [gain, s.zero]
  _ ≤ s.gain x 0 z := s.gain_anti_left hx _ _
  _ ≤ _ := s.gain_mono_right _ hy _

lemma gain_approx_nonneg {x x' : X} {y y' : Y} {ε : ℝ}
    (hx : x' ≤ 0) (hy : 0 ≤ y') (d : dist x x' ≤ ε) (e : dist y y' ≤ ε) (z : Z) :
    -(2 * ε * size z) ≤ s.gain x y z := by
  have h : dist (s.add x y) (s.add x' y') ≤ ε := by
    apply le_of_sq_le_sq _ (dist_nonneg.trans d)
    rw [s.dist_sq_add]
    exact (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg d 2) s.hp)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg e 2) s.hq)).trans_eq
        (by rw [← add_mul, s.one, one_mul])
  let g := s.add (s.first z) (s.last z)
  have kg : size g ≤ size z := le_of_sq_le_sq
    ((s.size_sq_add _ _).trans_le (s.size_sq_ge z)) (size_nonneg _)
  have gn := s.gain_nonneg hx hy z
  rw [gain, ← s.pair_add] at gn ⊢
  cash [abs_pair_sub_left (s.add x y) (s.add x' y') z,
    abs_pair_sub_left (s.add x y) (s.add x' y') g, size_nonneg g,
    (@dist_nonneg _ _ (s.add x y) (s.add x' y'))]

/-- Send two test velocities apart to read both grades of a target.
If shifting the two components produces the combined test, with each shifted
ray point close to its respective side of zero, the Busemann pairings approximately
average up to explicit corrections linear in the lengths of the grades. -/
lemma pair_split (F : Tits X) (G : Tits Y) (H : Tits Z) (z : Z)
    {a b ε : ℝ} (hε : 0 ≤ ε)
    (fx : ∀ t : ℝ, 0 < t → ∃ x ≤ anchor (-(a*t)), dist (F t) x ≤ ε*t)
    (gy : ∀ t : ℝ, 0 < t → ∃ y ≥ anchor (-(b*t)), dist (G t) y ≤ ε*t)
    (comb : ∀ t : ℝ, 0 < t → H t = s.add (shift (F t) (a*t)) (shift (G t) (b*t))) :
    |rayPair H z -
        (s.p * (rayPair F (s.first z) + a * len (s.first z)) +
         s.q * (rayPair G (s.last z) + b * len (s.last z)))| ≤ 2 * ε * size z := by
  let L :=
    rayPair H z -
      (s.p * (rayPair F (s.first z) + a * len (s.first z)) +
       s.q * (rayPair G (s.last z) + b * len (s.last z)))
  have lim : Tendsto (fun t => s.gain
      (shift (F t) (a*t)) (shift (G t) (b*t)) z / t) atTop (𝓝 L) := by
    refine (((tendsto_pair_apply H z).sub
      ((((tendsto_pair_apply F _).add_const _).const_mul s.p).add
        (((tendsto_pair_apply G _).add_const _).const_mul s.q)))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [gain, ← comb t ht, pair_shift_left, pair_shift_left]
    field_simp
  change |L| ≤ _
  refine abs_le.mpr ⟨?_, ?_⟩
  · apply ge_of_tendsto lim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    obtain ⟨x, hx, dx⟩ := fx t ht
    obtain ⟨y, hy, dy⟩ := gy t ht
    have hx' : shift x (a*t) ≤ 0 := shift_le_iff.mpr hx
    have hy' : 0 ≤ shift y (b*t) := le_shift_iff.mpr hy
    apply (le_div_iff₀ ht).mpr
    rw [show -(2 * ε * size z) * t = -(2 * (ε*t) * size z) by ring]
    exact s.gain_approx_nonneg hx' hy' (by rwa [dist_shift]) (by rwa [dist_shift]) z
  · apply le_trans (b := 0) _ (mul_nonneg (by positivity) (size_nonneg _))
    apply le_of_tendsto_of_tendsto lim
      ((tendsto_const_nhds (x := size z ^ 2 / 2)).div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact div_le_div_of_nonneg_right (s.gain_le ..) ht.le

end Split
end OAI.NumberTheory.BSD.C02.Backup
