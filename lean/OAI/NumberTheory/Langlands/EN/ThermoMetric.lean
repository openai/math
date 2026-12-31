module

public import OAI.NumberTheory.Langlands.EN.ThermoParts
public import Mathlib.Order.Preorder.Chain
import OAI.NumberTheory.Langlands.EntropyTensorBasic
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.PagesBasic
import OAI.NumberTheory.Langlands.Reading.CosetPage

/-!
# Metric interactions of thermals

Two flags always simultaneously admit product coordinates in which the
thermal states at nonnegative times are tensors of anchors. Use this to
compute the polarized pairing and squared distances. In particular,
interactions are bilinear in temperatures even without a cone axiom.

Key relations:
* speed squared = rate of cold subgroup + rate of hot quotient;
* cross (both opposite subgroup/quotient pairs orthogonal) →
  nonnegative pairing;
* cover (both hot and cold parts enlarged) → pairing equal to
  auto-pairing of smaller thermal.
-/

/-!
## Product coordinates simultaneously reading two coset flags
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

open Lab

/-- A finite product layout and a visibility assignment for cosets.
Visibility is chosen antitone on all subgroups, but need only match
the coset partition for selected subgroups (`Reads`).
-/
structure CosetPlate (A : Type) [AddCommGroup A] [Finite A] where
  I : Type
  [fintype : Fintype I]
  L : I → Lab finiteKit
  parts : Parts (.ofFinite A) L
  vis : AddSubgroup A → Set I
  anti : Antitone vis

attribute [instance] CosetPlate.fintype

namespace CosetPlate

variable {A : Type} [AddCommGroup A] [Finite A]

def Reads (p : CosetPlate A) (S : AddSubgroup A) : Prop :=
  ∀ x y : A, x - y ∈ S ↔ ∀ i ∈ p.vis S, p.parts.get i x = p.parts.get i y

lemma exists_chains {u v : Set (AddSubgroup A)}
    (hu : IsChain (· ≤ ·) u) (hv : IsChain (· ≤ ·) v) :
    ∃ p : CosetPlate A, ∀ S ∈ u ∪ v, p.Reads S := by
  obtain ⟨I, inst, pg, vis, anti, -, -, h⟩ := Reading.exists_coset_page _ _ hu hv
  refine ⟨⟨I, fun i => .ofFinite (pg.Letter i),
    ⟨fun i x => pg.enc x i, fun _ => trivial, pg.enc.bijective⟩, vis, anti⟩,
    fun S hS x y => ?_⟩
  rw [← Reading.coset_same, ← h S hS, pg.same_part]

lemma exists_flags {S T U V : AddSubgroup A} (h : S ≤ T) (k : U ≤ V) :
    ∃ p : CosetPlate A, p.Reads S ∧ p.Reads T ∧ p.Reads U ∧ p.Reads V := by
  obtain ⟨p, hp⟩ := exists_chains (.pair h) (.pair k)
  refine ⟨p, hp _ ?_, hp _ ?_, hp _ ?_, hp _ ?_⟩ <;> simp

lemma exists_two (S T : AddSubgroup A) : ∃ p : CosetPlate A, p.Reads S ∧ p.Reads T := by
  obtain ⟨p, h, -, k, -⟩ := exists_flags (le_refl S) (le_refl T)
  exact ⟨p, h, k⟩

end CosetPlate
end OAI.NumberTheory.Langlands.EN

end

/-!
## Thermals on common coset plate

Signed unit weights are the temperature slopes on digits. Pairings are
therefore sums of products of those weights with the digit rates. In
particular we can read off the sign of interactions in the presence
of subgroup relations.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.Langlands.EN.CosetPlate

open Lab

variable {A : Type} [AddCommGroup A] [Finite A] (p : CosetPlate A)
variable {S T U V : AddSubgroup A}

def digit (S : AddSubgroup A) (i : p.I) : ℝ :=
  if i ∈ p.vis S then 1 else 0

def weight (S T : AddSubgroup A) (i : p.I) : ℝ :=
  p.digit S i + p.digit T i - 1

lemma weight_pos_iff (i : p.I) :
    0 < p.weight S T i ↔ i ∈ p.vis S ∧ i ∈ p.vis T := by
  unfold weight digit
  split_ifs with h k k <;> norm_num [h,k]

lemma weight_neg_iff (i : p.I) :
    p.weight S T i < 0 ↔ i ∉ p.vis S ∧ i ∉ p.vis T := by
  unfold weight digit
  split_ifs with h k k <;> norm_num [h,k]

lemma weight_cross (h : S ≤ V) (k : U ≤ T) (i : p.I) :
    0 ≤ p.weight S T i * p.weight U V i := by
  by_contra! neg
  rw [mul_neg_iff] at neg
  simp only [weight_pos_iff, weight_neg_iff] at neg
  rcases neg with ⟨x,y⟩|⟨x,y⟩
  · exact y.1 (p.anti k x.2)
  · exact x.1 (p.anti h y.2)

lemma weight_cover (hst : S ≤ T) (h : U ≤ S) (k : T ≤ V) (i : p.I) :
    p.weight S T i * p.weight U V i = p.weight U V i * p.weight U V i := by
  rcases lt_trichotomy 0 (p.weight U V i) with pos | zero | neg
  · obtain ⟨a,b⟩ := (p.weight_pos_iff _).mp pos
    have t := p.anti k b
    have s := p.anti hst t
    simp [weight, digit, a, b, s, t]
  · rw [← zero, mul_zero, mul_zero]
  · obtain ⟨a,b⟩ := (p.weight_neg_iff _).mp neg
    have s : i ∉ p.vis S := fun hi => a (p.anti h hi)
    have t : i ∉ p.vis T := fun hi => s (p.anti hst hi)
    simp [weight, digit, a, b, s, t]

lemma weight_mul_self (hst : S ≤ T) (i : p.I) :
    p.weight S T i * p.weight S T i = (1 - p.digit S i) + p.digit T i := by
  by_cases hi : i ∈ p.vis T
  · have hs : i ∈ p.vis S := p.anti hst hi
    norm_num [weight, digit, hs, hi]
  · by_cases hs : i ∈ p.vis S <;> norm_num [weight, digit, hs, hi]

variable (G : Geo finiteKit) {a b : ℝ}

lemma rate_quot (hs : p.Reads S) :
    rate G (.ofFinite (A ⧸ S)) = ∑ i, p.digit S i * rate G (p.L i) := by
  rw [← lon_tag G (.coset S), tag, readLine_coset_parts G S p.parts (p.vis S) hs zero_le_one,
    lon_tensPi]
  simp only [lon_anchor, digit]

lemma rate_sub (hs : p.Reads S) :
    rate G (.ofFinite S) = ∑ i, (1 - p.digit S i) * rate G (p.L i) := by
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
  rw [← p.rate_quot G hs, ← rate_parts G p.parts, rate_piece G (.coset S), add_sub_cancel_left]
  rfl

lemma thermo_eq (hs : p.Reads S) (ht : p.Reads T) (ha : 0 ≤ a) :
    thermo G S T a = tensPi p.parts (fun i => anchor G _ (a * p.weight S T i)) :=
  thermo_parts' G _ _ p.parts _ _ hs ht ha

lemma pairing_eq (hs : p.Reads S) (ht : p.Reads T) (hu : p.Reads U) (hv : p.Reads V)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pairing (thermo G S T a) (thermo G U V b) =
      a * b * ∑ i, (p.weight S T i * p.weight U V i) * rate G (p.L i) := by
  rw [p.thermo_eq G hs ht ha, p.thermo_eq G hu hv hb, pairing_tensPi, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [pairing_anchor, lon_anchor]
  ring

end OAI.NumberTheory.Langlands.EN.CosetPlate

end
end

/-!
## Conclusions
-/

public section

namespace OAI.NumberTheory.Langlands.EN

open Lab CosetPlate

variable (G : Geo finiteKit) {A : Type} [AddCommGroup A] [Finite A]
variable {S T U V : AddSubgroup A} {a b : ℝ}

lemma pairing_thermo (h : S ≤ T) (k : U ≤ V) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pairing (thermo G S T a) (thermo G U V b) =
      a * b * pairing (thermo G S T 1) (thermo G U V 1) := by
  obtain ⟨p,s,t,u,v⟩ := exists_flags h k
  rw [p.pairing_eq G s t u v ha hb, p.pairing_eq G s t u v zero_le_one zero_le_one,
    one_mul, one_mul]

lemma pairing_thermo_nonneg (h : S ≤ V) (k : U ≤ T) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ pairing (thermo G S T a) (thermo G U V b) := by
  obtain ⟨p,s,v,u,t⟩ := exists_flags h k
  rw [p.pairing_eq G s t u v ha hb]
  exact mul_nonneg (mul_nonneg ha hb) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (p.weight_cross h k i) (rate_nonneg ..))

lemma pairing_thermo_cover (hst : S ≤ T) (h : U ≤ S) (k : T ≤ V)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pairing (thermo G S T a) (thermo G U V b) =
      pairing (thermo G U V a) (thermo G U V b) := by
  obtain ⟨p,u,s,t,v⟩ := exists_flags h k
  rw [p.pairing_eq G s t u v ha hb, p.pairing_eq G u v u v ha hb]
  simp only [p.weight_cover hst h k]

lemma pairing_thermo_same (h : S ≤ T) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pairing (thermo G S T a) (thermo G S T b) =
      a * b * (rate G (.ofFinite S) + rate G (.ofFinite (A ⧸ T))) := by
  obtain ⟨p,s,t⟩ := exists_two S T
  rw [p.pairing_eq G s t s t ha hb, p.rate_sub G s, p.rate_quot G t]
  simp only [p.weight_mul_self h, add_mul, Finset.sum_add_distrib]

lemma dist_thermo_zero_sq (h : S ≤ T) (ha : 0 ≤ a) :
    dist (thermo G S T a) 0 ^ 2 =
      a ^ 2 * (rate G (.ofFinite S) + rate G (.ofFinite (A ⧸ T))) := by
  rw [← pairing_self, pairing_thermo_same G h ha ha, sq]

lemma dist_thermo_sq (h : S ≤ T) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (thermo G S T a) (thermo G S T b) ^ 2 =
      (a - b) ^ 2 * (rate G (.ofFinite S) + rate G (.ofFinite (A ⧸ T))) := by
  rw [dist_sq_eq, dist_thermo_zero_sq G h ha, dist_thermo_zero_sq G h hb,
    pairing_thermo_same G h ha hb]
  ring

variable (S T)

lemma lon_thermo (a : ℝ) :
    lon (thermo G S T a) = a * (rate G (.ofFinite (A ⧸ T)) - rate G (.ofFinite S)) := by
  rw [thermo, lon_warm, lon_interp _ _ (by norm_num) (by norm_num), lon_readLine,
    lon_readLine, rate_piece G (.coset S)]
  change _ + -a * (_ + rate G (.ofFinite S)) = _
  ring

lemma dist_thermo_scale {c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    dist (thermo G S T (a*c)) (thermo G S T (b*c)) =
      |a - b| * dist (thermo G S T c) 0 := by
  obtain ⟨p,s,t⟩ := exists_two S T
  have hac := mul_nonneg ha hc
  have hbc := mul_nonneg hb hc
  rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg), mul_pow, sq_abs,
    dist_sq_eq, ← pairing_self, ← pairing_self, ← pairing_self,
    p.pairing_eq G s t s t hac hac, p.pairing_eq G s t s t hbc hbc,
    p.pairing_eq G s t s t hac hbc, p.pairing_eq G s t s t hc hc]
  ring

lemma interp_thermo (ha : 0 ≤ a) (hb : 0 ≤ b) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    interp (thermo G S T a) (thermo G S T b) r = thermo G S T ((1-r)*a + r*b) := by
  obtain ⟨p,s,t⟩ := exists_two S T
  have h := add_nonneg (mul_nonneg (sub_nonneg.mpr hr') ha) (mul_nonneg hr hb)
  rw [p.thermo_eq G s t ha, p.thermo_eq G s t hb, p.thermo_eq G s t h, interp_tensPi]
  simp only [interp_anchor _ _ _ _ hr hr', add_mul, mul_assoc]

lemma dilate_thermo [IsCone G] (a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    dilate r (thermo G S T a) = thermo G S T (r*a) := by
  rw [thermo, dilate_warm _ _ hr, dilate_interp, dilate_readLine _ _ _ hr,
    dilate_readLine _ _ _ hr, mul_neg, mul_left_comm, thermo]

end OAI.NumberTheory.Langlands.EN

end
