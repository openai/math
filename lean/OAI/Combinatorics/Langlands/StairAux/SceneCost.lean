module

public import OAI.Combinatorics.Langlands.StairAux.Scene
import OAI.NumberTheory.Langlands.Dot

/-!
# Cost for showing a jittered request on a scene

On the scene additionally showing a request of player `i`, its actual
digits differ in small mass from the intended digits according to the layer seats.
Indeed in gain convention a player's request must carry all their seats
outside the last layer. Therefore those seats have mass at most the request,
hence at most the player's budget. Seat mass is independent of scene;
thus summed deficits to budget are at most the last layer cost.
-/

noncomputable section
namespace OAI.Combinatorics.Langlands.StairAux

open NumberTheory.Langlands

variable {D ι G : Type} [AddCommGroup G] {s : StairSide} {p : Page G D}

theorem Shows.same {X : AddSubgroup G} {u : Set D} (h : Shows s p X u) (x y : G) :
    x - y ∈ X ↔ ∀ d ∈ flip s u, p.enc x d = p.enc y d := by
  rw [← p.same_part, h, Reading.coset_same]

private theorem spark {d} (hd : p.weight d ≠ 0) :
    ∃ x : G, p.enc x d ≠ p.enc 0 d ∧ ∀ i ≠ d, p.enc x i = p.enc 0 i := by
  classical
  cases subsingleton_or_nontrivial (p.Letter d)
  · let : Unique (p.Letter d) := ⟨⟨p.enc 0 d⟩, fun _ ↦ Subsingleton.elim ..⟩
    simp [Page.weight] at hd
  obtain ⟨y, hy⟩ := exists_ne (p.enc 0 d)
  obtain ⟨x, hx⟩ := p.enc.surjective (Function.update (p.enc 0) d y)
  exact ⟨x, by rwa [hx, Function.update_self], fun i hi ↦ by rw [hx, Function.update_of_ne hi]⟩

private theorem seat_mem {X Y Z : AddSubgroup G} {u v w : Set D}
    (hu : Shows s p X u) (hv : Shows s p Y v) (hw : Shows s p Z w)
    (gain : Gain s X Y Z)
    (d : D) (hd : p.weight d ≠ 0) (du : d ∉ u) (dv : d ∈ v) : d ∈ w := by
  by_contra dw
  obtain ⟨x, ne, eq⟩ := spark hd
  have same (t : Set D) (dt : d ∉ t) (i : D) (it : i ∈ t) :
      p.enc x i = p.enc 0 i := eq i (fun e ↦ dt (e ▸ it))
  cases s with
  | line =>
    have h : x - 0 ∈ Y :=
      gain ⟨(hu.same ..).mpr (same _ du), (hw.same ..).mpr (same _ dw)⟩
    exact ne ((hv.same ..).mp h d dv)
  | col =>
    have h := (hv.same ..).mpr (same vᶜ (fun n ↦ n dv))
    obtain ⟨a, ha, b, hb, he⟩ := AddSubgroup.mem_sup.mp (gain h)
    rw [sub_zero] at he
    have m : x - b ∈ X := by rwa [← he, add_sub_cancel_right]
    exact ne (((hu.same ..).mp m d du).trans ((hw.same b 0).mp (by rwa [sub_zero]) d dw))

private def bit (u : Set D) : D → ℝ := u.indicator 1

private theorem bit_mem {u : Set D} {d} (h : d ∈ u) : bit u d = 1 :=
  Set.indicator_of_mem h _

private theorem bit_not {u : Set D} {d} (h : d ∉ u) : bit u d = 0 :=
  Set.indicator_of_notMem h _

private theorem bit_compl (u : Set D) (d) : bit uᶜ d = 1 - bit u d := by
  by_cases h : d ∈ u <;> simp [bit, h]

variable [Finite G]

private theorem claimed [Fintype D] {X : AddSubgroup G} {u : Set D} (h : Shows s p X u) :
    ∑ d, p.weight d * bit u d = mass s X := by
  have read : ∑ d, p.weight d * bit (flip s u) d = Real.log X.index := by
    unfold Shows at h
    simpa only [bit, Page.dot, Pi.one_apply, mul_one, h, Partn.mass, Reading.coset_count] using
      p.dot_indicator_one (flip s u)
  cases s with
  | line => exact read
  | col =>
    simp only [flip, bit_compl, mul_sub, mul_one, Finset.sum_sub_distrib, p.sum_weight] at read
    rw [← X.card_mul_index, Nat.cast_mul, Real.log_mul] at read
    · rw [mass]; linarith
    · exact_mod_cast Nat.card_pos.ne'
    · exact_mod_cast AddSubgroup.index_ne_zero_of_finite

namespace Scene

variable [Fintype ι] {ys : ι → Set (AddSubgroup G)} {n : ℕ} {cost : ℝ}
variable {z : Plan s ys n cost} (r : Scene z)

private def early : Set r.D := {d | r.layer d < n}
private def good (i : ι) : Set r.D := {d | d ∈ r.early ∧ r.seat d = i}
private def share (i : ι) : ℝ := ∑ d, r.page.weight d * bit (r.good i) d

private theorem share_eq (r' : Scene z) (i : ι) : r.share i = r'.share i := by
  let f := bit {j | j < n ∧ z.who j = i} ∘ Function.invFun (level s n)
  have eq (r : Scene z) : r.share i = ∑ d, r.page.weight d * f (r.slope d) :=
    Finset.sum_congr rfl fun d _ ↦ by
      unfold f slope
      rw [Function.comp_apply, Function.comp_apply, Function.leftInverse_invFun level_inj]
      rfl
  rw [eq r, eq r']
  exact r.page.sum_congr_of_point_eq _ _ _ _ (r.slope_eq _)

omit [Finite G] in
private theorem good_mem (i : ι) {X : AddSubgroup G} (hx : X ∈ ys i) {u : Set r.D}
    (h : Shows s r.page X u) (d) (hd : r.page.weight d ≠ 0) (hg : d ∈ r.good i) :
    d ∈ u := by
  have hi : z.who (r.layer d) = i := hg.2
  exact seat_mem (r.shows _) (r.shows _) h
    (z.gain _ hg.1 X (by rwa [hi])) d hd (Nat.lt_irrefl (r.layer d)) (Nat.lt_succ_self _)

private theorem share_le (i : ι) : r.share i ≤ z.c := by
  classical
  obtain ⟨X, hx⟩ := z.players i
  obtain ⟨r', u, h⟩ := exists_showing z X
  refine le_trans ?_ (z.mass_le i X hx)
  rw [← claimed h, r.share_eq r']
  refine Finset.sum_le_sum fun d _ ↦ ?_
  by_cases hd : r'.page.weight d = 0
  · simp [hd]
  apply mul_le_mul_of_nonneg_left _ (r'.page.weight_nonneg _)
  by_cases hg : d ∈ r'.good i
  · rw [bit_mem hg, bit_mem (r'.good_mem i hx h d hd hg)]
  · rw [bit_not hg]
    exact ite_nonneg zero_le_one le_rfl

private theorem total : ∑ i, r.share i = mass s (z.X n) := by
  classical
  unfold share
  rw [Finset.sum_comm, ← claimed (r.shows n)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  change _ = _ * bit r.early d
  rw [← Finset.mul_sum]
  by_cases h : d ∈ r.early <;> simp [bit, good, Set.indicator, h]

private theorem debt_le (i : ι) : z.c - r.share i ≤ cost := by
  have hr := Finset.single_le_sum (fun j _ ↦ sub_nonneg.mpr (r.share_le j)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, r.total,
    ← z.total] at hr
  exact hr.trans z.edge

private theorem bit_cost (s : StairSide) (u seat early : Set D) (d : D)
    (h : d ∈ early ∩ seat → d ∈ u) :
    (bit (flip s u) d - bit (flip s seat) d)^2 ≤
      bit u d - bit (early ∩ seat) d + (1 - bit early d) := by
  have eq : (bit (flip s u) d - bit (flip s seat) d)^2 = (bit u d - bit seat d)^2 := by
    cases s
    · rfl
    · simp only [flip, bit_compl]; ring
  rw [eq]
  by_cases hu : d ∈ u <;> by_cases hs : d ∈ seat <;> by_cases he : d ∈ early <;>
    norm_num [bit, Set.indicator, hu, hs, he] at *

public theorem cost_le (i : ι) {X : AddSubgroup G} (hx : X ∈ ys i) {u : Set r.D}
    (h : Shows s r.page X u) :
    let diff := (flip s u).indicator 1 - r.intent i
    r.page.dot diff diff ≤ 2 * cost := by
  intro diff
  calc
    _ ≤ mass s X - r.share i + (Real.log (Nat.card G) - mass s (z.X n)) := by
      rw [← claimed h, share, ← r.page.sum_weight, ← claimed (r.shows n),
          ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun d _ ↦ ?_
      by_cases hd : r.page.weight d = 0
      · simp [hd]
      have h' : (diff d)^2 ≤ bit u d - bit (r.good i) d + (1 - bit r.early d) :=
        bit_cost s u {d | r.seat d = i} r.early d (r.good_mem i hx h d hd)
      replace h' := mul_le_mul_of_nonneg_left h' (r.page.weight_nonneg d)
      rw [sq, ← mul_assoc, mul_add, mul_sub, mul_sub, mul_one] at h'
      exact h'
    _ ≤ _ := by linarith [z.edge, z.mass_le i X hx, r.debt_le i]

end Scene
end OAI.Combinatorics.Langlands.StairAux
