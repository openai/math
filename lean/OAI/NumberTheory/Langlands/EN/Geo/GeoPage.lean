module

public import OAI.NumberTheory.Langlands.PieceReading
public import OAI.NumberTheory.Langlands.EN.TensPi
public import OAI.NumberTheory.Langlands.EN.ReadingDefs
import OAI.NumberTheory.Langlands.EN.ReadLine
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Max

/-!
# Books in finite-alphabet entropy geometries

A page is evaluated by a tensor product of anchors. This depends only on
the BookPoint since it may be broken down into ordinary readings of the
thresholds (using interpolation; no cone hypothesis).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN.Geo

open Lab

variable (G : Geo finiteKit)
variable {ι κ : Type} [Fintype ι] [Fintype κ] {A B : Lab finiteKit}

private def raw (p : Page A ι) (x : ι → ℝ) : State G A :=
  tensPi p.parts fun i => anchor G (p.lab i) (x i)

private lemma raw_const (p : Page A ι) (t : ℝ) :
    raw G p (fun _ => t) = anchor G A t :=
  tensPi_anchor ..

private lemma raw_set (p : Page A ι) (s : Set ι) (t : ℝ) :
    raw G p (s.indicator (fun _ => t)) = readLine G (p.piece s) t := by
  classical
  let x (i) := anchor G (p.lab i) ((s.indicator fun _ => t) i)
  let cut (b : Set ι) [Fintype b] : State G (p.subLab b) :=
    tensPi (Parts.fpi (fun i : b => p.lab i)) (fun i => x i)
  let e : Gate A ((p.subLab s).prod (p.subLab sᶜ)) := (p.piece s).coord
  have h : raw G p (s.indicator (fun _ => t)) =
      push e.symm (cut s ⊗ₑ cut sᶜ) := by
    rw [raw, ← tile_id_eq, tile_id_tensPi, tile_push, tile_tens]
    unfold cut
    rw [tile_tensPi, tile_tensPi]
    exact (Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ s)
      (fun i => tile (p.parts.get i) (x i))).symm
  have h₁ : cut s = anchor G _ t := by
    rw [← tensPi_anchor (Parts.fpi (fun i : s => p.lab i))]
    unfold cut
    apply congrArg
    funext i
    dsimp [x]
    rw [Set.indicator_of_mem i.prop]
  have h₂ : cut sᶜ = 0 := by
    rw [← tensPi_zero (Parts.fpi (fun i : ↥(sᶜ) => p.lab i))]
    unfold cut
    apply congrArg
    funext i
    dsimp [x]
    rw [Set.indicator_of_notMem (show (i : ι) ∉ s from i.prop), anchor_zero]
  rw [h, h₁, h₂]
  rfl

private lemma raw_combo (p : Page A ι) (x : ι → ℝ) (y z : ι → ℝ)
    (h : ∀ i, 2 * x i = y i + z i) :
    raw G p x = interp (raw G p y) (raw G p z) (1/2) := by
  classical
  let inp (x : ι → ℝ) (i) := anchor G (p.lab i) (x i)
  refine tensPi_induct p.parts
    (fun _ _ g => g G (inp x) = interp (g G (inp y)) (g G (inp z)) (1/2))
    (Subsingleton.elim ..) ?_ ?_
  · intro i _ _ _ _ ih
    rw [interp_tens, ← ih]
    dsimp [inp]
    rw [interp_anchor _ _ _ _ (by norm_num) (by norm_num)]
    rw [show (1-1/2) * y i + 1/2 * z i = x i by linarith [h i]]
  · intro _ _ _ ih
    rw [← push_interp, ← ih]

private lemma raw_eq (p : Page A ι) (q : Page A κ)
    (s : Finset ℝ) (hs : s.Nonempty) (x y)
    (h : p.point x = q.point y) (hx : ∀ i, x i ∈ s) (hy : ∀ i, y i ∈ s)
    (c : ℝ) (hc : 0 ≤ c) :
    raw G p (fun i => c * x i) = raw G q (fun i => c * y i) := by
  induction s using Finset.strongInductionOn generalizing x y c with
  | _ s ih =>
  let a := s.max' hs
  have ha := s.max'_mem hs
  change a ∈ s at ha
  by_cases hne : ¬(s.erase a).Nonempty
  · have u {t} (ht : t ∈ s) : t = a := by
      by_contra hne'
      exact hne ⟨t, Finset.mem_erase.mpr ⟨hne', ht⟩⟩
    simp_rw [show x = (fun _ => a) from funext fun i => u (hx i),
      show y = (fun _ => a) from funext fun i => u (hy i), raw_const]
  push Not at hne
  let b := (s.erase a).max' hne
  have hb := (s.erase a).max'_mem hne
  have hba : b < a := lt_of_le_of_ne (s.le_max' b (Finset.mem_erase.mp hb).2)
    (Finset.mem_erase.mp hb).1
  have hm {t} (ht : t ∈ s) : min t b ∈ s.erase a := by
    rcases le_total b t with h | h
    · rw [min_eq_right h]
      exact hb
    · rw [min_eq_left h]
      exact Finset.mem_erase.mpr ⟨(h.trans_lt hba).ne, ht⟩
  have hu (t) : p.part {i | t ≤ x i} = q.part {i | t ≤ y i} :=
    congrArg (fun z => z.cut t) h
  have hm' : p.point (fun i => min (x i) b) = q.point (fun i => min (y i) b) := by
    apply BookPoint.ext
    funext t
    by_cases ht : t ≤ b <;> simp [Page.cut_point, ht, hu]
  have ih' := ih _ (Finset.erase_ssubset ha) hne _ _ hm'
    (fun i => hm (hx i)) (fun i => hm (hy i)) (2*c) (by positivity)
  let d := 2*c*(a-b)
  have hcomb {J : Type} [Fintype J] (r : Page A J) (z : J → ℝ) (hz : ∀ i, z i ∈ s) :
      raw G r (fun i => c * z i) = interp (raw G r (fun i => 2*c* min (z i) b))
        (readLine G (r.piece {i | a ≤ z i}) d) (1/2) := by
    rw [← raw_set]
    apply raw_combo
    intro i
    by_cases hi : a ≤ z i
    · rw [Set.indicator_of_mem (show i ∈ {i | a ≤ z i} from hi),
        ← le_antisymm hi (s.le_max' _ (hz i)), min_eq_right hba.le]
      unfold d
      ring
    · have h' := Finset.mem_erase.mpr ⟨(not_le.mp hi).ne, hz i⟩
      rw [Set.indicator_of_notMem (show i ∉ {i | a ≤ z i} from hi),
        min_eq_left ((s.erase a).le_max' _ h')]
      ring
  rw [hcomb p x hx, hcomb q y hy, ih']
  have hr := readLine_eq G (p.piece {i | a ≤ x i}) (q.piece {i | a ≤ y i})
    (fun u v => iff_of_eq (congrArg (fun r => r.same u v) (hu a)))
    (show 0 ≤ d by unfold d; positivity)
  rw [hr]

/-- State of a book point. -/
def page (A : Lab finiteKit) (z : BookPoint A) : State G A :=
  Classical.epsilon fun a => ∃ (ι : Type) (_ : Fintype ι) (p : Page A ι) (x : ι → ℝ),
    p.point x = z ∧ raw G p x = a

private lemma page_point_raw (p : Page A ι) (x : ι → ℝ) :
    G.page A (p.point x) = raw G p x := by
  obtain ⟨k, _, q, y, h, h'⟩ := Classical.epsilon_spec
    (show ∃ a, ∃ (ι : Type) (_ : Fintype ι) (r : Page A ι) (z : ι → ℝ),
      r.point z = p.point x ∧ raw G r z = a from ⟨_, _, _, p, x, rfl, rfl⟩)
  refine h'.symm.trans ?_
  simpa only [one_mul] using raw_eq G q p
    (insert 0 (Finset.univ.image y ∪ Finset.univ.image x)) (by simp) _ _ h
    (by simp) (by simp) 1 zero_le_one

lemma page_point (p : Page A ι) (x : ι → ℝ) :
    G.page A (p.point x) = tensPi p.parts fun i => anchor G (p.lab i) (x i) :=
  page_point_raw ..

lemma page_comap (z : BookPoint A) (e : Gate B A) :
    G.page B (z.comap e.toEquiv) = push e.symm (G.page A z) := by
  obtain ⟨_, _, _, _, rfl⟩ := z.exists_page
  rw [← Page.point_comap, page_point, page_point, ← tile_id_eq, tile_id_tensPi,
    tile_push, tile_tensPi]
  rfl

lemma page_shift (z : BookPoint A) (t : ℝ) :
    G.page A (z.shift t) = warm (G.page A z) t := by
  obtain ⟨_, _, _, _, rfl⟩ := z.exists_page
  rw [← Page.point_shift, page_point, page_point, warm_tensPi]
  apply congrArg
  funext i
  exact (warm_anchor ..).symm

lemma page_readLine (r : Piece A B) {t : ℝ} (ht : 0 ≤ t) :
    G.page A (r.reading.point.scale t) = readLine G r t := by
  obtain ⟨j, _, p, s, h⟩ := r.reading.exists_page
  rw [h, ← Page.point_indicator, ← Page.point_smul _ _ ht, page_point_raw]
  have hs : t • s.indicator (1 : j → ℝ) = s.indicator (fun _ => t) := by
    ext i; by_cases hi : i ∈ s <;> simp [hi]
  rw [hs, raw_set]
  apply readLine_eq _ _ _ _ ht
  intro u v
  exact iff_of_eq (congrArg (fun b => b.part.same u v) h.symm)

lemma page_readLine_neg (r : Piece A B) {t : ℝ} (ht : 0 ≤ t) :
    G.page A (r.compl.reading.negPoint.scale t) = readLine G r (-t) := by
  rw [Reading.negPoint]
  have hz (z : BookPoint A) : (z.shift (-1)).scale t = (z.scale t).shift (-t) := by
    obtain ⟨_, _, p, x, rfl⟩ := z.exists_page
    rw [← Page.point_shift, ← Page.point_smul _ _ ht, ← Page.point_smul _ _ ht,
      ← Page.point_shift]
    congr 1
    ext i
    simp [mul_add]
  rw [hz, page_shift, page_readLine _ _ ht, readLine_compl, readLine,
    ← push_warm, warm_tens, warm_anchor]
  simp [anchor]

section rate

variable (ρ : ℝ) (hr : ∀ L, G.rate L = ρ * Real.log (Nat.card L))
include hr

lemma nonneg_ratio : 0 ≤ ρ := by
  refine nonneg_of_mul_nonneg_left (hr (Lab.ofFinite Bool) ▸ rate_nonneg G _) ?_
  exact Real.log_pos (show 1 < (Nat.card Bool : ℝ) from by simp)

lemma pairing_page_point (p : Page A ι) (x y : ι → ℝ) :
    pairing (G.page A (p.point x)) (G.page A (p.point y)) = ρ * p.dot x y := by
  classical
  rw [page_point, page_point, Page.dot, Finset.mul_sum]
  let u (i) := anchor G (p.lab i) (x i)
  let v (i) := anchor G (p.lab i) (y i)
  refine tensPi_induct p.parts
    (fun s _ g => pairing (g G u) (g G v) = ∑ i ∈ s, ρ * (p.weight i * x i * y i))
    (by simp [pairing]) ?_ ?_
  · intro i _ h _ _ ih
    rw [pairing_tens, Finset.sum_insert h, ih]
    dsimp [u, v]
    rw [pairing_anchor, lon_anchor, hr]
    unfold Page.weight
    ring
  · intro _ _ _ ih
    rw [pairing_push, ih]

@[expose] def book (A : Lab finiteKit) : Book A (State G A) where
  rate := ρ
  rate_nonneg := nonneg_ratio G ρ hr
  toFun := G.page A
  pairing_point' := pairing_page_point G ρ hr

end rate

end OAI.NumberTheory.Langlands.EN.Geo
