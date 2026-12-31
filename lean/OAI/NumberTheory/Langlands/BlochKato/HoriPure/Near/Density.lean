module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Gap
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Order.Zorn

/-!
# Two-coordinate proximity in complete sublattices

For the unary horizontal purity argument (`sw-slopes`, Paper 9).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.HoriPure

open Section
open scoped ENNReal

variable {F : Type} [CompleteLattice F]

/-- One-way proximity at each of two readings, with opposite directions.
The readings need not detect equality individually. -/
def Near (p d : Gap F) (s : Set F) (x : F) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ y ∈ s, p x y + d y x < ε

namespace Near

variable {p d : Gap F} {s : Set F} {x y : F}

theorem of_mem (hx : x ∈ s) : Near p d s x := by
  exact fun ε h => ⟨x, hx, by simpa⟩

theorem sup
    (hs : ∀ᵉ (u ∈ s) (v ∈ s), u ⊔ v ∈ s)
    (hx : Near p d s x) (hy : Near p d s y) :
    Near p d s (x ⊔ y) := by
  intro ε h
  obtain ⟨u, hu, ux⟩ := hx _ (ENNReal.half_pos h.ne')
  obtain ⟨v, hv, vy⟩ := hy _ (ENNReal.half_pos h.ne')
  refine ⟨_, hs _ hu _ hv, lt_of_le_of_lt
    (add_le_add (p.sup_cross ..) (d.sup_cross ..)) ?_⟩
  rw [add_add_add_comm]
  exact (ENNReal.add_lt_add ux vy).trans_eq (ENNReal.add_halves _)

/-- Arbitrary nonempty joins preserve proximity if the approximating set is
closed under binary join. -/
theorem sSup_of (hp : p.Lower) (hs : ∀ᵉ (u ∈ s) (v ∈ s), u ⊔ v ∈ s)
    {t : Set F} (ht : t.Nonempty) (hx : ∀ x ∈ t, Near p d s x)
    {k : F} (lo : ∀ x ∈ t, k ≤ x) (b : p (sSup t) k < ∞) :
    Near p d s (sSup t) := by
  let u := sSup t
  let w := {x | x ≤ u ∧ k ≤ x ∧ Near p d s x}
  have inc : t ⊆ w := fun x h => ⟨le_sSup h, lo x h, hx x h⟩
  have ne := (ht.mono inc).to_subtype
  have dir : Directed (· ≤ ·) (Subtype.val (p := w)) := fun i j =>
    ⟨⟨_, sup_le i.property.1 j.property.1, i.property.2.1.trans le_sup_left,
      sup hs i.property.2.2 j.property.2.2⟩,
      le_sup_left, le_sup_right⟩
  have e : (⨆ i : w, (i : F)) = u := le_antisymm (iSup_le fun i => i.property.1) <|
    sSup_le fun x h => le_iSup (fun i : w => (i : F)) ⟨x, inc h⟩
  intro ε h
  have : ∃ i : w, p u i < ε / 2 := by
    by_contra! a
    have e' : p u k = ⨆ i : w, p i k :=
      (congrArg (fun t => p t k) e.symm).trans (hp dir _)
    have le : p u k + ε / 2 ≤ p u k := by
      rw [add_comm]
      nth_rw 1 [e']
      rw [ENNReal.add_iSup]
      exact iSup_le fun i => (add_le_add_left (a i) _).trans_eq (p.add i.property.1 i.property.2.1)
    exact not_lt_of_ge le (ENNReal.lt_add_right b.ne (ENNReal.half_pos h.ne').ne')
  obtain ⟨i, h₁⟩ := this
  obtain ⟨y, hy, h₂⟩ := i.property.2.2 _ (ENNReal.half_pos h.ne')
  refine ⟨y, hy, lt_of_le_of_lt
    (add_le_add (p.triangle u i y) (d.anti_right i.property.1)) ?_⟩
  rw [add_assoc]
  exact (ENNReal.add_lt_add h₁ h₂).trans_eq (ENNReal.add_halves _)

private def rev (d : Gap F) : Gap Fᵒᵈ where
  run x y := d y x
  zero h := d.zero h
  add h k := (add_comm ..).trans (d.add k h)
  sup x y := by
    let u : F := y
    let v : F := x
    change d u (v ⊓ u) = d u v
    rw [inf_comm, d.inf]
  inf x y := by
    let u : F := y
    let v : F := x
    change d (v ⊔ u) v = d u v
    rw [sup_comm, d.sup]

private theorem reverse :
    Near p d s x ↔ Near (rev d) (rev p) s x := by
  unfold Near
  change _ ↔ ∀ ε : ℝ≥0∞, 0 < ε → ∃ y ∈ s, d y x + p x y < ε
  simp_rw [add_comm (p x _)]

theorem sInf_of (hd : d.Upper) (hs : ∀ᵉ (u ∈ s) (v ∈ s), u ⊓ v ∈ s)
    {t : Set F} (ht : t.Nonempty) (hx : ∀ x ∈ t, Near p d s x)
    {k : F} (hi : ∀ x ∈ t, x ≤ k) (b : d k (sInf t) < ∞) :
    Near p d s (sInf t) :=
  reverse.mpr <| sSup_of hd hs ht (fun _ h => reverse.mp (hx _ h)) hi b

/-- With complete join closure on the approximating side,
one can cover on the first reading exactly. -/
theorem cover (hd : d.Lower) (hs : ∀ t ⊆ s, sSup t ∈ s)
    (hx : Near p d s x) {ε : ℝ≥0∞} (h : 0 < ε) :
    ∃ y ∈ s, p x y = 0 ∧ d y x ≤ ε := by
  let w := {y | y ∈ s ∧ p x y + d y x ≤ ε}
  obtain ⟨u, hu, ux⟩ := hx _ h
  have chain : ∀ c ⊆ w, IsChain (· ≤ ·) c → ∀ a ∈ c, ∃ b ∈ w, ∀ z ∈ c, z ≤ b := by
    intro t ht tc a ha
    have : Nonempty t := ⟨⟨a, ha⟩⟩
    refine ⟨sSup t, ⟨hs _ (fun _ h => (ht h).1), ?_⟩, fun _ h => le_sSup h⟩
    have e : d (sSup t) x = ⨆ i : t, d i x := by
      rw [sSup_eq_iSup']
      exact hd (directedOn_iff_directed.mp tc.directedOn) x
    rw [e, ENNReal.add_iSup]
    exact iSup_le fun i =>
      (add_le_add_left (p.anti_right (le_sSup i.property)) _).trans (ht i.property).2
  obtain ⟨y,-, ym⟩ := zorn_le_nonempty₀ w chain u ⟨hu, ux.le⟩
  have θ : d y x ≤ ε := le_add_self.trans ym.1.2
  refine ⟨y, ym.1.1, ?_, θ⟩
  by_contra n
  obtain ⟨v, hv, vx⟩ := hx _ (pos_iff_ne_zero.mpr n)
  have wy : y ⊔ v ∈ w := by
    constructor
    · rw [← sSup_pair]
      exact hs _ (Set.insert_subset ym.1.1 (Set.singleton_subset_iff.mpr hv))
    calc p x (y ⊔ v) + d (y ⊔ v) x
      _ ≤ p x v + (d y x + d v x) := add_le_add (p.anti_right le_sup_right) (d.sup_left ..)
      _ = p x v + d v x + d y x := by ac_rfl
      _ ≤ p x y + d y x := add_le_add_left vx.le _
      _ ≤ ε := ym.1.2
  have ev := ym.eq_of_ge wy le_sup_left
  have := p.anti_right (le_sup_right.trans ev.le) (x := x)
  exact not_lt_of_ge (this.trans le_self_add) vx

/-- Pointwise one-way approximation at pairs of readings is enough for
membership in the closed lattice. -/
theorem mem {I : Type} (e : I → Gap F)
    (lo : ∀ i, (e i).Lower) (up : ∀ i, (e i).Upper)
    (sSup_s : ∀ t ⊆ s, sSup t ∈ s)
    (sInf_s : ∀ t ⊆ s, t.Nonempty → sInf t ∈ s)
    (sepL : ∀ y ∈ s, (∀ i, e i x y = 0) → x ≤ y)
    (sepR : ∀ y ∈ s, (∀ i, e i y x = 0) → y ≤ x)
    (h : ∀ i j, Near (e i) (e j) s x) :
    x ∈ s := by
  let t := {y | y ∈ s ∧ y ≤ x}
  let z := sSup t
  have zs : z ∈ s := sSup_s t fun _ hy => hy.1
  have le : z ≤ x := sSup_le fun _ hy => hy.2
  suffices z = x by exact this ▸ zs
  apply le_antisymm le
  apply sepL z zs
  intro i
  let w := {y | y ∈ s ∧ e i x y = 0}
  have ne : w.Nonempty := by
    obtain ⟨y, a, b,-⟩ := cover (lo i) sSup_s (h i i) zero_lt_one
    exact ⟨y, a, b⟩
  let u := sInf w
  have us : u ∈ s := sInf_s w (fun _ hy => hy.1) ne
  have uz : u ≤ z := by
    refine le_sSup (show u ∈ t from ⟨us, sepR u us ?_⟩)
    intro j
    by_contra hn
    obtain ⟨ε, a, b⟩ := exists_between (pos_iff_ne_zero.mpr hn)
    obtain ⟨y, ys, py, dy⟩ := cover (lo j) sSup_s (h i j) a
    have uy : u ≤ y := sInf_le (show y ∈ w from ⟨ys, py⟩)
    exact not_lt_of_ge (((e j).mono_left uy).trans dy) b
  refine nonpos_iff_eq_zero.mp (((e i).anti_right uz).trans ?_)
  dsimp only [u]
  rw [sInf_eq_iInf', up i]
  · exact iSup_le fun y => y.property.2.le
  · intro r t
    have both : (r : F) ⊓ t ∈ w := by
      constructor
      · rw [← sInf_pair]
        exact sInf_s _ (Set.insert_subset r.property.1
          (Set.singleton_subset_iff.mpr t.property.1)) (Set.insert_nonempty ..)
      exact (e i).inf_zero.mpr ⟨r.property.2, t.property.2⟩
    exact ⟨⟨_, both⟩, inf_le_left, inf_le_right⟩

end Near

end OAI.NumberTheory.Langlands.BlochKato.HoriPure
