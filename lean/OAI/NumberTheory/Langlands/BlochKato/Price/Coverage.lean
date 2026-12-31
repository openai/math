module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Comparison
import OAI.NumberTheory.Langlands.BlochKato.Price.BaseOps

/-! # Coverage of trials in a thermal room -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price
open scoped Ac
open TwoPositions

section

variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}

lemma Pre.gate_fit (P : Pre O K s) (i j : s)
    {α : Type} (t : Finset α) (z : α → P.V) :
    ∃ (X : P.venue i) (Y : P.venue j),
      ∀ a ∈ t, P.gate i j (spot X) (spot Y) (z a) = z a := by
  obtain ⟨X, hX, f⟩ := P.toBase.seat P.valid.support i (fun a : t => z a)
  obtain ⟨Y, hY, g⟩ := P.toBase.seat P.valid.support j (fun a : t => z a)
  refine ⟨⟨X, hX⟩, ⟨Y, hY⟩, ?_⟩
  intro a ha
  exact (congrArg (P.act i X) (g ⟨a, ha⟩)).trans (f ⟨a, ha⟩)

end

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {C : Venue (o k)}
variable {s : Set I}

namespace FloorEval

def used (p : Pencil k I) := p.support.biUnion fun m => (p m).support

def window (t : Test k I) : Finset ℕ := used t.P ∪ used t.Q

variable {R : Room k s}

variable {z y : ℕ → R.V} {l : Finset ℕ}

lemma via (F G : Module.End k R.V) (p : Pencil k I)
    (hs : used p ⊆ l)
    (u : ∀ a ∈ l, F (z a) = y a)
    (sq : ∀ m ∈ p.support, ∀ x,
      G (R.toPre.label m x) = R.toPre.label m (F x)) :
    G (R.toPre.eval p z) = R.toPre.eval p y := by
  unfold Pre.eval Finsupp.sum
  rw [map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [sq m hm, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ ha => by
    rw [map_smul, u _ (hs (Finset.mem_biUnion.mpr ⟨m, hm, ha⟩))]

lemma proportional (t : Test k I) {d : k} (hd : d ≠ 0)
    (u : ∀ a ∈ window t, d • z a = y a) :
    R.ratio t z = R.ratio t y := by
  let F : Module.End k R.V := d • LinearMap.id
  have f p (h : used p ⊆ window t) :
      d • R.toPre.eval p z = R.toPre.eval p y :=
    via F F p h u (fun m _ x => (map_smul (R.toPre.label m) d x).symm)
  unfold Room.ratio Room.h
  rw [← f t.P Finset.subset_union_left, ← f t.Q Finset.subset_union_right,
    R.ground, R.ground, mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hd)]

lemma shift_le (p : Pencil k I) (hs : used p ⊆ l)
    (i j : s) (a b)
    (u : ∀ n ∈ l, R.toPre.gate i j a b (z n) = y n) :
    R.h (R.toPre.eval p y) ≤ R.h (R.toPre.eval p z) := by
  obtain ⟨X, Y, h⟩ := R.toPre.gate_fit i j p.support R.toPre.mark
  rw [← via _ (R.toPre.gate i j ((R.S i).t (spot X) a) ((R.S j).t (spot Y) b)) p hs u]
  · exact R.charge.h_gate_le ..
  · intro m hm x
    rw [Pre.label, R.toPre.gate_t, h m hm]

lemma shift (t : Test k I) (i j : s) (a b a' b')
    (u : ∀ n ∈ window t, R.toPre.gate i j a b (z n) = y n)
    (v : ∀ n ∈ window t, R.toPre.gate i j a' b' (y n) = z n) :
    R.ratio t z = R.ratio t y := by
  have f p (h : used p ⊆ window t) :=
    le_antisymm (shift_le p h i j _ _ v) (shift_le p h i j _ _ u)
  unfold Room.ratio
  rw [f t.P Finset.subset_union_left, f t.Q Finset.subset_union_right]

end FloorEval
open FloorEval

theorem PairMap.covers_of_surj {R : Room k s} {i j : s}
    {B : TFun C.ac.op (R.toPre.venue i)} {A : TFun C (R.toPre.venue j)}
    (m : PairMap R.toPre i j B A)
    (h : ∀ (l : Finset ℕ) (z : ℕ → R.V),
      ∃ (X Y : C) (f : ℕ → Mor X Y), ∀ a ∈ l, m.val (f a) = z a) :
    m.Covers := by
  intro t z
  obtain ⟨X, Y, f, e⟩ := h (window t) z
  exact ⟨X, Y, f, proportional t one_ne_zero
    (fun a ha => (one_smul ..).trans (e a ha).symm)⟩

namespace TwoPositions.ThermalRoom

variable {r : Rank C} {w : ℝ} {i j : I} (H : ThermalRoom r i j w)

lemma priced : H.m.Priced r w := ⟨H.linear, H.price⟩

lemma clears_list (X Y : C) (z : ℕ → H.R.V) (l : Finset ℕ)
    (fit : ∀ a ∈ l, H.R.toPre.gate (input i j) (output i j)
      (spot (H.B X.op)) (spot (H.A Y)) (z a) = z a) :
    ∃ (c : k) (_ : c ≠ 0) (f : ℕ → Mor X Y),
      ∀ a ∈ l, c • z a = H.m.val (f a) := by
  rcases l.eq_empty_or_nonempty with e|ne
  · exact ⟨1, one_ne_zero, fun _ => 0, by simp [e]⟩
  have g (a : ℕ) : ∃ (d : o k) (f : Mor X Y), (d : k) ≠ 0 ∧
      (a ∈ l → H.m.val f = (d : k) • z a) := by
    by_cases ha : a ∈ l
    · obtain ⟨d, hd, f, e⟩ := H.clears X Y _ (fit a ha)
      exact ⟨d, f, hd, fun _ => e⟩
    · exact ⟨1, 0, one_ne_zero, fun h => (ha h).elim⟩
  choose d f hd e using g
  obtain ⟨b, _, hb⟩ := Finset.exists_min_image l (fun a => ‖(d a : k)‖) ne
  have den (a) (ha : a ∈ l) : (d b : k) / d a ∈ o k := by
    show ‖_‖ ≤ 1
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr (hd a))).mpr (hb a ha)
  refine ⟨d b, hd b,
    fun a => if h : a ∈ l then C.scale ⟨_, den a h⟩ (f a) else 0, ?_⟩
  intro a ha
  dsimp only
  rw [dite_eq_left ha, H.m.scale H.linear, e a ha, ← mul_smul]
  change _ = ((d b : k) / d a * d a) • _
  rw [div_mul_cancel₀ _ (hd a)]

lemma covers : H.m.Covers := by
  intro t z
  obtain ⟨U, W, fit⟩ := H.R.toPre.gate_fit (input i j) (output i j) (window t) z
  obtain ⟨X, ⟨e⟩⟩ := H.equivB.essSurj U
  obtain ⟨Y, ⟨d⟩⟩ := H.equiv.essSurj W
  let y a := H.R.toPre.gate (input i j) (output i j)
    (stamp e.inv) (stamp d.inv) (z a)
  have g a :
      H.R.toPre.gate (input i j) (output i j)
        (spot (H.B X)) (spot (H.A Y)) (y a) = y a := by
    dsimp only [y]
    rw [H.R.toPre.gate_mul H.m.ne, spot_stamp, spot_stamp]
  have move : H.R.ratio t z = H.R.ratio t y := by
    refine shift t (input i j) (output i j) (stamp e.inv) (stamp d.inv)
      (stamp e.hom) (stamp d.hom) (fun _ _ => rfl) ?_
    intro a ha
    dsimp only [y]
    rw [H.R.toPre.gate_mul H.m.ne, ← stamp_seq, ← stamp_seq, e.inv_hom, d.inv_hom]
    exact fit a ha
  obtain ⟨c, hc, f, p⟩ := H.clears_list X.unop Y y (window t) (fun a _ => g a)
  exact ⟨_, _, f, move.trans (proportional t hc p)⟩

theorem profile :
    H.R.profile = r.profile i j w := H.priced.profile H.covers rfl

end TwoPositions.ThermalRoom
end OAI.NumberTheory.Langlands.BlochKato.Price
