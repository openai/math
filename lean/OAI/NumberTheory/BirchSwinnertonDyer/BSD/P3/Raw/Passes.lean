module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Up.UpSat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.View
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-!
# Depth travel

Geometry and depth definitions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P3.Raw
open P2 Rx P4

variable {C : Context} {D E : Sheet C} {a b : Spokes}

/-- Change a single leaf's window. -/
structure Refill (i : ℝ) (a b : Spokes) : Prop where
  leaf : a.Leaf i
  root : a.root = b.root
  face : a.face = b.face
  other : ∀ j, a.Leaf j → j ≠ i → a.wind j = b.wind j

lemma Refill.le {i} (h : Refill i a b) (s : b.wind i ≤ a.wind i) : a ≤ b :=
  Stars.Aster.le_root (Finset.Subset.refl _ |>.trans h.face.subset) h.root
    (fun j hj => if e : j = i then e ▸ s else le_of_eq (h.other j hj e).symm)

/-- Burst a leaf window into two disjoint windows. -/
structure Burst (i : ℝ) (a b c : Spokes) : Prop where
  left : Refill i a b
  right : Refill i a c
  wind : ∀ g t, a.wind i g t = b.wind i g t + c.wind i g t
  apart : ∀ g t, b.wind i g t = 0 ∨ c.wind i g t = 0

namespace Burst
variable {i : ℝ} {c : Spokes}

lemma symm (h : Burst i a b c) : Burst i a c b :=
  ⟨h.right,h.left,fun g t => (h.wind g t).trans (add_comm ..), fun g t => (h.apart g t).symm⟩

lemma le_left (h : Burst i a b c) : a ≤ b :=
  h.left.le fun g t => (h.wind g t).symm ▸ le_add_of_nonneg_right ((c.wind i g).nonneg t)

lemma le_right (h : Burst i a b c) : a ≤ c := h.symm.le_left
end Burst

section Laurent

variable {v : Place ℚ} {a b c : Wheel C (.laur v)}

/-- Depth on Laurent sections written as a subobject of V. -/
abbrev Sheet.depth (D : Sheet C) (a : Wheel C (.laur v)) (M : FAb) (d : ℝ) :
    Subobject ((D.V a).obj M) :=
  ((D.wide a.val M).band v).depth d

lemma depth_move (δ : D ≤ E) (s : a.val ≤ b.val) (M : FAb) (d t : ℝ)
    (k : ((D.shift E a.val b.val M).localMap v).Allows d t) :
    D.depth a M d ≤ (E.depth b M t).pull ((move δ le_rfl s).app M) := by
  rw [move_app]
  exact (((D.shift E a.val b.val M).localMap v).allows_iff_depth _ _).mp k

lemma depth_same (δ : D ≤ E) (s : a.val ≤ b.val)
    (r : a.val.root = b.val.root) (M : FAb) {d t : ℝ} (td : t ≤ d) :
    D.depth a M d ≤ (E.depth b M t).pull ((move δ le_rfl s).app M) :=
  depth_move δ s M d t (((Pass.ofWheel δ s).strict r M v).le td)

lemma Sheet.depth_antitone (D : Sheet C) (a : Wheel C (.laur v)) (M : FAb) :
    Antitone (D.depth a M) :=
  ((D.wide a.val M).band v).depth_anti

lemma Sheet.depth_coeff (D : Sheet C) (a : Wheel C (.laur v))
    {M N : FAb} (f : M ⟶ N) (d) :
    D.depth a M d ≤ (D.depth a N d).pull ((D.V a).map f) :=
  (((D.coeff a.val f).localMap v).allows_iff_depth _ _).mp ((D.coeff_fits a.val f v).refl d)

end Laurent

/-! Sheet increases. -/

/-- Sheet increases at active axes only (pin increases there). -/
structure Inflate (D E : Sheet C) (a : Spokes) : Prop where
  le : D ≤ E
  pin : ∀ i, (E i - D i).IsPin
  off : ∀ i, i ∉ a.face → D i = E i

/-- Uniform pin added at the root. -/
structure RootLift (D E : Sheet C) (a : Spokes) (g : Place ℚ →₀ ℝ) : Prop where
  nonneg : 0 ≤ g
  root : E a.root = D a.root + Pole.uniform g
  off : ∀ i, i ≠ a.root → D i = E i

variable {g : Place ℚ →₀ ℝ}

lemma RootLift.inflate (h : RootLift D E a g) : Inflate D E a where
  le i := by
    obtain rfl|n := eq_or_ne i a.root
    · rw [h.root]
      exact le_add_of_nonneg_right (by rw [← Pole.uniform_zero, Pole.uniform_le]; exact h.nonneg)
    · exact (h.off i n).le
  pin i := by
    obtain rfl|n := eq_or_ne i a.root
    · rw [h.root, add_sub_cancel_left]
      exact Pole.isPin_uniform _
    · rw [h.off i n, sub_self]; intro z; rfl
  off i n := h.off i (fun e => n (e.symm ▸ a.root_mem))

lemma RootLift.le (h : RootLift D E a g) : D ≤ E := h.inflate.le

lemma exists_rootLift (D : Sheet C) (ha : Valid C a) (hg : 0 ≤ g) :
    ∃ E, RootLift D E a g := by
  have hp : 0 < (D a.root + Pole.uniform g).width :=
    (D.pos _).trans_le (Pole.strictMono_width.monotone
      (le_add_of_nonneg_right (by rw [← Pole.uniform_zero, Pole.uniform_le]; exact hg)))
  exact ⟨D.update (ha.live a.root_mem) hp,hg,by simp, fun i ne => by simp [ne]⟩

end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
