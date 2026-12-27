module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Mesh
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Directed

/-!
# Support in a region

We define subobjects for polyhedral / Boolean sets (`Zone`) by testing on
the outside against all bounded boxes. This file includes some details
on cofinality, directedness and completeness that will be helpful in
working with infinite supports.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open Radial SharedCat
open scoped Classical ENNReal
universe v u
variable {I : Type}


theorem disjoint_zone {s t : Zone I} :
    Disjoint s t ↔ ∀ ⦃x⦄, x ∈ s → x ∈ t → False :=
  le_compl_iff_disjoint_right.symm

lemma Span.range_short {s : Span} (h : ¬ s.Long) :
    s.range = Set.Ico s.lo (s.lo + s.width) := by
  obtain ⟨_, rfl⟩ := Span.seg_of_short h
  rfl

namespace Shape
variable [Fintype I] {q : Shape I} {x y : I → ℝ} {n m : ℕ}

lemma lo_le (h : x ∈ q.zone) : q.lo ≤ x := fun i => Span.lo_le (h i)

lemma mem_rays : x ∈ (rays y).zone ↔ y ≤ x := Iff.rfl

lemma Short.bdd (h : q.Short) : q.zone.Bdd := by
  intro i
  refine ⟨(q i).lo, (q i).lo + (q i).width, fun z hz => ?_⟩
  exact (Span.range_short (h i)) ▸ (show z i ∈ (q i).range from hz i)

theorem enclosed {s : Zone I} (h : s.Bdd) : ∃ q : Shape I, q.Short ∧ s ≤ q.zone := by
  choose a b h using h
  let q : Shape I := fun i =>
    .seg ⟨a i,max 1 (b i - a i),lt_max_of_lt_left zero_lt_one⟩
  refine ⟨q,fun _ => id,fun x hx i => ⟨(h i x hx).1,?_⟩⟩
  exact (h i x hx).2.trans_le (sub_le_iff_le_add'.mp (le_max_right ..))

omit [Fintype I] in
/-- Corner of the positive orthant based at x, sides n+1. -/
def corner (x : I → ℝ) (n : ℕ) : Shape I :=
  fun i => .seg ⟨x i,(n:ℝ)+1, by positivity⟩

omit [Fintype I] in
theorem short_corner : (corner x n).Short := fun _ => id

omit [Fintype I] in
theorem corner_le : corner x n ≤ rays x := le_rays.mpr le_rfl

omit [Fintype I] in
theorem corner_mono : Monotone (corner x) :=
  fun _ _ h _ => Span.seg_le_seg.mpr ⟨le_rfl,
    add_le_add le_rfl (add_le_add (Nat.cast_le.mpr h) le_rfl)⟩

theorem exists_nat_bound (x : I → ℝ) : ∃ n : ℕ, ∀ i, x i ≤ n := by
  obtain ⟨b,h⟩ := (Set.finite_range x).bddAbove
  obtain ⟨n,k⟩ := exists_nat_ge b
  exact ⟨n,fun i => (h (Set.mem_range_self i)).trans k⟩

omit [Fintype I] in
/-- Orthant exhaustion with prescribed first orthant. -/
def shift (x : I → ℝ) (n : ℕ) (i : I) := x i - n

omit [Fintype I] in
theorem shift_le : shift x n ≤ x :=
  fun _ => sub_le_self _ (Nat.cast_nonneg _)

omit [Fintype I] in
theorem shift_anti : Antitone (shift x) :=
  fun _ _ h _ => sub_le_sub_left (Nat.cast_le.mpr h) _

theorem shift_cofinal (x y : I → ℝ) : ∃ n, shift x n ≤ y :=
  (exists_nat_bound (x - y)).imp fun _ h i => sub_le_comm.mp (h i)

theorem le_shift (x : I → ℝ) (q) : ∃ n, q ≤ rays (shift x n) :=
  (shift_cofinal x q.lo).imp fun _ => le_rays.mpr

end Shape

variable [Fintype I]
variable {C : Type u} [Category.{v} C] [Abelian C]
variable [SubobjectComplete C] [LengthInf C] {L : C}

namespace Mesh
open Shape
variable (M : Mesh I L) {q r : Shape I} {s t : Zone I} {x y : I → ℝ}
variable {S T : Subobject L}

/-- Outside of rectangle. -/
def off (q : Shape I) : Subobject L :=
  ⨆ (r : Shape I) (_ : Disjoint r.zone q.zone), M.box r

/-- Subobject supported in a zone. -/
def paint (s : Zone I) : Subobject L :=
  ⨅ (q : Shape I) (_ : q.Short) (_ : Disjoint s q.zone), M.off q

lemma off_le : M.off q ≤ S ↔ ∀ r : Shape I, Disjoint r.zone q.zone → M.box r ≤ S := by
  simp [off]

lemma le_off (h : Disjoint r.zone q.zone) : M.box r ≤ M.off q :=
  (M.off_le.mp le_rfl) r h

lemma off_anti : Antitone M.off :=
  fun _ _ h => M.off_le.mpr fun _ d => M.le_off (d.mono_right (zone_mono h))

lemma le_paint :
    S ≤ M.paint s ↔ ∀ q : Shape I, q.Short → Disjoint s q.zone → S ≤ M.off q := by
  simp [paint]

lemma paint_le (hq : q.Short) (d : Disjoint s q.zone) : M.paint s ≤ M.off q :=
  (M.le_paint.mp le_rfl) _ hq d

lemma paint_mono : Monotone M.paint :=
  fun _ _ h => M.le_paint.mpr fun _ k d => M.paint_le k (d.mono_left h)

lemma box_paint (h : q.zone ≤ s) : M.box q ≤ M.paint s :=
  M.le_paint.mpr fun _ _ d => M.le_off (d.mono_left h)

lemma off_paint : M.off q ≤ M.paint q.zoneᶜ :=
  M.off_le.mpr fun _ d => M.box_paint (le_compl_iff_disjoint_right.mpr d)

/-- Orthant exhaustion. -/
def whole (x : I → ℝ) (n : ℕ) := M.box (rays (shift x n))

lemma whole_mono : Monotone (M.whole x) := fun _ _ h => M.mono (rays_anti (shift_anti h))

lemma iSup_whole (x) : ⨆ n, M.whole x n = ⊤ :=
  top_unique (M.cover.ge.trans (iSup_le fun y => by
    obtain ⟨n,h⟩ := le_shift x (rays y)
    exact le_iSup_of_le n (M.mono h)))

@[simp] lemma paint_top : M.paint ⊤ = ⊤ :=
  top_unique (M.cover.ge.trans (iSup_le fun _ => M.box_paint le_top))

/-- Tails in the orthant (complementary to corner). -/
def tails (x : I → ℝ) (n : ℕ) :=
  ⨆ i, M.box ((rays x).back i ((n:ℝ)+1))

lemma tails_fill (x) : Subobject.Fill (M.tails x) := by
  have d := M.fill x
  apply d.cofinal
  · exact fun _ _ h => iSup_mono fun _ => M.mono
      (back_anti (add_le_add (Nat.cast_le.mpr h) le_rfl))
  · exact fun n => ⟨n, iSup_mono fun _ => M.mono
      (back_anti (le_add_of_nonneg_right zero_le_one))⟩
  · exact fun n => ⟨n+1, iSup_mono fun _ => M.mono (back_anti (by simp))⟩

lemma tails_le {n : ℕ} : M.tails x n ≤ M.box (rays x) :=
  iSup_le fun _ => M.mono (back_le trivial (by positivity))

lemma tails_off (h : q.Short) (x) : ∃ n, M.tails x n ≤ M.off q := by
  choose a b c using h.bdd
  obtain ⟨n,hn⟩ := exists_nat_bound (b-x)
  refine ⟨n,iSup_le fun i => M.le_off (disjoint_zone.mpr fun y hy hy' => ?_)⟩
  have hyi : x i + ((n:ℝ)+1) ≤ y i := (mem_zone_set.mp hy).1
  have le : b i - x i ≤ n := hn i
  linarith [(c i _ hy').2]

lemma tails_closed (h : ∀ n, S ≤ M.paint s ⊔ M.tails x n) : S ≤ M.paint s := by
  apply M.le_paint.mpr
  intro q hq d
  obtain ⟨n, hn⟩ := M.tails_off hq x
  exact (h n).trans (sup_le (M.paint_le hq d) hn)

variable [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C]

lemma iSup_inf_whole (S : Subobject L) (x) :
    ⨆ n, S ⊓ M.whole x n = S := by
  rw [← Subobject.inf_iSup_of_monotone M.whole_mono, iSup_whole, inf_top_eq]

lemma orthants_below (x : I → ℝ)
    (h : ∀ y ≤ x, S ⊓ M.box (rays y) ≤ T) : S ≤ T :=
  (M.iSup_inf_whole S x).ge.trans (iSup_le fun _ => h _ shift_le)

lemma orthants (h : ∀ y, S ⊓ M.box (rays y) ≤ T) : S ≤ T :=
  M.orthants_below 0 fun y _ => h y

end Mesh

namespace Parts

variable {α : Type*} [Lattice α] [BoundedOrder α] {r u v w a b : α}

lemma mk' (hu : u ≤ r) (hv : v ≤ r) (hc : r ≤ u ⊔ v) (d : Disjoint u v) :
    Parts r u v := ⟨(sup_le hu hv).antisymm hc,d⟩

lemma bot : Parts r r ⊥ := ⟨sup_bot_eq _, disjoint_bot_right⟩

lemma top_iff : Parts ⊤ u v ↔ IsCompl u v :=
  ⟨fun h => ⟨h.disjoint,codisjoint_iff.mpr h.sup_eq⟩, fun h => ⟨h.sup_eq_top,h.disjoint⟩⟩

variable [IsModularLattice α]

lemma eq (h : Parts r u v) (l : u ≤ w) (p : w ≤ r) (d : Disjoint w v) : u = w :=
  eq_of_le_of_inf_le_of_le_sup l (d.le_bot.trans bot_le) (p.trans h.cover)

lemma compare (h : Parts r u v) (k : Parts r a b) (ha : u ≤ a) (hb : v ≤ b) : u = a :=
  h.eq ha k.left (k.disjoint.mono_right hb)

lemma restrict (h : Parts r u v) (l : u ≤ w) (p : w ≤ r) :
    Parts w u (w ⊓ v) :=
  ⟨by rw [inf_comm, ← sup_inf_assoc_of_le _ l,h.sup_eq,inf_eq_right.mpr p],
    h.disjoint.mono_right inf_le_right⟩

lemma slice (h : Parts r u v) (l : a ≤ u) :
    u ⊓ (a ⊔ v) = a := by rw [inf_comm,sup_inf_assoc_of_le _ l,h.symm.inf_eq,sup_bot_eq]

lemma trans (h : Parts r u v) (k : Parts u a b) :
    Parts r a (b ⊔ v) :=
  ⟨by rw [← sup_assoc,k.sup_eq,h.sup_eq],
    k.disjoint.disjoint_sup_right_of_disjoint_sup_left (k.sup_eq.symm ▸ h.disjoint)⟩

lemma cancel (h : Parts r u v) (la : a ≤ u) (lb : b ≤ u) (k : Parts r a (b ⊔ v)) :
    Parts u a b := by
  simpa only [h.slice lb] using k.restrict la h.left

end Parts

end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
