module

public import OAI.NumberTheory.BSD.C15.Mixed.ShapeAPI
public import OAI.NumberTheory.BSD.C06.Lex.Grid
public import OAI.NumberTheory.BSD.FParts
public import OAI.NumberTheory.BSD.AG.Widths.Unimodular
import OAI.NumberTheory.BSD.C13.Frame.Good
import OAI.NumberTheory.BSD.AG.Widths.Restrict

/-!
# More shape geography

* Grid widths: pure and loose
* High detectors
* Joining many shapes
* Marker basis changes

## Unpacking the auxiliary widths

For proving coherence of the mixed Künneth isomorphisms. A pure split
is `Loose` if we furthermore unpack the auxiliary width as a sum of
widths on single variables.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped ComplexOrder

namespace OAI.NumberTheory.BSD.Mixed.Shape

open FMat

structure Loose (s : Shape) (m : Width) (a : Axis → Width) : Prop
    extends s.Pure m (∑ i ∈ s.u, a i) where
  atom : ∀ i ∈ s.u, GoodWidthIn {i} (a i)

variable {s t r : Shape} {m n d : Width} {a b : Axis → Width}

namespace Loose

lemma make (hf : Frame s.z s.u) (hm : GoodWidthIn s.z m)
    (ha : ∀ i ∈ s.u, GoodWidthIn {i} (a i))
    (hw : s.w = m + ∑ i ∈ s.u, a i) :
    s.Loose m a where
  toFrame := hf
  mz := hm
  atom := ha
  nu := .sum fun i hi => (ha i hi).mono (Finset.singleton_subset_iff.mpr hi)
  eq := hw

lemma congr (h : s.Loose m a) (he : ∀ i ∈ s.u, a i = b i) :
    s.Loose m b :=
  .make h.toFrame h.mz (fun i hi => he i hi ▸ h.atom i hi)
    (by rw [h.eq, Finset.sum_congr rfl he])

lemma amalgamate (hs : s.Loose m a) (ht : t.Loose n b) (h : s.Apart t) :
    ∃ c, s.Loose m c ∧ t.Loose n c := by
  exact ⟨fun i => if i ∈ s.u then a i else b i,
    hs.congr (fun i hi => (ite_eq_left hi).symm),
    ht.congr (fun i hi => (ite_eq_right (Finset.disjoint_right.mp h.u hi)).symm)⟩

private lemma row (h : s.Loose m a) {i : Axis} (hi : i ∈ s.u) (j : Axis) :
    s.w i j = a i i j := by
  rw [h.eq, FMat.add_apply, FMat.sum_apply, h.mz.2.1 (Finset.disjoint_right.mp h.disj hi), zero_add]
  exact Finset.sum_eq_single_of_mem i hi fun k hk hki =>
    (h.atom k hk).2.1 (fun he => hki (Finset.mem_singleton.mp he).symm)

lemma unique (h : s.Loose m a) (g : s.Loose n b) :
    m = n ∧ ∀ i ∈ s.u, a i = b i := by
  refine ⟨h.marker.symm.trans g.marker, fun i hi => ?_⟩
  ext1 k j
  by_cases hk : k ∈ ({i} : Scope)
  · rw [Finset.mem_singleton.mp hk, ← h.row hi, ← g.row hi]
  · rw [(h.atom i hi).2.1 hk, (g.atom i hi).2.1 hk]

end Loose

lemma Step.loose (h : s.Step t d) (hs : s.Loose m a) :
    t.Loose (m + d) a where
  toPure := by
    rw [← h.same.2]
    exact h.pure hs.toPure
  atom := by rw [← h.same.2]; exact hs.atom

lemma Join.loose (h : s.Join t r) (hs : s.Loose m a) (ht : t.Loose n a) :
    r.Loose (m + n) a where
  toPure := by
    rw [h.u, Finset.sum_union h.apart.u]
    exact h.pure hs.toPure ht.toPure
  atom := by
    rw [h.u]
    exact fun i hi => (Finset.mem_union.mp hi).elim (hs.atom i) (ht.atom i)

lemma loose_proj (h : Frame s.z s.u) (q : ℚ) (hw : s.w = q • projW s.scope) :
    s.Loose (q • projW s.z) (fun i => q • i.sq) := by
  refine .make h ((GoodWidthIn.proj h.unif_z.2).qsmul h.unif_z.2 q) ?_ ?_
  · intro i hi
    have hd : AllDiv {i} := h.unif_u.2.mono (Finset.singleton_subset_iff.mpr hi)
    rw [i.sq_eq_proj]
    exact (GoodWidthIn.proj hd).qsmul hd q
  · rw [hw, ← Finset.smul_sum, ← smul_add]
    congr 1
    simp_rw [Axis.sq_eq]
    exact Finset.sum_union h.disj

variable {z u : Scope}

lemma Pure.make (f : Frame z u) (hm : GoodWidthIn z m) (hn : GoodWidthIn u n) :
    Pure ⟨z, u, m + n⟩ m n :=
  ⟨f, hm, hn, rfl⟩

lemma Pure.inc_z (h : s.Pure m n) (hd : GoodWidthIn s.z d) :
    (s.inc d).Pure (m + d) n := (Step.inc h.valid hd).pure h

lemma Pure.dec_z (h : s.Pure m n) (hd : GoodWidthIn s.z d) :
    (s.dec d).Pure (m-d) n := by
  rw [sub_eq_add_neg, ← inc_neg]
  exact h.inc_z hd.neg

lemma Pure.inc_u (h : s.Pure m n) (hd : GoodWidthIn s.u d) :
    (s.inc d).Pure m (n + d) :=
  ⟨h.toFrame, h.mz, h.nu.add hd, by rw [inc_w, h.eq, add_assoc]⟩

lemma pure_grid (f : Frame z u) : IsGrid (z ∪ u) {w | ∃ m n, Pure ⟨z, u, w⟩ m n} where
  nonempty := ⟨_, 0, 0, .make f .zero .zero⟩
  valid := fun _ ⟨_, _, h⟩ => h.valid.valid
  step := by
    rintro w i ⟨m, n, h⟩ hi
    rcases Finset.mem_union.mp hi with hi|hi
    · exact ⟨_, _, h.inc_z (.step hi)⟩
    · exact ⟨_, _, h.inc_u (.step hi)⟩

lemma Loose.inc_z (h : s.Loose m a) (hd : GoodWidthIn s.z d) :
    (s.inc d).Loose (m + d) a := ⟨h.toPure.inc_z hd, h.atom⟩

lemma Loose.dec_z (h : s.Loose m a) (hd : GoodWidthIn s.z d) :
    (s.dec d).Loose (m-d) a := ⟨h.toPure.dec_z hd, h.atom⟩

lemma Loose.inc_i (h : s.Loose m a) {i : Axis} (hi : i ∈ s.u) (hd : GoodWidthIn {i} d) :
    (s.inc d).Loose m (fun j => a j + if j = i then d else 0) := by
  refine .make h.toFrame h.mz ?_ ?_
  · intro j hj
    refine (h.atom j hj).add ?_
    split
    · subst j; exact hd
    · exact .zero
  · rw [inc_w, inc_u, h.eq, add_assoc, Finset.sum_add_distrib]; simp [hi]

lemma loose_grid (f : Frame z u) : IsGrid (z ∪ u) {w | ∃ m a, Loose ⟨z, u, w⟩ m a} where
  nonempty := ⟨0, _, _, loose_proj f 0 (zero_smul _ _).symm⟩
  valid := fun _ ⟨_, _, h⟩ => h.valid.valid
  step := by
    rintro w i ⟨m, a, h⟩ hi
    rcases Finset.mem_union.mp hi with hi|hi
    · exact ⟨_, _, h.inc_z (.step hi)⟩
    · exact ⟨_, _, h.inc_i hi (.step (Finset.mem_singleton_self _))⟩

lemma Center.good {r : Axis → ℚ} {p : Axis → MarkRow} {R}
    (h : Center s r p R) : s.Good := by
  apply h.split_pos.mp
  rw [h.split_center]
  exact (h.positive.pos_center h.centers).add_u h.aux'

/-- High width detectors, loose and cofinal. -/
def high (s : Shape) (k : ℕ) : Shape := ⟨s.z, s.u, k • projW s.scope⟩

lemma high_same (s : Shape) (k : ℕ) : (s.high k).Same s := ⟨rfl, rfl⟩

lemma Valid.high_loose (h : s.Valid) (k : ℕ) :
    (s.high k).Loose (k • projW s.z) (fun i => k • i.sq) := by
  simp_rw [← Nat.cast_smul_eq_nsmul ℚ]
  exact loose_proj (s := s.high k) h.toFrame k (Nat.cast_smul_eq_nsmul ℚ k (projW s.scope)).symm

lemma Valid.high (h : s.Valid) (k : ℕ) : (s.high k).Valid :=
  (h.high_loose k).valid

def rise (s : Shape) (k : ℕ) : Width := (s.high k).w - s.w

lemma Valid.diff_high (h : s.Valid) (k : ℕ) :
    s.Diff (s.high k) (s.rise k) :=
  ⟨h, h.high k, (high_same ..).symm, rfl⟩

lemma Join.high (h : s.Join t r) (k : ℕ) : (s.high k).Join (t.high k) (r.high k) := by
  refine ⟨h.left.high k, h.right.high k, h.apart,
    Shape.ext h.z.symm h.u.symm ?_⟩
  rw [add_w]
  simp only [Shape.high]
  rw [h.scope, ← smul_add, ← sum_sq, ← sum_sq, ← sum_sq,
    Finset.sum_union h.apart.disjoint]

lemma Join.rise (h : s.Join t r) (k : ℕ) : r.rise k = s.rise k + t.rise k := by
  rw [Shape.rise, Shape.rise, Shape.rise, (h.high k).w, h.w, add_sub_add_comm]

variable {s' t' r' : Shape} {e : Width}

lemma Join.diff (h : s.Join t r) (h' : s'.Join t' r')
    (hs : s.Diff s' d) (ht : t.Diff t' e) :
    r.Diff r' (d + e) := by
  rw [← h.sum, ← h'.sum]
  exact hs.add ht h.apart

lemma Join.step (h : s.Join t r) (h' : s'.Join t' r')
    (hs : s.Step s' d) (ht : t.Step t' e) :
    r.Step r' (d + e) := by
  rw [← h.sum, ← h'.sum]
  exact hs.add ht h.apart

lemma Diff.complete (h : s.Diff s' d) (g : s.Diff t e) (h' : t.Diff t' d) :
    s'.Diff t' e := by
  simpa only [add_comm e d, neg_add_cancel_left] using h.symm.trans (g.trans h')

lemma Diff.complete' (h : s.Diff s' d) (g : s'.Diff t' e) (h' : t.Diff t' d) :
    s.Diff t e :=
  h.symm.complete g h'.symm

lemma Diff.complete_step (h : s.Diff s' d) (g : s.Step t e) (h' : t.Diff t' d) :
    s'.Step t' e :=
  ⟨h.complete g.toDiff h', h.same.1 ▸ g.marker⟩

lemma Join.parts_z (h : s.Join t r) : FParts₂ s.z t.z r.z :=
  ⟨h.apart.z, h.z.symm⟩
lemma Join.parts_u (h : s.Join t r) : FParts₂ s.u t.u r.u :=
  ⟨h.apart.u, h.u.symm⟩
lemma Join.parts (h : s.Join t r) : FParts₂ s.scope t.scope r.scope :=
  ⟨h.apart, h.scope.symm⟩

lemma _root_.OAI.NumberTheory.BSD.Mixed.Frame.parts (h : Frame z u) :
    FParts₂ z u (z ∪ u) :=
  ⟨h.disj, rfl⟩

end OAI.NumberTheory.BSD.Mixed.Shape

namespace OAI.NumberTheory.BSD.Mixed.Shape

variable {ι : Type*} [Fintype ι]

/-- Many-shape version of `Join`. -/
structure Union (s : ι → Shape) (r : Shape) : Prop where
  left : ∀ i, (s i).Valid
  apart : Pairwise fun i j => (s i).Apart (s j)
  sum : ∑ i, s i = r

namespace Union

variable {s s' : ι → Shape} {r r' : Shape} (h : Union s r)

lemma make (hs : ∀ i, (s i).Valid) (hd : Pairwise fun i j => (s i).Apart (s j)) :
    Union s (∑ i, s i) := ⟨hs, hd, rfl⟩

include h

lemma valid : r.Valid := h.sum ▸ .sum_univ h.left h.apart

lemma good (hs : ∀ i, (s i).Good) : r.Good := h.sum ▸ .sum_univ hs h.apart

lemma unary [Subsingleton ι] (i : ι) : r = s i := by
  rw [← h.sum]
  exact Fintype.sum_eq_single i (fun j h => (h (Subsingleton.elim ..)).elim)

lemma w : r.w = ∑ i, (s i).w := by rw [← h.sum, sum_w]

lemma marker : r.marker = ∑ i, (s i).marker := h.sum ▸ marker_sum_univ h.left h.apart

lemma parts_z : FParts (fun i => (s i).z) r.z := by
  rw [← h.sum, sum_z]
  exact .of_pairwise fun _ _ e => (h.apart e).z

lemma parts_u : FParts (fun i => (s i).u) r.u := by
  rw [← h.sum, sum_u]
  exact .of_pairwise fun _ _ e => (h.apart e).u

lemma parts : FParts (fun i => (s i).scope) r.scope := by
  rw [← h.sum, sum_scope]
  exact .of_pairwise fun _ _ e => h.apart e

lemma reindex {κ : Type*} [Fintype κ] (e : κ ≃ ι) :
    Union (fun j => s (e j)) r :=
  ⟨fun _ => h.left _, fun _ _ n => h.apart (e.injective.ne n),
    (e.sum_comp s).trans h.sum⟩

lemma restrict {κ : Type*} [Fintype κ] {g : κ → ι} (hg : Function.Injective g) :
    Union (fun j => s (g j)) (∑ j, s (g j)) :=
  .make (fun _ => h.left _) fun _ _ n => h.apart (hg.ne n)

lemma subtype (p : ι → Prop) [Fintype {i // p i}] :
    Union (fun i : {i // p i} => s i) (∑ i : {i // p i}, s i) :=
  h.restrict Subtype.val_injective

lemma split [DecidableEq ι] (i : ι) :
    (s i).Join (∑ j : {j // j ≠ i}, s j) r :=
  ⟨h.left _, (h.subtype _).valid,
    (apart_sum_right ..).mpr (fun j _ => h.apart (Ne.symm j.property)),
    (Fintype.sum_eq_add_sum_subtype_ne s i).symm.trans h.sum⟩

variable {d : ι → Width}

lemma inc (hd : ∀ i, GoodWidthIn (s i).scope (d i)) :
    Union (fun i => (s i).inc (d i)) (r.inc (∑ i, d i)) :=
  ⟨fun i => (h.left i).inc (hd i), h.apart, by rw [sum_inc, h.sum]⟩

lemma dec (hd : ∀ i, GoodWidthIn (s i).scope (d i)) :
    Union (fun i => (s i).dec (d i)) (r.dec (∑ i, d i)) :=
  ⟨fun i => (h.left i).dec (hd i), h.apart, by rw [sum_dec, h.sum]⟩

lemma dec_one [DecidableEq ι] (i : ι) {x : Width} (hx : GoodWidthIn (s i).scope x) :
    Union (fun j => (s j).dec (if j = i then x else 0)) (r.dec x) := by
  have hd : ∀ j, GoodWidthIn (s j).scope (if j = i then x else 0) := by
    intro j
    split
    · subst j; exact hx
    · exact .zero
  simpa only [Fintype.sum_ite_eq'] using h.dec hd

lemma diff (h' : Union s' r') (hd : ∀ i, (s i).Diff (s' i) (d i)) :
    r.Diff r' (∑ i, d i) := by
  rw [← h.sum, ← h'.sum]
  exact Diff.sum_univ hd h.apart

lemma step (h' : Union s' r') (hd : ∀ i, (s i).Step (s' i) (d i)) :
    r.Step r' (∑ i, d i) := by
  rw [← h.sum, ← h'.sum]
  exact Step.sum_univ hd h.apart

end Union
end OAI.NumberTheory.BSD.Mixed.Shape

/-!
## Marker basis changes

`s.Rotates t A` if the polarization of `t` is the pullback of
that of `s` by an integral invertible change of marker coordinates, with
auxiliary coordinates untouched.

This file: geometry at shape level only; bundle change of coordinates later.
-/

namespace OAI.NumberTheory.BSD.Mixed

open FMat

namespace Frame

variable {z u : Scope} {A : Width} (h : Frame z u)
include h

lemma total (ha : IntegralUnimod z z A) :
    IntegralUnimod (z ∪ u) (z ∪ u) (A + projW u) :=
  ha.union (.proj u) h.disj h.disj

lemma total_shearW (i : Axis) (v : MarkRow) :
    shearW z i v + projW u = shearW (z ∪ u) i v := by
  have he : projW (z ∪ u) = projW z + projW u := Finset.sum_union h.disj
  rw [shearW, shearW, he, add_right_comm]

lemma total_apply_z (A : Width) (i : Axis) (hi : i ∈ z) (j : Axis) :
    (A + projW u) i j = A i j := by
  simp [projW, proj_apply, Finset.disjoint_left.mp h.disj hi]

lemma total_apply_u (ha : IntegralUnimod z z A) (i : Axis) (hi : i ∈ u) (j : Axis) :
    (A + projW u) i j = projW u i j := by
  simp [ha.rows (Finset.disjoint_right.mp h.disj hi)]

lemma total_z (A : Width) {w : Width} (hw : w.In z) :
    pullW (A + projW u) w = pullW A w :=
  hw.pullW_congr (h.total_apply_z A)

lemma total_u (ha : IntegralUnimod z z A) {w : Width} (hw : w.In u) :
    pullW (A + projW u) w = w :=
  (hw.pullW_congr (h.total_apply_u ha)).trans hw.pullW_proj

lemma total_marker (ha : IntegralUnimod z z A) (w : Width) :
    pullW (projW z) (pullW (A + projW u) w) = pullW A (pullW (projW z) w) := by
  have hz : projW u * projW z = 0 := by
    ext1 i j
    rw [projW, proj_mul_apply]
    split
    · rename_i hi
      simp [projW, proj_apply, Finset.disjoint_right.mp h.disj hi]
    · rfl
  rw [pullW_pullW, pullW_pullW, FMat.add_mul, hz, ha.cols.mul_proj,
      ha.rows.proj_mul, add_zero]

end Frame

namespace Shape

structure Rotates (s t : Shape) (A : Width) : Prop where
  left : s.Valid
  same : s.Same t
  unimod : IntegralUnimod s.z s.z A
  width : t.w = pullW (A + projW s.u) s.w

variable {s t : Shape} {A m n d : Width} (h : s.Rotates t A)

namespace Rotates

lemma shear (hs : s.Valid) (ht : s.Same t)
    {i : Axis} {v : MarkRow} (hi : i ∈ s.z) (hv : AGRow false i.color v)
    (hsupp : v.support ⊆ s.z) (he : v i = 0)
    (hw : t.w = pullW (shearW s.scope i v) s.w) :
    s.Rotates t (shearW s.z i v) :=
  ⟨hs, ht, .shearW hi hv hsupp he, by rw [hs.total_shearW]; exact hw⟩

include h

lemma right : t.Valid where
  toFrame := h.same.1 ▸ h.same.2 ▸ h.left.toFrame
  valid := by
    rw [← h.same.scope, h.width]
    exact (h.left.total h.unimod).pullW h.left.unif.2 h.left.valid

lemma marker : t.marker = pullW A s.marker := by
  rw [Shape.marker, ← h.same.1, h.width]
  exact h.left.total_marker h.unimod _

lemma good (hs : s.Good) : t.Good :=
  h.right.good (by rw [← h.same.1, h.marker]; exact h.unimod.pd hs.pd)

lemma pure (hp : s.Pure m n) : t.Pure (pullW A m) n where
  toFrame := h.right.toFrame
  mz := h.same.1 ▸ h.unimod.pullW h.left.unif_z.2 hp.mz
  nu := h.same.2 ▸ hp.nu
  eq := by
    rw [h.width, hp.eq, pullW_add, hp.total_z A hp.mz.2, hp.total_u h.unimod hp.nu.2]

lemma inc_z (hd : GoodWidthIn s.z d) :
    (s.inc d).Rotates (t.inc (pullW A d)) A :=
  ⟨h.left.inc_z hd, h.same, h.unimod, by
    rw [inc_w, inc_w, inc_u, pullW_add, h.width, h.left.total_z A hd.2]⟩

lemma dec_z (hd : GoodWidthIn s.z d) :
    (s.dec d).Rotates (t.dec (pullW A d)) A :=
  ⟨h.left.dec_z hd, h.same, h.unimod, by
    rw [dec_w, dec_w, dec_u, pullW_sub, h.width, h.left.total_z A hd.2]⟩

end Rotates
end Shape
end OAI.NumberTheory.BSD.Mixed
