module

import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.CRT.Duo
import OAI.NumberTheory.Langlands.BlochKato.TP.LiftChain
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RouteOps
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTools
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LoomTree

/-!
# Saturated cuts, adding a paid leaf
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near

open Studio Function

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

abbrev Full (T : Finset ℕ) (C : Set (Paint K)) :=
  Spindle (shortRoad K) T T C

/-- Admissible spectator twist with given marked axes. -/
structure Float (S : Stage K) (T : Finset ℕ) (d : Paint K) : Prop where
  skirts : Skirts T d
  nn : ∀ i ∉ T, 0 ≤ S.bed.w d i

/-- Increasing the set of paid axes by attaching one leaf. -/
inductive Leaf (T : Finset ℕ) (y : ℕ) : Paint K → ℝ → Prop
  | pole (hy : y ∉ T) (p : Pole K) (nn : 0 ≤ p) : Leaf T y (mark y p) p.width
  | edge (hy : y ∉ T) {x : ℕ} (hx : x ∈ T) (F : Seam K)
     (nn : 0 ≤ F) (cpt : shortRoad K x y F) :
      Leaf T y (seam x y F) F.flip.mass

variable {T U : Finset ℕ} {y : ℕ} {c d : Paint K} {m : ℝ}


namespace Leaf
variable (h : Leaf T y c m)
include h

lemma fresh : y ∉ T := by cases h <;> assumption

private lemma job :
    ∃ j, Job.val j = c ∧ j.payer = y ∧ j.Legal (shortRoad K) ∧ j.used ⊆ insert y T := by
  cases h with
  | pole _ p nn => exact ⟨.tag y p, rfl, rfl, nn, by simp⟩
  | @edge hy x hx E nn cpt =>
    refine ⟨.edge y x E.flip, Seam.seam_flip .., rfl, ⟨(ne_of_mem_of_not_mem hx hy).symm,
      Seam.flip_nonneg.mpr nn, Seam.compact_flip cpt⟩, ?_⟩
    simp [hx]

lemma nonneg : 0 ≤ c := by
  obtain ⟨j,rfl,-,e,-⟩ := h.job
  exact e.nonneg

lemma fee_nn : 0 ≤ m := by
  cases h with
  | pole _ p nn => exact Pole.width_nonneg nn
  | edge _ _ _ nn => exact Seam.mass_nonneg (Seam.flip_nonneg.mpr nn)

lemma skirts : Skirts T c := by
  cases h with
  | pole => exact Skirts.unary rfl
  | edge _ hx => exact Skirts.of_seam _ (.inl hx)

lemma shift (S : Stage K) {i} (hi : i ∉ T) :
    S.bed.shift c i = if y = i then m else 0 := by
  cases h with
  | pole => simp [Bed.shift_mark, Finsupp.single_apply, Stage.bed]
  | edge hy hx =>
    rw [Bed.shift_seam _ (ne_of_mem_of_not_mem hx hy)]
    simp [Finsupp.single_apply, ne_of_mem_of_not_mem hx hi, Stage.bed, Seam.turn_eq_flip]


lemma full {C : Set (Paint K)} (hc : Full T C) :
    Full (insert y T) (insert c C) := by
  obtain ⟨j,rfl,rfl,legal,sub⟩ := h.job
  obtain ⟨l,e,rfl,g,pay⟩ := hc
  refine ⟨.cons j l, ⟨legal,fun a => h.fresh (g a),e⟩, rfl, ?_, ?_⟩
  · exact Finset.union_subset sub (g.trans (Finset.subset_insert _ _))
  · rw [Route.pay, pay]

end Leaf

variable {S : Stage K}

lemma Float.mono (f : Float S T d) (e : T ⊆ U) :
    Float S U d :=
  ⟨f.skirts.mono e,fun i hi => f.nn i (fun a => hi (e a))⟩

lemma Float.add_leaf (f : Float S T d) (h : Leaf T y c m) :
    Float S T (d+c) where
  skirts := f.skirts.add h.skirts
  nn i hi := by
    rw [Bed.w_add,h.shift S hi]
    apply add_nonneg (f.nn i hi)
    split
    · exact h.fee_nn
    · exact le_rfl

lemma Float.sub_leaf (f : Float S T d) (h : Leaf T y c m)
    (enough : m ≤ S.bed.w d y) : Float S T (d-c) where
  skirts := f.skirts.sub h.skirts
  nn i hi := by
    rw [Bed.w_sub,h.shift S hi, sub_nonneg]
    split
    · subst i; exact enough
    · exact f.nn i hi


/-- Invisible to unpaid axes, e.g. changing a marked fee. -/
structure Internal (S : Stage K) (T : Finset ℕ) (c : Paint K) : Prop where
  skirts : Skirts T c
  shift : ∀ i ∉ T, S.bed.shift c i = 0

lemma Internal.mark (hy : y ∈ T) (p : Pole K) :
    Internal S T (mark y p) := by
  refine ⟨Skirts.unary rfl, fun i hi => ?_⟩
  simp [Bed.shift_mark, ne_of_mem_of_not_mem hy hi]

lemma Internal.seam {x} (ne : x ≠ y) (hx : x ∈ T) (hy : y ∈ T) (E : Seam K) :
    Internal S T (seam x y E) := by
  refine ⟨Skirts.of_seam E (.inl hx), fun i hi => ?_⟩
  simp [Bed.shift_seam _ ne,
    ne_of_mem_of_not_mem hx hi, ne_of_mem_of_not_mem hy hi]

lemma Float.add (f : Float S T d) (h : Internal S T c) : Float S T (d+c) where
  skirts := f.skirts.add h.skirts
  nn i hi := by rw [Bed.w_add,h.shift i hi,add_zero]; exact f.nn i hi

lemma Float.sub (f : Float S T d) (h : Internal S T c) : Float S T (d-c) where
  skirts := f.skirts.sub h.skirts
  nn i hi := by rw [Bed.w_sub,h.shift i hi,sub_zero]; exact f.nn i hi

variable {R : Type} [Ring R] {F : Fabric R (Paint K)}

structure Weave (S : Stage K) (F : Fabric R (Paint K)) : Prop where
  loom : F.Loom S.bed (shortRoad K)
  boost : F.Boost S.bed (shortRoad K)


namespace Weave

variable (w : Weave S F) {C : Set (Paint K)}
include w

lemma monic (h : Leaf T y c m) (hc : Full T C) :
    F.Monic C c := by
  by_cases z : c = 0
  · subst c; rw [F.monic_iff le_rfl]
    exact fun d => by rw [sub_zero]; exact inf_le_right
  apply (w.loom.reg (h.full hc).forest).monic
  obtain ⟨j,rfl,rfl,-⟩ := h.job
  obtain ⟨l,-,rfl,g,-⟩ := hc
  exact Job.notMem_cuts z (fun a => h.fresh (g a))

lemma upper (hc : Full T C) (f : Float S T d) :
    (F.slot C d).AtMost 0 := by
  simpa using hc.upper w.boost w.loom.ok f.skirts ∅ (by simp) (fun i _ => f.nn i)

lemma slack (hc : Full T C) (f : Float S T d) (hy : y ∉ T)
    (z : S.bed.w d y ≤ 0) : (F.slot C d).Van 0 := by
  have k := hc.lower w.boost w.loom.ok f.skirts {y} (by simpa)
    (by simpa [Stage.bed] using z)
  exact k 0 (by simp)


/-- Restriction at exact critical width is an isomorphism. -/
lemma activate (h : Leaf T y c m) (hc : Full T C) (f : Float S T d)
    (fee : S.bed.w d y = m)
    {B} (sub : C ⊆ B) (eq : B = insert c C) :
    Bijective ((F.res sub d).cycles 0) := by
  subst B
  have low := f.sub_leaf h fee.ge
  have ses := ((w.monic h hc).short d).ses_cycles 0 (w.upper hc low _ (by decide))
  have none : (F.slot C (d-c)).Van 0 := w.slack hc low h.fresh (by
    rw [Bed.w_sub,h.shift _ h.fresh,ite_eq_left rfl,fee,sub_self])
  refine ⟨(injective_iff_map_eq_zero _).mpr (fun x hx => ?_),ses.surj⟩
  obtain ⟨v,rfl⟩ := (ses.ex x).mp hx
  rw [(w.loom.pos.slot _ _).cycle_zero none v,map_zero]

end Weave

/-- Anchor increase: invisible on a pin-guarded slot. -/
def Nudge (y : ℕ) (d e : Paint K) : Prop :=
  ∃ a : Anchor K, 0 ≤ a ∧ e = d + mark y (Pole.anchor a)

lemma Nudge.le (n : Nudge y d c) : d ≤ c := by
  obtain ⟨a,h,rfl⟩ := n
  exact le_add_of_nonneg_right (mark_nonneg.mpr (by simpa))

lemma Nudge.snd (n : Nudge y d c) : c.2 = d.2 := by
  obtain ⟨a,_,rfl⟩ := n
  exact add_zero _

lemma Nudge.at_ne (n : Nudge y d c) (S : Stage K) {z} (ne : z ≠ y) :
    S.bed.w c z = S.bed.w d z := by
  obtain ⟨a,_,rfl⟩ := n
  simp [Bed.w_add, Bed.shift_mark, ne.symm]

/-- Adjust the width of one axis via invisible increases. -/
structure Trim (S : Stage K) (y : ℕ) (d : Paint K) (m : ℝ) where
  atop : Paint K
  low : Paint K
  left : Nudge y d atop
  right : Nudge y low atop
  fee : S.bed.w low y = m

private lemma bar_nn (nn : 0 ≤ m) : 0 ≤ Anchor.bar K 0 1 m := by
  intro x
  rw [Anchor.bar_apply]
  split
  · exact nn
  · exact le_rfl


lemma trim (S : Stage K) (y : ℕ) (d : Paint K) (m : ℝ) :
    Nonempty (Trim S y d m) := by
  let u := S.bed.w d y
  let a := max m u
  let credit r : Paint K := mark y (Pole.anchor (Anchor.bar K 0 1 r))
  have s r : S.bed.shift (credit r) y = r := by
    simp [credit, Bed.shift_mark, Stage.bed]
  let c := d + credit (a-u)
  refine ⟨⟨c,c - credit (a-m),
    ⟨_, bar_nn (sub_nonneg.mpr (le_max_right m u)), rfl⟩,
    ⟨_, bar_nn (sub_nonneg.mpr (le_max_left m u)), (sub_add_cancel ..).symm⟩,
    ?_⟩⟩
  rw [Bed.w_sub, Bed.w_add, s, s]
  change u + _ - _ = _
  ring

lemma cycles_bij {X Y : DC R} (g : X.Hom Y) (h : Bijective g.f) (i) :
    Bijective (g.cycles i) := by
  refine ⟨fun u v e => Subtype.ext (h.1 (congrArg Subtype.val e)), ?_⟩
  rintro ⟨z,hz⟩
  obtain ⟨x,rfl⟩ := h.2 z
  simp only [DC.mem_cycles, g.p_f, g.d_f, ← map_zero g.f,
    h.1.eq_iff] at hz
  exact ⟨⟨x,hz⟩,rfl⟩


lemma Weave.nudge (w : Weave S F) (n : Nudge y d c)
    {C : Set (Paint K)} (z : Pin)
    (guard : F.Guard C (mark y (Pole.pin K z))) :
    Bijective (F.up C n.le).f := by
  obtain ⟨a,h,rfl⟩ := n
  have hz : 0 ≤ z := by simpa using mark_nonneg.mp guard.nonneg
  have ds : Pole.anchor a ⊓ Pole.pin K z = 0 :=
    Prod.ext (inf_eq_left.mpr hz) (inf_eq_right.mpr h)
  exact (w.loom.covered y ds).bij_guard guard d

namespace Trim
variable (t : Trim S y d m)

lemma snd : t.low.2 = d.2 := t.right.snd.symm.trans t.left.snd

lemma at_ne {z} (ne : z ≠ y) : S.bed.w t.low z = S.bed.w d z :=
  (t.right.at_ne S ne).symm.trans (t.left.at_ne S ne)

lemma float (nn : 0 ≤ m) (h : Float S (insert y T) d) (k : Skirts T d) :
    Float S T t.low where
  skirts _ _ _ := by rw [t.snd]; exact k _ ‹_› ‹_›
  nn z hz := by
    by_cases e : z = y
    · rwa [e, t.fee]
    rw [t.at_ne e]
    exact h.nn z (by simpa [e])

end Trim

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near
