module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Support
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject

/-!
# Splitting boxes

We propagate ray splits to binary splits of rectangles; dually
build complementary subobjects to rectangles (the `off` construction).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open Radial SharedCat
open scoped Classical ENNReal
universe v u
variable {I : Type}


variable [Fintype I]
variable {C : Type u} [Category.{v} C] [Abelian C]
variable [SubobjectComplete C] [LengthInf C] {L : C}

namespace Mesh

open Shape
variable (M : Mesh I L) {q r u v : Shape I} {x : I → ℝ} {i : I} {a b c : ℝ}

/-- A transverse split. -/
structure Chops (i : I) (a : ℝ) (q u v : Shape I) : Prop where
  lower : u.zone = q.zone ⊓ (high (ax i) a)ᶜ
  upper : v.zone = q.zone ⊓ high (ax i) a
  boxes : Parts (M.box q) (M.box u) (M.box v)

def Fork (q u v : Shape I) : Prop :=
  ∃ (i : I) (a : ℝ), M.Chops i a q u v ∨ M.Chops i a q v u

section
variable {M}

lemma Chops.fork (h : M.Chops i a q u v) : M.Fork q u v := ⟨_,_,Or.inl h⟩

lemma Chops.zones (h : M.Chops i a q u v) : Parts q.zone u.zone v.zone := by
  rw [h.lower,h.upper]
  exact ⟨by rw [← inf_sup_left]; simp,
    disjoint_compl_left.mono inf_le_right inf_le_right⟩

lemma Fork.symm (h : M.Fork q u v) : M.Fork q v u :=
  let ⟨_,_,h⟩ := h
  ⟨_,_,h.symm⟩

lemma Fork.zones (h : M.Fork q u v) : Parts q.zone u.zone v.zone := by
  rcases h with ⟨_,_,h|h⟩
  · exact h.zones
  · exact h.zones.symm

lemma Fork.left (h : M.Fork q u v) : u ≤ q := zone_le_zone.mp h.zones.left
lemma Fork.right (h : M.Fork q u v) : v ≤ q := h.symm.left

lemma Fork.boxes (h : M.Fork q u v) : Parts (M.box q) (M.box u) (M.box v) := by
  rcases h with ⟨_,_,h|h⟩
  · exact h.boxes
  · exact h.boxes.symm

end

/-- Set a coordinate to a bounded interval. -/
def chunk (q : Shape I) (i : I) (h : a < b) : Shape I :=
  q.set i (.seg ⟨a,b-a,sub_pos.mpr h⟩)

omit [Fintype I] in
lemma chunk_self {d : Band} (h : q i = .seg d) :
    chunk q i (show d.lo < d.hi from lt_add_of_pos_right _ d.pos) = q := by
  rw [chunk]
  convert set_self (q := q) (i := i) using 2
  rw [h]
  exact congrArg _ (Band.ext rfl (add_sub_cancel_left ..))

lemma mem_chunk (h : a < b) :
    x ∈ (chunk q i h).zone ↔ (a ≤ x i ∧ x i < b) ∧ ∀ j, j ≠ i → x j ∈ q j := by
  rw [chunk,mem_zone_set,Span.mem_seg,Band.mem]
  simp

lemma ray_chop (q) (i : I) (h : a < b) :
    M.Chops i b (q.set i (.ray a)) (chunk q i h) (q.set i (.ray b)) := by
  constructor
  · apply SetLike.ext; intro y
    rw [mem_chunk,Zone.mem_inf,Zone.mem_compl,mem_high,not_le,ax_apply,
      mem_zone_set,Span.mem_ray]
    exact ⟨fun d => ⟨⟨d.1.1,d.2⟩,d.1.2⟩,fun d => ⟨⟨d.1.1,d.2⟩,d.1.2⟩⟩
  · apply SetLike.ext; intro y
    rw [mem_zone_set,Zone.mem_inf,mem_high,ax_apply,
      mem_zone_set,Span.mem_ray,Span.mem_ray]
    exact ⟨fun d => ⟨⟨h.le.trans d.1,d.2⟩,d.1⟩,fun d => ⟨d.2,d.1.2⟩⟩
  · have hi : i ∈ (q.set i (.ray a)).active := by simp [mem_active]
    simpa [front,back,chunk,lo] using M.split hi (sub_pos.mpr h)

lemma chunk_chop (q) (i : I) (h : a < b) (k : b < c) :
    M.Chops i b (chunk q i (h.trans k)) (chunk q i h) (chunk q i k) := by
  have l : (chunk q i h).zone = (chunk q i (h.trans k)).zone ⊓ (high (ax i) b)ᶜ := by
    apply SetLike.ext; intro y
    rw [mem_chunk,Zone.mem_inf,Zone.mem_compl,mem_high,not_le,ax_apply,mem_chunk]
    exact ⟨fun d => ⟨⟨⟨d.1.1,d.1.2.trans k⟩,d.2⟩,d.1.2⟩,
      fun d => ⟨⟨d.1.1.1,d.2⟩,d.1.2⟩⟩
  have r : (chunk q i k).zone = (chunk q i (h.trans k)).zone ⊓ high (ax i) b := by
    apply SetLike.ext; intro y
    rw [mem_chunk,Zone.mem_inf,mem_high,ax_apply,mem_chunk]
    exact ⟨fun d => ⟨⟨⟨h.le.trans d.1.1,d.1.2⟩,d.2⟩,d.1.1⟩,
      fun d => ⟨⟨d.2,d.1.1.2⟩,d.1.2⟩⟩
  refine ⟨l,r,(M.ray_chop q i (h.trans k)).boxes.cancel
    (M.mono (zone_le_zone.mp (l.le.trans inf_le_left)))
    (M.mono (zone_le_zone.mp (r.le.trans inf_le_left))) ?_⟩
  rw [(M.ray_chop q i k).boxes.sup_eq]
  exact (M.ray_chop q i h).boxes

lemma bisect (i : I) (a : ℝ) (q : Shape I) :
    q.zone ≤ (high (ax i) a)ᶜ ∨ q.zone ≤ high (ax i) a ∨
    ∃ u v, M.Chops i a q u v := by
  rcases le_or_gt a (q.lo i) with h|h
  · exact .inr (.inl fun x hx => h.trans (lo_le hx i))
  unfold lo at h
  cases e : q i with
  | ray b =>
    rw [e,Span.lo_ray] at h
    have d := M.ray_chop q i h
    rw [← e,set_self] at d
    exact .inr (.inr ⟨_,_,d⟩)
  | seg b =>
    rcases le_or_gt b.hi a with k|k
    · refine .inl fun x hx ha => ?_
      have d := hx i
      rw [e] at d
      exact d.2.not_ge (k.trans ha)
    · rw [e,Span.lo_seg] at h
      have d := M.chunk_chop q i h k
      rw [chunk_self e] at d
      exact .inr (.inr ⟨_,_,d⟩)

lemma Chops.refine_le {M : Mesh I L} (h : M.Chops i a q u v)
    (l : r ≤ q) {S : Subobject L}
    (hu : ∀ d ≤ r, d ≤ u → M.box d ≤ S) (hv : ∀ d ≤ r, d ≤ v → M.box d ≤ S) :
    M.box r ≤ S := by
  rcases M.bisect i a r with low|high|⟨d,d',c⟩
  · exact hu _ le_rfl (zone_le_zone.mp (by rw [h.lower]; exact le_inf (zone_mono l) low))
  · exact hv _ le_rfl (zone_le_zone.mp (by rw [h.upper]; exact le_inf (zone_mono l) high))
  · refine c.boxes.cover.trans (sup_le (hu d c.fork.left ?_) (hv d' c.fork.right ?_))
    · exact zone_le_zone.mp (by rw [c.lower,h.lower]; exact inf_le_inf (zone_mono l) le_rfl)
    · exact zone_le_zone.mp (by rw [c.upper,h.upper]; exact inf_le_inf (zone_mono l) le_rfl)

lemma Fork.refine_le {M : Mesh I L} (h : M.Fork q u v)
    (l : r ≤ q) {S : Subobject L}
    (hu : ∀ d ≤ r, d ≤ u → M.box d ≤ S) (hv : ∀ d ≤ r, d ≤ v → M.box d ≤ S) :
    M.box r ≤ S := by
  rcases h with ⟨_,_,h|h⟩
  · exact h.refine_le l hu hv
  · exact h.refine_le l hv hu

/-- Ascend to any containing orthant by reverse binary splits. -/
lemma ascend {P : Shape I → Prop} (base : P q)
    (step : ∀ {r u v}, M.Fork r u v → P u → P r)
    (h : q ≤ rays x) : P (rays x) := by
  have extend (r : Shape I) (i : I) (p : P r) : P (r.set i (.ray (r.lo i))) := by
    unfold lo
    cases e : r i with
    | ray a => rw [Span.lo_ray,← e,set_self]; exact p
    | seg b =>
      apply step (M.ray_chop r i (show b.lo < b.hi from lt_add_of_pos_right _ b.pos)).fork
      rw [chunk_self e]
      exact p
  have move (r : Shape I) (i : I) (p : P r) (l : x i ≤ r.lo i) :
      P (r.set i (.ray (x i))) := by
    rcases l.eq_or_lt with l|l
    · rw [l]; exact extend r i p
    exact step (M.ray_chop r i l).fork.symm (extend r i p)
  let f (s : Finset I) : Shape I := fun i => if i ∈ s then .ray (x i) else q i
  rw [show rays x = f Finset.univ by funext i; simp [f]]
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction with
  | empty => simpa [f] using base
  | @insert i s hi ih =>
    rw [show f (insert i s) = (f s).set i (.ray (x i)) by
      funext j; by_cases e : j=i <;> simp [e,f]]
    exact move _ _ ih (by simpa [lo,f,hi] using le_rays.mp h i)

/-- Outside within a rectangle. -/
private def rest (q r : Shape I) :=
  ⨆ (t : Shape I) (_ : t ≤ r) (_ : Disjoint t.zone q.zone), M.box t

private lemma rest_le {S : Subobject L} :
    M.rest q r ≤ S ↔ ∀ t ≤ r, Disjoint t.zone q.zone → M.box t ≤ S := by
  simp [rest]

private lemma le_rest (l : u ≤ r) (d : Disjoint u.zone q.zone) :
    M.box u ≤ M.rest q r :=
  M.rest_le.mp le_rfl u l d

private lemma rest_mono (l : u ≤ r) : M.rest q u ≤ M.rest q r :=
  M.rest_le.mpr fun _ k d => M.le_rest (k.trans l) d

private lemma rest_off : M.rest q r ≤ M.off q :=
  M.rest_le.mpr fun _ _ => M.le_off

private lemma rest_self : M.rest q q = ⊥ :=
  bot_unique (M.rest_le.mpr fun _ l d =>
    (disjoint_zone.mp d lo_mem (zone_mono l lo_mem)).elim)

private lemma rest_parts (l : q ≤ rays x) :
    Parts (M.box (rays x)) (M.box q) (M.rest q (rays x)) := by
  refine (M.ascend (P := fun r => q ≤ r ∧ Parts (M.box r) (M.box q) (M.rest q r))
    ⟨le_rfl,by rw [M.rest_self]; exact Parts.bot⟩ ?_ l).2
  rintro r u v f ⟨k,p⟩
  have d : Disjoint v.zone q.zone := f.zones.disjoint.symm.mono_right (zone_mono k)
  have e : M.rest q r = M.rest q u ⊔ M.box v :=
    le_antisymm
      (M.rest_le.mpr fun _ h g => f.refine_le h
        (fun _ e t => (M.le_rest t (g.mono_left (zone_mono e))).trans le_sup_left)
        (fun _ _ t => (M.mono t).trans le_sup_right))
      (sup_le (M.rest_mono f.left) (M.le_rest f.right d))
  rw [e]
  exact ⟨k.trans f.left, f.boxes.trans p⟩

variable [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C]

theorem parts_off : Parts ⊤ (M.box q) (M.off q) := by
  let R (n : ℕ) := M.rest q (rays (shift q.lo n))
  have e : M.off q = ⨆ n, R n :=
    le_antisymm
      (M.off_le.mpr fun t d =>
        let ⟨n,h⟩ := le_shift q.lo t; le_iSup_of_le n (M.le_rest h d))
      (iSup_le fun _ => M.rest_off)
  have mono : Monotone R := fun _ _ h => M.rest_mono (rays_anti (shift_anti h))
  have p (n) : Parts (M.whole q.lo n) (M.box q) (R n) :=
    M.rest_parts (le_rays.mpr shift_le)
  rw [e]
  constructor
  · exact top_unique ((M.iSup_whole q.lo).ge.trans (iSup_le fun n =>
      (p n).cover.trans (sup_le_sup le_rfl (le_iSup R n))))
  · rw [disjoint_iff, Subobject.inf_iSup_of_monotone mono]
    exact bot_unique (iSup_le fun n => (p n).inf_eq.le)

variable {M} in
lemma Fork.off_eq (f : M.Fork q u v) :
    M.off u = M.box v ⊔ M.off q :=
  ((M.parts_off.trans f.boxes).symm.compare M.parts_off.symm
    (sup_le (M.le_off f.zones.disjoint.symm) (M.off_anti f.left)) le_rfl).symm

variable {M} in
lemma Fork.off_inf (f : M.Fork q u v) : M.off u ⊓ M.off v = M.off q := by
  rw [f.off_eq,sup_comm,sup_inf_assoc_of_le _ (M.off_anti f.right),
    M.parts_off.inf_eq,sup_bot_eq]

private lemma rest_eq (h : q ≤ rays x) :
    M.box (rays x) ⊓ M.off q = M.rest q (rays x) :=
  ((M.rest_parts h).symm.compare (M.parts_off.restrict (M.mono h) le_top).symm
    (le_inf (M.rest_parts h).right M.rest_off) le_rfl).symm

lemma tails_eq (x n) :
    M.box (rays x) ⊓ M.off (corner x n) = M.tails x n := by
  apply le_antisymm
  · rw [M.rest_eq corner_le]
    refine M.rest_le.mpr fun t h d => ?_
    obtain ⟨i,hi⟩ := not_forall.mp (disjoint_zone.mp d lo_mem)
    have l : x i + ((n:ℝ)+1) ≤ t.lo i := le_of_not_gt (fun a => hi ⟨le_rays.mp h i,a⟩)
    refine le_iSup_of_le i (M.mono (zone_le_zone.mp fun y hy => ?_))
    exact mem_zone_set.mpr ⟨l.trans (lo_le hy i),fun j _ => zone_mono h hy j⟩
  · refine le_inf M.tails_le (iSup_le fun i => M.le_off
      (disjoint_zone.mpr fun y h g => ?_))
    exact (g i).2.not_ge (mem_zone_set.mp h).1

@[simp] lemma paint_bot : M.paint ⊥ = ⊥ := by
  refine bot_unique (M.orthants fun x => le_of_eq ((M.tails_fill x).of_le_all _ fun n => ?_))
  rw [← M.tails_eq]
  exact le_inf inf_le_right
    (inf_le_left.trans (M.paint_le short_corner disjoint_bot_left))

end Mesh

end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
