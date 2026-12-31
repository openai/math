module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Slide
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Temp.Toll

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace Bar

open Function DC

variable {R E : Type} [Ring R] [AddCommGroup E] [Module R E]
variable {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
variable {t : Bar P S B} {X : Twist P S → Submodule R E}

local notation "D" => Twist P S

variable {F : Fabric R (Twist P S)} {η : E →ₗ[R] F.A} {g : t.Wind}
variable (c : t.Cast X F η) (h : t.Fueled X g)

variable {z : Temp}

section
omit [Lattice P] [IsOrderedAddMonoid P] [PartialOrder S] [IsOrderedAddMonoid S]
  [Turn S] [Lattice B] [IsOrderedAddMonoid B]

variable {d e : Twist P S} {r : Pair}

private lemma Older.add_right (h : t.Older d r e) {u} (hu : u ∈ t.null) :
    t.Older d r (e + stitch r u) :=
  ⟨by simpa using t.null.add_mem h.1 hu,fun s ne => by simp [ne, h.2 s ne]⟩

private lemma Older.sub_right (h : t.Older d r e) {u} (hu : u ∈ t.null) :
    t.Older d r (e - stitch r u) := by
  simpa [sub_eq_add_neg] using h.add_right (t.null.neg_mem hu)

private lemma Older.crest (h : t.Older d r e) {u} (hu : u ∈ t.null) (z : Temp) :
    t.Older d r (e + z.crest (stitch r u)) := by
  cases z
  · exact h.add_right hu
  · simpa only [Temp.crest, add_zero]

private lemma Older.uncrest {u} (h : t.Older (d + z.crest (stitch r u)) r e) :
    t.Older d r e := by
  refine ⟨h.1,fun s ne => ?_⟩
  rw [h.2 s ne]
  cases z <;> simp [Temp.crest, ne]

end

namespace Cast

include c h

variable {n : ℤ}

local notation "sh" => Bed.shift (Bar.bed t)

/-- If a whole older box satisfies the cohomology bound, so does d.
Slide gives vanishing on the double slot, then the wedge argument
uses each constituent to transfer to the single slot and the complex. -/
lemma box (d : D) (r : Pair) {p q u v} (pq : t.Arms p q)
    (pu : t.Piece (d.2 r) p u) (qv : t.Piece (d.2 r) q v)
    (old : ∀ e, t.Older d r e → ∀ w : D, 0 ≤ w → w ≤ stitch r p + stitch r q →
      sh e = sh (d + z.crest (stitch r q) + z.crest (stitch r p) - w) →
      z.Bound n (F.slot ∅ e)) :
    z.Bound n (F.slot ∅ d) := by
  let a : D := stitch r p
  let b : D := stitch r q
  have la : 0 ≤ a := stitch_nonneg.mpr pq.lp
  have lb : 0 ≤ b := stitch_nonneg.mpr pq.lq
  have ma : F.Monic {b} a := Fabric.monic_singleton_left la lb (c.touch_slot h r pq)
  have mb := F.monic_empty lb
  let y := d + z.crest b
  let x := y + z.crest a
  change ∀ e, t.Older d r e → ∀ w : D, 0 ≤ w → w ≤ a+b →
    sh e = sh (x-w) → _ at old
  have one (e) (oe : t.Older d r e) (w : D) (lw : 0 ≤ w) (wa : w ≤ a)
      (eq : sh e = sh (x-w)) : z.Bound (z.toll n) (F.slot {b} e) := by
    rw [← show insert b (∅ : Set D) = {b} by simp]
    apply Temp.wedge mb
    · exact old e oe w lw (wa.trans (le_add_of_nonneg_right lb)) eq
    · apply old _ (oe.sub_right pq.nq) (w+b) (add_nonneg lw lb) (add_le_add wa le_rfl)
      rw [map_sub,eq, ← map_sub,sub_sub]
  have two : z.Bound (z.toll (z.toll n)) (F.slot {a,b} x) := by
    intro i hi
    refine c.slide h r pq x i ?_
    intro e oe eq
    have ne : t.Older d r e := oe.uncrest.uncrest
    refine Temp.wedge ma (one e ne 0 le_rfl la (by rw [eq,sub_zero]))
      (one (e-a) (ne.sub_right pq.np) a la le_rfl (by rw [map_sub,eq,← map_sub])) i hi
  have target : z.Bound (z.toll n) (F.slot {b} y) := by
    have lu := stitch_nonneg (P := P) (r := r) |>.mpr pu.nonneg
    have ua : stitch r u ≤ a := stitch_le_stitch.mpr pu.le
    refine Temp.back ma lu ua (one _ ?_ _ lu ua rfl) two
    unfold y
    rw [add_sub_right_comm, add_sub_right_comm d]
    have g : t.Older d r (d - stitch r u) := older_sub pu.packet
    exact (g.crest pq.nq z).crest pq.np z
  have lv := stitch_nonneg (P := P) (r := r) |>.mpr qv.nonneg
  have vb : stitch r v ≤ b := stitch_le_stitch.mpr qv.le
  apply Temp.back mb lv vb
  · have k : 0 ≤ z.crest a ∧ z.crest a ≤ a := by cases z <;> simp [Temp.crest,la]
    refine old _ ?_ (z.crest a + stitch r v) (add_nonneg k.1 lv) (add_le_add k.2 vb) ?_
    · rw [add_sub_right_comm]
      have g : t.Older d r (d - stitch r v) := older_sub qv.packet
      exact g.crest pq.nq z
    · unfold x y
      rw [← sub_sub,add_sub_cancel_right]
  · rwa [show insert b (∅ : Set D) = {b} by simp]

omit c h in
private lemma pay (ok : t.OK) {d e a b w : D} (hw : 0 ≤ w) (hl : w ≤ a+b)
    (eq : sh e = sh (d + z.crest b + z.crest a - w)) (i : ℕ) :
    t.score z d i ≤ t.score z e i + sh (a+b) i := by
  have f : t.bed.w e i = t.bed.w (d + z.crest b + z.crest a - w) i := by
    unfold Bed.w
    rw [eq]
  cases z
  · change -_ ≤ -t.bed.w e i + _
    rw [add_comm, ← sub_eq_add_neg, ← neg_sub, neg_le_neg_iff, f, sub_le_iff_le_add,show (@Temp.crest D _ .cold) = id by rfl,
      id_eq,id_eq,add_assoc,add_comm b a, ← Bed.w_add]
    exact ok.bed.w_mono (sub_le_self _ hw) i
  · change _ ≤ t.bed.w e i + _
    simp only [Temp.crest,add_zero] at f
    rw [f, ← Bed.w_add]
    exact ok.bed.w_mono ((sub_add_cancel d w).ge.trans (add_le_add le_rfl hl)) i

/-- Reduce raw inertia to null twists. -/
lemma change_packet (U : Set ℕ)
    (base : ∀ d, t.Null d → t.Raw z U d → z.Bound n (F.w d).cx) :
    ∀ d, t.Raw z U d → z.Bound n (F.w d).cx := by
  refine t.less_packets _ base ?_
  intro d r ih raw
  obtain ⟨p,q,u,v,pq,pu,qv,buy⟩ := raw.buy h.ok r
  rw [← Temp.Bound.empty]
  refine c.box h d r pq pu qv ?_
  intro e oe w hw hl eq
  rw [Temp.Bound.empty]
  refine ih e oe (buy e oe ?_)
  rw [map_add]
  exact pay h.ok hw hl eq

end Cast
end Bar
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
