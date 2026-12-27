module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Target
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Clear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Snip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PadApi

/-!
# Entering and paying for the removal zigzag

If a leaf is covered through a noncentral hook, both restriction
and payment must pass through a spoke. The attachment condition
gives the triangle rule needed for restriction through that spoke.
For payment: modulo the leaf pin, divide by the pad, in exchange for
a guard at the hook. If not yet at center, divide this out by paying
the center guard through the spoke. (Divisions are slot slides; only
needed after clearing the pad.)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.SharedCat.Sat.Slides

open _root_.CategoryTheory CategoryTheory

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C] {A : T ⥤ C} {p q r : Cut T}

/-- Successive slides, clearing one denominator after another. -/
lemma telescope (h : Slides A (q.val-p.val) p) (k : Slides A (r.val-q.val) q) :
    Slides A (r.val-p.val) p := by
  rw [← sub_add_sub_cancel r.val q.val p.val]
  refine ⟨h.slide k.sat, ?_⟩
  intro a b le
  have e : a + ((r.val-q.val)+q.val) ≤ b + p.val := by
    simpa only [sub_add_cancel,sub_add_sub_cancel,← add_sub_assoc,sub_le_iff_le_add] using le
  refine ⟨(add_le_add_right k.le _).trans e,?_⟩
  rw [(h.slide_refines k.sat a b le).eq]
  exact congrArg (fun f => f.app _ _ e) k.refines.eq_relax

end BSD.SharedCat.Sat.Slides

namespace BSD.P4

open P2 SharedCat


/-- Seam triangle resulting from the branch cover condition. -/
private lemma triangle {b : Branch} {X Y : Ribbon} (h : b.Fits X Y)
    {d : Pole} {s : Set ℝ} (hx : X.Good d s) (hy : Y.Good d s)
    (ne : b.hook ≠ Y.star.root) :
    Triangles.triangle (rev b.edge.seam) (Y.star.spoke b.hook).seam
      (X.star.spoke b.leaf).seam := by
  have a := hx.spoke h.leaf_mem
  have t := hy.spoke (Y.mem_leaves.mpr ⟨h.hook_mem,ne⟩)
  change b.edge.profile.transpose.Triangle (Y.star.spoke b.hook).profile
    (X.star.spoke b.leaf).profile
  intro u v w
  rw [Profile.thick_transpose, Profile.thick_pos, Profile.thick_pos]
  simp only [Profile.thick,h.valid.apply,a.apply,t.apply]
  intro px py
  have g := mul_le_mul_of_nonneg_left (h.atLeaf ne _ _ _ _ py px) v.R_pos.le
  have e : v.R * Real.exp (-(v/u).t) = u.R := by
    rw [Real.exp_neg]
    change v.R * (v/u).R⁻¹ = _
    rw [TimeType.div_R,inv_div,mul_div_cancel₀ _ v.R_ne_zero]
  rw [mul_add, ← mul_assoc, e, ← TimeType.mul_g,
    add_comm (u/w).t, ← TimeType.mul_t, div_mul_div_cancel] at g
  exact (add_comm ..).trans_le g

namespace WX

variable {C : Context} {W : WX C}
variable {p q : W.Pose} {X Y : W.α → Ribbon} {b : W.α → Branch}
variable {hx : p.Lays X} {hy : q.Lays Y}

namespace BranchPose

variable (h : W.BranchPose hx hy b)

open QSlot LegTwist

/-- The frame supplies regularity and annihilation. -/
private lemma rule (hy : q.Lays Y) {a b c : Cut (Twist W.I W.P W.S)}
    (t : FrameRule a b c) :
    Regular (W.XG (.clear _) hy.box.w) [plainCut a,plainCut b] ∧
      Killed (QSlot (W.XG (.clear _) hy.box.w) [plainCut a,plainCut b]) (plainCut c) := by
  have sf := (W.frameG (.clear _) hy.valid_word).sliced
  have sh := (W.isPMatG (.clear _) hy.valid_word).toIsSheaf
  have r := sh.regular (sf.clean_guard t)
  exact ⟨r,sh.killed_qslot r (sf.guarded t).2⟩

/-! ### Coverage -/

section
variable [Nonempty W.α]

private lemma center (e : h.hook = q.root) :
    h.needle.F ≤ hx.cut h.leaf := by
  rw [F,e,← h.root]
  change (LegTwist.pair h.leaf p.root h.edge : W.T) ≤ LegTwist.pair _ _ (hx.seam h.leaf)
  apply (pair ..).monotone'
  intro i
  rw [edge_apply,hx.seam_apply h.leaf_mem,h.leaf_eq]
  exact ((h.fits i).valid.profile_le ((hx.valid i).spoke (h.fits i).leaf_mem)).mpr
    ((h.fits i).atCenter ((h.hook_root i).mpr e))

private lemma via_spoke (hh : h.hook ∈ q.leaves) :
    Killed (QSlot (W.XG (.clear _) hy.box.w) [h.needle.F, hy.cut h.hook])
      (hx.cut h.leaf) := by
  have ne := q.ne_root hh
  have rt : Triangles.triangle (rev h.edge) (hy.seam h.hook) (hx.seam h.leaf) := by
    intro i
    change Triangles.triangle (rev (h.edge i)) _ _
    rw [edge_apply,hy.seam_apply hh,hx.seam_apply h.leaf_mem,h.hook_eq,h.leaf_eq]
    exact triangle (h.fits i) (hx.valid i) (hy.valid i) ((h.hook_root i).not.mpr ne)
  have t : FrameRule
      (seamCut h.hook h.leaf (revCut ⟨h.edge,h.edge_nonneg⟩) : Cut (Twist W.I W.P W.S))
      (seamCut h.hook q.root ⟨_,hy.seam_nonneg h.hook⟩)
      (seamCut h.leaf q.root ⟨_,hx.seam_nonneg h.leaf⟩) :=
    .triangle h.leaf_hook.symm ne h.leaf_ne
      h.ctrl.edge.short.rev (hy.geo.edge _).short (hx.geo.edge _).short rt
  rw [seamCut_rev] at t
  unfold Pose.Lays.cut
  rw [h.root]
  exact (rule hy t).2

lemma cover : hx.box.Feeds (hy.box.toTray.cut h.needle.F) := by
  refine ⟨h.w,?_⟩
  rw [h.w]
  intro z hz
  rcases List.mem_cons.mp (h.perm.mem_iff.mp hz) with rfl|m
  · rcases h.hook_mem with e|hh
    · exact (killed _ (List.mem_cons_self ..)).mono (h.center e)
    · exact (h.via_spoke hh).res (killed_of_subset _
        (List.cons_subset_cons _ (fun _ hm => (List.mem_singleton.mp hm).symm ▸ hy.cut_mem hh)))
  · exact killed _ (List.mem_cons_of_mem _ m)

end


/-! ### Payments -/

private abbrev faceCut (a : W.Cap) (ha : 0 ≤ a) : Cut W.P :=
  ⟨a.uniform,by rw [← Ctrl.uniform_zero,Ctrl.uniform_le_uniform]; exact ha⟩

private abbrev hookCap := h.place.single h.lock

private lemma hookCap_nonneg : 0 ≤ h.hookCap := by
  simpa [hookCap] using h.lock_nonneg

private abbrev hookCut : Cut W.P := faceCut h.hookCap h.hookCap_nonneg

private abbrev hookBill : Cut W.T := pinCut h.hook h.hookCut

private abbrev billCut : Cut W.P := faceCut h.cost h.cost_nonneg

private abbrev zCut : Cut W.P :=
  faceCut (h.place.single h.duration) (by simpa using h.duration_nonneg)

private lemma Z_cut : h.needle.Z = pinCut h.leaf h.zCut :=
  Subtype.ext h.Z_val


variable [Nonempty W.α]

private lemma rule_leaf : FrameRule
    (seamCut h.leaf h.hook ⟨h.pad,h.pad_nonneg⟩)
    (unaryCut h.leaf h.zCut) (unaryCut h.hook h.hookCut) := by
  apply FrameRule.costPin h.leaf_hook
  intro i
  apply (Seam.costPin_pole ..).mpr
  refine ⟨h.zCut.property i, Pole.isPin_uniform _, ?_⟩
  simp only [pad_apply,Ctrl.uniform_apply,hookCap,Places.single_apply,Pole.uniform_single]
  exact (b i).edge.guards_lock _ (h.fits i).gap_pos.le _ (h.duration_nonneg i)

private lemma slide_leaf :
    Sat.Slides (QSlot (W.XG (.clear _) hy.box.w) [h.needle.Z])
      (h.hookBill.val-h.needle.P.val) h.needle.P := by
  obtain ⟨r,k⟩ := rule hy h.rule_leaf
  rw [h.Z_cut]
  exact Sat.Slides.of_killed r.head k

omit [Nonempty W.α] in
private lemma rule_hook (hh : h.hook ∈ q.leaves) : FrameRule
    (seamCut h.hook q.root ⟨hy.seam h.hook,hy.seam_nonneg h.hook⟩)
    (unaryCut h.hook h.hookCut) (unaryCut q.root h.billCut) := by
  have ne := q.ne_root hh
  apply FrameRule.costPin ne
  intro i
  apply (Seam.costPin_pole ..).mpr
  refine ⟨h.hookCut.property i, Pole.isPin_uniform _, ?_⟩
  simp only [hy.seam_apply hh,h.hook_eq,Ctrl.uniform_apply,hookCap,
    Places.single_apply,cost_apply,Branch.costPole,Pole.uniform_single,
    Branch.cost,h.hook_root,ne,↓reduceIte]
  exact Spoke.guards_price _ _ (h.lock_nonneg i)


private lemma slide_hook :
    Sat.Slides hy.box.slot (h.bill.val-h.hookBill.val) h.hookBill := by
  rcases h.hook_mem with e|hh
  · have c : h.cost = h.hookCap := by
      exact Ctrl.ext (funext fun i => by
        simp [hookCap,Branch.costPole,Branch.cost,h.hook_root,e])
    apply Sat.Slides.nonneg
    rw [bill_val,c,← e]
    exact (sub_self _).ge
  · have r : Sat.Credit (QSlot (W.XG (.clear _) hy.box.w) [hy.cut h.hook])
        (h.bill.val-h.hookBill.val) :=
      let t := rule hy (h.rule_hook hh)
      Sat.Credit.of_pair t.1 t.2
    have k := r.slides (p := h.hookBill) (by rw [sub_add_cancel]; exact h.bill.property)
    exact k.descend (killed_of_subset _
      (fun _ m => (List.mem_singleton.mp m).symm ▸ hy.cut_mem hh))

lemma slide_Z : Sat.Slides (hy.box.toTray.cut h.needle.Z).slot
    (h.bill.val-h.needle.P.val) h.needle.P :=
  Sat.Slides.telescope
    (h.slide_leaf.descend (killed_of_subset _
      (fun _ m => List.mem_cons.mpr (.inl (List.mem_singleton.mp m)))))
    (h.slide_hook.qslot [_])

end BranchPose
end WX
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
