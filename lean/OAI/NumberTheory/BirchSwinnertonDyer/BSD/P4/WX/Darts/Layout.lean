module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Darts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invoice.Endpoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG

/-!
Invoice geometry and forest structure of a layout by darts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat LegTwist _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Invoice

variable {C : Context} {W : WX C}

namespace Darts

variable {p q : W.Pose} {D : W.α → Dart}
variable (h : W.Darts p q D) {i : W.I}

abbrev dAt (a : W.Cap) : W.T := (h.wireBox.boxE a).d

lemma valid_word : W.Valid h.box.w := h.X.valid_word

lemma cut_edge (hi : i ∈ p.leaves) : Edge W.edgeRule i p.root (h.cut i) := by
  refine .seam _ (Ctrl.Capped.mono (p := h.X.seam i)
    (.of_edge (h.X.geo.edge _).short) (h.seam i).prop ?_)
  rw [h.seam_eq hi]
  exact sub_le_self _ (h.offset_nonneg _)

-- Same star orientation as in P4.Grove.
lemma rooted (b) : W.Rooted b h.box.ps p.nodes := by
  refine ⟨fun i => if i = p.root then 0 else 1, p.nodup_nodes, ?_⟩
  simp only [box_ps, List.forall₂_map_right_iff, List.forall₂_same]
  exact fun _ m => .edge p.root (by simp [p.ne_root m]) (h.cut_edge m)

lemma rooted_mark {b c} (m : Mark b p.root c) :
    W.Rooted b (c :: h.box.ps) (p.root :: p.nodes) :=
  let ⟨_,o⟩ := h.rooted b; ⟨_,.cons (.mark m) p.root_notMem_nodes o⟩

lemma offset_out (hi : i ∉ q.leaves) : h.offset i = 0 :=
  Ctrl.ext (funext fun j => by
    have u := (h.Y.mem_leaves j i).not.mpr hi
    simp [(D j).offset_notMem (mt (h.valid j).keys u)])

lemma position (n : i ≠ p.root) (a : W.Cap) :
    Position (h.dAt a) p.root i (h.X.base i) 0 (h.offset i) := by
  have t : Position h.X.twist p.root i (h.X.base i) 0 0 := .rectangle ..
  refine Position.add_out ?_ (fun m => n (live_unary _ _ m))
  simpa [twist,back] using t.sub_pair_sum n q.leaves h.offset (fun u => h.offset_out u)

/-- Cuts give the same endpoint situations on each leaf. -/
structure Rows (ps : List (Cut W.T)) : Prop where
  away (i : W.I) : i ≠ p.root → i ∉ p.leaves → Away ps i
  focus (i : W.I) : i ∈ p.leaves → Focus ps i (h.cut i)

lemma rows : h.Rows h.box.ps := by
  have hc {i} (n : i ≠ p.root) (j) (_ : j ∈ p.nodes) (m : j ≠ i) :
      i ∉ (h.cut j).val.live 0 :=
    fun u => (live_pair _ _ _ u).elim m.symm n
  exact ⟨fun _ n u => away_list u (hc n),
    fun _ u => focus_list p.nodup_nodes u (hc (p.ne_root u))⟩

lemma Rows.pin {h : W.Darts p q D} {ps} (r : h.Rows ps) (c : Cut W.P) :
    h.Rows (pinCut p.root c :: ps) :=
  ⟨fun _ n u => (r.away _ n u).pin n c,
    fun _ u => (r.focus _ u).cons (fun m => p.ne_root u (live_unary _ _ m))⟩

lemma margin_ne (n : i ≠ p.root) (k) (l : k i = 0) :
    W.margins h.valid_word k i = 0 := by
  ext j
  rw [margins, Leg.sliceMargin_apply, l]
  simp [Pose.margin_ne n]

lemma leg_zero (a) : (h.dAt a).leg = 0 := by
  change (h.twist + W.pole p.root a).leg = _
  simp [twist, back, Sample.twist, pole_apply, leg_sum]

lemma margin_root (a j) :
    W.margins h.valid_word (h.dAt a).leg p.root j = (D j).X.margin C := by
  rw [margins, Leg.sliceMargin_apply, h.leg_zero]
  simp [Pose.margin_root]

lemma pole_root (a) :
    (h.dAt a).twist.pole p.root = h.X.base p.root + a.uniform := by
  change (h.twist + W.pole p.root a).twist.pole p.root = _
  simp [twist, back, Sample.twist, pole_apply, twist_sum, Twist.pole_sum]

lemma mass_root (a j) : mass ((h.dAt a).twist.pole p.root) j =
    (D j).X.width (D j).X.star.root + a.deg j := by
  rw [h.pole_root, map_add, Ctrl.mass_uniform, Ctrl.add_apply, Ctrl.mass_apply,
    Sample.base_apply, h.X.root]
  rfl

lemma fixed (dir : Dir) (a) (i : W.I) :
    Corners h.box.ps (h.dAt a) (fun x =>
      budget dir (W.margins h.valid_word) x i =
        budget dir (W.margins h.valid_word) (h.dAt a) i) := by
  apply budget_fixed <;> simp [cut]

lemma mass_out (n : i ≠ p.root) (m : i ∉ p.leaves) : 0 ≤ mass (h.X.base i) :=
  fun j => (h.X.valid j).spectator _ ((h.X.mem_face j i).not.mpr (not_or.mpr ⟨n,m⟩))

lemma between (m : i ∈ p.leaves) (a) :
    Between h.box.ps (h.dAt a) p.root i (h.X.base i) 0 (h.offset i) (h.X.seam i) :=
  (h.position (p.ne_root m) a).between (p.ne_root m) (h.rows.focus i m) (by
    simp [cut,h.seam_eq m])

end Darts

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
