module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Cable.Variation
public import OAI.NumberTheory.BSD.RADCOM.C04.Eval.Flat
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Product
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Killed
import OAI.NumberTheory.BSD.RADCOM.Pencil.Push

/-!
# Products of cables

Grid-flat pencils (local, killed at fixed duration) are closed under taking
external products, even though flatness is not assumed off-grid.
Indeed the completion theorem starts from a raw product of the two grid
restrictions. The enlarged values as well are killed at the same duration by
closure under kernels. Grid identities persist.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Braid.Cable

open Sheet

variable {T : Tower} {W : Coh} [W.Strict] {v : W.Place} {d : ℝ}

private lemma killed_closed (hd : 0 ≤ d) : Pen.KClosed (v.Killed d) where
  zero := v.killed_zero hd
  plus := .plus
  kernel hm he hk _ := hk.of_mono ⟨rfl,he.mid⟩ hm

variable [EvalTheory] [EvalFlatTheory]

lemma id_mul_exact {A} (ha : v.Flat d A)
    {f g : W.C.Arr} (he : ShortExact f g)
    (h : v.Killed d g.src) (h' : v.Killed d g.tgt) :
    ShortExact (A.id * f) (A.id * g) where
  mono := ha.mono_id_mul he.mono (he.mid.symm ▸ h)
  toExact := ha.exact_id_mul he.toExact h h'
  epi := he.3.id_mul A

variable {F : Pen T W.C}

lemma tensL_ex (hf : F.Ex) (hk : F.All (v.Killed d)) {A} (ha : v.Flat d A) :
    (F.tensL A).Ex := by
  refine .mk' hf.toDomain (hf.toAct.tensL A) ?_
  intro u e s t hu ho he hp
  rw [Pen.tensL_eq, Pen.push_exAt_iff _ trivial trivial trivial]
  apply id_mul_exact ha (hf.exAt hu ho he hp)
  · have h := hk (hf.add_step hu ho he)
    rw [Pen.src_row]
    exact h.plus h
  · rw [Pen.tgt_row]
    exact hk (hf.add_step (hf.add_step hu ho he) ho he)

lemma tensR_ex [T.BasicLaws] (hf : F.Ex) (hk : F.All (v.Killed d)) {A} (ha : v.Flat d A) :
    (F.tensR A).Ex :=
  Pen.tens_ex.mp (tensL_ex hf hk ha)

variable [W.C.Linear KB] [W.C.Compatible KB] [T.Laws] [Pen.Laws]
    {S U : Finset ℕ} {X Y : Cable T W.C} {b : ℚ}

omit [EvalFlatTheory] [W.C.Compatible KB] in
lemma Sound.killed_sound (h : X.Sound (v.Flat d) S b)
    (hd : 0 ≤ d) (hr : X.Rep S b F) : F.Sound (v.Killed d) :=
  h.pen_sound hr (killed_closed hd) (fun _ h => h.killed)

/-- Take raw product. -/
lemma raw_product {G : Pen T W.C}
    (hx : X.Sound (v.Flat d) S b) (hy : Y.Sound (v.Flat d) U b)
    (hd : 0 ≤ d) (hf : X.Rep S b F) (hg : Y.Rep U b G) (h : Disjoint S U) :
    ∃ H : Pen T W.C, H.Joint (F.over (grid S b)) (G.over (grid U b)) ∧ H.Fine := by
  let F' := F.over (grid S b)
  let G' := G.over (grid U b)
  have lf : F'.Linear := hf.linear.over hf.grid_subset
  have lg : G'.Linear := hg.linear.over hg.grid_subset
  have af : F'.Act := hf.act.over hf.grid_subset
  have ag : G'.Act := hg.act.over hg.grid_subset
  have c := af.crosses ag lf lg (show Disjoint F.supp G.supp by rwa [hf.supp,hg.supp])
  have r : (F'.box G').RawEx := by
    apply c.box_rawEx
    · rintro _ ⟨_,hc,rfl⟩
      have ha : v.Flat d (G.obj _) := (hg.obj hc).symm ▸ hy.all hc
      exact (tensR_ex hf.ex (hx.killed_sound hd hf).all ha).rawEx.over hf.grid_subset
        (show Pen.Grid F.supp _ by rw [hf.supp]; exact grid_grid ..)
    · rintro _ ⟨_,hc,rfl⟩
      have ha : v.Flat d (F.obj _) := (hf.obj hc).symm ▸ hx.all hc
      exact (tensL_ex hg.ex (hy.killed_sound hd hg).all ha).rawEx.over hg.grid_subset
        (show Pen.Grid G.supp _ by rw [hg.supp]; exact grid_grid ..)
  have j := (c.product r.rawLex).toJoint
  exact ⟨_, j, {
    toEx := r.up_ex
    toLinear := r.rawLex.up_linear (c.box_linear lf)
    nonempty := j.nonempty (grid_nonempty ..) (grid_nonempty ..)
  }⟩

omit [EvalTheory] [EvalFlatTheory] [Pen.Laws] in
theorem joint_rep {C : Sheet} [C.Tensor] [C.Linear KB]
    {F G H : Pen T C} {X Y : Cable T C}
    (hf : X.Rep S b F) (hg : Y.Rep U b G)
    (hh : H.Fine) (j : H.Joint (F.over (grid S b)) (G.over (grid U b)))
    (h : Disjoint S U) :
    (X*Y).Rep (S ∪ U) b H where
  toFine := hh
  supp := j.supp.trans (congrArg₂ (· ∪ ·) hf.supp hg.supp)
  mem hc := by
    rw [diag_union h]
    exact j.mem (hc.mem_grid S) (hc.mem_grid U)
  obj hc := by
    rw [diag_union h, obj_mul, ← hf.obj hc, ← hg.obj hc]
    exact j.obj (hc.mem_grid S) (hc.mem_grid U)
  map {c i q s} hc hq hs hi := by
    rw [diag_union h, map_mul]
    rcases Finset.mem_union.mp hi with hi|hi
    · rw [add_right_comm, ← hf.map hc hq hs hi,
        hg.off hc hq hs (Finset.disjoint_left.mp h hi), ← hg.obj hc]
      exact j.map_left (hg.act.over hg.grid_subset) (hc.mem_grid S)
        (diag_step hi c q ▸ (hc.step _ hq.le).mem_grid S) (hc.mem_grid U) (by simpa)
    · rw [add_assoc, ← hg.map hc hq hs hi,
        hf.off hc hq hs (Finset.disjoint_right.mp h hi), ← hf.obj hc]
      exact j.map_right (hf.act.over hf.grid_subset) (hc.mem_grid S) (hc.mem_grid U)
        (diag_step hi c q ▸ (hc.step _ hq.le).mem_grid U) (by simpa)
  off hc hq hs hi := by
    simp only [Finset.mem_union, not_or] at hi
    rw [map_mul, hf.off hc hq hs hi.1, hg.off hc hq hs hi.2, obj_mul, Ob.id_mul]

theorem Sound.mul (hx : X.Sound (v.Flat d) S b) (hy : Y.Sound (v.Flat d) U b)
    (hd : 0 ≤ d) (h : Disjoint S U) :
    (X*Y).Sound (v.Flat d) (S ∪ U) b where
  rep := by
    obtain ⟨H,j,hh⟩ := raw_product hx hy hd hx.rep_pen hy.rep_pen h
    exact ⟨_, joint_rep hx.rep_pen hy.rep_pen hh j h⟩
  all hc := (hx.all hc).mul (hy.all hc)

end OAI.NumberTheory.BSD.RADCOM.Braid.Cable
