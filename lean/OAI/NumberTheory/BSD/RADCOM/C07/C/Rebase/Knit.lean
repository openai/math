module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Rebase.Ballot
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Operations
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Map
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Check
import OAI.NumberTheory.BSD.RADCOM.Pencil.Push
import OAI.NumberTheory.BSD.RADCOM.Pencil.Linearity

/-!
# The new vertical action

Knit the reset active slices with the spectator-adjusted passive actions.
Compatibility with the phase masks.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot.Drill

open Sheet Pen Filter
open scoped Quaternion

variable {T : Tower} {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {G : QGroup}
variable (p : Drill T W P G)
variable {Y : Tests T W.G} {U : W.N.Ob} {l : Filter (RStep T W P p.r U)}
variable (R : RStep T W P p.r U)
variable {A A' d d' b b' : HMat ℕ}

/-- Reset active slice. -/
abbrev left (b) := R.act (p.voter b)

/-- Passive slice. -/
def right (U : W.N.Ob) (d : HMat ℕ) :=
  (((p.v.right U).V).slice p.passive d).over (dpDom p.passive)

/-- Rebasing one vertical axis with a given reset. -/
def after : PhaseV T W P G :=
  { p.v.right U with
    V := (knit {p.x} p.passive (dpDom {p.x}) (dpDom p.passive)
      (p.left R) (p.right U)).up }

lemma phase (A) : (p.after R).phase A = (p.v.phase A).right U.widen :=
  p.v.right_phase ..

structure Action : Prop where
  rank : U.rk = 1
  pd : (p.after R).V.PD p.y
  slices : (p.after R).V.Slices (dpDom {p.x}) (dpDom p.passive) (p.left R) (p.right U)
  fine {b : HMat ℕ} : b.DP p.passive → (p.left R b).Fine

lemma left_supp (b) : (p.left R b).supp = {p.x} := R.supp _
lemma left_dom (b) : (p.left R b).dom = dpDom {p.x} := R.dom _
lemma left_obj (b d) : (p.left R b).obj d = (p.v.right U).V.obj (d+b) := R.obj ..

lemma agree (b d) : (p.left R b).obj d = (p.right U d).obj b := by
  rw [p.left_obj, add_comm]; rfl

lemma right_map (d b b' t) :
    (p.right U d).map b b' t = (p.v.right U).V.map (d+b) (d+b') t := by
  rw [add_comm d b, add_comm d b']; rfl

lemma right_slot (d b b' t i) :
    (W.gv P i).arr ((p.right U d).map b b' t) =
      (W.gv P i).arr (p.v.V.map (d+b) (d+b') t) * (W.νη.ob U).id := by
  rw [p.right_map]
  change (W.gv P i).arr (_ ⋆[W.ract P] U.id) = _
  rw [W.arr_gv_star, Ob.widen_id, Map.arr_idT]
  rfl

section

lemma _root_.OAI.NumberTheory.BSD.RADCOM.Rot.Series.imp {r : Recipe} {l : Filter (RStep T W P r U)}
    (_h : Series Y r U l) {C : Prop} {B : RStep T W P r U → C → Prop}
    (h : ∀ c, ∀ᶠ R in l, B R c) :
    ∀ᶠ R in l, ∀ c, B R c := by
  by_cases hc : C
  · exact (h hc).mono (fun _ h _ => h)
  · exact Eventually.of_forall (fun _ c => False.elim (hc c))

private lemma pairing (h : Series Y p.r U l) :
    ∀ᶠ R in l, Match {p.x} p.passive (dpDom {p.x}) (dpDom p.passive)
      (p.left R) (p.right U) := by
  have sq : ∀ᶠ R in l, ∀ b b' t B w, HMat.DP b p.passive → HMat.DP b' p.passive → t ∈ T.H (b'-b) →
      ((p.left R b).push (W.gv P (.slot B w))).Hom ((p.left R b').push (W.gv P (.slot B w)))
        (fun d => (W.gv P (.slot B w)).arr (p.v.V.map (d+b) (d+b') t) * (W.νη.ob U).id) :=
    h.all fun _ => h.all fun _ => h.all fun _ => h.all fun B => h.all fun w =>
      h.imp fun hb => h.imp fun hb' => h.imp fun ht =>
        h.natural (p.voter_valid hb) (p.voter_valid hb') (p.passive_hom hb hb' ht B w)
  filter_upwards [sq] with R hr
  refine ⟨axes_disjoint, fun _ => p.left_supp .., fun _ => rfl, fun _ => p.left_dom ..,
    fun _ => rfl, fun _ _ => p.agree .., ?_⟩
  intro d d' b b' s t hd hd' hb hb' hs ht
  have := p.agree R b d
  have := p.agree R b d'
  have := p.agree R b' d
  have := p.agree R b' d'
  apply slot_ext (by wt)
  intro B w
  rwₒ [Map.arr_compT, Map.arr_compT, p.right_slot, p.right_slot]
  exact ((hr b b' t B w hb hb' ht).natural (by simpa [p.left_dom])
    (by simpa [p.left_dom]) hs).symm

lemma box : boxDom (dpDom {p.x}) (dpDom p.passive) = dpDom p.y := by
  ext A
  constructor
  · rintro ⟨_,hd,_,hb,rfl⟩; exact dp_add p.hx hd hb
  · intro ha
    obtain ⟨d,b,hd,hb,rfl⟩ := dp_split p.hx ha
    exact mem_boxDom hd.mem hb.mem

variable [T.Laws] [PhaseV.OperationTheory]

lemma twin_valid (U : W.N.Ob) (hU : U.rk = 1) :
    (p.v.right U).toVMark.Valid p.y 1 p.K := by
  have h := p.valid.right U
  rw [hU, mul_one] at h
  exact h

private lemma passive_laws (hU : U.rk = 1) (hd : d.DP {p.x}) :
    (p.right U d).RawEx ∧ (p.right U d).Linear := by
  have h := (p.twin_valid U hU).pd
  have sub : dpDom p.passive ⊆ ((p.v.right U).V.slice p.passive d).dom :=
    fun b (hb : HMat.DP _ _) => ⟨hb.width, by rw [add_comm]; exact h.mem (dp_add p.hx hd hb).toPD⟩
  exact ⟨(h.ex.slice (by rw [h.supp]; exact Finset.erase_subset ..) _).rawEx.over sub (dp_grid _),
    (h.linear.slice ..).over sub⟩

lemma action [Laws] (h : Series Y p.r U l) : ∀ᶠ R in l, p.Action R := by
  have hf : ∀ᶠ R in l, ∀ b ∈ dpDom p.passive, (p.left R b).Fine :=
    h.all fun _ => h.imp fun hb => h.fine (p.voter_valid hb)
  filter_upwards [hf, p.pairing h] with R hf hm
  have line := fun b hb => (hf b hb).linear
  have k := hm.knits (fun _ hb => (hf _ hb).act)
    (fun _ hd => (p.passive_laws h.rank hd).1.toAct)
    line (fun _ hd => (p.passive_laws h.rank hd).2)
  have ex := k.rawEx (fun _ hb => (hf _ hb).ex.rawEx)
    (fun _ hd => (p.passive_laws h.rank hd).1)
  refine ⟨h.rank, ⟨ex.up_ex, ex.rawLex.up_linear (k.linear line), axes_union p.hx, ?_⟩,
    k.slices.up ex.rawLex, hf _⟩
  change hull ({p.x} ∪ p.passive) (boxDom _ _) = _
  rw [p.box, axes_union p.hx, hull_dpDom]

end

abbrev gv (v : PhaseV T W P G) (B : Box) (w : ℝ) :=
  v.V.push (W.gv P (.slot B w))

abbrev leftG (b B w) := (p.left R b).push (W.gv P (.slot B w))

open HMat

namespace Action
variable {p R} (h : p.Action R)
include h

lemma twin (ha : A.DP p.y) : (p.after R).V.obj A = (p.v.right U).V.obj A := by
  obtain ⟨d,b,hd,hb,rfl⟩ := dp_split p.hx ha
  exact (h.slices.obj_left hd hb).trans (p.left_obj ..)

lemma gv_pd (B w) : (gv (p.after R) B w).PD p.y :=
  ⟨h.pd.ex.pushT _, h.pd.linear.pushT _, h.pd.supp, h.pd.dom⟩

lemma gv_left (hb : b.DP p.passive) (B w) :
    (solo (gv (p.after R) B w) p.x b).EqOn (p.leftG R b B w) (dpDom {p.x}) where
  obj hd := congrArg (W.gv P _).ob (h.slices.obj_left hd hb)
  map hd hd' hs := congrArg (W.gv P _).arr (h.slices.map_left hd hd' hb hs)

lemma gv_left_map (hd : d.DP {p.x}) (hd' : d'.DP {p.x}) (hb : b.DP p.passive)
    {s} (hs : s ∈ T.H (d'-d)) (B w) :
    (gv (p.after R) B w).map (d+b) (d'+b) s = (p.leftG R b B w).map d d' s :=
  (h.gv_left hb B w).map hd hd' hs

lemma gv_right (ha : A.DP p.y) (ha' : A'.DP p.y)
    (hx : A.diagonal p.x = A'.diagonal p.x) {s} (hs : s ∈ T.H (A'-A)) (B w) :
    (gv (p.after R) B w).map A A' s = (gv (p.v.right U) B w).map A A' s := by
  obtain ⟨d,b,hd,hb,rfl⟩ := dp_split p.hx ha
  obtain ⟨d',b',hd',hb',rfl⟩ := dp_split p.hx ha'
  obtain rfl : d = d' := hd.ext hd' (by
    have hz : p.x ∉ p.passive := Finset.notMem_erase _ _
    simpa [hb.on.diagonal_eq_zero hz, hb'.on.diagonal_eq_zero hz] using hx)
  rw [add_sub_add_left_eq_sub] at hs
  exact congrArg (W.gv P _).arr ((h.slices.map_right hd hb hb' hs).trans (p.right_map ..))

lemma gv_step (ha : A.DP p.y) {i} (hi : i ∈ p.y) (hix : i ≠ p.x) {q : ℚ} (hq : 0 < q)
    {s} (hs : s ∈ T.H (q • diagId {i})) (B w) :
    (gv (p.after R) B w).map A (A+q • diagId {i}) s =
      (gv (p.v.right U) B w).map A (A+q • diagId {i}) s :=
  h.gv_right ha (ha.step hi hq.le)
    (by rw [← Rat.cast_smul_eq_qsmul (R := ℝ)]
        simp [diagonal_diagId, Ne.symm hix])
    (by simpa) B w

variable [T.Laws] [PhaseV.OperationTheory]

lemma twin_valid : (p.v.right U).toVMark.Valid p.y 1 p.K := p.twin_valid U h.rank

lemma twin_masks : (p.v.right U).Masks p.y := p.masks.right p.valid (by rw [h.rank]; exact zero_lt_one)

lemma obj (ha : A.DP p.y) : (p.after R).V.obj A = (p.after R).q.X A :=
  (h.twin ha).trans (h.twin_valid.obj ha)

lemma gv_obj (ha : A.DP p.y) (B w) :
    (gv (p.after R) B w).obj A = (p.after R).q.gS A B w :=
  congrArg (W.gv P _).ob (h.obj ha)

private lemma masks (hf : ∀ b B w m, b ∈ dpDom p.passive → MeasurableSet m →
    (p.leftG R b B w).Hom (p.leftG R b B w) (fun d => (p.after R).proj (d+b) B w m)) :
    (p.after R).Masks p.y where
  phase ha := h.twin_masks.phase ha
  proj_packet ha := h.twin_masks.proj_packet ha
  proj_wall ha := h.twin_masks.proj_wall ha
  proj_map := by
    intro A A' s ha ha' hs B w m hm
    suffices (gv (p.after R) B w).HomOn (gv (p.after R) B w)
        (fun a => (p.after R).proj a B w m) (dpDom p.y) from
      (this.natural ha ha' hs).symm
    have pd := h.gv_pd B w
    have sub : dpDom p.y ⊆ (gv (p.after R) B w).dom := by
      rw [pd.dom]
      exact dpDom_subset_pdDom
    refine (dp_grid p.y).homOn (fun _ ha => DP.diag ha) pd.ex.toAct pd.linear sub
      pd.ex.toAct pd.linear sub ?_ ?_
    · intro a ha
      rw [h.gv_obj ha]
      exact (p.after R).proj_on ..
    intro a i q t (ha : a.DP _) hi hq ht
    by_cases hix : i = p.x
    · subst i
      obtain ⟨d,b,hd,hb,rfl⟩ := dp_split p.hx ha
      have hd' := hd.step (Finset.mem_singleton_self _) hq.le
      rw [add_right_comm d b, h.gv_left_map hd hd' hb (by simpa using ht)]
      exact (hf b B w m hb hm).natural
        (by simpa [leftG,p.left_dom] using hd.mem)
        (by simpa [leftG,p.left_dom] using hd'.mem) (by simpa)
    · rw [h.gv_step ha hi hix hq ht]
      exact (h.twin_masks.proj_map ha (ha.step hi hq.le) (by simpa using ht) B w hm).symm

end Action

lemma after_masks [T.Laws] [Laws] [PhaseV.OperationTheory] (h : Series Y p.r U l) :
    ∀ᶠ R in l, (p.after R).Masks p.y := by
  refine (p.action h).mp ?_
  refine Eventually.mono ?_ (fun R hmask hr => hr.masks hmask)
  exact h.all fun _ => h.all fun B => h.all fun w => h.all fun _ => h.imp fun hb =>
    h.imp fun hm => h.natural (p.voter_valid hb) (p.voter_valid hb) (p.mask_hom hb B w hm)

end OAI.NumberTheory.BSD.RADCOM.Rot.Drill
