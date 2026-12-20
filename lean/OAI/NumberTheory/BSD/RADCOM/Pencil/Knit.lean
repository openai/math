module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.HomBox
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Pull
import OAI.NumberTheory.BSD.RADCOM.Cat.Hom

/-!
# Knitting

Given matching families of slices:

* `Knits` (action in both coordinates, compatible scalars) implies
  `knit` gives an action on the box, with those slices.
* With `RawLex`/`RawEx` on all slices, get `RawLex`/`RawEx` for the
  knitted module, ready to use extension `up`.
* Linearity likewise.

No nonemptiness hypotheses. Build `Knits` by hand or from linear
families using `Match.knits`.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet Arr

variable {T : Tower} {C : Sheet} {H : Pen T C} {S U : Finset ℕ}
variable {D E : Set (HMat ℕ)} {X Y : HMat ℕ → Pen T C}
variable {u v u' v' : HMat ℕ} {s t : T.A}

/-- Conditions sufficient for `knit` to have an action with the
prescribed slices. -/
structure Knits (S U : Finset ℕ) (D E : Set (HMat ℕ)) (X Y : HMat ℕ → Pen T C) : Prop
    extends Match S U D E X Y where
  left {v : HMat ℕ} : v ∈ E → (X v).Act
  right {u : HMat ℕ} : u ∈ D → (Y u).Act
  scalar {u v : HMat ℕ} : u ∈ D → v ∈ E → ∀ a : KB,
    (X v).map u u (algebraMap KB T.A a) = (Y u).map v v (algebraMap KB T.A a)

theorem Match.mem_left (h : Match S U D E X Y) (hu : u ∈ D) (hv : v ∈ E) :
    u ∈ (X v).dom := by rwa [h.dom_left hv]

theorem Match.mem_right (h : Match S U D E X Y) (hu : u ∈ D) (hv : v ∈ E) :
    v ∈ (Y u).dom := by rwa [h.dom_right hu]

theorem Match.symm (h : Match S U D E X Y) : Match U S E D Y X :=
  ⟨h.disjoint.symm, h.supp_right, h.supp_left, h.dom_right, h.dom_left,
    fun hv hu => (h.obj hu hv).symm,
    fun hv hv' hu hu' ht hs => (h.square hu hu' hv hv' hs ht).symm⟩

theorem Match.knits [C.Linear KB] (h : Match S U D E X Y)
    (hx : ∀ v ∈ E, (X v).Act) (hy : ∀ u ∈ D, (Y u).Act)
    (lx : ∀ v ∈ E, (X v).Linear) (ly : ∀ u ∈ D, (Y u).Linear) :
    Knits S U D E X Y where
  toMatch := h
  left := hx _
  right := hy _
  scalar hu hv _ := by
    rw [(lx _ hv).map_sca (h.mem_left hu hv), (ly _ hu).map_sca (h.mem_right hu hv),
      h.obj hu hv]

namespace Knits
variable (h : Knits S U D E X Y)
include h

theorem symm : Knits U S E D Y X :=
  ⟨h.toMatch.symm, h.right, h.left, fun hv hu a => (h.scalar hu hv a).symm⟩

theorem widths_left (hv : v ∈ E) : Widths S D := by
  rw [← h.supp_left hv, ← h.dom_left hv]
  exact (h.left hv).toWidths

theorem widths_right (hu : u ∈ D) : Widths U E :=
  h.symm.widths_left hu

theorem widths : Widths (S ∪ U) (boxDom D E) := by
  constructor
  rintro _ ⟨u,hu,v,hv,rfl⟩
  exact add_width_union ((h.widths_left hv).width hu) ((h.widths_right hu).width hv)

variable [T.BasicLaws]

private theorem arrow (hu : u ∈ D) (hu' : u' ∈ D) (hv : v ∈ E) (hv' : v' ∈ E) :
    ∃ g : T.A →+ ((X v).obj u).Hom ((X v').obj u'),
      ∀ s ∈ T.H (u'-u), ∀ t ∈ T.H (v'-v),
        (g (s*t)).arr = (Y u').map v v' t ⊚ (X v).map u u' s := by
  have wu := h.widths_left hv
  have wv := h.widths_right hu
  have e := h.obj hu' hv
  let f (s t : T.A) : ((X v).obj u).Hom ((X v').obj u') :=
    ⟨(Y u').map v v' t ⊚ (X v).map u u' s, by rw [h.obj hu' hv']; wt⟩
  refine (T.kunneth_lift ((wu.width hu').sub (wu.width hu))
    ((wv.width hv').sub (wv.width hv)) h.disjoint f ?_ ?_ ?_).imp
      (fun _ hg s hs t ht => congrArg Ob.Hom.arr (hg s hs t ht))
  · intro s hs s' hs' t _
    apply Ob.Hom.ext
    simp only [f, Ob.Hom.arr_add]
    rwₒ [(h.left hv).map_add (h.mem_left hu hv) (h.mem_left hu' hv) hs hs', comp_add]
  · intro s _ t ht t' ht'
    apply Ob.Hom.ext
    simp only [f, Ob.Hom.arr_add]
    rwₒ [(h.right hu').map_add (h.mem_right hu' hv) (h.mem_right hu' hv') ht ht', add_comp]
  · intro a s hs t ht
    apply Ob.Hom.ext
    simp only [f, Algebra.smul_def]
    rw [← (h.left hv).map_comp (h.mem_left hu hv) (h.mem_left hu' hv)
        (h.mem_left hu' hv) hs (T.scalar_at u' a),
      h.scalar hu' hv a, ← comp_assoc,
      (h.right hu').map_comp (h.mem_right hu' hv) (h.mem_right hu' hv)
        (h.mem_right hu' hv') (T.scalar_at v a) ht, mul_comm]

private theorem model :
    ∃ K : Pen T C, K.supp = S ∪ U ∧ K.dom = boxDom D E ∧ K.Act ∧ K.Slices D E X Y := by
  let Z (w : HMat ℕ) := (X (w.onSet U)).obj (w.onSet S)
  have harrow (w w' : HMat ℕ) :
      ∃ g : T.A →+ (Z w).Hom (Z w'),
        ∀ u u' v v', u ∈ D → u' ∈ D → v ∈ E → v' ∈ E → w = u+v → w' = u'+v' →
          ∀ s ∈ T.H (u'-u), ∀ t ∈ T.H (v'-v),
            (g (s*t)).arr = (Y u').map v v' t ⊚ (X v).map u u' s := by
    by_cases hw : w ∈ boxDom D E ∧ w' ∈ boxDom D E
    · obtain ⟨_,hu,_,hv,-⟩ := hw.1
      have wu := h.widths_left hv
      have wv := h.widths_right hu
      have l := (mem_boxDom_iff wu wv h.disjoint).mp hw.1
      have r := (mem_boxDom_iff wu wv h.disjoint).mp hw.2
      obtain ⟨g,hg⟩ := arrow h l.1 r.1 l.2.1 r.2.1
      refine ⟨g, ?_⟩
      intro u u' v v' hu hu' hv hv' e e'
      obtain ⟨rfl,rfl⟩ := split_unique (wu.width hu).on (wv.width hv).on
        (wu.width l.1).on (wv.width l.2.1).on h.disjoint (e.symm.trans l.2.2)
      obtain ⟨rfl,rfl⟩ := split_unique (wu.width hu').on (wv.width hv').on
        (wu.width r.1).on (wv.width r.2.1).on h.disjoint (e'.symm.trans r.2.2)
      exact hg
    · exact ⟨0, by
        rintro u u' v v' hu hu' hv hv' rfl rfl
        exact False.elim (hw ⟨mem_boxDom hu hv, mem_boxDom hu' hv'⟩)⟩
  choose g hg using harrow
  let K : Pen T C :=
    { supp := S ∪ U
      dom := boxDom D E
      obj := Z
      map := fun w w' s => (g w w' s).arr
      map_on := fun w w' s => (g w w' s).on }
  have obj {u v} (hu : u ∈ D) (hv : v ∈ E) : K.obj (u+v) = (X v).obj u := by
    have wu := ((h.widths_left hv).width hu).on
    have wv := ((h.widths_right hu).width hv).on
    change Z _ = _
    unfold Z
    rw [onSet_add_left wu wv h.disjoint, onSet_add_right wu wv h.disjoint]
  have mul {u u' v v'} (hu : u ∈ D) (hu' : u' ∈ D) (hv : v ∈ E) (hv' : v' ∈ E)
      {s t} (hs : s ∈ T.H (u'-u)) (ht : t ∈ T.H (v'-v)) :
      K.map (u+v) (u'+v') (s*t) =
        (Y u').map v v' t ⊚ (X v).map u u' s :=
    hg _ _ _ _ _ _ hu hu' hv hv' rfl rfl _ hs _ ht
  have add (w w') (x y) :
      K.map w w' (x+y) = K.map w w' x + K.map w w' y :=
    congrArg Ob.Hom.arr (map_add (g w w') x y)
  have sl : K.Slices D E X Y := by
    refine ⟨fun hu hv => mem_boxDom hu hv, obj,
      fun hu hv => (obj hu hv).trans (h.obj hu hv), ?_, ?_⟩
    · intro u u' v s hu hu' hv hs
      conv => lhs; rw [← mul_one s]
      rwₒ [mul hu hu' hv hv hs (T.one_at v), (h.right hu').map_one (h.mem_right hu' hv),
        ← h.obj hu' hv, id_comp]
    · intro u v v' t hu hv hv' ht
      conv => lhs; rw [← one_mul t]
      rwₒ [mul hu hu hv hv' (T.one_at u) ht, (h.left hv).map_one (h.mem_left hu hv),
        h.obj hu hv, comp_id]
  refine ⟨K, rfl, rfl, ⟨h.widths, ?_, fun _ _ _ _ => add .., ?_⟩, sl⟩
  · rintro _ ⟨u,hu,v,hv,rfl⟩
    rw [sl.map_left hu hu hv (T.one_at u),
      (h.left hv).map_one (h.mem_left hu hv), obj hu hv]
  · rintro _ _ _ x y ⟨u,hu,v,hv,rfl⟩ ⟨u',hu',v',hv',rfl⟩ ⟨u'',hu'',v'',hv'',rfl⟩ hx hy
    have wu := h.widths_left hv
    have wv := h.widths_right hu
    rw [add_sub_add_comm] at hx hy
    induction x, hx using T.kunneth_induction
      ((wu.width hu').sub (wu.width hu)) ((wv.width hv').sub (wv.width hv)) h.disjoint with
    | add x y _ _ ih ih' => rwₒ [add, comp_add, ih, ih', mul_add, add]
    | mul s t hs ht =>
      induction y, hy using T.kunneth_induction
        ((wu.width hu'').sub (wu.width hu')) ((wv.width hv'').sub (wv.width hv')) h.disjoint with
      | add x y _ _ ih ih' => rwₒ [add, add_comp, ih, ih', add_mul, add]
      | mul s' t' hs' ht' =>
        rw [mul hu hu' hv hv' hs ht, mul hu' hu'' hv' hv'' hs' ht',
          mul_mul_mul_comm s' t' s t,
          mul hu hu'' hv hv'' (T.comp_mem hs' hs) (T.comp_mem ht' ht),
          comp_assoc, ← comp_assoc ((X v').map ..),
          ← h.square hu' hu'' hv hv' hs' ht,
          comp_assoc ((Y u'').map v v' t),
          (h.left hv).map_comp (h.mem_left hu hv)
            (h.mem_left hu' hv) (h.mem_left hu'' hv) hs hs',
          ← comp_assoc,
          (h.right hu'').map_comp (h.mem_right hu'' hv)
            (h.mem_right hu'' hv') (h.mem_right hu'' hv'') ht ht']

private theorem spec :
    (knit S U D E X Y).Act ∧ (knit S U D E X Y).Slices D E X Y := by
  let P (K : Pen T C) :=
    K.supp = S ∪ U ∧ K.dom = boxDom D E ∧ K.Act ∧ K.Slices D E X Y
  let K := Classical.epsilon P
  obtain ⟨hs,hd,hk⟩ : P K := Classical.epsilon_spec (model h)
  have eq : knit S U D E X Y = K := by
    change { K with supp := S ∪ U, dom := boxDom D E } = K
    rw [← hs, ← hd]
  exact eq.symm ▸ hk

theorem act : (knit S U D E X Y).Act := (spec h).1

theorem slices : (knit S U D E X Y).Slices D E X Y := (spec h).2

end Knits

namespace Slices
variable (p : H.Slices D E X Y)
include p

theorem subset : boxDom D E ⊆ H.dom := by
  rintro _ ⟨u,hu,v,hv,rfl⟩
  exact p.mem hu hv

theorem map_mul (hh : H.Act)
    (hu : u ∈ D) (hu' : u' ∈ D) (hv : v ∈ E) (hv' : v' ∈ E)
    (hs : s ∈ T.H (u'-u)) (ht : t ∈ T.H (v'-v)) :
    H.map (u+v) (u'+v') (s*t) = (Y u').map v v' t ⊚ (X v).map u u' s := by
  rw [hh.map_split (p.mem hu hv) (p.mem hu' hv) (p.mem hu' hv') hs ht,
    p.map_left hu hu' hv hs, p.map_right hu' hv hv' ht]

theorem symm : H.Slices E D Y X where
  mem hv hu := by rw [add_comm]; exact p.mem hu hv
  obj_left hv hu := by rw [add_comm]; exact p.obj_right hu hv
  obj_right hv hu := by rw [add_comm]; exact p.obj_left hu hv
  map_left {v v' u _} hv hv' hu ht := by
    rw [add_comm v u, add_comm v' u]; exact p.map_right hu hv hv' ht
  map_right {v u u' _} hv hu hu' hs := by
    rw [add_comm v u, add_comm v u']; exact p.map_left hu hu' hv hs

theorem of_eqOn {K : Pen T C} (eq : K.EqOn H (boxDom D E)) (h : boxDom D E ⊆ K.dom) :
    K.Slices D E X Y where
  mem hu hv := h (mem_boxDom hu hv)
  obj_left hu hv := (eq.obj (mem_boxDom hu hv)).trans (p.obj_left hu hv)
  obj_right hu hv := (eq.obj (mem_boxDom hu hv)).trans (p.obj_right hu hv)
  map_left hu hu' hv hs :=
    (eq.map (mem_boxDom hu hv) (mem_boxDom hu' hv) (left_mem _ hs)).trans
      (p.map_left hu hu' hv hs)
  map_right hu hv hv' hs :=
    (eq.map (mem_boxDom hu hv) (mem_boxDom hu hv') (right_mem _ hs)).trans
      (p.map_right hu hv hv' hs)

theorem up [T.Laws] [Laws] [C.Reg] (h : H.RawLex) : H.up.Slices D E X Y :=
  p.of_eqOn (h.up_eqOn.mono p.subset) (p.subset.trans h.toWidths.subset_up)

theorem linear [T.BasicLaws] [C.Linear KB] (hd : H.dom = boxDom D E)
    (h : Match S U D E X Y) (lx : ∀ v ∈ E, (X v).Linear) :
    H.Linear where
  map_sca := by
    rw [hd]
    rintro _ ⟨u,hu,v,hv,rfl⟩ a
    rw [p.map_left hu hu hv (T.scalar_at u a), p.obj_left hu hv]
    exact (lx v hv).map_sca (h.mem_left hu hv) _

theorem eqOn [T.BasicLaws] {K : Pen T C} (p' : K.Slices D E X Y)
    (hs : Disjoint S U) (hd : Widths S D) (he : Widths U E)
    (hh : H.Act) (hk : K.Act) : H.EqOn K (boxDom D E) :=
  .of_split hd he hs hh hk (Set.subset_inter p.subset p'.subset)
    (fun hu hv => by rw [p.obj_left hu hv, p'.obj_left hu hv])
    (fun hu hu' hv hv' hs ht => by
      rw [p.map_mul hh hu hu' hv hv' hs ht, p'.map_mul hk hu hu' hv hv' hs ht])

theorem slice_left (S) (hv : v ∈ E) : (H.slice S v).EqOn (X v) D where
  obj hu := p.obj_left hu hv
  map hu hu' hs := p.map_left hu hu' hv hs

theorem slice_right (U) (hu : u ∈ D) : (H.slice U u).EqOn (Y u) E :=
  p.symm.slice_left U hu

end Slices

theorem Match.grid_left (h : Match S U D E X Y) (hv : v ∈ E)
    (hX : Grid (X v).supp (X v).dom) : Grid S D := by
  rwa [← h.supp_left hv, ← h.dom_left hv]

theorem Match.grid (h : Match S U D E X Y)
    (hX : ∀ v ∈ E, Grid (X v).supp (X v).dom)
    (hY : ∀ u ∈ D, Grid (Y u).supp (Y u).dom) : Grid (S ∪ U) (boxDom D E) := by
  rcases (boxDom D E).eq_empty_or_nonempty with he | hne
  · rw [he]
    exact (domain_empty _).grid
  obtain ⟨_,u,hu,v,hv,-⟩ := hne
  exact (h.grid_left hv (hX _ hv)).boxDom (h.symm.grid_left hu (hY _ hu)) h.disjoint

namespace Slices
variable [T.Laws] [Laws] [C.Reg] (p : H.Slices D E X Y)
include p

open HMat

omit p [Laws] in
private theorem step_once (hd : Grid S D) {i} (hi : i ∈ S) (hu : u ∈ D) :
    u + diagId {i} ∈ D := by
  simpa using hd.step hu hi (show (0:ℚ) ≤ 1 by decide)

private theorem axis_lex (h : Match S U D E X Y) {i} (hi : i ∈ S)
    (hu : u ∈ D) (hv : v ∈ E) (hp : T.Pencil (diagId {i}) s t)
    (hx : (X v).RawLex) : H.LexAt (u+v) (diagId {i}) s t := by
  have g := h.grid_left hv hx.toGrid
  have hu' := step_once g hi hu
  have hu'' := step_once g hi hu'
  rw [← H.slice_lexAt S, (p.slice_left S hv).lexAt hu hu' hu'' hp]
  have hon : (diagId {i}).On (X v).supp := by
    rw [h.supp_left hv]
    exact (on_diagId _).mono (by simpa)
  exact hx.lexAt (h.mem_left hu hv) (h.mem_left hu' hv) (h.mem_left hu'' hv) hon (.axis i) hp

private theorem axis_ex (h : Match S U D E X Y) {i} (hi : i ∈ S)
    (hu : u ∈ D) (hv : v ∈ E) (hp : T.Pencil (diagId {i}) s t)
    (hx : (X v).RawEx) : H.ExAt (u+v) (diagId {i}) s t := by
  have g := h.grid_left hv hx.toGrid
  have hu' := step_once g hi hu
  have hu'' := step_once g hi hu'
  rw [← H.slice_exAt S, (p.slice_left S hv).exAt hu hu' hu'' hp]
  have hon : (diagId {i}).On (X v).supp := by
    rw [h.supp_left hv]
    exact (on_diagId _).mono (by simpa)
  exact hx.exAt (h.mem_left hu hv) (h.mem_left hu' hv) (h.mem_left hu'' hv) hon (.axis i) hp

theorem rawLex (h : Match S U D E X Y)
    (ha : H.Act) (hs : H.supp = S ∪ U) (hd : H.dom = boxDom D E)
    (hx : ∀ v ∈ E, (X v).RawLex) (hy : ∀ u ∈ D, (Y u).RawLex) : H.RawLex := by
  refine .of_axis ?_ ha ?_
  · rw [hs,hd]
    exact h.grid (fun _ hv => (hx _ hv).toGrid) (fun _ hu => (hy _ hu).toGrid)
  · rw [hs,hd]
    rintro i hi _ ⟨u,hu,v,hv,rfl⟩ s t hp
    rcases Finset.mem_union.mp hi with hi|hi
    · exact p.axis_lex h hi hu hv hp (hx _ hv)
    · rw [add_comm u v]
      exact p.symm.axis_lex h.symm hi hv hu hp (hy _ hu)

theorem rawEx (h : Match S U D E X Y)
    (ha : H.Act) (hs : H.supp = S ∪ U) (hd : H.dom = boxDom D E)
    (hx : ∀ v ∈ E, (X v).RawEx) (hy : ∀ u ∈ D, (Y u).RawEx) : H.RawEx := by
  refine .of_axis ?_ ha ?_
  · rw [hs,hd]
    exact h.grid (fun _ hv => (hx _ hv).toGrid) (fun _ hu => (hy _ hu).toGrid)
  · rw [hs,hd]
    rintro i hi _ ⟨u,hu,v,hv,rfl⟩ s t hp
    rcases Finset.mem_union.mp hi with hi|hi
    · exact p.axis_ex h hi hu hv hp (hx _ hv)
    · rw [add_comm u v]
      exact p.symm.axis_ex h.symm hi hv hu hp (hy _ hu)

end Slices

namespace Knits

theorem linear [T.BasicLaws] [C.Linear KB] (h : Knits S U D E X Y)
    (lx : ∀ v ∈ E, (X v).Linear) :
    (knit S U D E X Y).Linear :=
  h.slices.linear rfl h.toMatch lx

variable [T.Laws] [Laws] [C.Reg]

theorem rawLex (h : Knits S U D E X Y)
    (hx : ∀ v ∈ E, (X v).RawLex) (hy : ∀ u ∈ D, (Y u).RawLex) :
    (knit S U D E X Y).RawLex :=
  h.slices.rawLex h.toMatch h.act rfl rfl hx hy

theorem rawEx (h : Knits S U D E X Y)
    (hx : ∀ v ∈ E, (X v).RawEx) (hy : ∀ u ∈ D, (Y u).RawEx) :
    (knit S U D E X Y).RawEx :=
  h.slices.rawEx h.toMatch h.act rfl rfl hx hy

end Knits
end OAI.NumberTheory.BSD.RADCOM.Pen
