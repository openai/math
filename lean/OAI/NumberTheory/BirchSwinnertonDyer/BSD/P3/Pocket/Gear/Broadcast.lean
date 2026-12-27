module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Gear.Balcony
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.WideFace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Continuous
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.ProLimits

/-!
# Full-depth signal

All-star extension and formal faces implement full-depth readout.
Detection: all windows at a fixed root already suffice. Subdivision:
Mayer–Vietoris via an epic evaluation from the face.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

noncomputable section

namespace BSD.P3.Pocket.Gear

open Stars Raw SharedCat FM

variable {g : Gear}

private abbrev Long (g : Gear) := Subtype g.base.Valid

private abbrev Live.anchor {T} (h : g.Live T) : Long g := ⟨_,h.valid⟩

namespace Bed

variable {w : g.Bed}
    (D : FaceLimit w.sys) (E : Extension w.sys w.regular.domain.valid)

private abbrev room (s) := El (D.diagram.obj s)

private abbrev hall := D.wide w.regular.domain E

private structure Shot (T : Shape) where
  q : Book g.C
  f : D.diagram.obj T.face ⟶ q
  eye (h : g.Live T) : q ≅ E.wide.obj h.anchor
  focus (h : g.Live T) : f ≫ (eye h).hom = (hall D E).proj h.anchor (Finset.Subset.refl _)

private theorem can (T) : Nonempty (Shot D E T) := by
  by_cases h : g.Live T
  · exact ⟨⟨_, (hall D E).proj h.anchor (Finset.Subset.refl _),
      fun _ => Iso.refl _, fun _ => Category.comp_id _⟩⟩
  · exact ⟨⟨_,𝟙 _,fun j => (h j).elim,fun j => (h j).elim⟩⟩

variable {D E} (s : ∀ T, Shot D E T)

private abbrev iris {T} (h : g.Sharp T) : (s T).q ≅ w.sys.obj h.slot :=
  (s T).eye h.toLive ≪≫ E.iso.app h.slot

private abbrev signal : g.Signal where
  F := D.diagram
  q T := (s T).q
  π T := (s T).f
  project h := w.pull.app h.slot ≫ (iris s h).inv

variable {T U : Shape}

private theorem focus {T} (h : g.Sharp T) :
    (s T).f ≫ (iris s h).hom = D.proj h.slot (Finset.Subset.refl _) := by
  rw [iris,Iso.trans_hom,← Category.assoc,(s T).focus]
  exact D.wide_proj_hom w.regular.domain E h.slot _

private theorem reads (h : g.Sharp T) (x : room D T.face) (y) :
    (signal s).Reads h x y ↔
    ap (D.proj h.slot (Finset.Subset.refl _)) x = ap (w.pull.app h.slot) y := by
  change ap (s T).f x = ap (_ ≫ (iris s h).inv) y ↔ _
  rw [← (injective_ap (iris s h).hom).eq_iff,← ap_comp,focus,ap_comp _ (iris s h).inv,ap_inv_hom]
  rfl

section
variable (D E)

private def Agree {t} (a : Long g) (m : t ⊆ a.val.face) (x y : room D t) : Prop :=
  ap ((hall D E).proj a m) x = ap ((hall D E).proj a m) y

variable {D E} {t : Finset ℝ} {a b : Long g} {m : t ⊆ a.val.face} {x y : room D t}

private theorem grow (eq : Agree D E a m x y) (p : a ≤ b) :
    Agree D E b (m.trans p.1) x y := by
  unfold Agree
  rw [← (hall D E).proj_map (homOfLE p) m,ap_comp,ap_comp,eq]

private theorem agree_of (p : a.val = b.val) :
    Agree D E a m x y ↔ Agree D E b (p ▸ m) x y := by
  cases Subtype.ext p; rfl

end

private theorem meet (h : g.Live T) (x y : room D T.face) :
    ap (s T).f x = ap (s T).f y ↔ Agree D E h.anchor (Finset.Subset.refl _) x y := by
  rw [← (injective_ap ((s T).eye h).hom).eq_iff,← ap_comp,← ap_comp,(s T).focus]
  rfl

private theorem mute (h : g.Live T) (x : room D T.face) :
    ap (s T).f x = 0 ↔ Agree D E h.anchor (Finset.Subset.refl _) x 0 := by
  rw [← meet s,map_zero]

private theorem project (r : EpicShrink E.wide) (a : Long g) :
    Epi ((hall D E).proj a (Finset.Subset.refl _)) :=
  (hall D E).epi_proj (.long E.subdiv r) _ a rfl

section
variable (c : BinaryCut ℝ Raw.G) (m : c.Within g.base.Valid)
    {x y : room D c.parent.face}

private theorem mvSplit
    (a : Agree D E ⟨c.left,m.left⟩ (Finset.Subset.refl _) x y)
    (b : Agree D E ⟨c.right,m.right⟩ (Finset.Subset.refl _) x y) :
    Agree D E ⟨c.parent,m.parent⟩ (Finset.Subset.refl _) x y := by
  apply (E.subdiv.pullback c m).el_ext
  all_goals unfold arrow; rw [← ap_comp,← ap_comp,(hall D E).proj_map]
  · exact a
  · exact b

private theorem mvGlue (r : EpicShrink E.wide)
    (e : Agree D E ⟨c.meet,m.meet⟩ (Finset.Subset.refl _) x y) :
    ∃ z : room D c.parent.face,
      Agree D E ⟨c.left,m.left⟩ (Finset.Subset.refl _) z x ∧
      Agree D E ⟨c.right,m.right⟩ (Finset.Subset.refl _) z y := by
  obtain ⟨z,a,b⟩ := (E.subdiv.pullback c m).ex_el
    (ap ((hall D E).proj ⟨_,m.left⟩ (Finset.Subset.refl c.parent.face)) x)
    (ap ((hall D E).proj ⟨_,m.right⟩ (Finset.Subset.refl c.parent.face)) y)
    (by unfold arrow; rw [← ap_comp,← ap_comp,(hall D E).proj_map,(hall D E).proj_map]; exact e)
  obtain ⟨v,rfl⟩ := (FM.epi_iff_surjective _).mp
    (project (D := D) r ⟨_,m.parent⟩) z
  unfold arrow at a b
  rw [← ap_comp,(hall D E).proj_map] at a b
  exact ⟨v,a,b⟩

end

section
variable (h : g.Live T) {i : ℝ} (u : i ∈ T.leaves)
    (m a b : Window) (sep : Disjoint (tsupport a) (tsupport b))
    (eq : T.w i = m + a + b)

include sep in
private theorem cal (t : ℝ) :
    (m+a+b) t = max ((m+a) t) ((m+b) t) ∧ m t = min ((m+a) t) ((m+b) t) := by
  simp only [Window.add_apply]
  by_cases p : a t = 0
  · simp [p,b.nonneg t]
  have n : b t = 0 := by
    by_contra n; exact Set.disjoint_left.mp sep (subset_tsupport _ p) (subset_tsupport _ n)
  simp [n,a.nonneg t]

-- On an augmented window m+a+b.
private abbrev cut (u : i ∈ T.leaves)
    (sep : Disjoint (tsupport a) (tsupport b))
    (eq : T.w i = m + a + b) : BinaryCut ℝ Raw.G where
  parent := T.star h.root
  i := i
  leaf := Shape.star_leaf.mpr u
  u _ := m+a
  v _ := m+b
  both _ := m
  hi _ t := show T.w i t = _ from eq ▸ (cal m a b sep t).1
  lo _ t := (cal m a b sep t).2
  sep := by
    obtain ⟨d,p,t⟩ := Metric.exists_pos_forall_lt_edist b.compact (isClosed_tsupport _) sep.symm
    refine ⟨d,p,fun _ x y e f => ?_⟩
    simp only [Window.add_apply,add_lt_add_iff_left] at e f
    have r := t x (subset_tsupport _ ((a.nonneg _).trans_lt e).ne')
      y (subset_tsupport _ ((b.nonneg _).trans_lt f).ne')
    rw [edist_nndist,ENNReal.coe_lt_coe] at r
    rw [← Real.dist_eq]; exact r.le

private theorem valid (v : Window) :
    g.base.Valid ((T.star h.root).setWind i (fun _ => v)) :=
  h.valid.setWind _ (Palette.const ..)

include u sep eq in
private theorem within :
    (cut h m a b u sep eq).Within g.base.Valid :=
  ⟨h.valid,valid h _,valid h _,valid h _⟩

private theorem shrunk (v : Window) (x y : room D T.face) :
    ap (s (T.set i v)).f x = ap (s (T.set i v)).f y ↔
    Agree D E ⟨_,valid (i := i) h v⟩ (Finset.Subset.refl _) x y :=
  (meet s (T := T.set i v) ⟨h.sub,h.root⟩ x y).trans (agree_of (T.star_set ..))

include h u sep eq

private theorem split (x y : room D T.face) :
    ap (s (T.set i (m+a))).f x = ap (s (T.set i (m+a))).f y →
    ap (s (T.set i (m+b))).f x = ap (s (T.set i (m+b))).f y →
    ap (s T).f x = ap (s T).f y := by
  rw [shrunk s h,shrunk s h,meet s h]
  exact mvSplit _ (within h u m a b sep eq)

private theorem glue (r : EpicShrink E.wide) (x y : room D T.face)
    (e : ap (s (T.set i m)).f x = ap (s (T.set i m)).f y) :
    ∃ z : room D T.face,
      ap (s (T.set i (m+a))).f z = ap (s (T.set i (m+a))).f x ∧
      ap (s (T.set i (m+b))).f z = ap (s (T.set i (m+b))).f y := by
  simp_rw [shrunk s h] at e ⊢
  exact mvGlue _ (within h u m a b sep eq) r e

omit eq in
private theorem join (r : EpicShrink E.wide) (x y : room D T.face)
    (e : ap (s (T.set i m)).f x = ap (s (T.set i m)).f y) :
    ∃ z : room D T.face,
      ap (s (T.set i (m+a))).f z = ap (s (T.set i (m+a))).f x ∧
      ap (s (T.set i (m+b))).f z = ap (s (T.set i (m+b))).f y := by
  have t := glue (T := T.set i (m+a+b)) s ⟨h.sub,h.root⟩ u m a b sep (by simp) r x y
  unfold Shape.set Shape.atW at t
  dsimp only at t
  rw [Function.update_idem,Function.update_idem,Function.update_idem] at t
  exact t e

end

private theorem detect (t : Finset ℝ) (ht : t ⊆ g.V) (r : ℝ) (hr : r ∈ t)
    (x : room D t) (hx : ∀ a, ap (s ⟨t,r,a⟩).f x = 0) : x = 0 := by
  have := pro_limits (Curr g.C)
  apply FM.limit_ext ((hall D E).fixed (.long _) E.subdiv t r hr).isLimit
  rintro ⟨a,face,root⟩
  subst t r
  let list (i : ℝ) := g.base.palette.finite (a.property.2 i)
  let u (i : ℝ) := ∑ j ∈ (list i).toFinset, j
  have h : g.Live ⟨a.val.face,a.val.root,u⟩ := ⟨ht,hr⟩
  have p : h.anchor ≤ a := by
    apply Aster.le_root (A := h.anchor.val) (B := a.val) (Finset.Subset.refl _) rfl
    intro i _ c x
    change a.val.wind i c x ≤ u i x
    unfold u; rw [Window.sum_apply]
    exact Finset.single_le_sum (fun j _ => Window.nonneg j x)
      ((list i).mem_toFinset.mpr ⟨c,rfl⟩)
  exact grow ((mute s h x).mp (hx _)) p

private theorem path (h : g.Live T) (k : g.Live U) (p : T.Path U)
    (x : room D T.face) (hx : ap (s T).f x = 0) :
    ap (s U).f (ap (D.diagram.map (homOfLE p.sub)) x) = 0 := by
  have e : h.anchor ≤ k.anchor := p.le
  have z := grow ((mute s h x).mp hx) e
  apply (mute s k _).mpr
  change Agree D E _ _ (ap ((hall D E).diagram.map _) x) 0
  unfold Agree at z ⊢
  erw [map_zero] at z ⊢
  rw [← ap_comp,(hall D E).map_proj]
  exact z

private theorem all (r : EpicShrink E.wide)
    (b : (T : Shape) → ℝ → (signal s).Probe T) (fee pool) :
    ((signal s).vox b).Full (g.field fee pool) where
  epi {T} h := by
    apply (FM.epi_iff_surjective (s T).f).mp
    have : Epi ((s T).f ≫ ((s T).eye h.works).hom) := by
      rw [(s T).focus]
      exact project r _
    have eq : (s T).f = ((s T).f ≫ ((s T).eye h.works).hom) ≫ ((s T).eye h.works).inv := by simp
    rw [eq]; infer_instance
  detect ht _ hr := detect s _ ht _ hr
  dead h e x := by
    apply (mute s h.works x).mpr
    unfold Agree
    have z := E.subdiv.empty h.works.anchor (Set.eq_empty_of_forall_notMem
      (fun _ p => e _ (Shape.pos_mask p)))
    erw [map_zero]
    exact ((FM.isZero_iff _).mp z) _
  path h k := path s h.works k.works
  glue h u m a b sep := join s h.works u m a b sep r
  split h u m a b sep eq x := by
    have t := split s h.works u m a b sep eq x 0
    simp only [map_zero] at t
    exact t

private theorem current (r : EpicShrink E.wide) : (signal s).Current where
  full := all s r
  epi h := by
    change Epi (w.pull.app _ ≫ (iris s h).inv)
    have := w.epi h.slot
    infer_instance
  ker h y := by
    change ap (_ ≫ (iris s h).inv) y = 0 ↔ _
    rw [ap_comp,← map_zero (ap (iris s h).inv),(injective_ap _).eq_iff]
    exact w.ker _ _
  path {T U} h k p {x y} e := by
    rw [reads] at e ⊢
    let u : h.slot ⟶ k.slot := homOfLE p.le
    change ap (D.proj _ _) (ap (D.diagram.map _) x) =
      ap _ (ap ((g.actual ⋙ Pro.const).map u) y)
    rw [← ap_comp,D.map_proj,← ap_comp,w.pull.naturality,
        ← D.proj_map u (Finset.Subset.refl _),ap_comp,ap_comp,e]

end Bed

public theorem broadcast (g : Gear) :
    ∃ s : g.Signal, s.Current ∧ MatchesFace g.station g.D s.F := by
  obtain ⟨w⟩ := Bed.found g
  obtain ⟨D,d⟩ := w.viewpoint
  obtain ⟨E,r⟩ := w.regular.exists_epic
  let s T := Classical.choice (Bed.can D E T)
  exact ⟨Bed.signal s, Bed.current s r, d⟩

end BSD.P3.Pocket.Gear

end
end OAI.NumberTheory.BirchSwinnertonDyer
