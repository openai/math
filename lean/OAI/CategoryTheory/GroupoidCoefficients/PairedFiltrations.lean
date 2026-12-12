import OAI.CategoryTheory.DG.DGModule.Restriction
import OAI.RepresentationTheory.Graded.TorusGrading

/-!
Compatible filtrations on the two sides of a coefficient map extend across a family of cells.
-/

/-! A cellular criterion for exact base change on homs. -/

namespace OAI.CategoryTheory.GroupoidCoefficients.CellExtensions

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped Classical TensorProduct

open _root_.CategoryTheory DG DG.DGModule OAI.RepresentationTheory.Graded
open OAI.Algebra.BigradedComplex BigradedDG

variable {A C : DG.DGCat}

abbrev Subfamily (M : DGModule A) := ∀ a, M.C a → Prop

abbrev applyAction (M : DGModule A) {a b} := (M.act a b).e

abbrev joint (A : DG.DGCat) {a b c} := (A.comp a b c).e

abbrev scale (X : Cochain) := RepresentationTheory.Graded.scale X.cx.toGrading

variable {M : DGModule A}

/-- New layer on m is free by a representable summand e. -/
structure AttachCell (S T : Subfamily M) {a : A.Obj} (m : M.C a) (e : A.homComplex a a) : Prop where
  gen {b} (x : M.C b) :
    T b x ↔ ∃ y, S b y ∧ ∃ p : A.homComplex a b, x = y + applyAction M p m
  ind {b} (p : A.homComplex a b) : S b (applyAction M p m) → joint A p e = 0

structure Cell (S : Subfamily M) (i : Degree) {a : A.Obj} (m : M.C a) (e : A.homComplex a a) :
    Prop where
  grd : m ∈ (M.C a).G i
  dm : S a ((M.C a).d m)
  fixed : applyAction M e m = m
  closed : e ∈ (A.homComplex a a).cx.cycles 0
  idem : joint A e e = e

variable {I : Type} [CompleteLattice I] {N : DGModule C} {t : A ⟶ C}

structure ExhaustiveFiltration (S : I → Subfamily M) : Prop where
  bot (a x) : S ⊥ a x ↔ x = 0
  top (a x) : S ⊤ a x
  lim {J : Type} [Nonempty J] (p : J → I) (d : Directed (· ≤ ·) p) (a x) :
    S (⨆ j, p j) a x ↔ ∃ j, S (p j) a x

/-- Compatible presentations, on the two sides of a base change. -/
structure PairedFiltrations (F : M ⟶ restrict t N) (S : I → Subfamily M) (T : I → Subfamily N)
    (Ready : I → Prop) : Prop where
  left : ExhaustiveFiltration S
  right : ExhaustiveFiltration T
  first : Ready ⊥
  lim {J : Type} [Nonempty J] (p : J → I) (d : Directed (· ≤ ·) p) :
    (∀ j, Ready (p j)) → Ready (⨆ j, p j)
  step (s : I) (hs : Ready s) (h : s ≠ ⊤) :
    ∃ u : I, Ready u ∧ s < u ∧ ∃ (i : Degree) (a : A.Obj) (m : M.C a) (e : A.homComplex a a),
      Cell (S s) i m e ∧ AttachCell (S s) (S u) m e ∧
      AttachCell (T s) (T u) (F.app a m : N.C (t.obj a)) (t.map a a e)

private lemma filtration_induction {R : Type} [CompleteLattice R] (P : I → R → Prop)
    (start : ∃ r, P ⊥ r)
    (step : ∀ s r, P s r → s ≠ ⊤ → ∃ u r', P u r' ∧ s < u ∧ r ≤ r')
    (lim : ∀ {J : Type} [Nonempty J] (p : J → I) (r : J → R),
      Directed (· ≤ ·) p → Directed (· ≤ ·) r →
      (∀ j, P (p j) (r j)) → P (⨆ j, p j) (⨆ j, r j)) :
    ∃ r, P ⊤ r := by
  obtain ⟨r, b⟩ := start
  refine (zorn_le_nonempty₀ {x : I × R | P x.1 x.2} ?_ (⊥,r) b).elim ?_
  swap
  · rintro ⟨s, y⟩ ⟨_, ⟨h, m⟩⟩
    by_cases w : s = ⊤
    · exact ⟨y, w ▸ show P s y from h⟩
    obtain ⟨u, z, e, g, d⟩ := step s y h w
    exact False.elim (g.not_ge (m (y := (u, z)) e ⟨g.le, d⟩).1)
  · intro c hc d x hx
    let : Nonempty c := ⟨⟨x, hx⟩⟩
    have a := d.directedOn.directed_val
    refine ⟨(⨆ j : c, j.val.1, ⨆ j : c, j.val.2), lim _ _ ?_ ?_ (fun j => hc j.property), ?_⟩
    · exact fun j k => (a j k).imp fun _ ⟨u, v⟩ => ⟨u.1, v.1⟩
    · exact fun j k => (a j k).imp fun _ ⟨u, v⟩ => ⟨u.2, v.2⟩
    · exact fun z hz => ⟨le_iSup (fun j : c => j.val.1) ⟨z, hz⟩, le_iSup (fun j : c => j.val.2)
          ⟨z, hz⟩⟩

/-! Graphs of partial maps, with domain a stage of the tower. -/
abbrev RelationFamily (M N : DGModule A) := ∀ a, M.C a → N.C a → Prop

variable {X : DGModule A}

structure MapGraph (S : Subfamily M) (r : RelationFamily M X) : Prop where
  dom {a x} : S a x ↔ ∃ y, r a x y
  inj {a x y z} : r a x y → r a x z → y = z
  zero (a) : r a 0 0
  add {a x y u v} : r a x y → r a u v → r a (x+u) (y+v)
  smul (c : ℂ) {a x y} : r a x y → r a (c • x) (c • y)
  invariant_scale (z : GradingTorus) {a x y} : r a x y → r a (CellExtensions.scale _ z x) (CellExtensions.scale _ z y)
  diff {a x y} : r a x y → r a ((M.C a).d x) ((X.C a).d y)
  preserves_action {a b} (p : A.homComplex a b) {x y} : r a x y → r b (applyAction M p x) (applyAction X p y)

namespace MapGraph
variable {S : Subfamily M} {r : RelationFamily M X}

lemma sub (h : MapGraph S r) {a x y u v} (e : r a x y) (d : r a u v) : r a (x-u) (y-v) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using h.add e (h.smul (-1) d)

lemma grade (h : MapGraph S r) {a x y} (k : r a x y)
    {i : Degree} (hx : x ∈ (M.C a).G i) : y ∈ (X.C a).G i :=
  mem_degree.mpr fun z => h.inj (h.invariant_scale z k) (by
    have ex : CellExtensions.scale _ z x = character z i • x := mem_degree.mp hx z
    rw [ex]; exact h.smul _ k)

lemma bottom {W : I → Subfamily M} (w : ExhaustiveFiltration W) :
    MapGraph (W ⊥) (fun a x (y : X.C a) => x = 0 ∧ y = 0) where
  dom := by simp [w.bot]
  inj h k := h.2.trans k.2.symm
  zero := by simp
  add h k := by simp [h,k]
  smul _ _ _ _ h := by simp [h]
  invariant_scale _ _ _ _ h := by simp [h]
  diff h := by simp [h]
  preserves_action _ _ _ h := by simp [h]

lemma exists_map {W : I → Subfamily M} (w : ExhaustiveFiltration W) (h : MapGraph (W ⊤) r) :
    ∃ f : M ⟶ X, ∀ a x, r a x (f.app a x) := by
  choose g hg using fun a x => h.dom.mp (w.top a x)
  let f (a : A.Obj) : BigradedDG.Hom (M.C a) (X.C a) := {
    map := {
      toFun := g a
      map_add' _ _ := h.inj (hg ..) (h.add (hg ..) (hg ..))
      map_smul' c _ := h.inj (hg ..) (h.smul c (hg ..))
    }
    preservesDegree _ _ := h.grade (hg ..)
    comm _ := h.inj (hg ..) (h.diff (hg ..))
  }
  exact ⟨⟨f, fun p _ => h.inj (hg ..) (h.preserves_action p (hg ..))⟩, hg⟩

lemma at_iSup {J : Type} (b : J → RelationFamily M X) (a x y) :
    (⨆ j, b j) a x y ↔ ∃ j, b j a x y := by
  simp [iSup_apply]

lemma limit {W : I → Subfamily M} (w : ExhaustiveFiltration W)
    {J : Type} [Nonempty J] {p : J → I} {b : J → RelationFamily M X}
    (d : Directed (· ≤ ·) p) (l : Directed (· ≤ ·) b)
    (h : ∀ j, MapGraph (W (p j)) (b j)) :
    MapGraph (W (⨆ j, p j)) (⨆ j, b j) := by
  constructor
  · intro a x
    simp only [w.lim _ d, at_iSup, (h _).dom]
    exact exists_comm
  · intro a x y z
    simp only [at_iSup]
    rintro ⟨i, yi⟩ ⟨j, zj⟩
    obtain ⟨k, u, v⟩ := l i j
    exact (h k).inj (u _ _ _ yi) (v _ _ _ zj)
  · exact fun a => (at_iSup ..).mpr (Nonempty.elim ‹_› fun j => ⟨j, (h j).zero a⟩)
  · intro a x y u v
    simp only [at_iSup]
    rintro ⟨i, e⟩ ⟨j, f⟩
    obtain ⟨k, s, t⟩ := l i j
    exact ⟨k, (h k).add (s _ _ _ e) (t _ _ _ f)⟩
  · intro c a x y
    simp only [at_iSup]
    exact fun e => e.imp fun j => (h j).smul c
  · intro z a x y
    simp only [at_iSup]
    exact fun e => e.imp fun j => (h j).invariant_scale z
  · intro a x y
    simp only [at_iSup]
    exact fun e => e.imp fun j => (h j).diff
  · intro a b p x y
    simp only [at_iSup]
    exact fun e => e.imp fun j => (h j).preserves_action p

variable {a : A.Obj}

/-- Adjoin the assignment m ↦ n to a graph. -/
def extendCell (r : RelationFamily M X) (m : M.C a) (n : X.C a) : RelationFamily M X :=
  fun b x y => ∃ v w, r b v w ∧ ∃ p : A.homComplex a b,
    x = v + applyAction M p m ∧ y = w + applyAction X p n

lemma extendCell_le (r : RelationFamily M X) (m : M.C a) (n : X.C a) : r ≤ extendCell r m n :=
  fun _ _ _ h => ⟨_, _, h, 0, by simp⟩

lemma scale_applyAction {b : A.Obj} (z) (p : A.homComplex a b) (m : M.C a)
    {i : Degree} (gm : m ∈ (M.C a).G i) :
    CellExtensions.scale _ z (applyAction M p m) = applyAction M
      (character z i • CellExtensions.scale _ z p) m := by
  have h :
      Graded₂ (A.homComplex a b).cx.toGrading (M.C a).cx.toGrading (M.C b).cx.toGrading
        (applyAction M) :=
    (M.act a b).deg
  unfold CellExtensions.scale
  rw [graded₂_iff.mp h, scale_on gm, map_smul, map_smul, LinearMap.smul_apply]

lemma lift {T : Subfamily M}
    {i : Degree} {m : M.C a} {n : X.C a} {e : A.homComplex a a}
    (h : MapGraph S r) (rise : AttachCell S T m e)
    (gm : m ∈ (M.C a).G i) (fm : applyAction M e m = m)
    (gn : n ∈ (X.C a).G i) (fn' : applyAction X e n = n)
    (bd : r a ((M.C a).d m) ((X.C a).d n)) :
    MapGraph T (extendCell r m n) := by
  constructor
  · intro b x
    rw [rise.gen]
    constructor
    · rintro ⟨v, hv, p, rfl⟩
      obtain ⟨w, c⟩ := h.dom.mp hv
      exact ⟨_, v, w, c, p, rfl, rfl⟩
    · rintro ⟨_, v, w, c, p, rfl, rfl⟩
      exact ⟨v, h.dom.mpr ⟨w, c⟩, p, rfl⟩
  · intro b x y z
    rintro ⟨v, w, c, p, rfl, rfl⟩ ⟨v', w', d, q, eq, rfl⟩
    have sub : applyAction M (p-q) m = v'-v := by
      rw [map_sub, LinearMap.sub_apply]
      exact sub_eq_sub_iff_add_eq_add.mpr ((add_comm ..).trans eq)
    have pe := rise.ind (p-q) (sub ▸ h.dom.mpr ⟨_, h.sub d c⟩)
    have zv : applyAction M (p-q) m = 0 := by
      rw [← fm]
      unfold applyAction; rw [M.assoc', pe, map_zero, LinearMap.zero_apply]
    have vv := sub_eq_zero.mp (sub.symm.trans zv)
    subst v'
    rw [h.inj c d]
    have zw : applyAction X (p-q) n = 0 := by
      rw [← fn']
      unfold applyAction; rw [X.assoc', pe, map_zero, LinearMap.zero_apply]
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at zw
    rw [zw]
  · exact fun b => extendCell_le r m n b _ _ (h.zero b)
  · intro b x y x' y'
    rintro ⟨v, w, c, p, rfl, rfl⟩ ⟨v', w', d, q, rfl, rfl⟩
    exact ⟨_, _, h.add c d, p+q, by simp [add_add_add_comm]⟩
  · intro z b x y
    rintro ⟨v, w, c, p, rfl, rfl⟩
    exact ⟨_, _, h.smul z c, z • p, by simp [smul_add]⟩
  · intro z b x y
    rintro ⟨v, w, c, p, rfl, rfl⟩
    exact ⟨_,_,h.invariant_scale z c,_,by rw [map_add,scale_applyAction _ _ _ gm],
      by rw [map_add,scale_applyAction _ _ _ gn]⟩
  · intro b x y
    rintro ⟨v, w, c, p, rfl, rfl⟩
    refine ⟨_, _, h.add (h.diff c) (h.preserves_action ((A.homComplex a b).parity p) bd),
        (A.homComplex a b).d p, ?_, ?_⟩
    all_goals unfold applyAction; rw [map_add, Pairing.deriv, add_assoc]; congr 1; rw [add_comm]
  · intro b b' q x y
    rintro ⟨v, w, c, p, rfl, rfl⟩
    exact ⟨_, _, h.preserves_action q c,
        joint A q p, by simp [applyAction, M.assoc', X.assoc', joint]⟩

end MapGraph

private lemma pre {X Y : Cochain} (p : BigradedDG.Hom X Y)
    (hp : Function.Surjective p ∧ p.QuasiIso)
    {i : Degree} {dx : X} (z : dx ∈ X.cx.cycles (i+step))
    {y : Y} (g : y ∈ Y.G i) (d : p dx = Y.d y) :
    ∃ x ∈ X.G i, p x = y ∧ X.d x = dx := by
  have e : (-dx, y) ∈ p.cone.boundaries i :=
    p.quasiIso_iff_acyclic_cone.mp hp.2 i (p.mem_cone_cycles.mpr ⟨(X.cx.cycles _).neg_mem z, g,
      by dsimp only; rw [CochainMap.map_neg,d,neg_add_cancel]⟩)
  obtain ⟨x, hx, v, hv, a, b⟩ := p.mem_cone_boundaries.mp e
  obtain ⟨w, rfl⟩ := hp.1 v
  let u := X.cx.proj (i-step) w
  have gr : OAI.RepresentationTheory.Graded.PreservesDegree X.cx.toGrading Y.cx.toGrading p.map := p.preservesDegree
  have eu : p u = p w := (gr.proj _ w).trans (Y.cx.mem_component.mp hv)
  refine ⟨x+X.d u, (X.G i).add_mem hx
    (X.cx.d_mem_cycles (sub_add_cancel i step).symm ⟨_, rfl⟩).1, ?_, ?_⟩
  · rw [CochainMap.map_add, CochainMap.commute_d, eu]; exact b.symm
  rw [map_add, Cochain.dd, add_zero]; exact (neg_inj.mp a).symm

namespace PairedFiltrations
variable {F : M ⟶ restrict t N} {S : I → Subfamily M} {T : I → Subfamily N} {Ready : I → Prop}

lemma d_applyAction {a : A.Obj} {e : A.homComplex a a} (h : e ∈ (A.homComplex a a).cx.cycles 0)
    (m : M.C a) :
    (M.C a).d (applyAction M e m) = applyAction M e ((M.C a).d m) := by
  unfold applyAction
  rw [Pairing.diff _ h.1, show (A.homComplex a a).d e = 0 from h.2]
  simp

set_option maxHeartbeats 800000 in
lemma hp (k : PairedFiltrations F S T Ready) : ProjectivelyCofibrant M := by
  intro X Y p hp f
  let P (i : I) (r : RelationFamily M X) :=
    Ready i ∧ MapGraph (S i) r ∧ ∀ a x y, r a x y → p.app a y = f.app a x
  suffices ∃ r, P ⊤ r by
    obtain ⟨r, _, h, j⟩ := this
    obtain ⟨g, e⟩ := h.exists_map k.left
    exact ⟨g, hom_ext fun a x => j a _ _ (e a x)⟩
  refine filtration_induction P ?_ ?_ ?_
  · exact ⟨_,k.first,MapGraph.bottom k.left,fun _ _ _ d => by simp [d]⟩
  · rintro s r ⟨hr, h, j⟩ ht
    obtain ⟨u, hu, l, i, a, m, e, c, g, _⟩ := k.step s hr ht
    obtain ⟨w, d⟩ := h.dom.mp c.dm
    have z : w ∈ (X.C a).cx.cycles (i + OAI.Algebra.BigradedComplex.step) :=
      ⟨h.grade d ((M.C a).cx.d_mem c.grd),
        h.inj (h.diff d) (by rw [Cochain.dd]; exact h.zero _)⟩
    obtain ⟨x, hx, px, dx⟩ := pre (p.app a) (hp a) z ((f.app a).preservesDegree c.grd)
      ((j _ _ _ d).trans ((f.app a).commute_d m))
    let n := applyAction X e x
    have pn : p.app a n = f.app a m := by
      rw [← c.fixed]
      unfold n applyAction
      rw [p.linear, f.linear, px]; rfl
    refine ⟨u, MapGraph.extendCell r m n, ⟨hu, h.lift g c.grd c.fixed ?_ ?_ ?_, ?_⟩, l,
        MapGraph.extendCell_le _ _ _⟩
    · exact zero_add i ▸ (X.act a a).deg c.closed.1 hx
    · unfold n applyAction; rw [X.assoc', c.idem]
    · rw [← c.fixed]
      unfold n
      rw [d_applyAction c.closed, d_applyAction c.closed, dx]
      exact h.preserves_action e d
    · rintro b _ _ ⟨v, w, d', q, rfl, rfl⟩
      unfold applyAction
      rw [CochainMap.map_add, CochainMap.map_add, p.linear, f.linear, j _ _ _ d', pn]
  · intro J _ p' r d l h
    refine ⟨k.lim p' d (fun j => (h j).1),
      MapGraph.limit k.left d l (fun j => (h j).2.1), ?_⟩
    intro a x y
    rw [MapGraph.at_iSup]
    rintro ⟨j, g⟩
    exact (h j).2.2 a x y g

lemma commutes_action {X : DGModule C} (f : M ⟶ restrict t X) {a b : A.Obj}
    (q : A.homComplex a b) (x : M.C a) :
    f.app b (applyAction M q x) = applyAction X (t.map a b q) (f.app a x) :=
  f.linear _ _

lemma extend (k : PairedFiltrations F S T Ready) (X : DGModule C) :
    Function.Bijective (fun g : N ⟶ X => F ≫ (pull t).map g) := by
  rw [Function.bijective_iff_existsUnique]
  intro f
  change M ⟶ restrict t X at f
  let Sol (g : N ⟶ X) := F ≫ (pull t).map g = f
  let P (i : I) (r : RelationFamily N X) :=
    Ready i ∧ MapGraph (T i) r ∧
    (∀ a x, S i a x → r (t.obj a) (F.app a x) (f.app a x)) ∧
    ∀ g : N ⟶ X, Sol g → ∀ a x y, r a x y → g.app a x = y
  suffices ∃ r, P ⊤ r by
    obtain ⟨r, _, h, j, w⟩ := this
    obtain ⟨g, e⟩ := h.exists_map k.right
    exact ⟨g, hom_ext fun a x => h.inj (e _ (F.app a x)) (j _ _ (k.left.top ..)),
      fun z hz => hom_ext fun a x => w z hz _ _ _ (e a x)⟩
  refine filtration_induction P ?_ ?_ ?_
  · refine ⟨_,k.first,MapGraph.bottom k.right,?_,?_⟩
    · simp [k.left.bot]
    · exact fun _ _ _ _ _ h => by simp [h]
  · rintro s r ⟨hr, h, j, w⟩ ht
    obtain ⟨u, hu, l, i, a, m, e, c, g, o⟩ := k.step s hr ht
    refine ⟨u, MapGraph.extendCell r (F.app a m) (f.app a m),
      ⟨hu, h.lift o ((F.app a).preservesDegree c.grd) ?_ ((f.app a).preservesDegree c.grd) ?_ ?_, ?_, ?_⟩, l, MapGraph.extendCell_le _ _ _⟩
    · rw [← commutes_action, c.fixed]
    · rw [← commutes_action, c.fixed]
    · have := j a _ c.dm
      rw [CochainMap.commute_d, CochainMap.commute_d] at this
      exact this
    · intro b x hx
      obtain ⟨y, hy, q, rfl⟩ := (g.gen x).mp hx
      exact ⟨_, _, j b _ hy,
          t.map a b
          q, by rw [CochainMap.map_add, commutes_action], by rw [CochainMap.map_add, commutes_action]⟩
    · rintro z hz b _ _ ⟨_, _, hy, q, rfl, rfl⟩
      have eq : z.app _ (F.app a m) = f.app a m :=
        congrArg (fun l : M ⟶ restrict t X => l.app a m) hz
      unfold applyAction
      rw [CochainMap.map_add, z.linear, w z hz _ _ _ hy, eq]
  · intro J _ p r d l h
    refine ⟨k.lim p d (fun j => (h j).1),
      MapGraph.limit k.right d l (fun j => (h j).2.1), ?_, ?_⟩
    · intro a x
      rw [MapGraph.at_iSup, k.left.lim _ d]
      exact fun e => e.imp fun j => (h j).2.2.1 a x
    · intro z hz a x y
      rw [MapGraph.at_iSup]
      rintro ⟨j, g⟩
      exact (h j).2.2.2 z hz _ _ _ g

end PairedFiltrations

end

end OAI.CategoryTheory.GroupoidCoefficients.CellExtensions
