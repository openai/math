import OAI.CategoryTheory.DG.AttachingCells.Basic
import OAI.CategoryTheory.DG.Denominators

/-!
Two successive attachments of homotopy left inverses invert the prescribed homogeneous classes.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace DGLocalization

variable {A B : DG.DGCat}

/-- Presenting a dg functor over fixed object map. -/
structure FunctorOver (A B : DG.DGCat) (f : A.Obj → B.Obj) where
  val (i j : A.Obj) : Hom (A.homComplex i j) (B.homComplex (f i) (f j))
  comp {i j k} (y x) : val i k ((A.comp ..).e y x) =
    (B.comp ..).e (val j k y) (val i j x)
  unit (i) : val i i (A.unit i) = B.unit _

abbrev FunctorOver.map {f : A.Obj → B.Obj} (F : FunctorOver A B f) : A ⟶ B :=
  ⟨f, F.val, @F.comp, F.unit⟩

abbrev FunctorOver.of (F : A ⟶ B) : FunctorOver A B F.obj :=
  ⟨F.map, @F.map_comp, F.map_unit⟩

structure GeneratorImages (c : AttachingCells A) (f : A ⟶ B) where
  x : ∀ i, B.homComplex (f.obj (c.src i)) (f.obj (c.tgt i))
  gr (i) : x i ∈ (B.homComplex ..).G (c.deg i)
  d (i) : (B.homComplex ..).d (x i) = f.map _ _ (c.attachingCycle i)

structure CellAttachment (c : AttachingCells A) where
  T : Morita.IndexedCategory A.Obj
  base : FunctorOver A T.toCategory (fun i => i)
  gen : ∀ i, T.toCategory.homComplex (c.src i) (c.tgt i)
  gr (i) : gen i ∈ (T.toCategory.homComplex ..).G (c.deg i)
  d (i) : (T.toCategory.homComplex ..).d (gen i) = base.map.map _ _ (c.attachingCycle i)

  fill {B : DG.DGCat} (f : A ⟶ B) (h : GeneratorImages c f) : FunctorOver T.toCategory B f.obj
  fill_ι {B : DG.DGCat} (f : A ⟶ B) (h : GeneratorImages c f) :
    base.map ≫ (fill f h).map = f
  fill_map {B : DG.DGCat} (f : A ⟶ B) (h : GeneratorImages c f) (a b z) :
    (fill f h).map.map a b (base.map.map a b z) = f.map a b z
  fill_gen {B : DG.DGCat} (f : A ⟶ B) (h : GeneratorImages c f) (i) :
    (fill f h).map.map _ _ (gen i) = h.x i
  ext {B : DG.DGCat} {f g : T.toCategory ⟶ B} (e : base.map ≫ f = base.map ≫ g)
    (he : ∀ i, HEq (f.map _ _ (gen i)) (g.map _ _ (gen i))) : f = g

def attachment (c : AttachingCells A) : CellAttachment c where
  T := Morita.IndexedCategory.ofCategory c.attach
  base := FunctorOver.of c.ι
  gen := c.gen
  gr := c.gen_gr
  d := c.d_gen
  fill f h := FunctorOver.of (c.lift f h.x h.gr h.d)
  fill_ι f h := c.lift_ι f h.x h.gr h.d
  fill_map f h := c.lift_map f h.x h.gr h.d
  fill_gen f h := c.lift_gen f h.x h.gr h.d
  ext e he := c.ext e he

end DGLocalization

end

end OAI.CategoryTheory.DG

/-! One-sided inversion data for the cellular localization. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG
open scoped BigradedDG.Morita

set_option backward.isDefEq.respectTransparency false

namespace DGLocalization

variable {A B C : DG.DGCat}

/-- A homogeneous cycle. -/
structure HomogeneousCycle (A : DG.DGCat) where
  src : A.Obj
  tgt : A.Obj
  deg : Degree
  val : A.homComplex src tgt
  gr : val ∈ (A.homComplex src tgt).G deg
  closed : (A.homComplex src tgt).d val = 0

abbrev HomogeneousCycle.denom (n : HomogeneousCycle A) : HomogeneousClass A where
  src := n.src
  tgt := n.tgt
  deg := n.deg
  cls := (A.homComplex ..).cl n.val n.closed
  gr := (A.homComplex ..).cl_G _ n.gr

abbrev HomogeneousCycle.map (f : A ⟶ B) (n : HomogeneousCycle A) : HomogeneousCycle B where
  src := f.obj n.src
  tgt := f.obj n.tgt
  deg := n.deg
  val := f.map _ _ n.val
  gr := (f.map ..).preservesDegree n.gr
  closed := by rw [← CochainMap.commute_d, n.closed, CochainMap.map_zero]

abbrev HomogeneousCycle.of (s : HomogeneousClass A) : HomogeneousCycle A where
  src := s.src
  tgt := s.tgt
  deg := s.deg
  val := s.gr.representative.val
  gr := s.gr.representative.degree
  closed := s.gr.representative.closed

theorem HomogeneousCycle.denom_map (f : A ⟶ B) (n : HomogeneousCycle A) :
    (n.map f).denom = n.denom.map f := by
  refine HomogeneousClass.ext rfl rfl rfl ?_
  apply heq_of_eq
  rfl

theorem HomogeneousCycle.denom_of (s : HomogeneousClass A) :
    (HomogeneousCycle.of s).denom = s :=
  HomogeneousClass.ext rfl rfl rfl (heq_of_eq s.gr.representative.class_eq)

abbrev HomogeneousCycle.X (n : HomogeneousCycle A) := A.homComplex n.tgt n.src

abbrev HomogeneousCycle.Y (n : HomogeneousCycle A) := A.homComplex n.src n.src

structure InverseHomotopy (n : HomogeneousCycle A) where
  x : n.X
  y : n.Y
  dx : n.X.d x = 0
  dy : n.Y.d y = (A.comp ..).e x n.val - A.unit _

structure LeftInverse (n : HomogeneousCycle A) extends InverseHomotopy n where
  x_gr : x ∈ n.X.G (-n.deg)
  y_gr : y ∈ n.Y.G (0 - step)

variable {n : HomogeneousCycle A}

abbrev InverseHomotopy.map (f : A ⟶ B) (h : InverseHomotopy n) : InverseHomotopy (n.map f) where
  x := f.map n.tgt n.src h.x
  y := f.map n.src n.src h.y
  dx := by rw [← CochainMap.commute_d, h.dx, CochainMap.map_zero]
  dy := by rw [← CochainMap.commute_d, h.dy, CochainMap.map_sub, f.map_comp, f.map_unit]

abbrev LeftInverse.map (f : A ⟶ B) (h : LeftInverse n) : LeftInverse (n.map f) where
  toInverseHomotopy := h.toInverseHomotopy.map f
  x_gr := (f.map ..).preservesDegree h.x_gr
  y_gr := (f.map ..).preservesDegree h.y_gr

abbrev LeftInverse.homogeneousCycle (h : LeftInverse n) : HomogeneousCycle A where
  src := n.tgt
  tgt := n.src
  deg := -n.deg
  val := h.x
  gr := h.x_gr
  closed := h.dx

theorem LeftInverse.ext {h k : LeftInverse n} (hx : h.x = k.x) (hy : h.y = k.y) : h = k := by
  rcases h with ⟨⟨_, _, _, _⟩, _, _⟩
  rcases k with ⟨⟨_, _, _, _⟩, _, _⟩
  cases hx; cases hy; rfl

abbrev InverseHomotopy.xclass (h : InverseHomotopy n) :
    (Morita.IndexedCategory.ofCategory A).cohomHom n.tgt n.src :=
  n.X.cl h.x h.dx

theorem InverseHomotopy.left (h : InverseHomotopy n) :
    h.xclass ⋄ n.denom.cls = (Morita.IndexedCategory.ofCategory A).one _ := by

  rw [Morita.IndexedCategory.mul]
  dsimp only [HomogeneousCycle.denom, Morita.IndexedCategory.one, InverseHomotopy.xclass]
  rw [Pairing.H_cl]
  exact (Cochain.cl_eq _ _ _).mpr ⟨h.y, h.dy⟩

theorem LeftInverse.leftInverse_eq (h : LeftInverse n) :
    h.homogeneousCycle.denom.cls ⋄ n.denom.cls = (Morita.IndexedCategory.ofCategory A).one _ :=
  h.toInverseHomotopy.left

/-- Having also inverted the left inverse suffices. -/
theorem LeftInverse.invertible_of_two (h : LeftInverse n) (k : LeftInverse h.homogeneousCycle) :
    n.denom.Invertible := by
  refine ⟨h.homogeneousCycle.denom.cls, ?_, h.leftInverse_eq⟩
  have e : k.homogeneousCycle.denom.cls = n.denom.cls := by
    calc k.homogeneousCycle.denom.cls = k.homogeneousCycle.denom.cls ⋄ (h.homogeneousCycle.denom.cls ⋄ n.denom.cls) := by
                rw [h.leftInverse_eq, Morita.cohomComp_id]
         _ = n.denom.cls := by rw [← Morita.cohomComp_assoc, k.leftInverse_eq, Morita.id_cohomComp]
  rw [← e]
  exact k.leftInverse_eq

theorem InverseHomotopy.value (h : InverseHomotopy n) {b} (hb : Morita.AreInverses n.denom.cls b) :
    h.xclass = b := by
  calc h.xclass
      = h.xclass ⋄ (n.denom.cls ⋄ b) := by rw [hb.1, Morita.cohomComp_id]
    _ = b := by rw [← Morita.cohomComp_assoc, h.left, Morita.id_cohomComp]

theorem LeftInverse.next (h : LeftInverse n) (hn : n.denom.Invertible) :
    h.homogeneousCycle.denom.Invertible := by
  obtain ⟨b, hb⟩ := hn
  rw [← h.toInverseHomotopy.value hb] at hb
  exact ⟨n.denom.cls, hb.2, hb.1⟩

theorem InverseHomotopy.exists_of_invertible (hn : n.denom.Invertible) :
    Nonempty (InverseHomotopy n) := by
  obtain ⟨b, hb⟩ := hn
  obtain ⟨x, hx, rfl⟩ := n.X.surj b
  have hl := hb.2
  rw [Morita.IndexedCategory.mul] at hl
  dsimp only [HomogeneousCycle.denom, Morita.IndexedCategory.one] at hl
  rw [Pairing.H_cl] at hl
  obtain ⟨y, hy⟩ := (Cochain.cl_eq _ _ _).mp hl
  exact ⟨⟨x, y, hx, hy⟩⟩

abbrev InverseHomotopy.projectDegree (h : InverseHomotopy n) : LeftInverse n where
  x := n.X.cx.proj (-n.deg) h.x
  y := n.Y.cx.proj (0-step) h.y
  x_gr := n.X.cx.mem_component.mpr (n.X.cx.proj_idempotent ..)
  y_gr := n.Y.cx.mem_component.mpr (n.Y.cx.proj_idempotent ..)
  dx := by
    rw [← add_sub_cancel_right (-n.deg) step, ← Cochain.d_proj, h.dx, map_zero]
  dy := by
    let r := (A.comp _ _ n.src).e.flip n.val
    have c := n.X.cx.map_proj_of_shift n.Y.cx.toGrading r n.deg
      (fun _ _ hg => (A.comp ..).deg hg n.gr) (-n.deg) h.x
    rw [neg_add_cancel] at c
    rw [← Cochain.d_proj, h.dy, map_sub]
    exact congrArg₂ (· - ·) c.symm (n.Y.cx.mem_component.mp A.unit_deg)

abbrev InverseHomotopy.change (h : InverseHomotopy n) (u : n.X) (v : n.Y) : InverseHomotopy n where
  x := h.x + n.X.d u
  y := h.y + (A.comp ..).e u n.val + n.Y.d v
  dx := by rw [map_add, h.dx, Cochain.dd, zero_add]
  dy := by
    rw [map_add, map_add, h.dy, Pairing.deriv, n.closed, map_zero, Cochain.dd,
      add_zero, add_zero, map_add, LinearMap.add_apply]
    abel

theorem InverseHomotopy.ext {h k : InverseHomotopy n} (hx : h.x = k.x) (hy : h.y = k.y) :
    h = k := by
  cases h; cases k; cases hx; cases hy; rfl

private theorem adjust (hn : n.denom.Invertible) (t : n.Y) (ht : n.Y.d t = 0) :
    ∃ u : n.X, n.X.d u = 0 ∧
      ∃ v : n.Y, n.Y.d v = t - (A.comp ..).e u n.val := by
  obtain ⟨b, hb⟩ := hn
  let c : (Morita.IndexedCategory.ofCategory A).cohomHom n.src n.src := n.Y.cl t ht
  obtain ⟨u, hu, e⟩ := n.X.surj (c ⋄ b)
  have q :
      c = (@Morita.IndexedCategory.mul _ (Morita.IndexedCategory.ofCategory A) n.src n.tgt n.src)
        (n.X.cl u hu) n.denom.cls := by
    rw [e, Morita.cohomComp_assoc, hb.2, Morita.cohomComp_id]
  rw [Morita.IndexedCategory.mul] at q
  dsimp only [HomogeneousCycle.denom, c] at q
  rw [Pairing.H_cl] at q
  exact ⟨u, hu, (Cochain.cl_eq _ _ _).mp q⟩

/-- Relative contractibility of choices. -/
theorem InverseHomotopy.connected (hn : n.denom.Invertible) (h k : InverseHomotopy n) :
    ∃ u v, h.change u v = k := by
  obtain ⟨b, hb⟩ := hn
  obtain ⟨a, ha⟩ := (Cochain.cl_eq n.X k.dx h.dx).mp
    ((k.value hb).trans (h.value hb).symm)
  let t : n.Y := k.y - h.y - (A.comp ..).e a n.val
  have ht : n.Y.d t = 0 := by
    unfold t
    rw [map_sub, map_sub, k.dy, h.dy, Pairing.deriv, n.closed, map_zero, add_zero,
      ha, map_sub, LinearMap.sub_apply]
    abel
  obtain ⟨u, hu, v, hv⟩ := adjust ⟨_, hb⟩ t ht
  refine ⟨a + u, v, InverseHomotopy.ext ?_ ?_⟩
  · dsimp only [change]
    rw [map_add, ha, hu]
    abel
  · dsimp only [change]
    rw [hv, map_add, LinearMap.add_apply]
    dsimp only [t]
    abel

theorem InverseHomotopy.map_change (f : A ⟶ B) (h : InverseHomotopy n) (u v) :
    (h.change u v).map f = (h.map f).change (f.map _ _ u) (f.map _ _ v) := by
  apply InverseHomotopy.ext <;>
    dsimp only [map, change, HomogeneousCycle.map] <;>
    simp only [CochainMap.map_add, CochainMap.commute_d, f.map_comp]

theorem LeftInverse.projectDegree (k : LeftInverse n) : k.toInverseHomotopy.projectDegree = k := by
  exact LeftInverse.ext (n.X.cx.mem_component.mp k.x_gr) (n.Y.cx.mem_component.mp k.y_gr)

private theorem proj {X Y : Cochain} (f : Hom X Y) (d : Degree) (x : X) :
    f (X.cx.proj d x) = Y.cx.proj d (f x) :=
  X.cx.map_proj Y.cx.toGrading f.map (fun _ _ h => f.preservesDegree h) d x

theorem InverseHomotopy.map_projectDegree (f : A ⟶ B) (h : InverseHomotopy n) :
    h.projectDegree.map f = (h.map f).projectDegree := by
  apply LeftInverse.ext
  · exact proj (f.map ..) _ _
  · exact proj (f.map ..) _ _

theorem LeftInverse.lift (hn : n.denom.Invertible) (f : A ⟶ B)
    (hp : ∀ i j, Function.Surjective (f.map i j)) (k : LeftInverse (n.map f)) :
    ∃ h : LeftInverse n, h.map f = k := by
  obtain ⟨h⟩ := InverseHomotopy.exists_of_invertible hn
  have hh : (n.map f).denom.Invertible := by
    rw [HomogeneousCycle.denom_map]
    exact hn.map _
  obtain ⟨u, v, he⟩ := InverseHomotopy.connected hh (h.map f) k.toInverseHomotopy
  obtain ⟨u, rfl⟩ := hp _ _ (show B.homComplex (f.obj n.tgt) (f.obj n.src) from u)
  obtain ⟨v, rfl⟩ := hp n.src n.src v
  exact ⟨(h.change u
        v).projectDegree, by rw [InverseHomotopy.map_projectDegree, InverseHomotopy.map_change, he, LeftInverse.projectDegree]⟩

end DGLocalization

end

end OAI.CategoryTheory.DG

/-! Attaching homotopy left inverses, freely in the strict sense. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

namespace DGLocalization.AdjoinInverse

variable {A B C : DG.DGCat} {I : Type} (s : I → HomogeneousCycle A)

/-- Attach first the inverse cells `x`. -/
abbrev first : AttachingCells A where
  I := I
  src i := (s i).tgt
  tgt i := (s i).src
  deg i := -(s i).deg
  attachingCycle _ := 0
  attachingCycle_gr _ := Submodule.zero_mem _
  attachingCycle_closed _ := map_zero _

variable {s} (m : CellAttachment (first s))

theorem closed (i : I) :
    (m.T.toCategory.homComplex _ _).d (m.gen i) = 0 := by
  rw [CellAttachment.d]
  exact CochainMap.map_zero _

/-- Attach next the homotopies to the identity `y`. -/
abbrev second : AttachingCells m.T.toCategory where
  I := I
  src i := (s i).src
  tgt i := (s i).src
  deg _ := 0 - step
  attachingCycle i :=
    (m.T.toCategory.comp ..).e (m.gen i) ((s i).map m.base.map).val -
    m.T.toCategory.unit _
  attachingCycle_gr i := by
    rw [sub_add_cancel]
    apply Submodule.sub_mem
    · have hg := (m.T.toCategory.comp ..).deg (m.gr i)
        ((s i).map m.base.map).gr
      rw [show (first s).deg i + _ = _ from neg_add_cancel (s i).deg] at hg
      exact hg
    · exact m.T.toCategory.unit_deg
  attachingCycle_closed i := by
    rw [map_sub, m.T.toCategory.unit_closed, sub_zero]
    exact Pairing.deriv_closed _ (closed m i) ((s i).map m.base.map).closed

variable {m} (q : CellAttachment (second m))

abbrev stage : DGCat := q.T.toCategory

abbrev inc : A ⟶ stage q := m.base.map ≫ q.base.map

abbrev leftInverseData (i : I) : LeftInverse ((s i).map (inc q)) where
  x := q.base.map.map (s i).tgt (s i).src (m.gen i)
  y := q.gen i
  x_gr := (q.base.map.map ..).preservesDegree (m.gr i)
  y_gr := q.gr i
  dx := by
    refine ((q.base.map.map (s i).tgt (s i).src).commute_d (m.gen i)).symm.trans ?_
    rw [closed m i, CochainMap.map_zero]
  dy := by
    refine (q.d i).trans ?_
    change q.base.map.map _ _ ((m.T.toCategory.comp ..).e (m.gen i) ((s i).map m.base.map).val -
      m.T.toCategory.unit _) = _
    rw [CochainMap.map_sub, DGCat.DGFunctor.map_comp, DGCat.DGFunctor.map_unit]
    rfl

/-- Extensionality out of the double attachment. -/
theorem ext {f g : stage q ⟶ B} (e : inc q ≫ f = inc q ≫ g)
    (ex : ∀ i : I, HEq ((leftInverseData q i).map f).x ((leftInverseData q i).map g).x)
    (ey : ∀ i : I, HEq ((leftInverseData q i).map f).y ((leftInverseData q i).map g).y) : f = g :=
  q.ext (m.ext e ex) ey

section

variable (f : A ⟶ B) (h : ∀ i, LeftInverse ((s i).map f))

abbrev inverseImages : GeneratorImages (first s) f :=
  ⟨fun i => (h i).x, fun i => (h i).x_gr,
    fun i => (h i).dx.trans (CochainMap.map_zero _).symm⟩

variable (m)

abbrev extendInverse : m.T.toCategory ⟶ B := (m.fill f (inverseImages f h)).map

abbrev homotopyImages : GeneratorImages (second m) (extendInverse m f h) :=
  ⟨fun i => (h i).y, fun i => (h i).y_gr, fun i => by
    rw [(h i).dy]
    change _ = (extendInverse m f h).map _ _ ((m.T.toCategory.comp ..).e (m.gen i)
      (m.base.map.map _ _ (s i).val) - m.T.toCategory.unit _)
    rw [CochainMap.map_sub, DGCat.DGFunctor.map_comp, DGCat.DGFunctor.map_unit]
    unfold extendInverse
    rw [CellAttachment.fill_gen, CellAttachment.fill_map]⟩

variable {m}

abbrev extendHomotopy : stage q ⟶ B :=
  (q.fill (extendInverse m f h) (homotopyImages m f h)).map

theorem extendHomotopy_ι : inc q ≫ extendHomotopy q f h = f := by
  rw [inc, assoc, extendHomotopy, CellAttachment.fill_ι, extendInverse, CellAttachment.fill_ι]

theorem extendHomotopy_x (i) :
    ((leftInverseData q i).map (extendHomotopy q f h)).x = (h i).x :=
  (q.fill_map (extendInverse ..) (homotopyImages ..) _ _ (m.gen i)).trans (m.fill_gen ..)

theorem extendHomotopy_y (i) :
    ((leftInverseData q i).map (extendHomotopy q f h)).y = (h i).y :=
  q.fill_gen ..

theorem extendHomotopy_post (p : B ⟶ C) :
    extendHomotopy q f h ≫ p = extendHomotopy q (f ≫ p) (fun i => (h i).map p) := by
  refine ext q (by rw [← assoc, extendHomotopy_ι, extendHomotopy_ι]) (fun i => ?_) (fun i => ?_)
  · apply heq_of_eq
    exact (congrArg (p.map _ _) (extendHomotopy_x q f h i)).trans (extendHomotopy_x q (f ≫ p)
        (fun i => (h i).map p) i).symm
  · apply heq_of_eq
    exact (congrArg (p.map _ _) (extendHomotopy_y q f h i)).trans (extendHomotopy_y q (f ≫ p)
        (fun i => (h i).map p) i).symm

end

theorem extendHomotopy_surj (f : A ⟶ B) (g : stage q ⟶ B) (hg : inc q ≫ g = f) :
    ∃ h, extendHomotopy q f h = g := by
  subst f
  exact ⟨fun i => (leftInverseData q i).map g, ext q (extendHomotopy_ι ..)
    (fun _ => heq_of_eq (extendHomotopy_x ..))
    (fun _ => heq_of_eq (extendHomotopy_y ..))⟩

theorem extend (f : A ⟶ B) (hi : ∀ i, ((s i).map f).denom.Invertible) :
    ∃ g, inc q ≫ g = f :=
  ⟨extendHomotopy q f (fun i => (InverseHomotopy.exists_of_invertible (hi i)).some.projectDegree),
      extendHomotopy_ι ..⟩

theorem liftSq (f : A ⟶ B) (p : B ⟶ C) (u : stage q ⟶ C)
    (w : inc q ≫ u = f ≫ p)
    (hi : ∀ i, ((s i).map f).denom.Invertible)
    (hp : ∀ i j, Function.Surjective (p.map i j)) :
    ∃ g, inc q ≫ g = f ∧ g ≫ p = u := by
  obtain ⟨h, rfl⟩ := extendHomotopy_surj q _ _ w
  have e (i : I) :
      ∃ k : LeftInverse ((s i).map f), (k.map p : LeftInverse ((s i).map (f ≫ p))) = h i :=
    LeftInverse.lift (hi i) p hp (h i)
  choose k hk using e
  exact ⟨extendHomotopy q f k, extendHomotopy_ι ..,
    (extendHomotopy_post ..).trans (congrArg (extendHomotopy q _) (funext hk))⟩

set_option genInjectivity false

structure Result (s : I → HomogeneousCycle A) where
  T : DG.DGCat
  j : A ⟶ T
  leftInverse (i : I) : LeftInverse ((s i).map j)
  extends_to {B : DG.DGCat} (f : A ⟶ B)
    (hi : ∀ i, ((s i).map f).denom.Invertible) :
    ∃ g, j ≫ g = f
  lifts_to {B C : DG.DGCat} (f : A ⟶ B) (p : B ⟶ C) (u : T ⟶ C)
    (w : j ≫ u = f ≫ p)
    (hi : ∀ i, ((s i).map f).denom.Invertible)
    (hp : ∀ i k, Function.Surjective (p.map i k)) :
    ∃ g, j ≫ g = f ∧ g ≫ p = u

def result : Result s where
  T := stage q
  j := inc q
  leftInverse := leftInverseData q
  extends_to := extend q
  lifts_to := liftSq q

def construct (s : I → HomogeneousCycle A) : Result s :=
  result (attachment (second (attachment (first s))))

end DGLocalization.AdjoinInverse

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace DGLocalization

variable {A B C : DG.DGCat}

structure SplitCycle (A : DG.DGCat) where
  n : HomogeneousCycle A
  h : LeftInverse n

abbrev LeftInverse.splitCycle {n : HomogeneousCycle A} (h : LeftInverse n) : SplitCycle A := ⟨n, h⟩

namespace SplitCycle

theorem ext {a b : SplitCycle A} (e : a.n = b.n)
    (hx : HEq a.h.x b.h.x) (hy : HEq a.h.y b.h.y) :
    a = b := by
  cases a; cases b; cases e
  exact congrArg _ (LeftInverse.ext (eq_of_heq hx) (eq_of_heq hy))

abbrev map (f : A ⟶ B) (a : SplitCycle A) : SplitCycle B :=
  (a.h.map f).splitCycle

private theorem extract {n : HomogeneousCycle A} {a : SplitCycle A} (e : n = a.n) :
    ∃ h : LeftInverse n, h.splitCycle = a := by
  subst n
  exact ⟨a.h, rfl⟩

end SplitCycle

namespace AdjoinInverse
variable {I : Type} {s : I → HomogeneousCycle A} {m : CellAttachment (first s)} (q : CellAttachment (second m))

theorem extendHomotopy_splitCycle (f : A ⟶ B) (h : ∀ i, LeftInverse ((s i).map f)) (i : I) :
    (leftInverseData q i).splitCycle.map (extendHomotopy q f h) = (h i).splitCycle :=
  SplitCycle.ext (congrArg (fun g => (s i).map g) (extendHomotopy_ι q f h))
    (heq_of_eq (extendHomotopy_x ..)) (heq_of_eq (extendHomotopy_y ..))

end AdjoinInverse

variable {I J K : Type}

structure InverseAttachment (s : I → HomogeneousCycle A) where
  T : Morita.IndexedCategory A.Obj
  base : FunctorOver A T.toCategory (fun i => i)
  leftInverse (i : I) : LeftInverse ((s i).map base.map)
  extend {B : DG.DGCat} (f : A ⟶ B)
    (hi : ∀ i, ((s i).map f).denom.Invertible) :
    ∃ g, base.map ≫ g = f
  liftSq {B C : DG.DGCat} (f : A ⟶ B) (p : B ⟶ C) (u : T.toCategory ⟶ C)
    (w : base.map ≫ u = f ≫ p)
    (hi : ∀ i, ((s i).map f).denom.Invertible)
    (hp : ∀ i k, Function.Surjective (p.map i k)) :
    ∃ g, base.map ≫ g = f ∧ g ≫ p = u
  rotate {B : DG.DGCat} (f : A ⟶ B) (d : I → SplitCycle B)
    (e : ∀ i, (s i).map f = (d i).n) :
    ∃ g : FunctorOver T.toCategory B f.obj,
      base.map ≫ g.map = f ∧ ∀ i, (leftInverse i).splitCycle.map g.map = d i
  ext {B : DG.DGCat} {g h : T.toCategory ⟶ B}
    (e : base.map ≫ g = base.map ≫ h)
    (w : ∀ i, (leftInverse i).splitCycle.map g = (leftInverse i).splitCycle.map h) : g = h

variable {s : I → HomogeneousCycle A} {t : J → HomogeneousCycle B} {u : K → HomogeneousCycle C}

open AdjoinInverse

private def runInverseAttachment {m : CellAttachment (first s)} (q : CellAttachment (second m)) : InverseAttachment s where
  T := q.T
  base := FunctorOver.of (inc q)
  leftInverse := leftInverseData q
  extend := extend q
  liftSq := liftSq q
  rotate f d e := by
    choose h hh using fun i => SplitCycle.extract (e i)
    exact ⟨FunctorOver.of (extendHomotopy q f h), extendHomotopy_ι ..,
      fun i => (extendHomotopy_splitCycle ..).trans (hh i)⟩
  ext {B} g h e w := by
    refine AdjoinInverse.ext q e (fun i => ?_) (fun i => ?_)
    · exact (congr_x (w i))
    · exact (congr_y (w i))
where
  congr_x {B : DG.DGCat} {a b : SplitCycle B} (e : a = b) : HEq a.h.x b.h.x := by cases e; rfl
  congr_y {B : DG.DGCat} {a b : SplitCycle B} (e : a = b) : HEq a.h.y b.h.y := by cases e; rfl

def inverseAttachment (s : I → HomogeneousCycle A) : InverseAttachment s :=
  runInverseAttachment (attachment (second (attachment (first s))))

namespace InverseAttachment

abbrev ι (p : InverseAttachment s) := p.base.map

abbrev next (p : InverseAttachment s) (i : I) := (p.leftInverse i).homogeneousCycle

structure CompatibleMap (p : InverseAttachment s) (q : InverseAttachment t) (f : A ⟶ B) (φ : I → J)
    (g : p.T.toCategory ⟶ q.T.toCategory) : Prop where
  natural : p.ι ≫ g = f ≫ q.ι
  splitCycles (i) : (p.leftInverse i).splitCycle.map g = (q.leftInverse (φ i)).splitCycle

theorem compatibleMap (p : InverseAttachment s) (q : InverseAttachment t) (f : A ⟶ B) (φ : I → J)
    (w : ∀ i, (s i).map f = t (φ i)) :
    ∃ g : FunctorOver p.T.toCategory q.T.toCategory f.obj, CompatibleMap p q f φ g.map := by
  obtain ⟨g, h, w⟩ := p.rotate (f ≫ q.ι) (fun i => (q.leftInverse (φ i)).splitCycle)
    (fun i => congrArg (HomogeneousCycle.map q.ι) (w i))
  exact ⟨g, h, w⟩

theorem CompatibleMap.id (p : InverseAttachment s) : CompatibleMap p p (𝟙 _) (fun i => i) (𝟙 _) :=
  ⟨(comp_id _).trans (id_comp _).symm, fun _ => rfl⟩

variable {p : InverseAttachment s} {q : InverseAttachment t} {r : InverseAttachment u}
variable {f : A ⟶ B} {φ : I → J} {g g' : p.T.toCategory ⟶ q.T.toCategory}

theorem CompatibleMap.unique (m : CompatibleMap p q f φ g) (n : CompatibleMap p q f φ g') :
    g = g' :=
  p.ext (m.natural.trans n.natural.symm)
    (fun i => (m.splitCycles i).trans (n.splitCycles i).symm)

theorem CompatibleMap.next (m : CompatibleMap p q f φ g) (i : I) :
    (p.next i).map g = q.next (φ i) :=
  congrArg (fun a => a.h.homogeneousCycle) (m.splitCycles i)

theorem CompatibleMap.comp {k : B ⟶ C} {ψ : J → K} {h : q.T.toCategory ⟶ r.T.toCategory}
    (m : CompatibleMap p q f φ g) (n : CompatibleMap q r k ψ h) :
    CompatibleMap p r (f ≫ k) (fun i => ψ (φ i)) (g ≫ h) where
  natural := by rw [← assoc, m.natural, assoc, n.natural, assoc]
  splitCycles i := (congrArg (SplitCycle.map h) (m.splitCycles i)).trans (n.splitCycles _)

end InverseAttachment
end DGLocalization

end

end OAI.CategoryTheory.DG

/-! Functorial cellular localization model. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

variable {A B C : DG.DGCat}

namespace DGLocalization

abbrev MarkedCycle (S : Denominators A) := {n : HomogeneousCycle A // n.denom ∈ S}

structure LocalizationCells (S : Denominators A) where
  first : InverseAttachment (fun i : MarkedCycle S => i.val)
  second : InverseAttachment first.next

namespace LocalizationCells

variable {S : Denominators A} {T : Denominators B} {U : Denominators C}

abbrev shape (p : LocalizationCells S) : Morita.IndexedCategory A.Obj := p.second.T

abbrev ι (p : LocalizationCells S) : A ⟶ p.shape.toCategory := p.first.ι ≫ p.second.ι

private theorem criterion (f : A ⟶ B) :
    InvertsClasses S f ↔ ∀ i : MarkedCycle S, (i.val.map f).denom.Invertible := by
  simp only [HomogeneousCycle.denom_map, Subtype.forall]
  refine ⟨fun h _ => h _, fun h d hd => ?_⟩
  simpa only [HomogeneousCycle.denom_of] using
    h (HomogeneousCycle.of d) (by simpa only [HomogeneousCycle.denom_of])

variable (p : LocalizationCells S)

private theorem ready (g : p.first.T.toCategory ⟶ B) (hg : InvertsClasses S (p.first.ι ≫ g))
    (i : MarkedCycle S) : ((p.first.next i).map g).denom.Invertible :=
  ((p.first.leftInverse i).map g).next ((criterion _).mp hg i)

theorem cellAt : LocalizingCell S p.ι where
  inverts := (criterion _).mpr fun i =>
    ((p.first.leftInverse i).map p.second.ι).invertible_of_two (p.second.leftInverse i)
  extend f hf := by
    obtain ⟨g, rfl⟩ := p.first.extend _ ((criterion f).mp hf)
    obtain ⟨h, rfl⟩ := p.second.extend _ (ready p g hf)
    exact ⟨h, assoc ..⟩
  liftSq f r u w hf hr := by
    rw [ι, assoc] at w
    obtain ⟨g, rfl, wu⟩ := p.first.liftSq f r _ w ((criterion f).mp hf) hr
    obtain ⟨h, rfl, v⟩ := p.second.liftSq g r u wu.symm (ready p g hf) hr
    exact ⟨h, assoc .., v⟩

variable (q : LocalizationCells T) (r : LocalizationCells U)

def CompatibleComposite (f : A ⟶ B) (φ : MarkedCycle S → MarkedCycle T)
    (g : p.shape.toCategory ⟶ q.shape.toCategory) :
    Prop :=
  ∃ k, p.first.CompatibleMap q.first f φ k ∧ p.second.CompatibleMap q.second k φ g

theorem compatibleComposite (f : A ⟶ B) (φ : MarkedCycle S → MarkedCycle T)
    (w : ∀ i : MarkedCycle S, i.val.map f = (φ i).val) :
    ∃ g : FunctorOver p.shape.toCategory q.shape.toCategory f.obj,
      p.CompatibleComposite q f φ g.map := by
  obtain ⟨k, hk⟩ := p.first.compatibleMap q.first f φ w
  obtain ⟨g, hg⟩ := p.second.compatibleMap q.second k.map φ hk.next
  exact ⟨g, k.map, hk, hg⟩

theorem CompatibleComposite.id : p.CompatibleComposite p (𝟙 _) (fun i => i) (𝟙 _) :=
  ⟨_, .id _, .id _⟩

variable {p q r}
variable {f : A ⟶ B} {φ : MarkedCycle S → MarkedCycle T} {g g' : p.shape.toCategory ⟶
    q.shape.toCategory}

theorem CompatibleComposite.unique (h : p.CompatibleComposite q f φ g)
    (h' : p.CompatibleComposite q f φ g') :
    g = g' := by
  obtain ⟨_, m, n⟩ := h
  obtain ⟨_, m', n'⟩ := h'
  cases m.unique m'
  exact n.unique n'

theorem CompatibleComposite.natural (h : p.CompatibleComposite q f φ g) : p.ι ≫ g = f ≫ q.ι := by
  obtain ⟨_, m, n⟩ := h
  rw [ι, assoc, n.natural, ← assoc, m.natural, assoc, ι]

theorem CompatibleComposite.comp {k : B ⟶ C} {ψ : MarkedCycle T → MarkedCycle U}
    {h : q.shape.toCategory ⟶ r.shape.toCategory}
    (m : p.CompatibleComposite q f φ g) (n : q.CompatibleComposite r k ψ h) :
    p.CompatibleComposite r (f ≫ k) (fun i => ψ (φ i)) (g ≫ h) := by
  obtain ⟨_, m, m'⟩ := m
  obtain ⟨_, n, n'⟩ := n
  exact ⟨_, m.comp n, m'.comp n'⟩

end LocalizationCells

abbrev MarkedCycle.map {S : Denominators A} {T : Denominators B} (f : A ⟶ B)
    (h : Set.MapsTo (HomogeneousClass.map f) S T) (i : MarkedCycle S) : MarkedCycle T :=
  ⟨i.val.map f, by rw [HomogeneousCycle.denom_map]; exact h i.property⟩

end DGLocalization

open DGLocalization

namespace Denominators

def localizationCells (S : Denominators A) : LocalizationCells S :=
  Classical.choice ⟨⟨inverseAttachment _, inverseAttachment _⟩⟩

variable (S : Denominators A) (T : Denominators B) (U : Denominators C)

/-- Functorial cellular localization target (same objects). -/
abbrev localizedCat : Morita.IndexedCategory A.Obj := S.localizationCells.shape

abbrev localizationMap : A ⟶ S.localizedCat.toCategory := S.localizationCells.ι

theorem localizingCell_localizationMap : LocalizingCell S S.localizationMap :=
  S.localizationCells.cellAt

section
variable (f : A ⟶ B) (h : Set.MapsTo (HomogeneousClass.map f) S T)

abbrev mapLocalization : S.localizedCat.toCategory ⟶ T.localizedCat.toCategory :=
  (S.localizationCells.compatibleComposite T.localizationCells f (MarkedCycle.map f h)
      (fun _ => rfl)).choose.map

theorem compatibleComposite_mapLocalization :
    S.localizationCells.CompatibleComposite T.localizationCells f (MarkedCycle.map f h)
      (S.mapLocalization T f h) :=
  (S.localizationCells.compatibleComposite T.localizationCells f (MarkedCycle.map f h)
      (fun _ => rfl)).choose_spec

theorem localizationMap_natural :
    S.localizationMap ≫ S.mapLocalization T f h = f ≫ T.localizationMap :=
  (S.compatibleComposite_mapLocalization T f h).natural

end

theorem mapLocalization_id (h) : S.mapLocalization S (𝟙 _) h = 𝟙 _ :=
  (S.compatibleComposite_mapLocalization S _ h).unique (.id _)

theorem mapLocalization_comp (f : A ⟶ B) (g : B ⟶ C) (hf) (hg) (h) :
    S.mapLocalization U (f ≫ g) h = S.mapLocalization T f hf ≫ T.mapLocalization U g hg :=
  (S.compatibleComposite_mapLocalization U _ h).unique
    ((S.compatibleComposite_mapLocalization T f hf).comp
        (T.compatibleComposite_mapLocalization U g hg))

end Denominators

end

end OAI.CategoryTheory.DG
