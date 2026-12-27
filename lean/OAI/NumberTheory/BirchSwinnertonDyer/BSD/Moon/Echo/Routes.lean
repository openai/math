module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.EchoPoints
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Geo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.ChartCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Dimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Induction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Criteria
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoDimension

/-!
Geometry to reduce to the line, and to reduce small dimensional supports to fields.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo
open CategoryTheory AlgebraicGeometry

variable {k : Type} [Field k] [Finite k] {X Y Z : Land}

/-- Zero dimensional or empty. -/
def Tiny (X : Land) : Prop := topologicalKrullDim X.scm ≤ 0

theorem Tiny.lqf {f : Y ⟶ X} (h : Tiny X) (hf : LQF f) : Tiny Y :=
  (Common.Dimension.le_lqf f.scm).trans h

theorem Tiny.field (k : Type) [Field k] [Countable k] : Tiny (spec k) := by
  change topologicalKrullDim (Spec (.of k)) ≤ _
  rw [Common.Dimension.spec, Common.Dimension.field]

variable (k) in
abbrev lane := axis Unit (spec k)

theorem lane.tiny {j : Y ⟶ affine Unit (spec k)} [Nonempty Y.scm]
    {i : X ⟶ affine Unit (spec k)} (hi : Cl i)
    (e : Set.range i = (Set.range j)ᶜ) : Tiny X := by
  have := affine_integral (k := k) Unit
  obtain ⟨y, -⟩ := Y.top_surjective Classical.ofNonempty
  have h : ¬ Function.Surjective i := by
    intro s
    have : j y ∈ Set.range i := s _
    rw [e] at this
    exact this ⟨y,rfl⟩
  have a := hi.dim_lt (d := 1) h (by rw [affine_dim]; simp)
  rw [Nat.cast_one] at a
  exact WithBot.le_coe_iff.mpr fun x e => by
    have : x < 1 := WithBot.lt_coe_iff.mp a x e
    rw [show (1:ℕ∞) = 0 + 1 by simp, ENat.lt_add_one_iff (by simp)] at this
    exact this

theorem lane.chart : Chart 1 (lane k) := by
  simpa using (frame_axis Unit (spec k)).chart

theorem window (X : Land) [Nonempty X.scm] :
    ∃ (V : Land) (j : V ⟶ X), Op j ∧ Nonempty V.scm ∧ IsAffine V.scm := by
  obtain ⟨U, h, x, -⟩ := exists_isAffineOpen_mem_and_subset
    (show (Classical.ofNonempty : X.scm) ∈ (⊤ : X.scm.Opens) from trivial)
  exact ⟨_, _, X.op_ι U, ⟨⟨_,x⟩⟩, h⟩

theorem lane.clear :
    ∃ (V : Land) (j : V ⟶ affine Unit (spec k)), Op j ∧ Nonempty V.scm ∧
      IsEmpty (Sections (j ≫ lane k)) := by
  let M := affine Unit (spec k)
  have := affine_integral (k := k) Unit
  let x := genericPoint M.scm
  have := (axis_compact Unit (spec k)).ft.finite_sections
  have cl (s : Sections (lane k)) : Cl s.1 :=
    Cl.of_comp (by rw [s.prop]; exact .id _) (axis_sepMap _ _)
  let D : Set M.scm := ⋃ s : Sections (lane k), Set.range s.1.scm
  have c (s : Sections (lane k)) : IsClosed (Set.range s.1.scm) := by
    have := cl s
    exact s.1.scm.isClosedEmbedding.isClosed_range
  have cd : IsClosed D := isClosed_iUnion_of_finite c
  have nx : x ∉ D := by
    intro h
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp h
    have := cl s
    have : Surjective s.1.scm :=
      ⟨fun y => (genericPoint_specializes y).mem_closed (c s) hs⟩
    have eq := Common.Dimension.eq_finite s.1.scm
    change topologicalKrullDim (Spec (.of k)) = _ at eq
    rw [Common.Dimension.spec, Common.Dimension.field, affine_dim] at eq
    simp at eq

  let U : M.scm.Opens := ⟨Dᶜ,cd.isOpen_compl⟩
  refine ⟨_, _, M.op_ι U, ⟨⟨x,nx⟩⟩, ⟨fun t => ?_⟩⟩
  let s := Samples.map (M.ι U) (lane k) _ t
  let y : (spec k).scm := IsLocalRing.closedPoint k
  have hy : s.1.scm y ∈ U := by
    change (t.1 ≫ M.ι U).scm y ∈ U
    rw [Land.comp_scm, Land.ι_scm]
    exact (t.1.scm y).prop
  exact hy (Set.mem_iUnion.mpr ⟨s, y, rfl⟩)

section
variable {h : X ⟶ affine Unit (spec k)}

theorem normal_open {L : Type} [Field L] [Countable L] {f : X ⟶ spec L}
    (hf : SM f) [IrreducibleSpace X.scm] :
    ∃ (R : Type) (_ : CommRing R) (_ : Countable R) (_ : IsNoetherianRing R)
      (j : spec R ⟶ X), Op j ∧ IsDomain R ∧ IsIntegrallyClosed R := by
  obtain ⟨x, -⟩ := X.top_surjective Classical.ofNonempty
  obtain ⟨U,j,_,o,⟨y,_⟩,c,a⟩ := hf.chart x
  have : Nonempty U.scm := ⟨y.top⟩
  have := j.scm.isOpenEmbedding.irreducibleSpace
  obtain ⟨R,_,_,_,u,_,r⟩ := c.exists_normal inferInstance a
  exact ⟨_, _, _, _, _, (Op.of_iso u).comp o, r⟩

theorem lane.aff (o : Op h) [Nonempty X.scm] :
    ∃ (R : Type) (_ : CommRing R) (_ : Countable R) (_ : IsNoetherianRing R)
      (j : spec R ⟶ X), Op j ∧ IsDomain R ∧ IsIntegrallyClosed R := by
  have := affine_integral (k := k) Unit
  have := h.scm.isOpenEmbedding.irreducibleSpace
  exact normal_open (lane.chart.pre_et o.et o.sepMap).sm

theorem lane.fiber {L : Type} [Field L] [Countable L] (o : Op h)
    {a : Y ⟶ X} {b : Y ⟶ spec L} {g : spec L ⟶ spec k}
    (e : PB a b (h ≫ lane k) g) [Nonempty Y.scm] :
    IrreducibleSpace Y.scm := by
  obtain ⟨u, pb, -⟩ := e.factorVert (affineMap_pb Unit g)
  have := o.bc pb
  have := affine_integral (k := L) Unit
  exact u.scm.isOpenEmbedding.irreducibleSpace

end
theorem ft_surj {f : X ⟶ spec k} (hf : Ft f) [Nonempty X.scm] : Function.Surjective f := by
  have : Subsingleton (spec k).scm := inferInstanceAs (Subsingleton (Spec (.of k)))
  exact fun y => (hf.mem_range y).mpr ⟨Classical.ofNonempty, Subsingleton.elim ..⟩

section
open Land
variable {L : Type} [Field L] [Finite L]

theorem ff_maps (f : spec L ⟶ spec k) : FinMap f ∧ Et f := by
  let := f.ring.toAlgebra
  rw [← specMap_of_ring f, FinMap, Et, specMap_scm]
  refine ⟨(IsFinite.SpecMap_iff _).mpr ?_, HasRingHomProperty.Spec_iff.mpr ?_⟩
  · exact inferInstanceAs (Module.Finite k L)
  · have := Algebra.FormallyEtale.of_isSeparable k L
    have : Algebra.FinitePresentation k L :=
      Algebra.FinitePresentation.of_finiteType.mp inferInstance
    exact ({} : Algebra.Etale k L)

theorem ff_iso {f : spec L ⟶ spec k} (h : Function.Bijective f.ring) : IsIso f := by
  let e := RingEquiv.ofBijective _ h
  exact ⟨specMap e.symm.toRingHom,
    ext_ring (by rw [comp_ring, id_ring, specMap_ring]; exact RingHom.ext e.apply_symm_apply),
    ext_ring (by rw [comp_ring, id_ring, specMap_ring]; exact RingHom.ext e.symm_apply_apply)⟩

theorem ff_of_section {f : spec L ⟶ spec k} (s : Sections f) :
    Function.Bijective f.ring :=
  ⟨f.ring.injective, fun x => ⟨s.1.ring x, s.1.ring.injective (by
    rw [← comp_ring_apply, s.prop, id_ring]; rfl)⟩⟩
end

/-- Dévissage rules: closed/open, fields, and composition by rational fibers. -/
structure Routes (P : ∀ {X : Land}, (X ⟶ spec k) → Prop) : Prop where
  empty {X : Land} (f : X ⟶ spec k) : Compact f → IsEmpty X.scm → P f
  glue {X Y Z : Land} {f : X ⟶ spec k} {j : Y ⟶ X} {i : Z ⟶ X} :
    Compact f → Op j → Cl i → Set.range i = (Set.range j)ᶜ →
    P (j ≫ f) → P (i ≫ f) → P f
  point {L : Type} [Field L] [Finite L] (f : spec L ⟶ spec k) : P f
  proj {X Y : Land} {u : X ⟶ Y} {g : Y ⟶ spec k} :
    Compact (u ≫ g) → Compact g → P g →
    (∀ (s : Sections g) {Z : Land} {x : Z ⟶ X} {a : Z ⟶ spec k},
      PB x a u s.1 → P a) → P (u ≫ g)

namespace Routes
variable {P : ∀ {X : Land}, (X ⟶ spec k) → Prop} (h : Routes P) {f : X ⟶ spec k}

include h

private theorem cover (hf : Compact f)
    (every : ∀ {Y : Land} (u : Y ⟶ X), Imm u → AlgebraicGeometry.IsIntegral Y.scm →
      ∃ (Z : Land) (j : Z ⟶ Y), Op j ∧ Nonempty Z.scm ∧ P (j ≫ u ≫ f)) : P f :=

  Land.induct_cuts (X := X) (fun u => P (u ≫ f))
    (fun _ i => h.empty _ (hf.pre_imm i))
    (fun _ i _ _ => h.glue (hf.pre_imm i))
    (fun u i iy _ => every u i iy)

theorem low (hf : Compact f) (t : Tiny X) : P f := by
  refine h.cover hf fun {Y} u hu _ => ?_
  obtain ⟨L,_,_,i,hi⟩ := (hf.pre_imm hu).ft.exists_cl_point
  have : Function.Surjective i := by
    by_contra n
    have a := hi.dim_lt (d := 0) n (by rw [Nat.cast_zero]; exact t.lqf hu.lqf)
    change topologicalKrullDim (Spec (.of L)) < _ at a
    rw [Common.Dimension.spec, Common.Dimension.field, Nat.cast_zero] at a
    exact (lt_irrefl _ a)
  have := hi.imm.isIso_of_surjective this
  exact ⟨_, i, .of_iso i, inferInstanceAs (Nonempty (Spec (.of L))), h.point _⟩

theorem fin (hf : FinMap f) : P f :=
  h.low hf.proper.compact ((Tiny.field k).lqf hf.lqf)

private theorem chart (l : P (lane k)) {d} (hf : Chart d f) : P f := by
  induction d generalizing X with
  | zero => exact h.low hf.compact ((Tiny.field k).lqf hf.et.lqf)
  | succ d ih =>
    obtain ⟨u,c,rfl⟩ := hf.step
    exact h.proj hf.compact lane.chart.compact l fun _ {_} {_} {_} pb => ih (c.bc pb)

/-- Reduction to the affine line. -/
theorem done (l : P (lane k)) (hf : Compact f) : P f := by
  refine h.cover hf fun {Y} u i _ => ?_
  obtain ⟨Z,j,o,_,a⟩ := window Y
  refine ⟨Z,j,o,‹_›,?_⟩
  have c := (hf.pre_imm i).pre_op o
  obtain ⟨d,g,-,b,-,e⟩ := exists_finMap' c.ft a
  rw [← e] at c ⊢
  have m := (frame_axis (Fin d) (spec k)).chart
  exact h.proj c m.compact (h.chart l m) fun _ {_} {_} {_} pb => h.fin (b.bc pb)

end Routes
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo
