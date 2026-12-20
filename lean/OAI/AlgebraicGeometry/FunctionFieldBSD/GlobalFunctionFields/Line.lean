module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Window
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Defs
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Line
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Compactification
import OAI.NumberTheory.Transcendence.Geo.Proj.Dimension

/-! # The projective line over the prime field with its G_m open -/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory ProjectiveLine

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Line
variable (p : ℕ)

lemma dim_one : SmoothOfRelativeDimension 1 (π (Sp (ZMod p))) :=
  Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr
    ⟨inferInstance, fun _ => ProjectiveLine.rdim_π _⟩

lemma geom : GeometricallyConnected (π (Sp (ZMod p))) := by
  have : GeometricallyIrreducible (π (Sp (ZMod p))) := by
    unfold ProjectiveLine.π; infer_instance
  constructor
  intro K _ y Z f g h
  have : IrreducibleSpace Z := this.geometrically_irreducibleSpace y f g h
  exact (inferInstance : ConnectedSpace Z)

variable [Fact p.Prime]

abbrev B : Base where
  k := ZMod p
  p := p
  X := ProjectiveLine (Sp (ZMod p))
  π := ProjectiveLine.π (Sp (ZMod p))
  smoothDim := dim_one p
  geomConn := geom p

def j : Sp (La.G p) ⟶ (B p).X :=
  Sp.map Polynomial.toLaurent ≫ ofPoly (ZMod p) 0

instance : IsOpenImmersion (j p) :=
  inferInstanceAs (IsOpenImmersion (Gm.j (ZMod p)))

lemma _root_.OAI.AlgebraicGeometry.FunctionFieldBSD.Base.η_subset (B : Base) {U : Scheme.{0}} (j : U ⟶ B.X)
    [IsOpenImmersion j] [Nonempty U] :
    Set.range B.η.hom ⊆ Set.range j := by
  rintro _ ⟨x,rfl⟩
  have e : B.η.hom x = genericPoint B.X := by
    rw [Subsingleton.elim x (IsLocalRing.closedPoint B.K)]
    exact Scheme.fromSpecStalk_closedPoint
  rw [e]
  apply ((genericPoint_spec B.X).mem_open_set_iff j.opensRange.isOpen).mpr
  rw [Set.univ_inter]
  exact Set.range_nonempty _

def η : (Sp (La.G p)).pt (B p).K :=
  ⟨IsOpenImmersion.lift _ _ ((B p).η_subset (j p))⟩

def generic : La.G p →+* (B p).K := (η p).toRingHom

lemma generic_j : Sp.map (generic p) ≫ j p = (B p).η.hom := by
  have e : Sp.map (generic p) = (η p).hom := congrArg Scheme.pt.hom (Sp.pt_toRingHom _)
  rw [e]
  exact IsOpenImmersion.lift_fac ..

def idx : Bool → Fin 2
  | false => 0
  | true => 1

lemma center_set (v : Bool) :
    ({center (Sp (ZMod p)) (idx v) default} : Set (B p).X) =
     (chart (Sp (ZMod p)) (idx v).rev : Set (B p).X)ᶜ :=
  Set.range_unique.symm.trans (range_center _ (rev_ne (idx v)).symm)

def endpt (v : Bool) : (B p).V where
  x := center (Sp (ZMod p)) (idx v) default
  closed := center_set p v ▸ (chart (Sp (ZMod p)) (idx v).rev).isOpen.isClosed_compl

lemma notMem_chart (x : (B p).X) (v : Bool) :
    x ∉ chart (Sp (ZMod p)) (idx v).rev ↔ x = (endpt p v).x :=
  Set.ext_iff.mp (center_set p v).symm x

lemma endpt_mem (v : Bool) :
    (endpt p v).x ∈ chart (Sp (ZMod p)) (idx v) :=
  (lands_center ..).mem _

lemma endpt_injective : Function.Injective (endpt p) := by
  have : endpt p false ≠ endpt p true := fun e =>
    (notMem_chart p _ true).mpr (congrArg Base.V.x e) (endpt_mem p false)
  rintro (_ | _) (_ | _) h
  · rfl
  · exact (this h).elim
  · exact (this h.symm).elim
  · rfl

def ends : Finset (B p).V :=
  Finset.univ.map ⟨endpt p, endpt_injective p⟩

lemma range_j :
    Set.range (j p) =
    (chart (Sp (ZMod p)) 0 : Set (B p).X) ∩ (chart (Sp (ZMod p)) 1 : Set (B p).X) :=
  Gm.range_j _

lemma mem_ends (v : (B p).V) : v ∈ ends p ↔ v.x ∉ Set.range (j p) := by
  rw [ends, Finset.mem_map, range_j, Set.mem_inter_iff, not_and_or]
  simp only [Bool.exists_bool,Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  exact or_comm.trans (or_congr
    (eq_comm.trans ((Base.V.ext_iff ..).trans (notMem_chart p _ true).symm))
    (eq_comm.trans ((Base.V.ext_iff ..).trans (notMem_chart p _ false).symm)))

abbrev win : Window (B p) where
  U := Sp (La.G p)
  j := j p
  η := Sp.map (generic p)
  triangle := generic_j p
  ends := ends p
  mem_ends := mem_ends p

end OAI.AlgebraicGeometry.FunctionFieldBSD.Line
