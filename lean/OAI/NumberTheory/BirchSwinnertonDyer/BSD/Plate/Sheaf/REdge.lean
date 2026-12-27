module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RGlobal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Cohomology

/-!
# The edge map

Quasi-isomorphism on stalks; edge of the Godement resolution and its first degree.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {K L : Type} [CommRing K] [CommRing L] {i j : ℤ}
  {A : Sheaf X} {x : X}
  {A' D D' E : Sheaf X} {B B' : Sheaf Y} {C C' : Sheaf Z}
  {f : CMap Y X} {g : CMap Z Y}

namespace DR
variable (d : DR A D)

@[simp] theorem Hp_Hη (x a) : (d.p x).H ((d.η.here x).H a) = a :=
  DG.Hom.H_leftInverse (d.pη x) a

@[simp] theorem Hη_Hp (x b) : (d.η.here x).H ((d.p x).H b) = b := by
  obtain ⟨b,c,rfl⟩ := (D.stalk x).exists_cl b
  rw [DG.Hom.H_cl,DG.Hom.H_cl,eq_comm,DG.cl_eq,← d.homotopy,c.eq,map_zero,add_zero]
  exact DG.boundary_d ..

theorem qi_η : d.η.QI :=
  fun x => Function.bijective_iff_has_inverse.mpr ⟨(d.p x).H,d.Hp_Hη x,d.Hη_Hp x⟩

theorem qi_p (x) : (d.p x).QI :=
  Function.bijective_iff_has_inverse.mpr ⟨(d.η x).H,d.Hη_Hp x,d.Hp_Hη x⟩

/-- The stalk projection on cohomology respects sections. -/
@[expose] def Hp : D.H.Hom A.H where
  at_ x := (d.p x).H
  good' g := (d.η.H.good_iff d.qi_η.bijective.injective).mp
    (g.congr (.of_forall fun x => (d.Hη_Hp x _).symm))

theorem Hp_apply (x) : d.Hp x = (d.p x).H := rfl

@[simp] theorem Hp_η (x a) : d.Hp.here x (d.η.H.here x a) = a := d.Hp_Hη x a
@[simp] theorem η_Hp (x b) : d.η.H.here x (d.Hp.here x b) = b := d.Hη_Hp x b

theorem Hp_bijective : d.Hp.Bijective := fun x => d.qi_p x

variable {d}
theorem Scalar.Hp_linear [∀ x, Module K (A.stalk x)] [A.Linear K]
    [∀ x, Module K (D.stalk x)] [D.Linear K]
    (hd : d.Scalar K) : d.Hp.Linear K :=
  fun x => (hd.p x).H

end DR

@[simp] theorem qi_η (A : Sheaf X) : A.η.QI := A.dr.qi_η
@[simp] theorem qi_projR (A : Sheaf X) (x) : (A.projR x).QI := A.dr.qi_p x

namespace Map

theorem R_stalk_qi_iff (u : A.Map f B i) (y) : (u.R y).QI ↔ (u y).QI := by
  have e : (u.R y).composeRight (A.η (f y)) = (B.η y).composeLeft (u y) :=
    DG.Hom.ext (u.R_η y)
  have h₁ : ((u.R y).composeRight (A.η (f y))).QI ↔ (u.R y).QI :=
    (DG.Hom.qi_cast _).trans (A.qi_η _).compose_right_iff
  rw [← h₁,e]
  exact (DG.Hom.qi_cast _).trans (B.qi_η _).compose_left_iff

@[simp] theorem R_qi_iff (u : A.Map f B i) : u.R.QI ↔ u.QI :=
  forall_congr' (u.R_stalk_qi_iff)

theorem QI.R {u : A.Map f B i} (h : u.QI) : u.R.QI := u.R_qi_iff.mpr h

theorem Hp_RH (u : A.Map f B i) (y b) :
    B.dr.Hp y (u.R.H y b) = u.H y (A.dr.Hp (f y) b) :=
  DG.Hom.H_comm (u.projR_R y) b

end Map

@[simp] theorem R_acyclic_iff : A.R.Acyclic ↔ A.Acyclic := A.qi_η.acyclic_iff.symm

theorem qi_pullRCompare (A : Sheaf X) (f : CMap Y X) : (A.pullRCompare f).QI :=
  (qi_toPull A f).R

section Edge
variable (A)

/-- Hypersection cohomology to sections of cohomology. -/
def edge : A.RΓ.H.Hom A.H.Γ :=
  A.dr.Hp.Γ.comp A.R.edgeΓ

theorem edge_eq : A.edge = A.dr.Hp.Γ.comp A.R.edgeΓ := by rfl

theorem edge_apply (a x) : A.edge a x = (A.evR x).H a := by
  rw [evR,DG.Hom.H_comp]
  rfl

theorem edge_cl (s c x) :
    A.edge (A.RΓ.cl s c) x =
      (A.stalk x).cl (A.evR x s) ((A.evR x).cycle c) := by
  rw [edge_apply,DG.Hom.H_cl]

def edgeOn (U : Set X) : (A.RΓOn U).H.Hom (A.H.ΓOn U) :=
  (A.dr.Hp.on U).comp (A.R.edgeΓOn U)

@[expose] def evROn (U : Set X) (z : U) : (A.RΓOn U).Hom (A.stalk z) :=
  (A.projR z).comp ((A.R.restrict U).eval z)

theorem evROn_apply (U : Set X) (z : U) (s) :
    A.evROn U z s = A.projR z (s z) := rfl

theorem edgeOn_eq (U) : A.edgeOn U = (A.dr.Hp.on U).comp (A.R.edgeΓOn U) := by rfl

theorem edgeOn_apply (U a z) : A.edgeOn U a z = (A.evROn U z).H a := by
  rw [evROn,DG.Hom.H_comp]
  rfl

theorem edgeOn_cl (U s c z) :
    A.edgeOn U ((A.RΓOn U).cl s c) z =
      (A.stalk z).cl (A.evROn U z s) ((A.evROn U z).cycle c) := by
  rw [edgeOn_apply,DG.Hom.H_cl]

section
variable (K) [∀ x, Module K (A.stalk x)] [A.Linear K]

theorem edge_linear : A.edge.Linear K := by
  exact ((A.scalarR K).Hp_linear.Γ).comp (A.R.edgeΓ_linear K)

theorem edgeOn_linear (U) : (A.edgeOn U).Linear K := by
  exact ((A.scalarR K).Hp_linear.on U).comp (A.R.edgeΓOn_linear K U)

theorem evROn_linear (U) (z) : (A.evROn U z).Linear K :=
  fun r s => A.projR_smul _ r (s z)

end

theorem edge_project (a) : A.η.H.Γ (A.edge a) = A.R.edgeΓ a :=
  Γ.ext fun x => A.dr.Hη_Hp x _

theorem edge_η (a) : A.edge (A.η.Γ.H a) = A.edgeΓ a :=
  (A.qi_η.bijective.Γ).injective (by rw [edge_project, Map.edgeΓ])

theorem edgeOn_project (U a) :
    A.η.H.on U (A.edgeOn U a) = A.R.edgeΓOn U a :=
  Γ.ext fun z => A.dr.Hη_Hp z _

theorem edgeOn_η (U a) :
    A.edgeOn U ((A.η.on U).H a) = A.edgeΓOn U a := by
  rw [edgeOn,DG.Hom.comp_apply,Map.edge_on]
  exact Γ.ext fun z => A.dr.Hp_η z _

theorem edgeOn_res (U a) :
    A.edgeOn U ((A.R.res U).H a) = A.H.res U (A.edge a) := by
  rw [edgeOn,DG.Hom.comp_apply,edgeΓ_res]; rfl

theorem edgeOn_resOn {U V} (h : V ⊆ U) (a) :
    A.edgeOn V ((A.R.resOn h).H a) = A.H.resOn h (A.edgeOn U a) := by
  rw [edgeOn,DG.Hom.comp_apply,edgeΓ_resOn]; rfl

theorem evR_compare (U : Set X) (s) (z : U) :
    (A.restrict U).evR z (A.RCompare U s) = A.evROn U z s :=
  (A.toPull (.subtype U)).projR_R z _

theorem edge_compare_apply (U a z) :
    (A.restrict U).edge ((A.RCompare U).H a) z = A.edgeOn U a z := by
  obtain ⟨s,c,rfl⟩ := (A.RΓOn U).exists_cl a
  rw [DG.Hom.H_cl,edge_cl,edgeOn_cl]
  exact DG.cl_congr (A.evR_compare ..)

theorem edge_compare (U a) :
    (A.restrict U).edge ((A.RCompare U).H a) =
      (A.pullH (.subtype U)).Γ (A.edgeOn U a) :=
  Γ.ext (A.edge_compare_apply U a)

variable {A}

theorem Map.edge (u : A.Map f B i) (a) :
    B.edge (u.RΓ.H a) = u.H.Γ (A.edge a) := by
  rw [Sheaf.edge,DG.Hom.comp_apply,u.R.edgeΓ]
  exact Γ.ext fun y => u.Hp_RH y _

theorem Map.edgeOn (u : A.Map f B i) {U V} (h : Set.MapsTo f V U) (a) :
    B.edgeOn V ((u.RΓOn h).H a) = u.H.ΓOn h (A.edgeOn U a) := by
  rw [Sheaf.edgeOn,DG.Hom.comp_apply,u.R.edgeΓOn]
  exact Γ.ext fun y => u.Hp_RH y _

theorem Map.edge_on_R (u : A.Hom D i) (U a) :
    D.edgeOn U ((u.Ron U).H a) = u.H.on U (A.edgeOn U a) :=
  u.edgeOn (Set.mapsTo_id U) a

theorem GE.edge (h : A.GE i) : Function.Bijective (A.edge.slice i) := by
  have b := A.dr.Hp_bijective.Γ
  rw [DG.Hom.bijective_iff_slice] at b
  exact (b i).comp h.R.edgeΓ

theorem GE.edgeΓOn (h : A.GE i) (U : Set X) :
    Function.Bijective ((A.edgeΓOn U).slice i) := by
  have t : (A.unpullH (.subtype U)).Bijective := fun _ => Function.bijective_id
  exact ((DG.Hom.bijective_iff_slice _).mp t.Γ i).comp (h.pull (.subtype U)).edgeΓ

theorem GE.edgeOn (h : A.GE i) (U : Set X) :
    Function.Bijective ((A.edgeOn U).slice i) := by
  have t : (A.dr.Hp.pull (.subtype U)).Bijective := fun z => A.dr.Hp_bijective z
  have := ((DG.Hom.bijective_iff_slice _).mp t.Γ i).comp (h.R.edgeΓOn U)
  exact this

theorem GE.η_Hi (h : A.GE i) : Function.Bijective (A.η.Γ.Hi i) := by
  apply (h.edge.of_comp_iff' _).mp
  convert h.edgeΓ using 1
  exact funext fun _ => Subtype.ext (A.edge_η _)

theorem GE.ηon_Hi (h : A.GE i) (U : Set X) :
    Function.Bijective ((A.η.on U).Hi i) := by
  apply ((h.edgeOn U).of_comp_iff' _).mp
  convert h.edgeΓOn U using 1
  exact funext fun _ => Subtype.ext (A.edgeOn_η U _)

end Edge

section Local
variable {U : Set X}

/-- A section whose value at a point is a boundary restricts locally to
a boundary. -/
theorem local_boundary {s : A.ΓOn U} (z : U)
    (h : (A.stalk z).Boundary (s z)) :
    ∃ W : Set X, IsOpen W ∧ (z : X) ∈ W ∧
      (A.ΓOn (U ∩ W)).Boundary (A.resOn Set.inter_subset_left s) := by
  obtain ⟨a,e⟩ := h
  obtain ⟨V,o,m,t,rfl⟩ := A.realize_open a
  have g := eq_local (s := (A.ΓOn V).d t) (t := s) (hx := m) (kx := z.property) e
  obtain ⟨W,k,o',m'⟩ := mem_nhds_iff.mp (inter_mem (o.mem_nhds m) g)
  have l : U ∩ W ⊆ V := fun _ x => (k x.2).1
  exact ⟨W,o',m',A.resOn l t, Γ.ext fun x => (k x.property.2).2 _ _⟩

theorem edgeΓOn_local_zero (a : (A.ΓOn U).H) (z : U) :
    A.edgeΓOn U a z = 0 ↔
      ∃ W : Set X, IsOpen W ∧ (z : X) ∈ W ∧
        (A.resOn (show U ∩ W ⊆ U from Set.inter_subset_left)).H a = 0 := by
  constructor
  · obtain ⟨s,c,rfl⟩ := (A.ΓOn U).exists_cl a
    rw [edgeΓOn_cl,DG.cl_eq_zero]
    simp only [DG.Hom.H_cl,DG.cl_eq_zero]
    exact local_boundary z
  · rintro ⟨W,_,m,e⟩
    have f := A.edgeΓ_resOn (show U ∩ W ⊆ U from Set.inter_subset_left) a
    rw [e,map_zero] at f
    have := DFunLike.congr_fun f.symm ⟨z,z.property,m⟩
    exact this

theorem edgeOn_local_zero (a : (A.RΓOn U).H) (z : U) :
    A.edgeOn U a z = 0 ↔
      ∃ W : Set X, IsOpen W ∧ (z : X) ∈ W ∧
        (A.R.resOn (show U ∩ W ⊆ U from Set.inter_subset_left)).H a = 0 := by
  rw [← edgeΓOn_local_zero,← A.edgeOn_project]
  exact (map_eq_zero_iff (A.η.H z) (A.qi_η _).1).symm

theorem edgeΓ_local_zero (a : A.Γ.H) (x : X) :
    A.edgeΓ a x = 0 ↔ ∃ W, IsOpen W ∧ x ∈ W ∧ (A.res W).H a = 0 := by
  constructor
  · intro h
    have m := A.edgeΓ_res Set.univ a
    obtain ⟨W,o,k,e⟩ := (edgeΓOn_local_zero ((A.res Set.univ).H a) ⟨x,trivial⟩).mp (by
      rw [m]; exact h)
    have q : (A.res (Set.univ ∩ W)).H a = 0 := by
      rw [← DG.Hom.comp_apply, ← DG.Hom.H_comp] at e
      exact e
    rw [Set.univ_inter] at q
    exact ⟨W,o,k,q⟩
  · rintro ⟨W,_,k,e⟩
    have m := A.edgeΓ_res W a
    rw [e,map_zero] at m
    have := DFunLike.congr_fun m.symm ⟨x,k⟩
    exact this

theorem edge_local_zero (a : A.RΓ.H) (x : X) :
    A.edge a x = 0 ↔ ∃ W, IsOpen W ∧ x ∈ W ∧ (A.R.res W).H a = 0 := by
  rw [← edgeΓ_local_zero,← A.edge_project]
  exact (map_eq_zero_iff (A.η.H x) (A.qi_η _).1).symm

theorem realize_open_cycle (A : Sheaf X) {a} (c : (A.stalk x).Cycle a) :
    ∃ W, IsOpen W ∧ ∃ (m : x ∈ W) (s : A.ΓOn W),
      (A.ΓOn W).Cycle s ∧ s ⟨x,m⟩ = a := by
  obtain ⟨W,o,m,t,e⟩ := A.cycles.sheaf.realize_open (x:=x) ⟨a,c⟩
  exact ⟨W,o,m,A.cycles.ι.on W t,
    (Γ.cycle_iff _).mpr fun z => (t z).prop, congrArg Subtype.val e⟩

theorem edgeΓOn_realize (A : Sheaf X) (a : (A.stalk x).H) :
    ∃ W, IsOpen W ∧ ∃ m : x ∈ W, ∃ b, A.edgeΓOn W b ⟨x,m⟩ = a := by
  obtain ⟨a,c,rfl⟩ := (A.stalk x).exists_cl a
  obtain ⟨W,o,m,s,d,rfl⟩ := A.realize_open_cycle c
  exact ⟨W,o,m,_,A.edgeΓOn_cl s d _⟩

theorem edgeOn_realize (A : Sheaf X) (a : (A.stalk x).H) :
    ∃ W, IsOpen W ∧ ∃ m : x ∈ W, ∃ b, A.edgeOn W b ⟨x,m⟩ = a := by
  obtain ⟨W,o,m,b,rfl⟩ := A.edgeΓOn_realize a
  exact ⟨W,o,m,(A.η.on W).H b, by rw [edgeOn_η]⟩

end Local

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
