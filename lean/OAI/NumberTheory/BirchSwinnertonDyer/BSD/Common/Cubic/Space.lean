module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Point
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Space
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Properties
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Section.ZeroLocus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineEval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent

/-!
# The projective cubic
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic

open AlgebraicGeometry CategoryTheory

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable (W : WeierstrassCurve R)

private abbrev L (R : Type) [CommRing R] := PS.hyperplane R (Fin 3)

private def mono3 (R : Type) [CommRing R] (i j k : Fin 3) : ((L R)^3).Section :=
  let a := (PS.coord R i).pow 1
  let b := (PS.coord R j).pow 1
  let c := (PS.coord R k).pow 1
  (a.gmul' b (d := 2) rfl).gmul' c rfl

private theorem mono3_read {f : R →+* S} (u : (L R).Total f) (i j k : Fin 3) :
    u.read (mono3 R i j k) =
      u.coord (PS.coord R i) * u.coord (PS.coord R j) * u.coord (PS.coord R k) := by
  simp [mono3, L]

private def eqn : ((L R)^3).Section :=
  let m := mono3 R
  m 1 1 2 + W.a₁ • m 0 1 2 + W.a₃ • m 1 2 2 -
    (m 0 0 0 + W.a₂ • m 0 0 2 + W.a₄ • m 0 2 2 + W.a₆ • m 2 2 2)

private theorem eqn_app_coord (f : R →+* S)
    (p : PS.Point (Fin 3) S) (v : Fin 3 → S) (h : p.Coords v) :
    (eqn W).app (f := f) p = 0 ↔ (W.map f).toProjective.Equation v := by
  let u : (L R).Total f := ⟨p,h.frame⟩
  have i (i) : u.coord (PS.coord R i) = v i := h.frame_coord i
  refine (map_eq_zero_iff _ (u.pow 3).frame.coord.injective).symm.trans ?_
  change u.read (eqn W) = 0 ↔ _
  simp only [eqn, map_sub, map_add, LineBundle.Total.read_smul, mono3_read, i]
  rw [WeierstrassCurve.Projective.equation_iff]
  simp only [WeierstrassCurve.toProjective, WeierstrassCurve.map]
  ring_nf

private def zeroPt (f : R →+* S) (p : Point (W.map f)) :
    (eqn W).zeroLocus.pt f := by
  refine ⟨p.proj, ?_⟩
  refine ((eqn W).of_hom_eq_zero (x := p.proj) (y := p.proj) ?_).2
  apply Sch.pt_ext_local
  intro T _ _ i
  rw [← Sch.NatHom.naturality, ← Sch.NatHom.naturality]
  apply LineBundle.Section.zero_hom_eq
  obtain ⟨j,h⟩ := (p.proj.map i).exists_inChart
  exact (eqn_app_coord W (i.comp f) _ _ h.coords).mpr (p.valid i h.coords)

private theorem zeroBij (f : R →+* S) : Function.Bijective (zeroPt W f) := by
  constructor
  · intro p p' h
    exact Point.ext (congrArg Subtype.val h)
  · rintro ⟨p,h⟩
    refine ⟨⟨p, ?_⟩,rfl⟩
    intro T _ i v e
    exact (eqn_app_coord W (i.comp f) _ _ e).mp ((eqn W).zero_map h i rfl)

/-! ## Space and embedding -/

@[expose] public section

theorem map_triangle {f : R →+* S} {g : R →+* T} {i : S →+* T}
    (h : i.comp f = g) : (W.map f).map i = W.map g :=
  congrArg (fun k => W.map k) h

theorem reprSpace : Nonempty (SchemeModel
    (fun {S} _ (f : R →+* S) => Point (W.map f))
    (fun i h x => x.map i (map_triangle W h))) :=
  SchemeModel.of_bijective (eqn W).zeroLocus (zeroPt W) (fun _ _ _ => rfl) (zeroBij W)

/-- Projective Weierstrass cubic. -/
@[instance_reducible] def space : Sch R where
  pt f := Point (W.map f)
  map i h x := x.map i (map_triangle W h)
  representable := reprSpace W

def embed : space W ⟶ PS R (Fin 3) where
  app _ p := p.proj
  naturality _ _ _ := rfl

instance : IsClosedImmersion (embed W).scheme.left := by
  let j : space W ⟶ (eqn W).zeroLocus := ⟨zeroPt W, fun _ _ _ => rfl⟩
  have hj := (Sch.isIso_scheme_iff j).mpr ((Sch.isIso_iff_app _).mpr (zeroBij W))
  change IsClosedImmersion (j ≫ (eqn W).zeroι).scheme.left
  rw [Sch.scheme_comp, Over.comp_left]
  infer_instance

instance : IsProper (space W).scheme.hom := by
  rw [← Over.w (embed W).scheme]
  infer_instance

theorem space_bc (f : R →+* S) : (space W).bc f = space (W.map f) := rfl

/-- Package for simultaneous group structure, used internally.
Structure across all rings to have definitional base-change. -/
structure Law where
  group {A : Type} [CommRing A] (V : WeierstrassCurve A) [V.IsElliptic] :
    AddCommGroup (Point V)
  zero {A : Type} [CommRing A] (V : WeierstrassCurve A) [V.IsElliptic] :
    letI := group V; (0 : Point V) = .origin V
  map_add {A B : Type} [CommRing A] [CommRing B]
      (V : WeierstrassCurve A) [V.IsElliptic] (p r : Point V) (i : A →+* B) :
    letI := group V; letI := group (V.map i)
    (p + r).map i rfl = p.map i rfl + r.map i rfl
  interp_add {K : Type} [Field K] [DecidableEq K]
      (V : WeierstrassCurve K) [V.IsElliptic] (p r : V.toAffine.Point) :
    letI := group V
    Point.interp (p+r) = Point.interp p + Point.interp r

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic
