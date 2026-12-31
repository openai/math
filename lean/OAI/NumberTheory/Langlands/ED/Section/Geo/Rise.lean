module

public import OAI.NumberTheory.Langlands.ED.Section.Geo.Azimuth
public import OAI.NumberTheory.Langlands.ED.Pairing

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Section.Geo

open scoped Ac
open AG _root_.CategoryTheory LineData Division Division.Laws

variable [Curve] {d e : Type} [Fintype d] [Fintype e] [IsScheme (TE d)] [IsScheme (TE e)]
variable {R : Ac} {T : Target R}

lemma skyPull_clear (f : TE e ⟶ TE d) : ClearSky (skyPull f) where
  bundle h := QC.IsBundle.pull h f
  short h := h.pull f
  linear X a := by
    change (QC.pull f).map (a • 𝟙 (q X)) = a • 𝟙 ((QC.pull f).obj (q X))
    rw [Functor.map_smul,(QC.pull f).map_id]

variable (L : Matrix d e GaussRat)

/-- Row substitution on the QC assignment (precomposition with pullback). -/
def rise (F : Assignment e R) : Assignment d R :=
  (skyPull_clear (TE.change L)).compose F

lemma Elliptic.rise {F : Assignment e R} (h : Elliptic T F) :
    Elliptic T (rise L F) :=
  h.compose _

variable [OriginData] [LineData] [Division] [Realize]

lemma rise_compares (F : Assignment e R) :
    Compares Set.univ (lines (rise L F)) Set.univ (lines F) L := by
  let K := skyPull (TE.change L)
  have k : ClearSky K := skyPull_clear _
  let i (W) : IsoA (K (line W)) (line (W.pull L)) := iso (pullIso L W)
  let z (W) := F.iso (k.bundle (vb_line W)) (vb_line _) (i W)
  refine ⟨fun _ _ => Set.mem_univ _, ?_⟩
  refine Diagram.Natural.isoOn (u := fun W => (z W).hom) ?_ (fun _ _ => (z _).hom_isIso)
  intro W V _ _ g
  change F.map (K.map (line.map g)) ≫ₐ F.map (i V).hom =
    F.map (i W).hom ≫ₐ F.map (line.map (Division.pull L g))
  rw [← F.seq (k.bundle (vb_line W)) (k.bundle (vb_line V)) (vb_line _),
    ← F.seq (k.bundle (vb_line W)) (vb_line _) (vb_line _)]
  have h := congrArg (fun t => (pullIso L W).hom ≫ t) (realize_pull L g)
  rw [Iso.hom_inv_id_assoc] at h
  exact congrArg F.map h.symm

open ArithmeticIntersections

lemma rise_horizontal [PencilExtension.{0}] {S : Arith} {s : Scalar S} (v : s.Valid)
    {F : Assignment e S.B} (h : s.Horizontal (lines F)) :
    s.Horizontal (lines (rise L F)) := by
  have a := h.subst v L
  have i := (rise_compares L F).iso.symm
  refine ⟨a.pencil.iso v.effective i, ?_⟩
  exact (brank_iso (i.app (Set.mem_univ 0)).some) ▸ a.pos

end OAI.NumberTheory.Langlands.ED.Section.Geo
