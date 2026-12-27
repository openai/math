module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Range
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.DepthCat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Face
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Exposure.Exposure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Refresh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Comparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Expansion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Local

/-!
# The comparison through cohomology

Assembly:
1. `formal_qi`: completion at formal depth, actual comparison map on faces.
2. `with_comparison`: apply face calculation at formal depth and transport
   the answer back and through the recurrence.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
noncomputable section

open _root_.CategoryTheory CategoryTheory Limits P3.Paired P4.Rope Depth

variable {ι : Type} [DecidableEq ι] {k : Schedule ι} {P : Config}
variable {C O : Type*} [Category* C] [Preadditive C]
    [∀ a b : C, TopologicalSpace (a ⟶ b)]
variable {D : Type*} [Category* D] [Abelian D]
namespace PipeProof

open SharedCat

variable [HasLimitsOfSize.{0,0} D]

section Cube
variable {X Y Z : Sys P D} {l : X.Laws} {l' : Y.Laws} {l'' : Z.Laws}
    (A : Expansion l) (B : Expansion l') (C' : Expansion l'')

public abbrev across (f : X ⟶ Y) : A.complex ⟶ B.complex :=
  (cube ℕ).cochainMap (A.morph B f.slice)

private lemma across_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    across A C' (f ≫ g) = across A B f ≫ across B C' g := by
  unfold across
  change (cube ℕ).cochainMap (A.morph C' (f.slice ≫ g.slice)) = _
  rw [A.morph_comp B]
  exact (cube ℕ).cochainFunctor.map_comp _ _

private lemma walk (f : X ⟶ Y) {x : (program P).Raw X} {y : (program P).Raw Y}
    (g : X.Split) (g' : Y.Split)
    (qi : QuasiIso (Assemble (x.arrow y f))) : QuasiIso (across A B f) := by
  have a := (program_correct A (A.epic_of_split g)).prediction x.realizes (std _)
  have b := (program_correct B (B.epic_of_split g')).prediction y.realizes (std _)
  have eq : across A B f ≫ b.projection = a.projection ≫ Assemble (x.arrow y f) :=
    (a.naturality b _ (x.inter y f)).symm
  rw [← quasiIso_iff_comp_right _ b.projection,eq]
  infer_instance
end Cube

section Answer
variable {L : Ledger k D} {t : Track k} (p : Page L)
    (m : Mono (𝟙 _ - p.rot (Desk.reference k) 1))
    {E : Type*} [Category* E] [Preadditive E]
    {K : Sys P E} {l : K.Laws} (g : K.Split)
    {F : E ⥤ D} [F.Additive]
    {lens : Exposure L t (l.toLaws.system ⋙ F)}
    {s : PrefixSystem E} (mark : lens.Marked s)
include m g mark

lemma with_comparison {A : Expansion (l.map F)} {B : Expansion (l.map (s.completion F))}
    (y : (program P).Raw (K.map F))
    (qi : QuasiIso (across A B (Sys.compare _ K _ (s.comparison F)))) :
    ∃ j : Answer (𝟙 _ - p.rot (Desk.reference k) 1) (Curve y.pair),
      ∀ (α : L.Operator) (f : K ⟶ K), p.Compatible α →
        lens.Compatible α
          (Functor.whiskerRight (f.slice.toNat l.toLaws l.toLaws) F) →
        j.Compatible (α.seat (Desk.reference k)) (onCurve (y.arrow y (f.map F))) := by
  obtain ⟨v,a⟩ := Exposure.view mark B (l.map (s.completion F)).toLaws.subdivision
  obtain ⟨h,b⟩ := faceAnswer p v m
  have q := (program_correct A (A.epic_of_split (g.map F))).prediction y.realizes (std _)
  let w := across A B (Sys.compare _ K _ (s.comparison F))
  refine ⟨(h.transport (Transport.qi w).symm).transport (Transport.qi q.projection),
    fun α f u r => ?_⟩
  have c : h.Compatible (α.seat (Desk.reference k))
      (onH (across B B (f.map (s.completion F)))) :=
    b α _ u (a α (f.slice.toNat l.toLaws l.toLaws) r)
  refine (c.transport (l' := onH (across A A (f.map F))) ?_).transport
    (Transport.qi_comm q.projection (q.naturality q _ (y.inter y (f.map F))).symm)
  refine (Transport.qi_comm w ?_).symm
  dsimp only [w]
  rw [← across_comp,← across_comp]
  exact congrArg (across A B) (Sys.hom_ext (fun t => (s.comparison F).naturality (f.app t)))
end Answer

universe w
variable [IsTopCat C]
variable {R : Type} [AddCommMonoid R] [SemilatticeSup R] [Subsingleton R]
    {S : WSys.{w} C R} [S.Law]

/-- Passing to formal depth, on formal face complexes. -/
public theorem formal_qi {X : Sys P (RF S)} {l : X.Laws}
    (g : X.Split) (e : Pushes X) (J : RF S ⥤ D) [J.Additive]
    (A : Expansion (l.map J)) (B : Expansion (l.map ((scan S).completion J))) :
    QuasiIso (across A B (Sys.compare _ X _ ((scan S).comparison J))) := by
  obtain ⟨x,hx⟩ := exists_firm_raw X e (program_sound l g)
  refine walk A B _ (x := x.map J) (y := x.map _) (g.map _) (g.map _) ?_
  rw [← x.compare]
  exact quasiIso_scan J e (program_quality P) hx x.realizes

variable {K : Sys P (DCat S)} {L : Ledger k (DCat S)} {t : Track k}

public theorem responds (s : Source K L t) (p : Page L)
    (F : DCat S ⥤ D) [F.Additive] : s.Responds p F := by
  intro m c
  -- Lift the kernel system to row-finite propagators.
  have h := s.renewable.pushes
  have cut (a u) := (Push.of_nondec (s.renewable.cut a u)).rowFinite (h.nonneg a)
  let X : Sys P (RF S) := h.lift cut
  have l : X.Laws := h.lift_laws cut s.renewable.laws
  have g : X.Split := h.lift_split cut (fun {_ b} e =>
    let ⟨f,q,r⟩ := s.renewable.split e
    ⟨f,(Push.of_nondec q).rowFinite (h.nonneg b),r⟩)
  have e : Pushes X := h.lift_pushes cut
  let J : RF S ⥤ D := S.dmat.rfForget ⋙ F
  have : J.Additive := ⟨fun {_ _ f g} =>
    F.map_add (f:=S.dmat.rfForget.map f) (g:=S.dmat.rfForget.map g)⟩
  -- The lens now marks completion prefixes.
  let y : Exposure (L.map F) t (l.toLaws.system ⋙ J) := s.lens.map F
  have mark : y.Marked (scan S) := by
    intro a n
    have eq : s.lens.mark a n = S.dmat.rfForget.map ((scan S).p (X.obj a) n) :=
      MatSystem.hom_ext (s.prefix_eq a n)
    exact (s.lens.mark_map F a n).trans (congrArg F.map eq)
  -- Use the completion quasi-isomorphism.
  obtain ⟨j,q⟩ := with_comparison (l:=l) (p.map F) m g mark c
    (formal_qi (l:=l) g e J (.chosen _) (.chosen _))
  refine ⟨j,fun α f pv sv => ?_⟩
  let z : X ⟶ X := h.liftEnd cut f (fun i =>
    (Push.of_nondec (sv.respectful i)).rowFinite (h.nonneg i))
  refine q (α.map F) z (pv.map F) ?_
  intro i n
  simpa only [F.map_comp] using! congrArg F.map (sv.read i n)

end PipeProof

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
