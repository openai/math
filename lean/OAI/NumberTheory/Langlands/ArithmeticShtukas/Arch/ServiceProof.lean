module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Service
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.BareTriple
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneTender
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open DG LatticeModifications Emission PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Lab
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I : Type} {S : Theme I} {U : UFrame I}
  {x : Years K S} {c : Seal.Mode} {p : x.Buttons}
  {s : ℕ → ℕ} {F : Face} {m : S.Records}

private abbrev noteEdge (U : UFrame I) (F : Face) (m : S.Records) (a : Note x) :
    (x.lot U F m).grove.edge (vertex x U F m).1 (vertex x U F m).1 :=
  stroke x U F m a.voice (a.close U)

variable [CastLaw] [CanvasLaw] [DayLaw]

private theorem plants (h : x.Grown U p s F m) (c : Seal.Mode) :
    (x.lot U F m).grove.Plants (((x.scene U F m).gen c).row 0) := by
  obtain ⟨_,h⟩ := h
  exact h.polished.toProduction.plants c 0

private theorem note_clone {n r} (h : x.Incl U p s F m n r)
    (peg : InclPeg x U c F m n) (a : Note x) :
    ((bareDepot K c).incl U x F m n).h.map (chant x U c F m a) ≫ peg.iso.hom =
      peg.iso.hom ≫ chant x U c F n a := by
  refine (peg.shape.hom.naturality
    (((x.lot U F m).take F.plainHead.eff).map
      (strokeEdge x U F m a.voice (a.close U)))).trans ?_
  refine congrArg (peg.iso.hom ≫ ·) ?_
  refine (plants h.tgt c).same (peg.incl.graph.map (noteEdge U F m a)) (noteEdge U F n a) ?_
  refine Eventually.mono peg.incl.covers (fun i hi => ?_)
  let A := ((x.lot U F m).grain (one I K)).atom i
  exact (Car.Twin.ofEq (x i).bench.A (x := A) (y := A) hi rfl (a.voice i)).clone_eq

private theorem note_sum (h : x.Grown U p s F m)
    {a b d : Note x} (eq : ∀ i, d.voice i = a.voice i + b.voice i) :
    chant x U c F m d = chant x U c F m a + chant x U c F m b := by
  let f : Bool → Note x := fun b' => cond b' a b
  have same : (noteEdge U F m d).shoot.Same U (∑ i, (noteEdge U F m (f i)).shoot) := by
    apply Eventually.of_forall
    intro i
    rw [Fintype.sum_bool,Shoot.val_add]
    let A := ((x.lot U F m).grain (one I K)).atom i
    let g := Ent.ofEq ((x.lot U F m).M.R i) (x i).bench.A (x := A) (y := A) rfl
    change g (d.voice i) = g (a.voice i) + g (b.voice i)
    unfold g Ent.ofEq
    erw [eq,Car.pure_add,Car.regrade_add]
  have add := (plants h c).sums _ (noteEdge U F m d) same
  rw [Fintype.sum_bool] at add
  exact add

private theorem note_seq (h : x.Grown U p s F m)
    {a b d : Note x} (eq : ∀ i, d.voice i = a.voice i ≫ₐ b.voice i) :
    chant x U c F m d = chant x U c F m a ≫ chant x U c F m b := by
  refine (plants h c).seq (noteEdge U F m a) (noteEdge U F m b) (noteEdge U F m d) ?_
  apply Shoot.ext
  intro i
  let A := ((x.lot U F m).grain (one I K)).atom i
  let g := Ent.ofEq ((x.lot U F m).M.R i) (x i).bench.A (x := A) (y := A) rfl
  change g (d.voice i) = Ent.seq (g (a.voice i)) (g (b.voice i))
  unfold g
  erw [eq,Ent.ofEq_seq]
  rfl

variable [BareLaw] [HallLaw] [BookLaw] [SealLaw]

private theorem serves (h : x.Grown U p s F m) : Service x U c p s F m where
  unit := (plants h c).id (noteEdge U F m (Rest x)) rfl
  sum := note_sum h
  seq := note_seq h
  change := note_clone
  air ha := ⟨(ha.emits c).admits, (ha.emits c).carries.some⟩
  chain h hx hy hz x y z := by
    obtain ⟨e,h⟩ := h.triple hx hy hz x.carry y.carry z.carry
    exact ⟨e,h _⟩
  sample h := by
    obtain ⟨p,e,w⟩ := ((BareLaw.valid K c).sampled h).issues
    exact ⟨p,fun i => (e i).some,w.some⟩
  incl h := ⟨(h.admission c).includes,(h.admission c).gen.some⟩

omit [Serre.Available] in
theorem serviceAPI : ServiceAPI where
  works _ := serves

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

