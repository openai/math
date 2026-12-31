module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Pads
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pickup

/-!
# Univariate pickup at lab speed
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

open LatticeModifications Filter Topology
open Supply Emission

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {R : RGov g K L} {G : GGov g L} {s : Stage g.d.N}

variable {q p : Donor K} {I J : Type} {U : UFrame I} {V : UFrame J}
variable {G₀ : GGov g L}


variable [StandardLaw] {D : Depot L}

private abbrev subF (U : UFrame I) := mainU.bind fun _ => U

private def manifest (U : UFrame I) : Manifest (labF U) (subF U) where
  flat := ⟨fun x => ⟨x.1.1, x.1.2, x.2⟩, fun _ h => h⟩
  bij := by
    let f (x : Lab I) : Σ (_ : Σ _ : MainIdx, I), MainIdx :=
      ⟨⟨x.1,x.2.1⟩,x.2.2⟩
    exact ⟨fun _ _ e => congrArg f e, fun x => ⟨f x, rfl⟩⟩
  row := fun x => ⟨x.1,x.2.1⟩
  read _ _ := rfl

omit [Serre.Available] in
private lemma main (U : UFrame I) : (manifest U).Main (labTempo U) :=
  .of_forall fun i => (labTempo_reads U i.1).comp (cupTempo_reads U i.2)


namespace Wave

def unary (w : Wave g s q p I) (U : UFrame I) (b : Spark g) :=
  (b.spin U w.x.lag).toRamp

variable {S : Finset Nat.Primes}
  {u : Traffic R G s}
  {w : Wave g s q p I} {b : Spark g}
  {Q : Service g.setup L p.p} {r : Q.RHitch R} {h : Q.GHitch K G s} {a : Q.film.Tariff D}
  {i : G.Pad mainU} {j : R.Pad (labF U)}

lemma pickup_lab (hc : Service.Pickup S u p Q r h a)
    (hp : p.p ∉ S) (hw : w.OK U) (hb : b.Short) (c : MainIdx → Multiplier)
    (hi : G.GApt (b.ramp _) i)
    (hj : R.RApt (.long w.lab.one) (w.lab.unary (labF U) b) j)
    (e : i.tempo = mainTempo) (f : j.tempo = labTempo U) :
    (D.dispatch (w.labShift U u)
      (R.rPatch (.long w.lab.one) (w.lab.unary (labF U) b))
      b.face b.face i j).pull
      (Q.toll r a (c ∘ (labBranch U).base) b.face (w.lab.unary (labF U) b) w.lab.y.visit j) =
    (Q.tips p h a).read c b i := by
  let r' : (subF U).Reindex U := ⟨Sigma.snd, fun _ he =>
    (UFrame.eventually_bind mainU).mpr (.of_forall fun _ => he)⟩
  let z := w.map r'
  have hz : z.OK (subF U) := hw.map r'
  have ci : (subF U).CI := by
    let := main_ci
    unfold subF; infer_instance
  have m : (manifest U).Main j.tempo := f.symm ▸ main U
  have le : i.tempo.roll (labBranch U) ≤ j.tempo := by rw [e, f]; exact roll_le_lab U
  exact hc (labBranch U) (manifest U) z.y z.x z.v c b i j ci
    ⟨Sigma.fst, fun _ _ => rfl⟩ rfl hz.right hz.left
    (hw.lab.soars hp) hw.lab.fresh_y hb (hw.lab.sked.twine_one b) hi hj le m

end Wave
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
