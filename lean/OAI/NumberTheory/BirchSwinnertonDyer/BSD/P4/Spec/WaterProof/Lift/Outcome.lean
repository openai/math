module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof.Recovery
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof.Evaluates
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.Disk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Subharmonic.API

/-!
# Results on a lift
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof

open _root_.CategoryTheory CategoryTheory Limits Filter BSDSpec Laurent Topology
open scoped ENNReal
open Ports

open Ports.Disk Exact P3 P3.Vol ArcCat TopologicalSpace MeasureTheory

variable {S : Probe.{0}} [S.Saturated] {B : S.Stone} {q : B.Privacy}
  {F : Family (canvas q)} (L : Lift F)

namespace Lift

lemma u_eq : F.rows.u = P3.PV.u L.pair := by
  funext j z
  erw [Rows.u, P3.PV.u]
  exact congrArg P3.Det.D ((L.p j).eval z).symm

lemma Φ_eq : F.rows.Φ = P3.PV.Φ L.pair := by
  funext z
  rw [Rows.Φ, L.u_eq]
  rfl

lemma absSum_eq : F.rows.absSum = P3.PV.absSum L.pair := by
  funext z
  rw [Rows.absSum, L.u_eq]
  rfl

lemma stable (h : Hyp F) (hb : P3.PV.Bounds L.pair) : Stable F where
  priceable := priceable q h.growth
  subharmonic j := by rw [L.u_eq]; exact subharmonic_iff.mpr (hb.subharmonic j)
  summability := by
    obtain ⟨g,hg,hne,hp⟩ := hb.polar
    rw [L.absSum_eq]
    exact ⟨g,subharmonic_iff.mpr hg,hg.ae_ne_bot hne,fun z hz => (hp z hz).1⟩
  measurable := by
    have hm : Measurable EReal.abs := by
      have e : EReal.abs = fun x => if x = ⊤ ∨ x = ⊥ then ⊤ else ENNReal.ofReal |x.toReal| := by
        funext x
        cases x <;> simp [EReal.abs_def]
      rw [e]
      exact Measurable.ite ((measurableSet_singleton _).union (measurableSet_singleton _))
        measurable_const (by fun_prop)
    rw [L.absSum_eq]
    exact Measurable.tsum fun j => hm.comp (hb.subharmonic j).usc.measurable
  growth := by
    obtain ⟨p,hp⟩ := hb.growth
    obtain ⟨n,hn⟩ := p.power
    rw [L.absSum_eq]
    exact ⟨n, fun r hr => (hp r hr).trans (ENNReal.ofReal_le_ofReal (hn r hr))⟩
  sharp := by rw [L.absSum_eq]; exact hb.decay

private abbrev kit {C : Type 1} [LargeCategory C] [Abelian C]
    (K : Paired.Pair C ℤ) : Kit K.R where
  a := K.blocks.a
  b := K.blocks.b
  c := K.blocks.c
  p := K.blocks.p
  chain := K.complex
  chart := (readingB (promoteB K) (𝟭 C)).chart
  block := (readingB (promoteB K) (𝟭 C)).block

variable (i : Disk.Index) (d : Closed) {U : Opens ℂ} {g : ℂ → ℂ} {v : ℝ}

private lemma euler (q : B.Privacy) (K : Paired.Pair (ArcCat U S) ℤ)
    (hd : (disc d).set ⊆ U)
    (h : P3.PV.χ K (prec i) (disc d) hd v) :
    Euler (lens q i)
      (kit (K.map (P3.PV.sheaf (prec i) (disc d) hd))).chain v := by
  simp only [Euler, lengths, len_eq]
  exact h

abbrev MassOf (hb : P3.PV.Regularity L.pair) := mass hb.curvature

lemma curve (hb : P3.PV.Regularity L.pair) : Curvature F.rows.Φ (L.MassOf hb) := by
  rw [L.Φ_eq]; exact curvature hb.curvature

lemma plain (hb : P3.PV.Regularity L.pair) :
    Plain F (water q i) d ((L.MassOf hb).val d.set) :=
  ⟨kit (L.pair.map (O i d)),
    euler i d q _ _ (hb.toAdmissible.length _ _),
    fun p j =>
      ⟨acts q i p _ (L.a j).expands, acts q i p _ (L.b j).expands,
        acts q i p _ (L.c j).expands, acts q i p _ (L.p j).expands⟩⟩

lemma pulled (hg : Substitution d U g)
    (h : P3.PV.χ (L.pair.map (ArcCat.pull hg.hol)) (prec i) (disc d) hg.contains v) :
    Pulled F (water q i) d U g v :=
  ⟨kit ((L.pair.map (ArcCat.pull hg.hol)).map (P3.PV.sheaf (prec i) (disc d) hg.contains)),
    euler i d q _ _ h, fun p hp j =>
      ⟨acts_after q i hg.contains hg.hol p hp _ (L.a j).expands,
        acts_after q i hg.contains hg.hol p hp _ (L.b j).expands,
        acts_after q i hg.contains hg.hol p hp _ (L.c j).expands,
        acts_after q i hg.contains hg.hol p hp _ (L.p j).expands⟩⟩

end Lift

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof
