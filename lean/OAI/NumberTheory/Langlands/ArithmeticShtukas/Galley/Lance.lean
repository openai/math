module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.LanceLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Aye
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Literal

/-!
# Comparing via the literal resize arrow on cells
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

set_option backward.isDefEq.lazyProjDelta false

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {x : Brine K S U} {T : Theme I}

variable [Db.Law] [PrismLaw] [PricingAPI] [InkLaw] [SealLaw]

theorem Winch.Tight.eq_boost [S.Pulls] [U.CI] {z : Bow x} {F : Face}
    {L N : Layout S} {A : Dock z F L} {D : Dock z F N}
    {k : Wind L N} (t : (Winch.boost k).Tight A D)
    {f : A.D ⟶ D.D} {r : ℝ} (run : A.Runs D.price r f)
    (i : ∀ v X, f.h.obj (A.cell v X) ≅ D.cell (v.enlarge k.roles) X)
    (n : ∀ {v u X Y} (e : z.Arrow F L ⟨v,X⟩ ⟨u,Y⟩),
      f.h.map (A.send e) ≫ (i u Y).hom = (i v X).hom ≫ D.send (k.drift e)) :
    DMap.mk ((Winch.boost k).send A D) = f := by
  have h : A.Runs D.price r (DMap.mk f.rep) := by rwa [DMap.mk_rep]
  obtain ⟨j,-⟩ := t.compare zero_lt_one h i n
  exact (DMap.mk_eq.mpr ⟨j.symm⟩).trans (DMap.mk_rep _)

variable [EnlargeLaw] [ShrinkLaw] [DayLaw]

omit [Serre.Available] in
theorem lance : LanceLaw where
  works p m F c L N := {
    up := by
      intro b s e ro ho t
      have h := e.points c
      unfold Years.Enlarges.recast Hedge.Includes.seeds at h
      rw [Hedge.Includes.graph_literal] at h
      obtain ⟨i⟩ := h.gen
      refine t.eq_boost (fun _ hz => h.toPassport.shows
          (e.src.choose_spec.lights c).staffed.bench
          (e.tgt.choose_spec.lights c).staffed.bench hz (.self hz))
        (fun v X => Graph.Rep.isoAt i ((p.bow m).name F L ⟨v, X⟩)) ?_
      intro v u X Y g
      exact i.hom.naturality ((p.bow m).write F L g)
    down := by
      intro b s ν e ro ho t
      have h := (e.valid c).points
      obtain ⟨i⟩ := h.gen
      refine t.eq_boost (fun _ hz => h.toPassport.shows
          (e.large.choose_spec.lights c).staffed.bench
          (e.small.choose_spec.lights c).staffed.bench hz (.self hz))
        (fun v X => Graph.Rep.isoAt i ((p.bow m).name F N ⟨v, X⟩)) ?_
      intro v u X Y g
      exact i.hom.naturality ((p.bow m).write F N g)
    across := by
      intro b s ν R u d ro ho t
      have q := (d.valid c).points
      have h := ((u.points c).post q.toPassport).of_iso
        (Graph.Rep.isoPre q.gen.some ((u.toGrowth.includes F m).seeds F.plainHead.eff))
      unfold Hedge.Includes.seeds at h
      rw [Hedge.Includes.graph_literal] at h
      obtain ⟨i⟩ := h.gen
      refine t.eq_boost (fun _ hz => h.toPassport.shows
          (u.src.choose_spec.lights c).staffed.bench
          (d.small.choose_spec.lights c).staffed.bench hz (.self hz))
        (fun v X => Graph.Rep.isoAt i ((p.bow m).name F L ⟨v, X⟩)) ?_
      intro v u X Y g
      exact i.hom.naturality ((p.bow m).write F L g) }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
