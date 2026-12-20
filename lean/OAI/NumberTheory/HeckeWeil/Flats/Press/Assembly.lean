module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Bench

/-! Generating scoring jobs.

Public circuit: use batch lookups on incident arcs; tabulate arbitrary conversion from
panels to job fields and port names.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit

namespace Index

variable {c : Scale} {f : Format c} (k : Index f)

@[wire_rule] lemma outer_gates : Gates (@outer c) (c.h ^ 8) := by
  unfold outer Fin.castAdd; wire; oom

@[wire_rule] lemma panel_gates : Gates (panel (f := f)) (toll c ⌜10000000⌝) := by
  change Gates (fun a : f.Front =>
    let n := batch (chunks a) (fun r : f.B × f.Side => arc a r.1 r.2)
    fun v => (⟨fun p => (origin a v p).2, fun j => (socket a v j).map Prod.snd,
      fun p => n (v, p)⟩ : Panel f)) _
  simp -zeta only [Circuit.option_map]; wire; oom

@[wire_rule] lemma sources_gates : Gates k.sources (toll c ⌜20000000⌝) := by
  change Gates (fun a : f.Front =>
    let where_ := batch (fun v => k.p.loc v) (fun r : f.B × f.Side => (arc a r.1 r.2).1)
    let plugs := batch (addr a) (fun r : f.B × f.Side => arc a r.1 r.2)
    fun v => concat (fun _ : Unit => inner (k.s.p.loc v))
      (concat (fun p => inner (where_ (v, p)))
        (concat (fun j => outer (input a v j))
          (fun r : f.Side × Part c => inner (plugs (v, r.1) r.2))))) _
  wire; oom

@[wire_rule] lemma job_gates (key) :
    Gates (k.job key) (toll c ⌜30000000⌝) := by
  let e := Finite.equivFin f.Name
  let admin := fun w : Panel f =>
    (w.ports.size, key w, fun i => e (w.ports.name i))
  refine Gates.congr (f := fun a =>
    let orders := tabulate c admin (panel a)
    let src := k.sources a
    fun v =>
      let table := fun j => src v (e.symm j)
      (⟨(orders v).1, (orders v).2.1, fun i => table ((orders v).2.2 i)⟩ : c.Job)) ?_ ?_
  · wire; oom
  · intro a; funext v
    simp [tabulate, admin, job, Ports.job, Function.comp_def]

end OAI.NumberTheory.HeckeWeil.Flats.Press.Index
