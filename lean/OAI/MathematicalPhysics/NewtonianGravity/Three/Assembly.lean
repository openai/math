module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Encounter
public import OAI.MathematicalPhysics.NewtonianGravity.Three.PathSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Spec
import OAI.MathematicalPhysics.NewtonianGravity.Three.JobNC

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Filter

public section

/-- Strengthening: fine control on the installations (in isolation), including
simultaneous depth choice. -/
@[expose] def FullEncounterTheorem : Prop :=
  ∃ radix : ℕ → ℕ, Tendsto radix atTop atTop ∧
  ∀ D : Dim, ∀ᶠ k in hierarchy, ∃ V : Virtual D, VirtualFor k V ∧
    ∀ᶠ j in atTop, ∀ (S : Setup D) speeds,
      IsCompact speeds → speeds ⊆ Set.Ioi 0 → ∀ ε, 0 < ε →
        ∃ t : Installation D, t.Spec S k speeds V ∧
          t.toTerminalSite.Certified k (radix j) ε

theorem FullEncounterTheorem.encounter (h : FullEncounterTheorem) : EncounterTheorem := by
  obtain ⟨_, _, h⟩ := h
  intro D
  filter_upwards [h D] with k hk
  obtain ⟨V, hV, h⟩ := hk
  obtain ⟨_, hj⟩ := h.exists
  refine ⟨V, hV, fun S speeds compact pos => ?_⟩
  obtain ⟨t, ht, _⟩ := hj S speeds compact pos 1 zero_lt_one
  exact ⟨t, ht⟩

namespace Assembly

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} {S : Setup D} {k : Knobs}
  {l : Lab E}

/-- Compile both lanes onto the engine. -/
private theorem compile
    (hE : E.Spec)
    (tick : CE.Tick.Compiles E k)
    (arm : CK.Arms.Compiles E k)
    (cf : CF.Supports E k)
    (packet : ∃ P : CC.Packet, P.Good k ∧ P.Compiles E k)
    (p : Lab.Physical D l) (hp : p.Good S k D.maxMoment)
    (c : Plug.Ctl D) (hc : Plug.Good S k c) :
    ∃ d M b, ∃ r : CK.Arms D, Plug.Socket S k l.j c d M b ∧ r.Spec S k p d := by
  obtain ⟨P, hPg, hPc⟩ := packet

  -- Two simultaneous compilers on the header engine.
  obtain ⟨tickOps, idxTick, buildTick⟩ := tick S l hp.lab hp.mass P hPg hPc c hc
  have run (s) : NC.Runs .nc (Plug.ctx S k) (Plug.hatch c s) := by
    have h := hc.easy.journal
    cases s
    · exact h.snap (.refl _) h.last
    · exact h.snap (.refl _) h.first
  obtain ⟨armOps, idxArm, buildArm⟩ :=
    arm S l p _ hp P hPg (fun i s => Plug.hatch c s i) run

  -- Specialize ROM now. Still completely independent of any microcode to
  -- issue gates, or program to choose a virtual circuit!
  obtain ⟨rom, loadTick, loadArm⟩ := Macro.specialize hE k idxTick idxArm
  obtain ⟨T, family, hatch⟩ := buildTick rom loadTick
  obtain ⟨r, hr⟩ := buildArm rom loadArm

  -- The interaction with exterior sites.
  obtain ⟨M, b, socket⟩ := cf S l p c T P rom hp hc family hatch
  exact ⟨_, M, b, r, socket, hr⟩

/-- Assemble one installation. -/
private theorem install
    (hE : E.Spec)
    (tick : CE.Tick.Compiles E k)
    (arm : CK.Arms.Compiles E k)
    (cf : CF.Supports E k)
    (packet : ∃ P : CC.Packet, P.Good k ∧ P.Compiles E k)
    (plug : ∃ c, Plug.Good S k c ∧ Plug.Works S k c)
    (glue : Terminal.Solvable D E k)
    {V : Virtual D} (virtual : VirtualFor k V)
    {speeds} {p : Lab.Physical D l} {t}
    (hp : Lab.Works S k D.maxMoment speeds l p t) :
    ∃ i : Installation D, i.toTerminalSite = t ∧ i.Spec S k speeds V := by
  -- Digital program at the bottom.
  obtain ⟨c, hc, runtime⟩ := plug
  obtain ⟨d, M, b, r, socket, arms⟩ := compile hE tick arm cf packet p hp.good c hc

  -- Build the processor on this.
  obtain ⟨micro, ch, bus, proc, f, charts, decode, digital, inner⟩ :=
    runtime V virtual l.j hp.good.lab.j_pos d M b socket

  -- Solve for terminals of this processor.
  obtain ⟨term, sol⟩ := glue S _ _ l p t hp d r micro ch f charts arms inner
  let i : Installation D := ⟨⟨t, r.rule, micro, ch, term⟩, bus, proc⟩

  -- Identify the two installation spin references.
  have hj : i.j = l.j := congrArg Prod.fst hp.site.ref
  refine ⟨i, rfl, hp.valid, hp.fast, hp.rich, ?_, sol, ?_, ?_, ?_⟩
  · rw [hj]; exact hp.good.lab.j_rat
  · rw [hj]; exact charts
  · rw [hj]; exact decode
  · rw [hj]; exact digital

/-- Assemble the encounter theorem. -/
theorem encounter
    (lab : Lab.Contract)
    (engine : CB.Contract)
    (packet : CC.PacketTheorem)
    (tick : CE.Tick.Contract)
    (arm : CK.Arms.Contract)
    (cf : CF.Contract)
    (plug : Plug.Contract)
    (glue : Terminal.Glue)
    (virtual : CL.VirtualTheorem) :
    FullEncounterTheorem := by
  obtain ⟨radix, grow, lab⟩ := lab
  refine ⟨radix, grow, ?_⟩
  intro D
  obtain ⟨A, hA, gen⟩ := lab D CD.alphabet
  obtain ⟨E, hE⟩ := engine D.two_le A

  filter_upwards [gen E hE, packet E hA hE, tick E hA hE, arm E hA hE,
    cf E, plug D, glue D E, virtual D] with k lab packet tick arm cf plug glue v
  obtain ⟨V, virtual⟩ := v
  refine ⟨V, virtual, ?_⟩
  filter_upwards [lab] with j hj
  intro S speeds compact pos ε hε
  obtain ⟨l, p, t, works, cert⟩ := hj S D.maxMoment speeds compact pos ε hε
  obtain ⟨i, rfl, spec⟩ := install hE tick arm cf packet (plug S) glue virtual works
  exact ⟨i, spec, cert⟩

end Assembly

end

end OAI.MathematicalPhysics.NewtonianGravity.Three
