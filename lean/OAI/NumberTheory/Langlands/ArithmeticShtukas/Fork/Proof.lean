module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork.Pulse
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork.Bridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.DualTape
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork.Duel
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork.Down
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Narrow

/-!
# Tuning fork via the dual tapes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

open Mixed

private abbrev bw : ℝ := 1/50

private def Supplies (B : Base) : Prop :=
  ∀ a : Tape B.P bw, a.Valid → a.Full → a.uses = Set.univ → a.mult = 1 → AJ a

private theorem tuning {E : Base} [Ambient E.R] (d : DualSpindle E)
    [d.E.R.NeutralTensor]
    (hd : d.Laws) (br : Bridge d.r) (l : Supplies d.E) (r : Supplies E) :
    TuningFork (B := d.E) d.s := by
  have pos : 0 < bw := by norm_num [bw]
  have short : bw ≤ 0.54 := by norm_num [bw]
  let a : Tape E.P bw := d.tape.narrow short
  have q := hd.artin ⊥
  have aj := r a (q.tape.narrow short pos) (q.full.narrow short) q.uses rfl
  have flip {v} (hv : 0 ≤ v) (i : Box bw) :
      K a v i = d.r.cut (d.s.slot v ⊥ i.profile) :=
    (q.label.kernel_profile q.tape hv (i.relax short)).symm.trans (hd.kernel ⊥ hv _)
  have move {v} (hv : 0 ≤ v) (i : Box bw) :
      (sm d.E).IsCoreFamily (d.s.X v)
        (fun z => d.s.slot v ⊥ (i.shift z.1.toAdd).profile) := by
    apply (br.iff _ _).mp
    simpa only [flip hv] using! aj.move hv i
  constructor
  · intro i v hv n
    refine (br.left.action.D_mem _).mpr ?_
    rw [← box_shift0 i]
    exact (move hv i).core_one
  · intro i v hv n t
    refine (br.left.action.D_eval _ _).trans ?_
    nth_rw 1 [← box_shift0 i]
    exact (br.left.action.eq_act (move hv i) (Multiplicative.ofAdd t, 1)).symm
  · intro T ht hf hu hm i j band c pc large w hi n ε he
    obtain ⟨f,s,g,v,hf,hs,Z,h⟩ :=
      br.duel (l T ht hf hu hm) hi.le (j := j) (c := c) ⟨band,pc,large⟩ aj pos he
    have hv := (f.mass_pos.trans hf).le
    have hn := (move hv f).neutral
    refine ⟨hn.inN, tine _ _ f hn, tine _ _ s hn, .mk f s g.band g.large hf hn, ?_, ?_⟩
    · have rank := aj.rank hs.le
      rw [flip hv] at rank
      have e : rk (tine _ _ s hn) = s.mass :=
        (corank d.r (d.s.X v) (d.s.slot v ⊥ s.profile)).symm.trans rank
      exact e.symm ▸ s.mass_pos
    · rw [flip hv, flip hv] at h
      exact down br (C := n.inN) (D := hn.inN) h

open FundamentalCurve Jet

theorem forkAPI [SetupAPI] [ScalarLevelAPI] [KernelAPI] [MotionAPI]
    [TangentAPI] [EvalSimplex] [PNT.PrimeTheorem] [OptimizationAPI]
    [SharpAPI] [SpecializationAPI] [HaveTiltTrick] [Base.HaveDual] [DualSpindleAPI] :
    ForkAPI := by
  have s (B : Base) [B.Valid] : Supplies B := fun _ => drum
  refine ⟨?_⟩
  intro B _ _ f hf
  obtain ⟨E,hE,r,hr⟩ := B.exists_dual
  let d : DualSpindle E := ⟨B,r,f⟩
  have g : d.Good := ⟨hE, show B.Valid from inferInstance, hr, hf⟩
  let : d.E.R.NeutralTensor := show B.R.NeutralTensor from inferInstance
  exact tuning d g.laws (bridge hr) (s B) (s E)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork
