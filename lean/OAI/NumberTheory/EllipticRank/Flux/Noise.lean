module
public import OAI.NumberTheory.EllipticRank.Flux.Paint
public import OAI.NumberTheory.EllipticRank.Flux.Stamp

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open Pool Paint Knobs Stamp

variable {r : Pool z} {a : z.Reg} [z.G.Small z.Ω]

abbrev wirePowΩ (a : z.Reg) := Knobs.pi (K := z.knobs) (fun _ : z.Ω => a)

/-- Quote (`Aware`) for noise given by projections of one recipe. -/
def noiseBudget (m : Mill z) (d : r.Paint (wirePowΩ a)) : z.G.R :=
  z.G.res' (ink d.batch
    (opack (fun i => (eval (K := z.knobs) (fun _ => a) i).comp d.out))
    (opack (fun _ => d.lock))) ((aware d.batch _ _ m r d.fine d.allowed).1)

@[legal] theorem legal_noiseBudget (m : Mill z) :
    Legal (fun a => noiseBudget (r := r) (a := a) m) := by unfold noiseBudget; legal

theorem noiseBudget_aware (m : Mill z) (d : r.Paint (wirePowΩ a)) :
    Aware m (fun i => (d.read m).image (eval (K := z.knobs) (fun _ => a) i))
      (noiseBudget m d) := by
  unfold noiseBudget Scale.res'
  convert (aware d.batch
    (opack (fun i => (eval (K := z.knobs) (fun _ => a) i).comp d.out))
    (opack (fun _ => d.lock)) m r d.fine d.allowed).2 using 1
  funext i
  simp (disch := licit) only [mist,opack_apply,Zone.image_comp]
  rfl

private theorem evalPi (m : Mill z) (N : z.Ω → m.C.Zone a) (hN : Legal N) (i) :
    (Zone.pi N).image (eval (K := z.knobs) (fun _ => a) i) = N i := by
  apply le_antisymm (Zone.image_eval_pi_le ..)
  rw [Zone.le_iff]
  intro x hx
  refine Zone.mem_image.mpr ⟨m.C.act (single (K := z.knobs) (fun _ => a) i) x,
    (Zone.mem_pi (by legal) hN).mpr ?_, Pin.eval_act_single_self⟩
  intro j
  by_cases h : j = i
  · subst j
    simpa (disch := licit)
  rw [Pin.eval_act_single_of_ne h]
  exact Zone.zero_mem _

/-- Quote for rolling noise, via projections of product. -/
def noise (m : Mill z) (d : z.Ω → r.Paint a) (hd : Legal d := by legal) :=
  noiseBudget m (Paint.pi d)

@[legal] theorem legal_noise (m : Mill z) : Legal (fun a d hd => noise (r := r) (a := a) m d hd) := by
  unfold noise; legal

theorem noise_aware (m : Mill z) (d : z.Ω → r.Paint a) (hd : Legal d := by legal) :
    Aware m (fun i => (d i).read m) (noise m d hd) := by
  unfold noise
  convert noiseBudget_aware m (Paint.pi d) using 1
  funext i
  rw [read_pi,evalPi m _ (by legal)]
