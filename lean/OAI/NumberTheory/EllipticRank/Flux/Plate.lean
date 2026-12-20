module
public import OAI.NumberTheory.EllipticRank.Flux.UnwrapMatrix
public import OAI.NumberTheory.EllipticRank.Flux.Meet
public import OAI.NumberTheory.EllipticRank.HX.Plate

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

open HX.Obj
namespace Menu
variable (d : Menu p)

namespace Band
variable {d} (b : d.Band)

open Little

abbrev Wire := Little.Wire compileScale

theorem wire_small (A : Wire) : z.G.Small A.ix := A.small.mono (high z)

attribute [local instance] wire_small

/-- Actual power associated to the Little wire. -/
abbrev slot := on (high z) b.tray

/-- Product via meet of preimages. -/
theorem valid_pi [compileScale.Small I] {W : I → Wire}
    (l : Legal W) {U : ∀ i, (b.slot (W i)).Sub}
    (lu : Legal U) (h : ∀ i, b.Valid (U i)) :
    b.Valid ((onPi (high z) b.tray W l).hom.preimage (.pi U)) := by
  rw [Sub.pi_eq_meet,Hom.preimage_meet (onPi (high z) b.tray W l).hom]
  apply b.valid_meet
  intro i
  have e : (Hom.eval _ i).comp (onPi (high z) b.tray W l).hom =
      run (high z) b.tray (Little.eval W i) := by
    apply Hom.ext; intro
    rw [Hom.comp_apply,Hom.eval_apply,run_eval]
  rw [← Hom.preimage_comp,e]
  exact (h i).preimage _

/-- Plate for compiling: `Valid` cuts of tray powers are the codes for tight pairs,
  already equipped with modular length and closed under all required operations;
  enumeration inherited from Mill. -/
def plate : Plate (high z) b.tray where
  Tight := b.Valid
  length U := b.length (b.release U)
  tight_bot _ := b.codes_bot.valid b.tight_s
  tight_top _ := b.codes_top.valid b.tight_n
  tight_inf := Valid.inf
  tight_sup := Valid.sup
  tight_image f := Valid.image f
  tight_preimage f := Valid.preimage f
  tight_pi := b.valid_pi
  legal_length := by
    change Legal (fun (A : Wire) (U : (b.slot A).Sub) (h : b.Valid U) =>
      b.certified (b.release U) h.2)
    legal
  length_bot _ := by rw [b.codes_bot.release,length_s]
  length_mono t u l := t.2.mono u.2 (b.release_mono l)
  length_modular t u := by
    rw [(t.1.inf u.1).release,(t.1.sup u.1).release]
    exact t.2.modular u.2
  length_split f _ t := t.split f
  browse n A i := (b.slot A).hull (m.browse n _ i)
  legal_browse _ := by unfold slot; legal
  enum_all {_ A} l {U} lu _ := by
    obtain ⟨N,g⟩ := m.enum_all (U := fun a => (U a).zone) (by legal) (by legal)
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨i,e⟩ := g n hn
    exact ⟨i, fun a => by
      rw [e]
      apply Sub.zone_injective
      dsimp only [hull]
      rw [inf_eq_left.mpr (U a).hi,sup_eq_left.mpr (U a).lo]⟩
