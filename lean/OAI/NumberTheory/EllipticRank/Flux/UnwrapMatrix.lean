module
public import OAI.NumberTheory.EllipticRank.Flux.Unwrap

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

theorem high (z : Input) [Regime z] : compileScale ≤ z.G := by xrtrop

variable [compileScale.Small I] [compileScale.Small J]
variable (f : compileScale.MatZ J I)

local notation "run" => Hom.actZ (high z)

private theorem natural_proj :
    (b.boxProj J).comp (run _ f) = (run _ f).comp (b.boxProj I) :=
  Hom.actZ_natural ..

private theorem natural_incl :
    (b.boxIncl J).comp (run _ f) =
    ((run p.V f).prod (run p.V f)).comp (b.boxIncl I) := by
  rw [boxIncl,Hom.comp_assoc,Hom.actZ_natural,boxIncl]
  apply Hom.ext
  intro
  simp only [Hom.comp_apply,prodPow, Hom.pair_apply, Hom.prod_apply, El.fst_pair, El.snd_pair]
  rw [← Hom.comp_apply ((Hom.fst _ _).pow _), ← Hom.comp_apply ((Hom.snd _ _).pow _),
    Hom.actZ_natural,Hom.actZ_natural]
  simp only [Hom.comp_apply]

variable {b} {x : (p.V.pow I).Sector} {y : (p.V.pow J).Sector}
    {U : (b.tray.pow I).Sub} {V : (b.tray.pow J).Sub}

/-- Integer matrix operation through the presentation,
  by naturality. -/
theorem Codes.image (c : b.Codes U x) :
    b.Codes ((run _ f).image U) (x.image (run p.V f) ⊔ b.s.pow J) := by
  unfold Codes at *
  rw [Sector.envelope_sup,Sector.envelope_image, ← c, ← b.reveal_bot]
  exact Viewlift.up_image b.epi_proj (b.natural_incl f) (b.natural_proj f) _

/-- Integer matrix operation through the presentation,
  by naturality. -/
theorem Codes.preimage (c : b.Codes V y) :
    b.Codes ((run _ f).preimage V) (b.n.pow I ⊓ y.preimage (run p.V f)) := by
  rw [Codes,Sector.envelope_inf,Sector.envelope_preimage, ← c, ← b.reveal_top]
  exact Viewlift.up_preimage b.inj_incl (b.natural_incl f) (b.natural_proj f) _

/-- Integer matrix operation through the presentation,
  by naturality. -/
theorem Codes.ker (c : b.Codes U x) :
    b.Codes (U ⊓ (run _ f).ker) (x ⊓ (b.s.pow J).preimage (run p.V f)) := by
  have g := c.inf (b.codes_bot.preimage f)
  rwa [← inf_assoc,inf_eq_left.mpr ((c.le_iff b.codes_top).mp le_top)] at g

theorem Valid.image (c : b.Valid U) : b.Valid ((run _ f).image U) :=
  have k := c.1.image f
  k.valid (k.of_crisp ((b.splice (Moves.actZ p.base (high z) f)).crisp
    c.2.2.2 b.tight_s.2.2).2)

theorem Valid.preimage (c : b.Valid V) : b.Valid ((run _ f).preimage V) :=
  have k := c.1.preimage f
  k.valid (k.of_crisp ((b.splice (Moves.actZ p.base (high z) f)).crisp
    b.tight_n.2.2 c.2.2.2).1)

/-- Length formula via exchange: splice toward the south pair. -/
theorem Valid.split (c : b.Valid U) :
    b.length (b.release (U ⊓ (run _ f).ker)) + b.length (b.release ((run _ f).image U)) =
      b.length (b.release U) := by
  have ker := c.1.ker f
  have im := c.1.image f
  have e := b.splice (x := b.release U) (y := b.s.pow J) (Moves.actZ p.base (high z) f)
  obtain ⟨a,g⟩ := e.crisp c.2.2.2 b.tight_s.2.2
  rw [ker.release,im.release,e.add c.2 b.tight_s (ker.of_crisp a) (im.of_crisp g),
    length_s,add_zero]
