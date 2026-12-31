module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Folio
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Promo

/-!
# URI Actual endpoint
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open _root_.Filter Supply Stereo Cuisine Tide Emission PIT Anchor

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {g : Foundry B S} {s : g.Shop}
variable {I : Type} {W : I → WireSys B.N} {U : UFrame I}
variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
variable {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}

namespace Origin

variable (z : Origin l a) (K : Career s U (fun _ => o.sys))
variable (T : I → Terrain l (fun _ => a)) (x : ℕ) {D : Face} (b : Bay D)
open scoped _root_.Topology

/-- A single pose's unary issuance at the Actual crew.
`stamped` is the Actual analogue of `Lit.stamped`, which applies for the
signet itself (gap 0) but also for anything asymptotically near the
signet, to cater for lens passage by flowing issue. -/
structure Story (f : Pose l) (R : Recipe U (gloss K) (Set Unit)) : Prop where
  lamp : ULit b K.m R
  stamped (t : Buoy I B.N.op) : t.Valid (quay K D) → b.Wide t.fare →
    ∀ p : K.Issue t.toSticker,
    Tendsto (fun i => z.miss f x (T i) (K.word t.toSticker i) (p i)) U.f (𝓝 0) →
    ∀ Ω, ink K t p Ω = R.k t.fare (t.batch (quay K D)) Ω

structure Daily (R : Fleet l U (gloss K)) : Prop where
  story (f) : z.Valid f → z.Story K T x b f (R f)
  tiled : Tiled z K.m b R

end Origin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
