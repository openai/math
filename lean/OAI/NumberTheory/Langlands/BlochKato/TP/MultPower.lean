module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Battery
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Orb
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Fleet.Mult
import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Release
import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Engine
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Shines.Radiance

/-!
# Batteries with movement laws

This follows the construction of `Crown.Summit.battery`, recording a
further property of the movements one gets in that construction
(not assuming it of an arbitrary choice of battery).
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {epochIndex : Unit} [epoch : Epoch epochIndex]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open Studio Pixel Scale

namespace MUL.Kin.Engine

open Studio.Fabric _root_.Filter

variable {I : Batch} {Λ : Type} [Ring Λ] {F : Fabric Λ (HD I K)} {a : Dust F}

/-- Guided movement has the Mult laws. -/
private theorem algebra (G : Engine a)
    {M : Fleet a.X} (guide : G.m.Guides G.l G.S M) :
    M.Mult G.l G.S G.coef := by
  intro x y E r h
  have canon {f} (hf : Letter G.l f) :
      M.move f x y E r = G.fleet.move f x y E r :=
    G.hall.deterministic G.l G.S hf h (guide hf h) (G.guides hf h)

  -- On detecting patches, movement is mask action with explicit labels.
  let lab {f} (hf : Letter G.l f) (P : Patch a.X {seam x y E}) (t : Tile P x y) :=
    (P.duo t).cashArray (f := fun _ _ => f) hf.cash (P.floats _) (P.floats _)
  have test {f} (hf : Letter G.l f) :
      ∀ᶠ P in patches a.X {seam x y E}, ∀ t : Tile P x y,
        (M.move f x y E r).restrict P.down = (P.map G.m t (lab hf P t)).pay h.fee_nonneg := by
    rw [canon hf]
    exact ((G.tells hf h).test _).mono fun _ k t => k _ t (fun _ _ => rfl)

  have bare : Bare (P := HP I K) (hRoad I K) {seam x y E} := .one h.ne h.nonneg h.short
  refine ⟨h.fee_nonneg, fun c => (canon (.const G.l c)).trans (G.const h c), ?_, ?_, ?_⟩
  · intro f g hf hg
    apply G.hall.check bare
    filter_upwards [tile_eventually h.ne, test hf, test hg, test (hf.plus hg)] with P t u v w
    rw [w t, Op.restrict_add, u t, v t, ← Op.pay_add, ← map_add]
    rfl
  · intro f g hf hg
    apply G.hall.check bare
    filter_upwards [tile_eventually h.ne, test hf, test hg, test (hf.times hg)] with P t u v w
    have eq : lab (hf.times hg) P t = lab hf P t * lab hg P t := rfl
    rw [Op.restrict_comp _ _ _ P.down, Op.restrict_pay,
      w t, u t, v t, Op.comp_pay, Op.pay_comp, eq, map_mul, Op.mul_eq]
    rfl
  · intro e he f g hf hg eq
    rw [canon hf, canon hg]
    apply G.replace h hf hg
    rw [he]
    exact (HS.draw_const e).eventually.mono fun _ a i z => by rw [a i]; exact eq z

end MUL.Kin.Engine

open MUL

public theorem Crown.Summit.multBattery
    {R : Rates K} [ContactMarginal K] [PrimeDistribution K] [R.Valid]
    (g : Crown.Summit R) (kit : Kit R) (h : SoundAPI)
    {A : Aura K} {l : LieQuotient K} {S : Finset (Place ℚ)}
    (stage : A.StageLights R) (face : A.dye.Face R) (taxed : Taxed l S) (I : Batch) :
    ∃ b : Battery A R l S I, b.fleet.Mult l S (b.a.coef I) := by
  have sh := h K R A stage
  obtain ⟨m, pol⟩ := g.polish sh I
  have q := I.alloySize
  obtain ⟨man, license⟩ := g.lower sh.toStageLights q sh.rig kit face (sh.clear q)
    (sh.air q _) (sh.boarded q) pol.bottom
  obtain ⟨det, f, guide, works, _⟩ :=
    g.kinematics sh.toShines sh.toAlloy I m man pol.ok pol.pays pol.stirs l S taxed
  refine ⟨⟨sh, taxed, f, works, license guide det⟩, ?_⟩

  -- As in Kin.release
  obtain ⟨w,declares,voices⟩ := man
  let G : Kin.Engine (A.salt I) :=
    ⟨Kin.hall sh.toShines I kit, (sh.boarded q).raw.toHBasicWeft,
      Kin.goods sh.toShines I, R, kit.splash, kit.chorus,
      S, l, taxed, sh.coef I, m, pol.ok, pol.pays, w, declares, voices⟩
  exact G.algebra guide

end OAI.NumberTheory.Langlands.BlochKato.TP
