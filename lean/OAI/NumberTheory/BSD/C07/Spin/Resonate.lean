module

public import OAI.NumberTheory.BSD.C07.Spin.Solo

/-!
# Spin compatibility with duets

We identify the output duet with a limit of the window LexMods.
This gives the spin property assuming a second finite input, the
measurement `Chime`.
-/

@[expose] public section
noncomputable section

open Filter Topology
open OAI.NumberTheory.ShaFiniteness Stage Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)
open scoped Quaternion

namespace OAI.NumberTheory.BSD.Spin
open C07

variable {E : Geo} {S : ArithSys} (s : Spindle E S)
  {X : ℚ → ℚ → S.A.G.Obj} {p r : Set ℚ}
  [AG.stage.GradeAPI]

abbrev Spindle.joint (p r) (u : Duet X) :=
  Joint s.foot S.k.G.toScalars p r u

variable {s} {u : Duet X}

@[implicit_reducible]
def Joint.music (J : s.joint p r u) (w : Window) :
    LexMod (widthChart E xz) S.A.G :=
  w.ring (s.scale w) J.L

/-- Measurement condition. -/
def Joint.Chime (J : s.joint p r u) : Prop :=
  (∀ w, (J.music w).IsLinear S.k.G.toScalars) ∧
    ∃ W, ∀ᶠ w in (Window.U : Filter Window),
      (J.music w).Good W ∧
        (s.P.gen.H (J.music w) 0).entry x z =
          (s.q : ℍ) * mix s.P.gen S.k.G p r u

namespace Orbit

variable [MarkAPI] [AG.EncodeAPI] [AG.stage.SetupAPI]
  [LexCogenAPI] [EP.EulerAPI] [VoiceBuildAPI]
  (o : Orbit s) (hs : s.Tuned)
include hs

theorem ties₂ {u : GDuet X} (hu : u.Valid E S.k.G.toScalars x z p r)
    (J : s.joint p r u.toDuet) :
    ∃ l, Ties₂ (P:=o.g) E x z p r
      (fun w => (J.music w).duet x z) (o.spin.first p u).toDuet l := by
  have a e (he : e ∈ r) := o.plays hs (hu.va he) (J.fits he)
  choose i hi using a
  let k (d e : ℚ) w :
      (J.music w).eval (chord d e) ≅ₒ (J.slice e).target (s.scale w) w d :=
    J.sync (s.scale w) w d e
  refine ⟨fun d hd e he => (i e he d hd).l.pre (k d e), ⟨?_,?_⟩⟩
  · intro e he
    exact (hi e he).pre (f:=fun w d => (k d e w).hom)
      (fun w _ _ _ _ _ hk => (J.sync_x (s.scale w) w e hk).flip.w)
      (fun w d _ => (k d e w).bijective)
  · intro d hd
    constructor
    intro e f k' he hf hk
    have h := (i e he d hd).carry (i f hf d hd) (he:=(add_zero d).symm)
      (J.flow_carries hk hd he hf)
    apply ((i f hf d hd).l.rel_pre (k d f)).hom.of_comp_injective (Iso.injective _)
    exact (h.comp ((i e he d hd).l.rel_pre (k d e)).hom).congr
      (fun w => (J.sync_z hk (s.scale w) w d).w)

variable [LexMod.XPStageAPI] [LexMod.XPAPI] [Probes.API] [Probes.LimitAPI]

theorem update {u : GDuet X} (hu : u.Valid E S.k.G.toScalars x z p r)
    {J : s.joint p r u.toDuet} (h : J.Chime) :
    mix (o.V.push s.P.gen) o.T.k.G p r (o.spin.first p u).toDuet =
      (s.q : ℍ) * mix s.P.gen S.k.G p r u.toDuet := by
  obtain ⟨_,lt⟩ := o.ties₂ hs hu J
  obtain ⟨lin,W,h⟩ := h
  have echo : Echo o.g Window.U (fun _ => S.k.G) o.T.k.G
      (fun _ => s.P.gen) (o.V.push s.P.gen) :=
    o.drift.echo s.good.gen
  have t := echo.test ((o.valid hs).first o.V.linear hu).duet lin
    (h.mono fun _ e => e.1) lt
  exact tendsto_nhds_unique t (tendsto_const_nhds.congr' (h.mono fun _ e => e.2.symm))

end Orbit
end OAI.NumberTheory.BSD.Spin
