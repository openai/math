module
public import OAI.NumberTheory.EllipticRank.Oscillator.Gaze.Urn
public import OAI.NumberTheory.EllipticRank.Oscillator.Kiln.Tint
public import OAI.NumberTheory.RankCircuits.Ramp.Shade
public import OAI.NumberTheory.EllipticRank.Oscillator.Aura.Pin

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable (E : EC.Env)

/-- Beacon with bits masked. -/
def veiled (F : Shape) (m : IPred Bit) : Keys E :=
  jointKeys (intentKeys F 1) (sees (withheld 1 m))

theorem playable_veiled {F} (b : Briefly F) (m) : Playable (veiled E F m) := by
  apply Works.joint (playable_intent E b)
  apply playable
  intro j h
  rw [sees_val]
  exact delta_tuneful (by brief [terse_tick h]) (by trop [info_bits_bound E])

theorem hears_veiled (F m) :
    Hears tickDepth (veiled E F m) (partialCodon E m) := by
  refine Hears.joint ((hears_intent E F).of (by
    standardize; exact fun _ _ e => (Prod.mk.inj e).1)) ?_
  intro j _
  rw [sees_val]
  apply (delta_keyed _).of
  rw [hFactors_iff]
  intro p q e
  rw [partialCodon_iff] at e
  apply arr_ext; intro i
  rw [gaps,gaps]; split
  · rfl
  next g =>
    simp only [disclosed_apply,glow_val]
    split
    · simpa using e.2 i g
    · rfl

theorem tunes_intent {F} (b : Briefly F) : Tunes (intentKeys F 1) (singers E) :=
  ⟨playable_intent E b, hears_intent E F⟩

theorem beads_ferric : Ferric (beads E) :=
  ⟨by trop, by brief, by brief, by brief, by standardize; exact Uniform.snd.comp Uniform.fst⟩

theorem beads_free : hIndep (beads E) (singers E) := by
  standardize; exact (Indep.fst_snd.of (.refl _) (fun _ _ e => congrArg Prod.fst e)).symm

namespace Console

open Arena.Pt HChannel
variable {E} {A : Arena topS} {V : A.Obj} [Oven V] (c : Console E V)

private theorem iridesce {F} (b : Briefly F)
    (x : ℕˢ ⟶ᵢ Packet E ⟶ᵢ Bits E) (bx : Briefly x)
    {f} (e : ∀ j, hSame (x j) (face (beads E) (screen f j))) :
    (c.rise (jointKeys (intentKeys F 1) (sees x))).Near sampleS
      (c.tint (intentKeys F 1) (beads E) f) := by
  refine near_bake tick_ok (by legal) (by legal) fun j hj => ?_
  rw [jointKeys_val,sees_val,← c.beam_same (e j)]
  refine c.leaf_plus ?_ (by brief) (by brief [terse_tick hj])
    ((playable_intent E b).ok j hj)
    (delta_tuneful (by brief [terse_tick hj]) (by trop [info_bits_bound E]))
    (hears_intent E F j hj)
  exact (beads_free E).symm.of (.refl _)
    (((hSame_iff ..).mp (e j)).1.trans (factors_face ..))

theorem beacon_tint {F} (b : Briefly F) :
    (c.rise (beaconKeys F 1)).Near sampleS
      (c.tint (intentKeys F 1) (beads E) bitTime) :=
  c.iridesce b _ (by brief) (disclosed_reveals E)

theorem veil_tint {F} (b : Briefly F) (m) :
    (c.rise (veiled E F m)).Near sampleS
      (c.tint (intentKeys F 1) (beads E) (dark m)) :=
  c.iridesce b _ (by brief) (withheld_reveals E m)

theorem beacon_veil {F} (b : Briefly F) (m) :
    ((c.rise (beaconKeys F 1)).d (c.rise (veiled E F m))).val ^ 2 =ₐ[pressS.v]
      screenCost (HZMod (radix E)) bitTime (dark m) := by
  have cost := (c.tint_brim (beads_ferric E) (by brief) (beads_free E) (tunes_intent E b)
    bitTime (dark m)).dsq
  have eqn := (c.beacon_tint b).d_sq (c.veil_tint b m)
    (by rtrop [c.words_mod (playable_beacon E b) (playable_veiled E b m)])
  rtrop

theorem beacon_peel :
    ∃ u v : V.Pt, ∀ {F}, Briefly F →
      (c.rise (beaconKeys F 1)).Near sampleS (c.aim F + u) ∧
      Split u v (c.aim F) := by
  obtain ⟨u,v,p⟩ := c.tint_peel (beads_ferric E) (by brief) (beads_free E) bitTime
  refine ⟨u,v,fun b => ?_⟩
  have t := p _ (tunes_intent E b)
  refine ⟨?_,t.2⟩
  rw [aim,← t.1]
  exact c.beacon_tint b
