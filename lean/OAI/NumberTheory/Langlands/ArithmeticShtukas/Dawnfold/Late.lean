module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.ToneEngine
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Climate

/-!
# Late terrain for a static center
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold

open LatticeModifications FieldSetup Filter Config.Artificial

/-- Angle ultrafilter at each year. -/
def Night : UFrame ℤ := ⟨Ultrafilter.of atTop⟩

lemma night_late : Night.f ≤ atTop := Ultrafilter.of_le atTop

instance : Night.CI :=
  ⟨Int.toNat, by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [night_late (eventually_ge_atTop (n : ℤ))] with i hi
    omega⟩

variable {I : Type}

abbrev Late (I : Type) := (Σ _ : I, ℤ)

abbrev later (U : UFrame I) : UFrame (Σ _ : I, ℤ) := U.bind fun _ => Night

abbrev earlier (U : UFrame I) : (later U).Reindex U := U.bindFst _

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  {p : Nat.Primes} {l : g.setup.Scope p}

variable (l) in
structure Hover (I : Type) where
  rig : l.Rigging Unit I
  base : I → Terrain l (fun _ => rig.nest.shape)
  mist : g.setup.clock.Panel → StringTag p

namespace Hover

variable (v : Hover l I)

abbrev active := v.rig.nest.active
abbrev k := v.rig.k
abbrev shape := v.rig.nest.shape
abbrev Area := Terrain l (fun _ => v.shape)

def changes (t : v.Area) (z : g.setup.clock.Panel → StringTag p) : v.Area :=
  { t with venue := ⟨fun _ => z⟩ }

def lift (i : I) (k : ℤ) : v.Area :=
  { v.base i with venue :=
    if k = 0 then (v.base i).venue else ⟨fun _ => tones p v.active (v.k i) k⟩ }

lemma lift_zero (i : I) : v.lift i 0 = v.base i := rfl

def lifted (j : Late I) := v.lift j.1 j.2

/-- Annual tone hypotheses. -/
structure Floats (i : I) : Prop where
  near slot : (v.base i).venue.tag slot = g.tags p (v.k i)
  replay (x : g.d.Leg) : v.mist (.inl x) =
    Coil.hue p (if v.active x then none else some (v.k i x))

lemma Floats.tag {v : Hover l I} {i} (h : v.Floats i) (k s) :
    (v.lift i k).venue.tag s = tones p v.active (v.k i) k := by
  by_cases hk : k = 0
  · rw [hk, lift_zero, h.near, tones_zero]
  rw [lift, ite_eq_right hk]

variable {v} {U : UFrame I} {f : Supply.Face}

/-- Era without unfolded data. -/
structure Glides (v : Hover l I) (U : UFrame I) (f : Supply.Face) : Prop where
  floats : ∀ᶠ i in U.f, v.Floats i
  climate : ∃ t, Terrain.Climate U f v.base t
  concord : v.shape.Concord {x | v.active x = false}
  legal : (v.rig.nest.cue v.mist).Legal
  standard : (v.rig.nest.cue v.mist).Standard
  ready : v.rig.nest.Ready
  halo : v.rig.nest.Halo v.mist

def Fires (v : Hover l I) (U : UFrame I) (dc : ℝ) : Prop :=
  ∀ᶠ i in U.f, Nonempty (Scope.Quake.Engine v.shape
    (fun k => (v.lift i k).venue.tag 0) dc)

lemma Glides.ignite (h : v.Glides U f) : v.Fires U 0 := by
  filter_upwards [h.floats] with i hi
  simp_rw [hi.tag]
  exact engine_exists _ _ h.concord

lemma Glides.fuel (h : v.Glides U f) (L : ℤ)
    (k : ∀ᶠ i in U.f, ∀ x, v.active x = true → L ≤ v.k i x) :
    v.Fires U (p.val ^ L * Cyc.v (Cyc.base p 0)) := by
  filter_upwards [h.floats, k] with i hi hk
  simp_rw [hi.tag]
  exact engine_available _ _ hk h.concord

end Hover
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold
