module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Pontoon
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Canopy

/-!
# Reel over both angles (at a single epoch)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold


open LatticeModifications Slot Filter FieldSetup Scope.Quake MGL
open scoped Ac
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

variable [GenericKit.{0}] [VelocityKit.{0}]
  {I : Type} {U : UFrame I} {B : Backdrop} {o : Outpost B}
  {l : S.Scope o.p} {a : S.QuakeShape}
  {W V : I → WireSys B.N}
local notation "T" => Terrain l (fun _ => a)
local notation "Dusk" => Pontoon (W := W) (o := o) (l := l) (a := a)

-- by exact delays elaboration of the dependent targets at Era indices.

lemma spinYear {c d : Canopy l a} {n : ℕ} {dc ε η b : ℝ}
    (g : c.Relays d dc) (hp : η < ε) (hb : 0 < b) (ord : a.Ordinary)
    {e : Dusk} {r : Mission.Run V o l (fun _ => a)}
    {X Y : Badges} {z : I → Badge → ℕ} {base : T}
    (vl : (Terrain.land r.site base (z ∘ Sigma.fst)).Valid (r.during U) X)
    (vr : (Terrain.land r.site base (z ∘ Sigma.fst)).Valid (r.during U) Y)
    (eq : ∀ᶠ i in U.f, (r i).terrain = fun _ => e.base i)
    {x : ∀ i, ℤ → Sb (gen o.C
      (o.vox.parcel S (X.withZoom (z i)) ⊗ₒ o.vox.parcel S (Y.withZoom (z i))))}
    (hot : Launches o.vox U e.site x dc)
    (far : ∀ᶠ j in (e.far.during U).f,
      (∀ s, (e.far.site j).venue.tag s = (e.far.site j).venue.tag 0) →
      ∀ H ≥ 1, d.Here o.vox B.gears n X Y (z j.1) (e.far.site j) (by exact x j.1 j.2) b η H) :
    ∀ᶠ j in (r.during U).f, ∀ᶠ H in atTop,
      c.Here o.vox B.gears n X Y (z j.1) (r.site j) (by exact x j.1 0) b ε H := by
  change ∀ᶠ i in U.f, ∀ᶠ k in Night.f, _ at far
  refine Canopy.spin (t' := fun j => e.site j.1) (x := fun j => x j.1) g hp hb ord vl vr ?_ ?_ ?_
  · exact ((r.down U).tendsto.eventually eq).mono fun j h => congrFun h j.2
  · obtain ⟨w,u,su,ad,t⟩ := hot
    exact ⟨w,u,su,ad,(r.down U).tendsto.eventually t⟩
  · exact (r.down U).tendsto.eventually (far.mono fun i hi => hi.frequently.filter_mono night_late)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold
