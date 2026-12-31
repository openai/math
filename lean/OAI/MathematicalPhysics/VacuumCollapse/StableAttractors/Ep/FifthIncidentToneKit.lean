module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentTone
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthSendPose

/-!
# Tone laws

Inheritance of signed emission laws from Eulerian transport.
Statements restricted to the small world patch.

Note conjugate scaling in `drive` (drive on late-B
bias; negative carrier slot); likewise in `superpose` on a fast glyph if
that beam has negative fast carrier sign (`sign` chooses fast sign on A).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth Fifth.Canon
variable [Epoch]

structure ToneLaw (c : Tint) (s : ℋ Spot) (n : ℋ ℤ) (sign : ℋ Bool) : Prop where
  sym {v : ℋ Low} (hv : Low.Good v) {x : ℋ (X 4)} (hx : World x) :
    K.Sym c.x 8501 (tone c.sender n v s sign) x

  plot {v : ℋ (ℝ → Low)}
      (hv : ∀ t : ℋ ℝ, K.Bd 0 t → Low.Good (v t)) (hp : Low.Plots .arc v)
      {x : ℋ (X 4)} (hx : World x) :
    K.Plot .arc (fun t => tone c.sender n (v t) s sign x)

  sync {v v' : ℋ Low}
      (hv : Low.Good v) (hv' : Low.Good v')
      {τ : RefTime} (hn : τ.has (mark n))
      (lf : τ.Agrees lfView v.lf v'.lf)
      (drive : c = .act → LowDrive.Sync τ v.drive v'.drive)
      {x : ℋ (X 4)} (hx : World x) :
    K.Negl (tone c.sender n v s sign x -
      tone c.sender (n + τ.epochs) v' s sign x)

  drive (hc : c = .act) {v v' w : ℋ Low}
      (hv : Low.Good v) (hv' : Low.Good v') (hw : Low.Good w)
      (h : Ev (w.lf = v.lf)) (h' : Ev (w.lf = v'.lf))
      {z : ℋ ℂ} (hz : K.Modt z)
      (hd : K.Similar (w.drive (s.loom.beam true).spout n)
        (v.drive (s.loom.beam true).spout n + z • v'.drive (s.loom.beam true).spout n))
      {x : ℋ (X 4)} (hx : World x) :
    K.Negl (tone c.sender n w s sign x -
      (tone c.sender n v s sign x + star z • tone c.sender n v' s sign x))

  superpose {v : ℋ Low} (hv : Low.Good v) (b : Bool)
      {ι : Type} (T : ℋ (Finset ι))
      (ht : K.Modt (Nat.cast (R := ℝ) T.card))
      (z : ℋ (ι → ℂ)) (S : ℋ (ι → Spot))
      (hz : ∀ j : ℋ ι, Ev (j ∈ T) → K.Modt (z j))
      (hs : ∀ j : ℋ ι, Ev (j ∈ T) → Spot.Ready c (S j))
      (hfix : Ev (∀ j ∈ T, (S j).loom = s.loom ∧ (S j).center = s.center))
      (hg : K.Similar (s.glyph b) (∑ j ∈ T, z j • (S j).glyph b))
      (hg' : ∀ j : ℋ ι, Ev (j ∈ T) → K.Similar (s.glyph (!b)) ((S j).glyph (!b)))
      {x : ℋ (X 4)} (hx : World x) :
    K.Negl (tone c.sender n v s sign x -
      ∑ j ∈ T, (if sign || b then z j else star (z j)) • tone c.sender n v (S j) sign x)

class ToneKit : Prop where
  law {c : Tint} {s : ℋ Spot} (hs : Spot.Ready c s) (n : ℋ ℤ) (sign : ℋ Bool) :
    ToneLaw c s n sign

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
