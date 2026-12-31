module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Inputs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Calendar

/-!
# Symmetry at the lobby

In the exterior construction, the many uses of pens are organized into calls
at a pair of year stands. Here we specialize some of the symmetry criterion
to this setting:

* Geometric matching for a cell.
* Switches for the plan: optional wing exchange (inducing a tile clock flip),
  and any guest and tone flips.
* Stamp matching; canonical stamp permutation on the minimal alphabet.

We consider rotation at fixed plan and active years, not comparing different
plans. This is best suited to rotations of a complete stage or auxiliary
calls for comparing stages.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open DSL Stave
open scoped Matrix

open Crown Pen

section
variable [Zoom]

/-- Closed under hinge motion, from Flash roots (not just Face). -/
def TrailSafe (s : Stave K) (U : Set K4) : Prop :=
  ∀ e {z a r}, z ∈ offsets s → Flash (s.wing e) a → (s.wing e).hit z a ∈ U →
    Trail (s.wing e) a r → (s.wing e).hit z (a.1, r) ∈ U

theorem TrailSafe.univ (s) : TrailSafe s Set.univ := by
  intro _ _ _ _ _ _ _ _
  exact Set.mem_univ _

theorem StaveMatch.refl_of {pitch ratio full s U} (h : TrailSafe s U) :
    StaveMatch pitch ratio U .ident false full s s where
  tiled := rfl
  port := rfl
  wing e := by
    rw [Bool.xor_false]
    have hb {a z} (hz : z ∈ offsets s) (ha : Flash (s.wing e) a)
        (hx : (s.wing e).hit z a ∈ U) :
        BridgePair pitch ratio U .ident full (s.wing e) (s.wing e) z a a :=
      { here := .refl ..
        trail ht := ⟨h e hz ha hx (ht.elim id id), .refl ..⟩
        slope _ _ _ := .refl _ _ }
    exact {
      left hz ha hx := ⟨_, hb hz ha hx⟩
      right hz ha hx := ⟨_, hb hz ha (by simpa using hx)⟩ }
  flag _ := by rw [Iso.pos_ident]
  freq _ _ := by rw [Iso.pos_ident, Wing.sign, Iso.m_ident, Matrix.one_mulVec, one_smul]

end

variable [Request] [Design]

section Cells
variable [Forecast] [Zoom]

/-- Geometric part of the criterion, for a cell.
`flip`: exchange the two wings; also picks up a minus sign on tile speed.
`full`: match through slope samples (to handle transactions). -/
structure CellMatch (φ : Map) (U : Set K4) (Y : Set (K4 × K4)) (c : K)
    (y : Year) (l : Leaflet K) (a : Year.Cell) (flip full : Bool)
    (p q : Lobby K) : Prop where
  nom : NomMatch φ.iso U p.base q.base
  stave : StaveMatch (y.pen a 20000) (l.ratio a) U φ.iso flip full (p.stave a) (q.stave a)
  glass : GlassMatch φ Y c flip (p.glass a) (q.glass a)

namespace CellMatch

variable {φ : Map} {U : Set K4} {Y : Set (K4 × K4)} {c : K}
    {y : Year} {l : Leaflet K} {a : Year.Cell} {flip full : Bool} {p q : Lobby K}

theorem of_ident_iso (hi : φ.iso = Iso.ident) (h : TrailSafe (p.stave a) U) :
    CellMatch φ U Y 1 y l a false full p p where
  nom := by rw [hi]; exact .refl ..
  stave := by rw [hi]; exact .refl_of h
  glass := .refl hi ..

theorem refl_of (h : TrailSafe (p.stave a) U) : CellMatch .ident U Y 1 y l a false full p p :=
  .of_ident_iso rfl h

theorem refl : CellMatch .ident Set.univ Y 1 y l a false full p p := .refl_of (.univ _)

theorem mono_phase (h : CellMatch φ U Y c y l a flip full p q) {Y'} (hy : Y' ⊆ Y) :
    CellMatch φ U Y' c y l a flip full p q :=
  ⟨h.nom, h.stave, h.glass.mono hy⟩

theorem weak (h : CellMatch φ U Y c y l a flip full p q) :
    CellMatch φ U Y c y l a flip false p q :=
  ⟨h.nom, h.stave.weak, h.glass⟩

end CellMatch

theorem DrumMatch.leaflet (φ : Map) (flip : Bool) (l : Leaflet K) (m : Menu) (a : Year.Cell) :
    DrumMatch φ flip (l.drum m a) (l.drum m a) :=
  fun _ _ _ _ => (φ.scalar_ofK _).symm

end Cells

/-- Choices of flips when comparing at a plan. -/
structure Switch (p : Plan) where
  pen : p.Leaf → Bool := fun _ => false
  guest : Bool := false
  tone : Fin p.tone.notes → Bool := fun _ => false

namespace Switch
variable {p : Plan} (f : Switch p)

def off : Switch p := {}

/-- Flip on a clock. For a pen, flip just tile if exchanging wings. -/
def note : p.tune.Note → Bool :=
  p.noteCases (fun _ => Bool) (fun i j => if j = 2 then f.pen i else false)
    (fun _ => f.guest) (fun _ => f.tone)

@[simp] theorem note_pen (i : p.Leaf) (j : Fin 3) :
    f.note (i.seat.note j) = if j = 2 then f.pen i else false := by
  rw [note, Plan.noteCases_pen]

@[simp] theorem note_hard (i : p.Leaf) : f.note i.seat.hard = false := f.note_pen i 0
@[simp] theorem note_mask (i : p.Leaf) : f.note i.seat.mask = false := f.note_pen i 1
@[simp] theorem note_tile (i : p.Leaf) : f.note i.seat.tile = f.pen i := f.note_pen i 2

@[simp] theorem note_guest (v : p.visits) : f.note (p.guestNote v) = f.guest := by
  rw [note, Plan.noteCases_guest]

@[simp] theorem note_tone (r : p.rings) (j : Fin p.tone.notes) :
    f.note (p.toneNote r j) = f.tone j := by
  rw [note, Plan.noteCases_tone]

@[simp] theorem pen_off (i : p.Leaf) : off.pen i = false := rfl
@[simp] theorem guest_off : (off : Switch p).guest = false := rfl
@[simp] theorem tone_off (j) : (off : Switch p).tone j = false := rfl
@[simp] theorem note_off (a : p.tune.Note) : off.note a = false := by
  cases a using p.noteCases <;> simp

end Switch

variable [Zoom]

namespace Mirrors
variable {p : Plan} {f : Switch p} {θ θ' : Clocks p.tune.key} (h : Mirrors f.note θ θ')

include h

theorem hard (i : p.Leaf) : θ' i.seat.hard = θ i.seat.hard := by
  simpa using h i.seat.hard

theorem mask (i : p.Leaf) : θ' i.seat.mask = θ i.seat.mask := by
  simpa using h i.seat.mask

theorem tile (i : p.Leaf) : Mirror (f.pen i) (θ i.seat.tile) (θ' i.seat.tile) := by
  simpa using h i.seat.tile

theorem guest (v : p.visits) :
    Mirror f.guest (θ (p.guestNote v)) (θ' (p.guestNote v)) := by
  simpa using h (p.guestNote v)

theorem tone (r : p.rings) (j : Fin p.tone.notes) :
    Mirror (f.tone j) (θ (p.toneNote r j)) (θ' (p.toneNote r j)) := by
  simpa using h (p.toneNote r j)

omit h

theorem off_iff : Mirrors Switch.off.note θ θ' ↔ θ' = θ := by
  simp only [Mirrors, Switch.note_off, mirror_false, funext_iff]

end Mirrors

variable [Forecast] {p : Plan} {menus : p.Leaf → Menu} {σ : Type}

/-- Match stamps, given a permutation for guest payments and one
for the alphabet of stamps. -/
structure TokenMatch (φ : Map) (pg : Equiv.Perm (Fin p.cameo.colors))
    (π : Equiv.Perm σ) (s s' : Stamps p menus σ) : Prop where
  pen (i : p.Leaf) : StampMatch φ π (s.pen i) (s'.pen i)
  guest (j) : s'.guest (pg j) = π (s.guest j)

def coinPerm (φ : Map) {n} : Equiv.Perm (Coin n) where
  toFun k := bif φ.star then k.flip else k
  invFun k := bif φ.star then k.flip else k
  left_inv := by intro; cases φ.star <;> simp [Coin.flip_flip]
  right_inv := by intro; cases φ.star <;> simp [Coin.flip_flip]

omit [Request] [Design] [Forecast] in
theorem coinPerm_apply (φ : Map) {n} (k : Coin n) :
    coinPerm φ k = bif φ.star then k.flip else k := rfl

/-- Canonical permutation on the minimal alphabet. -/
def badgePerm (φ : Map) (pg : Equiv.Perm (Fin p.cameo.colors)) :
    Equiv.Perm (p.Badge menus) :=
  Equiv.sumCongr (Equiv.sigmaCongrRight (fun _ => coinPerm φ)) pg

section
variable (φ : Map) (pg : Equiv.Perm (Fin p.cameo.colors))

@[simp] theorem badgePerm_pen (i : p.Leaf) (k) :
    badgePerm (menus := menus) φ pg (.inl ⟨i, k⟩) = .inl ⟨i, coinPerm φ k⟩ := rfl

@[simp] theorem badgePerm_guest (j) :
    badgePerm (menus := menus) φ pg (.inr j) = .inr (pg j) := rfl

theorem TokenMatch.badge :
    TokenMatch φ pg (badgePerm φ pg) (.badge p menus) (.badge p menus) where
  pen _ _ := rfl
  guest _ := rfl

end

namespace TokenMatch
variable {φ : Map} {pg : Equiv.Perm (Fin p.cameo.colors)} {π : Equiv.Perm σ}
  {s s' : Stamps p menus σ}

theorem read (h : TokenMatch φ pg π s s') (k) :
    s'.read (badgePerm φ pg k) = π (s.read k) := by
  rcases k with (⟨i, k⟩ | j)
  · exact h.pen i k
  · exact h.guest j

theorem of_star_false (h : φ.star = false) (s : Stamps p menus σ) :
    TokenMatch φ (Equiv.refl _) (Equiv.refl _) s s where
  pen _ _ := by rw [h]; rfl
  guest _ := rfl

theorem refl (s : Stamps p menus σ) : TokenMatch .ident (Equiv.refl _) (Equiv.refl _) s s :=
  of_star_false rfl _

end TokenMatch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate
