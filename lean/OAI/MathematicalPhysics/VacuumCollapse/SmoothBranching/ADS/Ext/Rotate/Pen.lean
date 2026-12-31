module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Inputs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkChief

/-!
# Pen symmetry theorem

A single-pen result for comparing WKB solvers under motions. It concerns
all the pen-local checks needed in the score criterion: the pilots
(vacuum operators through the pulses, and optical devices) and seeds.

Geometry: the snapshots should be ready, with same settings and palette.
They should have matching nominal metric and their staves should match,
which asks for some width in patch coordinates and matching through ruling
motions. Also, the glasses should match on the phase domain. One can
optionally exchange wings (with a flip on the tile shift). Then the pilots
match. This works **without** needing any kind of matching specially over
the support of an integral kernel of a wave solver, let alone a criterion
depending on actual solution fields.

Programs: for the comparison of seeds we work without veils. Under the same
snapshot hypotheses and shifts as for the comparison of pilots, if in
addition stamps match and inputs agree at samples, the seed emissions match.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open Pen

section

variable [Zoom]

/-- Geometric criterion on a pair of snapshots. -/
structure SnapMatch (φ : Map) (U : Set K4) (flip full : Bool) (k : Key)
    {s : Staff} (p q : Snap s K) : Prop where
  left : p.Ready k
  right : q.Ready k
  mill : q.mill = p.mill
  nom : NomMatch φ.iso U p.nom q.nom
  stave : StaveMatch (k.w 20000) p.mill.ratio U φ.iso flip full p.stave q.stave

/-- Shift relation specialized to the scalar clock. -/
def Shift (flip : Bool) (t t' : K) : Prop :=
  Mirror flip (fun _ : Fin 1 => t) (fun _ => t')

/-- Matching of the device pilots. Only tile flips in case we're flipping. -/
structure PilotFamilyMatch (φ : Map) (U : Set K4) (Y : Avg.Port) (c : K) (flip : Bool)
    (Ω Ω' : Avg.Port) {s : Staff} (d d' : Device s) : Prop where
  hard {t t'} : Shift flip t t' → ∀ u,
    PilotMatch φ U Y c false Ω Ω' (d.hard t u) (d'.hard t' u)
  mask {t t'} : Shift flip t t' → PilotMatch φ U Y c false Ω Ω' (d.mask t) (d'.mask t')
  tile : PilotMatch φ U Y c flip Ω Ω' d.tile d'.tile

end

class PenTheory [Chief] : Prop where
  /-- Snapshots and glasses match ⇒ pilots match. -/
  pilots [Zoom] {φ U Y c flip full k} {s : Staff} {p q : Snap s K} {Ω Ω'} :
    SnapMatch φ U flip full k p q →
    GlassMatch φ Y c flip p.glass q.glass →
    Domains φ U Y c Ω Ω' →
      PilotFamilyMatch φ U Y c flip Ω Ω' (p.device k) (q.device k)
  /-- Matching programs on sample sets gives matching seeds. -/
  emit [Zoom] {σ : Type} {φ U flip full k} {π : Equiv.Perm σ}
    {s : Staff} {p q : Snap s K} {ct ct' d d' f f'} {g g' : Coin s.size → σ} :
    SnapMatch φ U flip full k p q →
    Shift flip ct ct' →
    StampMatch φ π g g' →
    DrumMatch φ flip d d' →
    p.Periodic f → q.Periodic f' →
    InkMatch φ U (k.w 20000) flip full p.stave q.stave s f f' →
      ∀ cm n, ProfileMatch φ U (Mirror false)
        ((p.device k).emit ct cm 0 d f g n)
        ((q.device k).emit ct' cm 0 d' f' g' (perm π n))

variable [Zoom] {φ : Map} {U : Set K4} {flip full : Bool} {k : Key}
  {s : Staff} {p q : Snap s K} {t : Tune} {σ : Type}

theorem Mirror.shift {v w : Clock (Fin 1)} (h : Mirror flip v w) :
    Shift flip (v 0) (w 0) := by
  have he (v : Clock (Fin 1)) : (fun _ : Fin 1 => v 0) = v :=
    funext fun j => congrArg v (Subsingleton.elim _ j)
  rwa [Shift, he, he]

/-- Condition on the clock flips for a particular pen. -/
structure Flips (flip : Bool) (a : t.Seat .pen) (r : t.Note → Bool) : Prop where
  hard : r a.hard = false
  mask : r a.mask = false
  tile : r a.tile = flip

namespace Flips
variable {a : t.Seat .pen} {r : t.Note → Bool} {θ θ' : Clocks t.key}

theorem shift (hr : Flips flip a r) (h : Mirrors r θ θ') :
    Shift flip (θ a.tile 0) (θ' a.tile 0) :=
  hr.tile ▸ (h a.tile).shift

theorem hard_mirror (hr : Flips flip a r) (h : Mirrors r θ θ') :
    Mirror false (θ a.hard) (θ' a.hard) :=
  hr.hard ▸ h a.hard

theorem mask_eq (hr : Flips flip a r) (h : Mirrors r θ θ') :
    θ' a.mask = θ a.mask :=
  mirror_false.mp (hr.mask ▸ h a.mask)

end Flips

variable {a : t.Seat .pen} {r : t.Note → Bool}

theorem PilotFamilyMatch.pilot {Y c Ω Ω'} {d d' : Device s} {θ θ'}
    (h : PilotFamilyMatch φ U Y c flip Ω Ω' d d')
    (hr : Flips flip a r) (hm : Mirrors r θ θ') (j : Fin 3) :
    PilotMatch φ U Y c (r (a.note j)) Ω Ω' (d.pilot a j θ) (d'.pilot a j θ') := by
  rcases show j = 0 ∨ j = 1 ∨ j = 2 from by omega with rfl | rfl | rfl
  · rw [Device.pilot_hard, Device.pilot_hard, hr.hard, hr.mask_eq hm]
    exact h.hard (hr.shift hm) _
  · rw [hr.mask]
    exact h.mask (hr.shift hm)
  · rw [hr.tile]
    exact h.tile

namespace SnapMatch
export PenTheory (pilots emit)

theorem refl (hp : p.Ready k) : SnapMatch .ident Set.univ false full k p p :=
  ⟨hp, hp, rfl, .refl _ _, .refl ..⟩

theorem seed [Chief] [PenTheory] {π : Equiv.Perm σ}
    {d d'} {f f' : Clocks t.key → Ink K KC} {g g' : Coin s.size → σ}
    (h : SnapMatch φ U flip full k p q)
    (hr : Flips flip a r) (hs : StampMatch φ π g g') (hd : DrumMatch φ flip d d')
    (hf : ∀ θ, p.Periodic (f θ)) (hf' : ∀ θ, q.Periodic (f' θ))
    (hi : ∀ θ θ', Mirrors r θ θ' →
      InkMatch φ U (k.w 20000) flip full p.stave q.stave s (f θ) (f' θ'))
    (j : Fin 3) (D : Set (MI σ)) :
    InSync π D (ProfileMatch φ U (Mirrors r))
      ((p.device k).seed a 0 d f g j) ((q.device k).seed a 0 d' f' g' j) := by
  unfold Device.seed
  split
  · intro n _ θ θ' hm x hx
    change (q.device k).emit (θ' a.tile 0) (θ' a.mask 0) 0 d' (f' θ') g' (perm π n)
      (θ' a.hard, φ.iso.pos x) = _
    rw [hr.mask_eq hm]
    exact h.emit (hr.shift hm) hs hd (hf θ) (hf' θ') (hi θ θ' hm)
      _ n (hr.hard_mirror hm) hx
  · exact AdditiveMatch.zero

end SnapMatch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate
