module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gilt.Lode
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.StrokeCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking.Letterpress

/-!
# Clearing a band

One positive denominator for the finite width: the same arithmetic
arrow does all the local columns, at all coefficient primes and precisions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gilt
open _root_.CategoryTheory CategoryTheory SharedCat P3.Raw Pin Fax

namespace Ore

variable {C : Context} {m : Fax.Msg} {X : Ribbon} {W : WX C}
variable {p : W.Pose} {c β : ℝ} {d : ℕ} [Subsingleton W.α]
variable (f : Ore m β c p.root d)
variable (x : p.Lays (fun _ => X.tag 1)) (y : p.Lays (fun _ => X.prim m.A c))
variable (s : W.Probe)

local notation "v" => W.snow m.p
local notation "k" => W.layer 0
local notation "l" => W.layer β

set_option maxHeartbeats 30000

attribute [local irreducible] BSD.P2.Γ BSD.P2.Γmap
attribute [local instance_reducible] QSlot Matrix.map Matrix.of Equiv.refl

lemma rel :
    ((x.frost_slot v (l-k)).test s).Rel ((y.frost_slot v (l-k)).test s)
      (f.toDrop.slot x y) (peel m x β d s c) := by
  rw [peel_desc m x β d s f.loaded]
  exact (m.source_solid W p.root (dur 0 β)).rel_descend
    (m.target_solid W p.root (dur 0 β) c)
    (x.frost_slot v (l-k)) (y.frost_slot v (l-k)) (restrict m x β) s (f.trace s)

attribute [local irreducible] Sat.Γ

omit [Subsingleton W.α] in
private lemma tracks_of
    (g : Sat (x.sysR v (l-k)) (y.sysR v (l-k)) 0)
    (h : Sat
      (QSlot (s.sense.X 1) (s.cuts W.dial (m.ps 0 β x)))
      (QSlot (s.sense.X (m.word p.root c)) (s.cuts W.dial (m.ps 0 β x))) 0)
    (r : ((x.frost_slot v (l-k)).test s).Rel ((y.frost_slot v (l-k)).test s) g h) :
    WX.Box.Tracks s (x.solidB v k l) (y.solidB v k l)
      (g.Γ.app (x.top ((v).single (-k))) (y.top ((v).single (-k)))
        (x.same_top y _))
      (h.Γ.app (x.bTop s v k) (y.bTop s v k) (add_zero _).le) :=
  WX.Box.tracks_Sat s (x.solidB v k l) (y.solidB v k l) (f := g) (g := h) r (x.same_top y _)

lemma tracks :
    WX.Box.Tracks s (x.solidB v k l) (y.solidB v k l)
      (f.toDrop.onSlot x y ((v).single (-k))) (peelHere m x y β d s) :=
  tracks_of x y s (f.toDrop.slot x y) (peel m x β d s c) (rel f x y s)

abbrev pane (i : W.α) :
    rawBand C (X.tag 1) m.p β ⟶ rawBand C (X.prim m.A c) m.p β :=
  x.shutter y v k l k l i (f.toDrop.onSlot x y _)

lemma peer :
    (x.bandChart s v k l).peer (y.bandChart s v k l) (peelHere m x y β d s) =
      s.raw.map (pane f x y s.i) :=
  (x.bandFilm v k l s.i).peer_send s (y.bandFilm v k l s.i)
    (tracks f x y s)

lemma nib :
    (listensAt s).map (pane f x y s.i) =
      viewed m x y β d s :=
  congrArg (reader s).map (peer f x y s).symm

lemma ink (i : W.α) :
    C.Q.map (pane f x y i) = f.toDrop.dab x y i :=
  f.toDrop.shutter x y i

end Ore

set_option maxHeartbeats 30000

variable {C : Context} {X : Ribbon} {Y : Primary}
variable (m : Marking Y) (D : Sheet C) (hx : X.Valid C)
variable (c β : ℝ) (q : Nat.Primes)

abbrev brush :
    D.lamp.rational ⟶ (rawBand C (X.prim m.E c) q β).rational :=
  (m.stroke D X c (.finite q)).app (m.stroke_depth D hx c _) β

lemma brush_eq :
    brush m D hx c β q =
      C.Q.map (flare (X := X) (m.msg q) β D) ≫ m.bleach C q X c 0 β :=
  m.stroke_bleach D hx c q le_rfl β

theorem clear_band :
    ∀ᶠ d in clears, (m.msg q).Loaded (dur 0 β) c d ∧
      ∀ (p : Press (m.msg q) C X c),
      ∃ g : D.lamp ⟶ rawBand C (X.prim m.E c) q β,
        g.rational = d • brush m D hx c β q ∧
        ∀ ℓ n, (channel C ℓ n).map g = p.leaf β d D ℓ n := by
  filter_upwards [lode C (m.msg q) β c] with d h
  refine ⟨h.1, fun p => ?_⟩
  let := p.tiny
  obtain ⟨f⟩ := h.2 p.W ⟨p.idx⟩ p.pose.root
  refine ⟨flare (m.msg q) β D ≫ f.pane p.x p.y p.idx, ?_, fun ℓ n => ?_⟩
  · change C.Q.map _ = _
    rw [C.Q.map_comp, f.ink, m.bleach_dab C q X c 0 β p.x p.y f.toDrop p.idx,
        brush_eq, Preadditive.comp_nsmul]
  · change (listensAt (probe p.W p.idx ℓ n)).map _ = _
    rw [Functor.map_comp]
    exact congrArg (_ ≫ ·) (f.nib p.x p.y (probe p.W p.idx ℓ n))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gilt
