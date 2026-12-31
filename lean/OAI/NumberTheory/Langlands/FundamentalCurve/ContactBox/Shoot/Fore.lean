module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.PlaceWire
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Slit
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcLattice
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcSpot

/-!
# Compatibility of raw cuts with age prefixes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot

open scoped Ac

open ArithmeticIntersections Arith Tower.Level
open scoped NNReal

variable [Projector] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level}
    (m : Shoot L)

open Ctx

variable {e : Sector m.μ} {s t u : ℝ}

def Fore (e : Sector m.μ) (s u : ℝ) {X} (x y) :=
  (m.portR e s (e.width u) X).up x = y ⊔ (m.portR e s (e.width u) X).den

local notation "W" => Reel.W m.reel
local notation "putₛ" => put W L.unary.ten
local notation "leafₛ" a:arg => leaf (e.rate.slot a)

omit [T.Valid] [Projector] in
lemma fore_place {A B : Ctx Cartridge} (i : A.Emb B)
    {x y} (h : m.Fore e s u (X := A.eval W) x y) :
    m.Fore e s u (X := B.eval W)
      (putₛ (i.pair (.refl (leafₛ s))) x)
      (putₛ (i.pair (.refl (leafₛ u))) y) := by
  let f : Mor ((leafₛ s).eval W) ((leafₛ u).eval W) := m.port e.tag _ _
  let p : BoundedLatticeHom (L.unary.pred (A.eval W ⊗ₒ (m.hl e.tag).wire (e.width u)))
      (L.unary.pred (B.eval W ⊗ₒ (m.hl e.tag).wire (e.width u))) := putₛ (i.pair (.refl (leafₛ u)))
  have d := congrArg p h
  have den : p (m.portR e s (e.width u) _).den =
      (m.portR e s (e.width u) _).den :=
    put_lcyl _ _ i _
  rw [Plug.up,map_sup,map_sup,den] at d
  exact (congrArg (· ⊔ _) (map_put _ _ f i x)).trans d

variable (hs : 0 < s) (k : s ≤ u)
include hs k

lemma fore_slit (he : OnReel e) {d : Sector m.μ} (hd : OnReel d) (ht : 0 < t) (F) :
    m.Fore e s u (X := m.wire d.tag (d.width t))
      (L.unary.map (tBraid ..).hom (m.slit e d s t F))
      (L.unary.map (tBraid ..).hom (m.slit e d u t F)) := by
  rw [← m.slit_prefix hs ht he hd k,m.braid_down]
  exact Plug.up_down _ (m.portFits hs.le (e.width_mono k) _) _

lemma fore_project {X} (x : Reel.KeyIn L.unary X) :
    m.Fore e s u (X := X) (m.reel.project e s x) (m.reel.project e u x) := by
  have hu := hs.le.trans k
  have g := m.runs.shows e.tag (e.date hu)
  have a := Arc.spot_earlier e.meas hs.le k
  cases x with
  | inl x =>
    exact (m.port_up hs.le (e.width_mono k) (e.date hs.le).self x).trans
      (g.restrict a g.self x).symm
  | inr t =>
    have h := g.den_inf (e.earlier hu t) a X
    have eq : e.atTime u t ⊓ e.span s = e.atTime s t := by
      ext y
      by_cases b : y ∈ e.area
      · simp [Sector.atTime, Sector.span, Arc.spot,b,min_assoc,min_eq_right k]
      · simp [Sector.atTime, Sector.span, Arc.spot,b]
    erw [eq] at h
    exact (m.port_up_den hs.le (e.width_mono k) (e.earlier hs.le t) X).trans h

omit k in
lemma project_zero (X) : m.reel.project e s (U := X) (.inr 0) = ⊤ := by
  change (m.arc e.tag).den _ (e.atTime s 0) _ = _
  have h : e.atTime s 0 = 0 := by
    ext y; simp [Sector.atTime,Sector.span,Arc.spot,min_eq_left hs.le]
  rw [h]
  exact (m.runs.shows e.tag (e.date hs.le)).den_zero _

omit [Projector] [T.Valid] in
lemma project_span (X) :
    m.reel.project e u (U := X) (.inr s) = (m.portR e s (e.width u) X).den := by
  change (m.arc e.tag).den _ (e.atTime u s) _ = _
  rw [Sector.atTime,max_eq_left hs.le,min_eq_left k]

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot
