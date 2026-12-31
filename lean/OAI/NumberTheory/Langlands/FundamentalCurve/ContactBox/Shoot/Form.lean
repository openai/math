module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Pass
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Broad

/-!
# Wide slit reading
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot

open scoped Ac

open ArithmeticIntersections Arith Tower.Level
open scoped NNReal

variable [Projector] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level}
    (m : Shoot L)


variable {s t : ℝ} {F : Light L.K} {w : ℝ≥0}

/-- Membership in sector slots implies correct label. -/
def OnReel {n : Option Nat.Primes} (e : Sector (L.compactLaw n)) : Prop :=
  ∀ x ∈ e.area, x.label = n

lemma onReel_iff {e : Sector m.μ} :
    OnReel e ↔ e.area ⊆ MulAction.orbit L.Z m.χ := by
  rw [m.χ.orbit_eq]; rfl

abbrev atPoint {x : L.CompactPt} (hx : x.label = m.χ.label) : Shoot L :=
  { m with χ := x, away := fun k b => hx.symm ▸ m.away k b }

lemma covers_at {x : L.CompactPt} (hx : x.label = m.χ.label) (h : m.site.Covers s t F) :
    (m.atPoint hx).site.Covers s t F := by
  have r : (m.atPoint hx).site.period = m.site.period :=
    congrArg (fun n => (Place.ratEquiv.symm n).period) hx
  rwa [Site.Covers,r]

abbrev patchAt {μ : MeasureTheory.Measure L.CompactPt}
    (e : Sector μ) (x : L.CompactPt) (F : Light L.K) :=
  F.pr.restrict (e.meas.preimage (show Measurable (fun a : L.Z => a • x) by fun_prop))

/-- slit precursor, primal orientation. -/
def wide (e d : Sector m.μ) (s t : ℝ) (F : Light L.K) (w : ℝ≥0) :=
  (m.portL e s w _).down <|
    (m.arc d.tag).wCut (d.width t) (d.span t) ((m.hl e.tag).kernel w F.pr)

def front {n} (e : Sector (L.compactLaw n)) (s : ℝ) (F : Light L.K) (w : ℝ≥0) :
    Panel L ((m.hl e.tag).wire (e.width s)) :=
  fun x d => (x.read d).pre (m.port e.tag _ w)
    ((x.read d).sp ((m.hl e.tag).kernel w F.pr) ⊔
     (x.read d).sp (((m.hl e.tag).arc n).kernel w (e.span s)))

def spotAt {n} (e : Sector (L.compactLaw n)) (s : ℝ) (F : Light L.K) :
    Panel L ((m.hl e.tag).wire (e.width s)) :=
  fun x d => (x.read d).sp ((m.hl e.tag).kernel _ (patchAt e x F))

variable (hs : 0 < s) (ht : 0 < t) {e d : Sector m.μ} (he : OnReel e)
    (h : m.site.Covers s t F) (hw : s ≤ w)
include hs

lemma sectorFits : (e.width s : ℝ) ≤ s := by
  rw [e.width_eq hs.le]
  exact mul_le_of_le_one_left hs.le MeasureTheory.measureReal_le_one

include ht hw

lemma front_pass : m.Pass d t (m.wide e d s t F w) (m.front e s F w) := by
  unfold wide Plug.down portL
  dsimp only
  have fit := m.portDate hs.le (e := e) (w := w)
    (NNReal.coe_le_coe.mp ((m.sectorFits hs).trans hw))
  have r := m.runs.cylinder d.tag (d.date ht.le) (m.runs.kernel e.tag fit)
  rw [(m.runs.shows d.tag (d.date ht.le)).den_bot (d.full ht.le),sup_bot_eq] at r
  rw [← r]
  exact Pass.pre (m.port e.tag ..) (.sup (.wind _) (.wind _))

include he h

lemma front_spot {x : L.CompactPt} (hx : x.label = m.χ.label) :
    m.front e s F w x t = m.spotAt e s F x t := by
  let m' := m.atPoint hx
  change m'.front e s F w m'.χ t = m'.spotAt e s F m'.χ t
  revert e
  change ∀ {e : Sector (L.compactLaw m.χ.label)}, _
  rw [← (show m'.χ.label = m.χ.label from hx)]
  exact fun he => (m'.cutout_full hs ht (m.covers_at hx h) hw ((m'.onReel_iff).mp he) false).symm

lemma wide_unique (hd : OnReel d) {u : ℝ≥0} (hu : s ≤ u) :
    m.wide e d s t F w = m.wide e d s t F u := by
  exact le_antisymm
    ((m.front_pass hs ht hw).le ht (m.front_pass hs ht hu)
      (fun _ hx => (m.front_spot hs ht he h hw (hd _ hx)).le.trans
        (m.front_spot hs ht he h hu (hd _ hx)).ge))
    ((m.front_pass hs ht hu).le ht (m.front_pass hs ht hw)
      (fun _ hx => (m.front_spot hs ht he h hu (hd _ hx)).le.trans
        (m.front_spot hs ht he h hw (hd _ hx)).ge))

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot
