module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Deliver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Reserve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark.Harbor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Settling up for emission

ADS dann. Applying the exit reports and the through-axial
correction control to the charged target. We pay from the
long-residual edits in the deep pocket and from the short-residual
edits in the shallow pocket. The on-axis part of that correction
needn't be so tiny: it's needed only in regions of matching,
and there we will know exactly that there is no correction at all.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Place Engine Campaign Ark Step

variable [Request] [Design] [Forecast] [Zoom]
variable {i : G.Issue} {z : Slip}

theorem earned (i : G.Issue) (z : Slip) (x) :
    deckFee i.y z x ≤ 9.62 * z.year.P 2 ∧ deckFee i.y z x ≤ peak z := by
  unfold deckFee peak Year.P Year.p
  rw [show (1 : Year.Rank).val = 1 from rfl, show (2 : Year.Rank).val = 2 from rfl]
  split <;> eprice [z.pos]

variable [E.Size] [Socket] (o : Office (volume i))

/-- Through-balcony fee control. -/
def PocketPrice (Y₀ Y : Page (volume i)) (q : ℝ) (low : K) : Prop :=
  ∀ p : K4, i.d.Ap i.ann 608 (p 3) → Fuzzy low (p 2) →
    Fuzzy (p 2) (o.a.depth (-1)) →
      Price q (beam o .full Y 0 p - beam o .full Y₀ 0 p)

def BeamSlip (Y : Page (volume i)) : Prop :=
  ∀ p, Kiln.Walk (volume i) p → ∀ θ,
    beam o .full Y 0 p - beam o .full Y 0 (slide 0 θ p) =
      axis o .full Y 0 p - axis o .full Y 0 (slide 0 θ p)

/-- Final bill. -/
structure Sending {i : G.Issue} (bat : Bat i) (z : Slip) (o : Office (volume i))
    (s : Office.Seed (volume i)) (k Y : Page (volume i)) : Prop
    extends Boarded bat z o s k where
  valid : Valid o z (plate o k) (sunset (volume i)) Y
  moving : OnBeat (volume i) Y
  real : Whole (volume i) Y
  gantry : Gantry o z (plate o k)
  porch : Porch z o (total Y)
  deep : PocketPrice o (plate o k) Y (9.62*z.year.P 2) (0.4*i.d.Odiam)
  shallow : PocketPrice o (plate o k) Y (9.62*z.year.P 1) (0.5e-16*i.d.Ldiam)
  far {p} : Quay (volume i) p → i.ann.pocketChart p ∉ jamb o.a →
    axis o .full Y 0 p = axis o .full (plate o k) 0 p
  incoming : BeamSlip o (plate o k)
  outgoing : BeamSlip o Y

namespace Sending

local notation "bk" => volume i
variable {o} {bat : Bat i} {s : Office.Seed (volume i)} {k Y : Page (volume i)}
variable (r : Sending bat z o s k Y)

omit [E.Size] [Socket] in
private theorem deckbase (i : G.Issue) :
    floor (volume i) ≤ 1e-16 * i.d.Ldiam ∧
      0.5e-16 * i.d.Ldiam ≤ 1e-16 * i.d.Ldiam := by
  have p : 0 < 1e-18 * i.d.Ldiam := (floor_mark (volume i)).pos
  change 1e-18 * i.d.Ldiam ≤ _ ∧ _
  constructor <;> linarith only [p]

omit [E.Size] [Socket] in
private theorem deck_zone : deck i ⊆ zone bk :=
  fun _ hx => ⟨hx.1.1.trans_left (deckbase i).1, hx.1.2, hx.2⟩

def Current (o : Office (volume i)) (p : K4) : Prop :=
  i.d.Ap i.ann 610 (p 3) ∧ Fuzzy (p 2) (o.a.depth (-1))

variable {p : K4} (hp : Quay (volume i) p)

include r hp

private theorem live (hx : i.ann.pocketChart p ∈ jamb o.a) : Current o p := by
  obtain ⟨_,d,b⟩ := mem_jamb.mp hx
  have h := r.yard.shelter
  have s : Fuzzy (p 2) (o.a.depth (-0.4)) := h.level hp ▸ d
  exact ⟨(Dial.admit_pocket h.regular hp.band).mp (b.mono (bk).yr.nextScale.Δ_pos.le (by norm_num)),
    s.trans_right h.edge_fund.lt.le⟩

private theorem price (c : Current o p) : Mark bk (p 2) := by
  have h := r.yard.shelter
  exact span (floor_mark bk) h.edge_fund.right (h.level hp ▸ hp.zone.1) c.2

private theorem target :
    ∀ j, Price (deckFee i.y z (p 2)) (axis o .full (plate o k) 0 p j - bat.j 0 p j) :=
  fun j => (r.arm.aim _ hp.band hp.zone j).mono (earned _ _ _).2

private theorem aim
    (pass : Fuzzy (2e-6 * i.d.W) (p 2) ∨ ¬ i.d.Admit i.ann 610 (i.ann.pocketChart p)) :
    ∀ j, Price (deckFee i.y z (p 2)) (axis o .full Y 0 p j - bat.j 0 p j) := by
  have no : ¬Current o p := by
    intro c
    rcases pass with f|a
    · exact (r.price hp c).not_W 2e-6 (by norm_num) (by rw [real_scientific]; exact f)
    · exact a ((Dial.admit_pocket r.yard.shelter.regular hp.band).mpr c.1)
  rw [r.far hp (mt (r.live hp) no)]
  exact r.target hp

private theorem base_axial (small : Fuzzy (p 2) (3e-6*i.d.W)) (θ) :
    Price (deckFee i.y z (p 2))
      (axis o .full (plate o k) 0 p - axis o .full (plate o k) 0 (slide 0 θ p)) := by
  obtain ⟨_,c⟩ := r.charged
  intro j
  apply (r.target hp j).sub_trans
  rw [j_still_slide r.yard.shelter c hp small 0 θ]
  simpa [slide] using (r.target (r.yard.shelter.shift hp 0 θ) j).sub_symm

omit hp in
private theorem fee (now : Current o p) (low : Fuzzy (1e-16 * i.d.Ldiam) (p 2)) :
    Price (deckFee i.y z (p 2)) (beam o .full Y 0 p - beam o .full (plate o k) 0 p) := by
  have ap := now.1.mono (bk).yr.nextScale.Δ_pos.le (show (608:K) ≤ 610 by norm_num)
  by_cases shallow : Fuzzy (p 2) (0.42*i.d.Odiam)
  · apply (r.shallow _ ap (low.trans_left (deckbase i).2) now.2).mono
    unfold deckFee
    rw [ite_eq_left shallow]
    unfold Year.P Year.p
    rw [show (1 : Year.Rank).val = 1 from rfl]
    eprice [z.pos]
  · have _pos : 0 < 10*i.d.Odiam := (ten_gap bk).right.pos
    have d : Fuzzy (0.4*i.d.Odiam) (p 2) := by
      rcases le_total (p 2) (0.4*i.d.Odiam) with h|h
      · exact (shallow (.of_le (h.trans (by linarith only [_pos])))).elim
      · exact .of_le h
    exact (r.deep _ ap d now.2).mono (earned i z _).1

/-- The through-axial price at deck, now with acquired correction. -/
theorem axial (low : Fuzzy (1e-16 * i.d.Ldiam) (p 2))
    (small : Fuzzy (p 2) (3e-6*i.d.W)) (θ) :
    Price (deckFee i.y z (p 2))
      (axis o .full Y 0 p - axis o .full Y 0 (slide 0 θ p)) := by
  have t := r.base_axial hp small θ
  have same : Current o (slide 0 θ p) ↔ Current o p := by simp [Current, slide]
  by_cases now : Current o p
  · have w : Kiln.Walk bk p :=
      ⟨now.1.mono (bk).yr.nextScale.Δ_pos.le (by norm_num), (r.price hp now).cost.price⟩
    have f := r.fee (same.mpr now) (by simpa [slide] using low)
    rw [show slide 0 θ p 2 = p 2 by simp [slide]] at f
    rw [← r.incoming p w θ] at t
    rw [← r.outgoing p w θ]
    exact ((r.fee now low).sub_trans t).sub_trans f.sub_symm
  · have q := r.yard.shelter.shift hp 0 θ
    rw [r.far hp (mt (r.live hp) now), r.far q (mt (r.live q) (mt same.mp now))]
    exact t

omit hp in
theorem harbor [BoilerTheory] : Harbor bat z o Y where
  legal := r.valid.toLegal
  moving := r.moving
  real := r.real
  porch := r.porch
  support := (r.started r.valid).1
  price := (r.started r.valid).2.mono (by
    change (bk).f * (bk).page.v 233.38 ≤ _
    eprice [(bk).yr.pos])
  earns a X h θ :=
    (r.gantry.vacuum ⟨Age.dawn_valid (Nat.succ_pos _) le_rfl, by
      simp [Age.dawn, Age.late]⟩ r.valid a (θ,X) (deck_zone h)).mono (earned _ _ _).1
  aim h g := r.aim ⟨h,deck_zone g⟩
  axial h g := by
    have q : Quay bk _ := ⟨h,deck_zone g⟩
    exact fun small θ j => r.axial q (r.yard.shelter.level q ▸ g.1.1) small θ j

end Sending

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band
