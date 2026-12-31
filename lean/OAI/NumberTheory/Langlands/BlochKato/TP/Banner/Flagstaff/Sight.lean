module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff.Horizon
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Shines.Glass
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink.Goalie.Witness
public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff.Site.Patch

/-!
# Reading a tail via finite local answers
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff

open Studio Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

/-! ## Tracing a difference and descending it -/

section

open Horizontal _root_.Filter

variable {A : Aura K} {R : Rates K} {I : Batch} {d : HD I K}
  {f : RowSeq I (Paint K)}

def Watch (s : A.Shines R) (q : QBatch I) (t : A.Tableau d f)
    (x : (A.dust I).X.A) (r : A.Tracing I) : Prop :=
  ∃ u : (A.dust I).X.W d, u.val = x ∧
    ∃ y, (s.lit q t.high).lightWin.Rep Flash y u ∧
      s.toStageLights.Traces q t y r

namespace Watch

variable {s : A.Shines R} {q : QBatch I} {t : A.Tableau d f}
  {x : (A.dust I).X.A} {r : A.Tracing I}

lemma of_rubbing {z x} (rep : (s.rubbing q t).Rep Flash z x) :
    Watch s q t x (fun ω i => (A.T.rep z ω i).val) := by
  refine ⟨_, rfl, _, ?_, s.traces_symm q t z⟩
  apply (s.rubbing_rep q t).mp
  rw [LinearEquiv.apply_symm_apply]
  exact rep

lemma sub {x' r'} (u : Watch s q t x r) (u' : Watch s q t x' r') :
    Watch s q t (x - x') (fun ω i => r ω i - r' ω i) := by
  obtain ⟨u, rfl, y, rep, hy⟩ := u
  obtain ⟨u', rfl, y', rep', hy'⟩ := u'
  exact ⟨_, Submodule.coe_sub _ u u', _, rep.sub rep', hy.sub hy'⟩

lemma up (u : Watch s q t x r)
    {d' f'} (t' : A.Tableau d' f') (le : d ≤ d') :
    Watch s q t' x r := by
  obtain ⟨u, rfl, y, rep, hy⟩ := u
  exact ⟨_, (A.dust I).X.Wup_val le u, _,
    (s.lit q t.high).up den_flash rep (s.lit q t'.high) le, hy.rise t' le⟩

private lemma mem
    {B J : Type} [Ring B] [PartialOrder J] {F : Fabric B J} {a : Dust F}
    {b b' : J} (l : a.Lit b) (l' : a.Lit b') (le : b' ≤ b)
    {y x} (rep : l.lightWin.Rep Flash y x)
    {z : F.W b'} (e : z.val = y.val) :
    x.val ∈ a.X.W b' := by
  rw [← show F.Wup le z = y from Subtype.ext e] at rep
  obtain ⟨w, -, hw⟩ := l'.descend den_flash l le rep
  rw [← hw]
  exact w.property

lemma descend (u : Watch s q t x r)
    {d' f'} (t' : A.Tableau d' f') (le : d' ≤ d)
    (m : ∀ᶠ ω in A.T.env, ∀ i, r ω i ∈ A.D.X (dark _) (f' (A.T.idx ω) i).1) :
    x ∈ (A.dust I).X.W d' := by
  obtain ⟨u, rfl, y, rep, hy⟩ := u
  obtain ⟨z, -, e⟩ := hy.descend t' m
  exact mem (s.lit q t.high) (s.lit q t'.high) le rep e

end Watch

end

/-! ## Comparing via finite matches -/

open Aura Gait Horizontal _root_.Filter ED

namespace Horizon

variable {A : Aura K} {S : Finset (Place ℚ)} {I : Batch} (c : Horizon A S I)
local notation "d₀" => Cadre.baseline A.D S

variable {R : Rates K} {d : Type} [Fintype d] {χ : Chime K d}

abbrev panel : RowSeq I (Paint K) := fun n (_ : I n) => rect ((c.site n).page)

/-- The finite page matches normalized marker answers. -/
def Matches (r : A.Rink R χ) (p : d → GaussRat)
    {n : ℕ} (u : A.shot n) (y : A.D.X (dark n) (c.site n).page) : Prop :=
  (c.site n).Reads (fun v =>
    r.hit n c.x p v (c.site n).h u - r.hit n c.x p (firstPlace S) 1 u) y

def InSight (r : A.Rink R χ) (p : d → GaussRat)
    (w : A.T.Obj (A.volley I)) (z : A.T.Obj (A.etch c.panel)) : Prop :=
  ∀ᶠ ω in A.T.env, ∀ i, c.Matches r p (A.T.rep w ω i) (A.T.rep z ω i)

variable {s : A.Shines R} {a : A.Alloy} {r : A.Rink R χ} {q : QBatch I}
  (g : r.Goalie s a q S)

lemma sight (hx : r.active c.x) {p} (hp : OnPitch χ p)
    {w t} (ht : (r.lamp.drum I).Rep 1 w t)
    {tf : A.Tableau c.page c.panel}
    {z y} (hy : (s.rubbing q tf).Rep Flash z y)
    (sight : c.InSight r p w z) :
    ((A.dust I).X.up ∅ c.covered).H 1 (g.fund c.x p c.h t) =
      (d₀).codec (A.dust I).X c.x c.stripe y := by
  rw [g.fund_tail]
  refine c.read (s.boarded q).X_use.loom.toAligned (g.fits hx hp t) ?_
  intro v mv
  let root := A.perch_table (x := c.x) (v := firstPlace S) (I := I) le_rfl HB.draw_one
  have crit : ∀ {v₀ h i f}, 1 ≤ h → Draw h i →
      ∀ tg : A.Tableau (perch c.x Y.berth v₀ h) f,
      Watch s q tg ((g.pin c.x p t).pivot v₀ h) (r.ray I c.x p v₀ i w) := by
    intro v₀ h i f hh hi tg
    refine ⟨_, rfl, ?_⟩
    simpa only [mul_one] using g.critical hx hp Den.one ht hh hi tg
  let tab := c.rise_tab v
  have root_le : perch c.x Y.berth (firstPlace S) 1 ≤ c.rise v := by
    simpa [perch, pun] using! add_nonneg c.room_nn (c.roost_nn v)
  have u := (Watch.of_rubbing hy).up tab (c.page_le v)
  have u₁ := (crit c.h_one c.h_draw (c.roost_tab v)).up tab (le_add_of_nonneg_left c.room_nn)
  have u₂ := (crit le_rfl HB.draw_one root).up tab root_le
  exact (u.sub (u₁.sub u₂)).descend (c.kernel_tab v) (sub_le_self _ (c.q_nn v))
    (sight.mono fun _ m i => m i v mv)

end Horizon

end OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff
