module

public import OAI.NumberTheory.Langlands.BaseDual
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Last
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.PinBroker.Kiln
public import OAI.NumberTheory.Langlands.LatticeModifications.RepLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Till.Theory
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Tripod.Gear
import OAI.NumberTheory.Langlands.Clime
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Die
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Plaid.Smooth
import OAI.NumberTheory.Langlands.PriceCuts

public section

noncomputable section

/-!
## Playing the last card

Apply the warranty trial at a sufficiently wide Grid and
the chassis-smoothed climatological gauge.
The consequence needed is sobriety; see Kiln.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.PinBroker

open _root_.CategoryTheory _root_.MeasureTheory LatticeModifications PIT Supply DG Galley Probe
open Podium Laureate Stitch Till Telemetry

-- Convert consensus blurring (displayed comparison) to
-- exclusion of proxy discrepancy, with margin.
private lemma sober {K : Ac.{0}} [Tensor K] {S : Store.{0}} {ι J : Type}
    {U : UFrame ι} {V : UFrame J} [Serre.Available.{0}]
    {x : Brine K S U} {y : Brine K S V}
    {z : Galley.Bow x} {w : Galley.Bow y} {F : Face} {L : Galley.Layout S}
    {r : Derby z w F L}
    {Z W : Type} [Group Z] [TopologicalSpace Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {c : Cup r} {s : Climate Z W} {T}
    {v : W →ₗ[ℝ] (r.o.D.Obj → ℝ)}
    (h : Consensus c s T v) : Sobers c s T v := by
  intro X f through m bill t ne gap
  choose g known using fun i => (h.1 i m).exists
  have blur := h.2 m bill _ known
  have eqn (i) : g i X = v m (f i) := (known i).2 _ _ (through i).some
  rcases ne.lt_or_gt with neg|pos
  · obtain ⟨Y, sy⟩ := c.C.triCat.exists_susp X
    apply blur.prevents Y _ (half_pos (neg_pos.mpr neg))
    intro i j yes no
    rw [(known i).1.1.susp sy, (known j).1.1.susp sy, eqn, eqn]
    have a := gap i
    have b := gap j
    rw [ite_eq_left yes, abs_of_neg neg] at a
    rw [ite_eq_right no, abs_of_neg neg] at b
    linarith only [abs_le.mp a, abs_le.mp b]
  · apply blur.prevents X _ (half_pos pos)
    intro i j yes no
    rw [eqn, eqn]
    have a := gap i
    have b := gap j
    rw [ite_eq_left yes, abs_of_pos pos] at a
    rw [ite_eq_right no, abs_of_pos pos] at b
    linarith only [abs_le.mp a, abs_le.mp b]

section

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Link a o}
    {σ : ℕ → ℕ} {d : ℕ} {x y : Panel}
    [Db.Law] [PricingAPI] [RoofLaw] [MintLaw]

variable {Z W : Type} [Group Z] [TopologicalSpace Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [MeasurableSpace Z] [IsTopologicalGroup Z] [LocallyCompactSpace Z] [T2Space Z]
    [BorelSpace Z] {μ : Measure Z} [μ.IsHaarMeasure] [complete : CompleteSpace W]
    {l : Z → ℝ} {s : Climate Z W} {T : Set W}

-- Warranty recourse from a successful trial.
private lemma recall
    (good : Successful W μ e x y d (stroke r) (Author μ e x y d) (Author μ e y x d))
    {v : W →ₗ[ℝ] ((o.dock x.F (big r)).D.Obj → ℝ)}
    {w : W →ₗ[ℝ] ((o.dock y.F (big r)).D.Obj → ℝ)}
    (fx : Bill.Sound ((o.dock x.F (big r)).price (fun _ => Complex.I)) v)
    (fy : Bill.Sound ((o.dock y.F (big r)).price (fun _ => Complex.I)) w)
    (wx : ∀ G, Warrant e x y d G s μ T v w (Author μ e x y d))
    (wy : ∀ G, Warrant e y x d G s μ T w v (Author μ e y x d))
    (gauge : Detect.Extract.Gauge μ l) (texture : Plaid.Texture l μ)
    (pair : e.Beside σ d x y) (ore : Arch.Quarry a.br) :
    Recourse e σ d x y s T v := by
  intro g Λ _ u p ax ay mx my cx cy ex ey key
  let span (p : Panel) := ∑ i : p.F, σ i.val.1
  let G : Sweep.Grid := ⟨max d (max (span x) (span y)), _, le_rfl⟩
  have md : d ≤ G.d := le_max_left ..
  have dx : span x ≤ G.d := le_trans (le_max_left ..) (le_max_right ..)
  have dy : span y ≤ G.d := le_trans (le_max_right ..) (le_max_right ..)
  exact sober (good gauge texture md pair ore key
    (ax := ax) (ay := ay) (wx := mx) (wy := my) (cy := cy)
    ⟨ex.paso, ex.prize, ex.glows, dx, fx⟩
    ⟨ey.paso, ey.prize, ey.glows, dy, fy⟩
    (wx G) (wy G)).1

end

-- Can focus on compactum and still test booked angles.
open MGL FieldSetup Space in
private lemma ample {F : Type} [Field F] [NumberField F] (S : FieldSetup F) :
    Ample (climate S) (fun T => ∃ A, IsCompact A ∧ T = focus S A) := by
  intro w ε pos
  obtain ⟨A, cpt, v, ok, gap, -⟩ := Space.approx w (half_pos pos)
  obtain ⟨s, cs, nb⟩ := exists_compact_mem_nhds (1 : Offset S.n F)
  refine ⟨v, ?_, _, ⟨_, isCompact_wash cpt cs, rfl⟩, booked_wash ok nb⟩
  rw [dist_comm]
  exact gap.trans_lt (half_lt_self pos)

/-- The trial assumption for arbitration. -/
@[expose] def Prosperity : Prop :=
  ∀ {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Link a o} {d : ℕ} {x y : Panel}
    [Db.Law] [PricingAPI] [RoofLaw] [MintLaw] [S.Pulls] [a.U.CI] [o.U.CI]
    {Z W : Type} [Group Z] [TopologicalSpace Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [MeasurableSpace Z] {μ : Measure Z},
    Successful W μ e x y d (stroke r) (Author μ e x y d) (Author μ e y x d)

/-- Collision of any eruption (paid) with warranty. -/
theorem play
    [ArchLaw] [SlotLaw] [Arch.WardAPI] [BUP.Law]
    [Recording.HasReadPerm.{0}] [Price.MultiPullAPI]
    [ComparisonAPI] [Rollout.Tools] [SealLaw] [PrismLaw] [BrewLaw] [InkLaw]
    [Stock.StepLaw] [Base.HaveDual] [HaveOkLie]
    (prosper : Prosperity) : LastLaw := by
  constructor
  intro F _ _ g _ _ _ _ _ _ _ _ W I U α b _ _ _ _ _ _ v ex hb insurance
  obtain ⟨t⟩ := tripods b
  have h := insurance t
  have : t.a.U.CI := main_ci
  have : t.o.U.CI := ‹U.CI›
  have pair := t.beside hb false
  refine ⟨t, fun q re im => contained pair (t.adjustable ex hb) (t.whole hb)
    (ample g.setup) ⟨fun _ => Complex.I, by simp⟩ (h.paid false) ?_ re im⟩
  rintro T ⟨A, cpt, rfl⟩
  obtain ⟨_, ⟨gauge⟩, texture⟩ := Plaid.smooth (HaveOkLie.law g.setup).chart_ok
  exact recall (W := g.setup.Space)
    (complete := by exact g.setup.isClosed_spa.isComplete.completeSpace_coe)
    prosper (h.paid false) (h.paid true)
    (fun G => h.warrant false G A cpt)
    (fun G => h.warrant true G A cpt)
    gauge texture pair t.quarry

end OAI.NumberTheory.Langlands.ArithmeticShtukas.PinBroker
