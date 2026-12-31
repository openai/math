module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Kernel.Deck.Storm
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Beams
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Configure gate estimates

Paper III Part N. Two decks: day rig and active band rig.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

section
variable [Scale]

namespace Kernel

/-- Deck with wide steps a horizontal disk of size R⁻¹. -/
def Deck.disks {Ω : Set AsymptoticVector3} (o : OpenRep Ω)
    (A : Set AsymptoticVector3) (R D H : ℝ) (c : 𝓡)
    (hr : 1 ≤ R) (hd : R ≤ D) (hb : 1 ≤ H) (hc : ‖c‖ = H⁻¹)
    {U} (hs : U ⊆ hor R) : Deck :=
  ⟨Ω, A, D, H, U, hor R, c, o, hr.trans hd, hb, hc, hs, fun _ h => h.1,
    hor_subset (inv_anti₀ (zero_lt_one.trans_le hr) hd)⟩

/-!
## Day rig
-/

section
variable [p : Params] [HarmonicTransfer.FarApart]
variable {v : Venue} {U : Set AsymptoticVector3}

/-- Day rig. U is the set of thin steps (`∅` or `thin`). -/
def rig (h : v.OK) (m : U ⊆ thin) (A : Set AsymptoticVector3) : Deck :=
  Deck.disks h.board.openΩ A (cost 549) (cost 674) bandwidth
    (cpowN (-(p.B 800 * 0.997)))
    (one_le_cost _) (by tfast) one_le_bandwidth
    (by rw [norm_cpowN, Real.exp_neg]) (m.trans thin_width)

/-- Day rig with full horizontal band. -/
abbrev banded (h : v.OK) := rig h Subset.rfl

theorem dense (h : v.OK) : ∀ {A}, (banded h A).Dense :=
  fun {_} _ hw => hor_scale hw.1 (width_small hw) (Real.exp_pos _)

variable {g : Vie} {c : Cut} {t : 𝓡}

/-- Conditions for sending through a day. -/
structure Fair (h : v.OK) (m : U ⊆ thin) (vws : Bool → View)
    (t : 𝓡) (δ : ℝ) (A : Set AsymptoticVector3) :
    Prop where
  air : (rig h m A).Air (fun i => (vws i).g.shot t) δ
  dir (n) : (rig h m A).Pay δ A 10 (fun i => (vws i).dir n) (rig h m A).P

/-- Mast data for an individual rig. -/
private structure Supplies (h : v.OK) (m : U ⊆ thin)
    (r : View) (t : 𝓡) (A : Set AsymptoticVector3) : Prop where
  seed : (rig h m A).Seed (r.g.shot t)
  dir (i) : Tab (rig h m A).mast (r.dir i) (cost 674)

variable {h : v.OK} {m : U ⊆ thin} {A : Set AsymptoticVector3}

private theorem plant {d : Drum}
    (ht : t ∈ v.b.U) (ht' : t ∈ d.span)
    (hv : g.OK v.b) (hr : g.Rate (d.box v.b) (cost 545))
    (hs : Steady v.b.Ω width (slice g.Y t))
    (p : (d.spatial v.b.Ω).Gives (rig h m A).mast) :
    (rig h m A).Seed (g.shot t) :=
  let bill := hr.Y.prod (hr.L.prod (hr.density.prod hr.inverse))
  ⟨hv.shot ht, hs,
    ((bill.slice ht ht').restrict p).mono (show _ ≤ cost 674 by tfast)⟩

private theorem width_ball : width ⊆ ball (cost 545) :=
  Drum.Gives.sunny_comparison.thin 0

private theorem day (b : Day v g) (ht : t ∈ wide) : Supplies h m (smoothView g) t A := by
  refine ⟨plant (h.wide ht) ht b.vie b.rate (b.move.steady ht width_ball)
    ⟨.rfl, .rfl, ?_, .inr (.inl rfl)⟩,
    fun i => (Tab.const _).mono ((fixed_unit i).le.trans (one_le_cost _))⟩
  rintro _ v (hv | ⟨_, hv⟩)
  · exact width_ball hv
  · exact le_trans hv (show (cost 674)⁻¹ ≤ (cost 545)⁻¹ by tfast)

private theorem comp_box :
    (comparison.spatial v.b.Ω).Gives (rig h m ∅).mast :=
  ⟨.rfl, .rfl, fun _ _ hv => hv.resolve_right (fun e => e.1), .inr (.inl rfl)⟩

private theorem cleared_box :
    ((cloudy v).spatial v.b.Ω).Gives (rig h m ∅).mast :=
  Drum.Gives.cloudy_comparison.spatial.trans comp_box

private theorem cleared (b : ClearDay v c) (ht : t ∈ wide) : Supplies h m c.v t ∅ :=
  have s : width ⊆ hor (cost 545) := fun _ hv => ⟨hv.1, width_ball hv⟩
  ⟨plant (h.wide ht) ht b.vie b.rate (b.move.steady ht s) cleared_box,
    fun i => ((b.tab_dir i).restrict cleared_box).mono (one_le_cost _)⟩

theorem fair_day (b : Day v g) (ht : t ∈ wide) (d : (rig h m A).Dense ∨ A = ∅) :
    Fair h m (fun _ => smoothView g) t 1 A :=
  have s : Supplies h m (smoothView g) t A := day b ht
  ⟨s.seed.air d, fun i => .same zero_le_one (Deck.mast_plus (s.dir i) _)⟩

theorem fair_compare (b : Matchup v g c) (ht : t ∈ wide) :
    Fair h Subset.rfl (fun i => cond i c.v (smoothView g)) t (Real.sqrt fine) ∅ := by
  let s (i : Bool) := cond i c.v (smoothView g)
  have e i : Supplies h Subset.rfl (s i) t ∅ := by
    cases i
    · exact day b.day ht
    · exact cleared b.clear ht
  have ht' := h.wide ht
  have pos : 0 < fine := Real.exp_pos _
  have ep := Real.sqrt_pos.mpr pos
  have el : Real.sqrt fine < 1 := by tfast
  have bill := b.companion.Y.prod
    (b.companion.L.prod (b.companion.density.prod b.companion.inverse))
  have sm : fine ≤ Real.sqrt fine * cost 674 := by tfast
  refine ⟨⟨fun i => (e i).seed, .inr rfl, ep, fun _ => ⟨dense h, el, ?_⟩,
    ((bill.slice ht' ht).restrict comp_box).mono (by rw [max_self, max_self, max_self]; exact sm)⟩,
    fun i => Deck.mast_pay (fun j => (e j).dir i) ep.le
      (((b.clear.dir i).restrict cleared_box).mono sm) _⟩
  rw [Real.sq_sqrt pos.le]
  exact b.step _ ht

theorem coef_plus {f} (u : Coef v f) :
    PlusTab ((rig h m A).box 10) A (rig h m A).jump f (rig h m A).P := by
  have e : bandwidth⁻¹ ≤ (cost 674)⁻¹ := by tfast
  have j : (rig h m A).jump ∈ ball (cost 674) := by
    change ‖_‖ ≤ _
    rw [Deck.jump, norm_smul, Deck.lift_cost, norm_asymptoticUnitVec, mul_one]
    exact e
  have s : ((body 10).spatial v.b.Ω).Gives ((rig h m A).box 10) :=
    ⟨.rfl, .rfl, fun _ => m, .inl ⟨.rfl, le_rfl⟩⟩
  have o := h.board.openΩ.isOpen
  have cv {z : AsymptoticVector3 → Duo} (g : Tab (Box.jet v.b.Ω (ball (cost 674))) z (cost 674)) :
      Tab ((rig h m A).box 10) z (rig h m A).P := by
    refine ((Tab.spatial_body (d := design (cost 674) geometryPace) g 10
      (one_le_cost _) e (fun _ => hor_ball)).restrict s).mono ?_
    rw [← pow_succ]
    exact pow_le_pow_right₀ (one_le_cost _) (show 10 + 1 ≤ 20 by decide)
  exact ⟨o, cv u.tab, (cv (u.tab.thin_dirDerivWithin o (fun _ _ _ => j))).window A⟩

/-!
## Day estimates
-/

/-- Price of a run, before applying mask gains. -/
private abbrev price := (cost 674 ^ 20) ^ 42

private theorem affordable : price ≤ cost 674.1 := by tfast

variable [NearlyInternal.ColKernelTheory]

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
variable {lo hi : ℕ}

/-- Combine runs on smooth geometry (including vertical step)
with comparison runs. -/
private theorem pair {D : (AsymptoticVector3 → E) → Prop}
    {T : Bool → (AsymptoticVector3 → E) → AsymptoticVector3 → E}
    (r : (banded h univ).Sends 1 lo hi D (fun _ => T false))
    (c : (banded h ∅).Sends (Real.sqrt fine) lo hi D T) :
    Pair v.b.Ω lo hi D (T false) (T true) := by
  constructor
  · intro f p hf b
    exact ((r.recover hf b).plus false).mono
      (mul_le_mul_of_nonneg_right affordable b.nonneg)
  · intro f p hf b w hw
    refine (r (.blow hw isClosed_univ (dense h)) hf
      (fun _ _ _ => trivial) b).pair.left.mono ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (show bandwidth * (fine * bandwidth⁻¹) * price ≤ gain by tfast) b.nonneg
  · intro f p hf b
    refine (c.recover hf b).pair.diff.mono ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (show Real.sqrt fine * price ≤ gain by tfast) b.nonneg

end

variable [Projection]

theorem Fair.gate {vws δ} (e : Fair h m vws t δ A)
    (src dst : Station) {c d : AsymptoticVector3 → Duo} (hc : Coef v c) (hd : Coef v d)
    {n : AsymptoticVector3} (hn : ‖n‖ ≤ 1) {lo hi j} (s : Step lo hi j) :
    (rig h m A).Sends δ lo hi (fun _ => True)
      (fun i => gateAt v (vws i) t src dst c d n j) := by
  exact e.air.sends_gate ⟨v.Q, h.law, h.cover.trans h.workspace⟩
    ⟨e.dir src, .same e.air.pos.le (coef_plus hc), fun _ => hc.inside⟩
    ⟨e.dir dst, .same e.air.pos.le (coef_plus hd), fun _ => hd.inside⟩ hn s

theorem day_fitted (b : Day v g) (ht : t ∈ wide) : Fitted v (smoothView g) t := by
  have e := fair_day (h := b.venue) (m := empty_subset thin) b ht (.inr rfl)
  intro src dst _ _ hc hd _ hn _ _ _ s _ _ hf
  exact ((e.gate src dst hc hd hn s).recover trivial hf).pair.left.mono
    (mul_le_mul_of_nonneg_right affordable hf.nonneg)

theorem across (b : Matchup v g c) (ht : t ∈ wide) :
    Across v g c.v t := by
  have h := b.day.venue
  have e : Fair h Subset.rfl (fun _ => smoothView g) t 1 univ :=
    fair_day b.day ht (.inl (dense h))
  have p := fair_compare (h := h) b ht
  exact {
    tr := fun _ hk => pair (e.air.sends_tr hk) (p.air.sends_tr hk)
    gate := by
      intro src dst _ _ hc hd _ hn _ _ _ s
      exact pair (e.gate src dst hc hd hn s) (p.gate src dst hc hd hn s)
  }

end

/-!
## RF deck
-/

variable [Params] [HarmonicTransfer.FarApart]
variable [NearlyInternal.ColKernelTheory]

/-- Active band rig: thin and wide steps coincide, so lossless
promotion and unit vertical step. Use tr estimates both for
recovery and to kill masks on inputs supported in A. -/
theorem orchard {s : Shot} {Ω A} (h : Lush s Ω A) : Fruit s Ω A := by
  let X := Deck.disks h.op A bandwidth (cost 802.1) 1 1
    one_le_bandwidth (by tfast) le_rfl (by simp) Subset.rfl
  have h₁ : X.H = 1 := rfl
  have d : X.Dense := fun _ hw => ⟨1, by simp [h₁], by rwa [one_smul]⟩
  have seed : X.Seed s :=
    ⟨h.ok, h.steady, (h.Y.prod (h.L.prod (h.density.prod h.reciprocal))).mono
      (show _ ≤ cost 802.1 by simp)⟩
  have sent := (seed.air (.inl d)).sends_tr (Nat.le_refl 1)
  have price : X.P ^ 42 ≤ cost 802.2 := by
    change (cost 802.1 ^ 20) ^ 42 ≤ cost 802.2
    tfast
  have plus : (band Ω).Gives (X.box 1) := ⟨.rfl, .rfl, fun _ => .rfl, .inr (.inr fun _ => .rfl)⟩
  have back : (X.box 1).Gives (band Ω) := ⟨.rfl, .rfl, fun _ => .rfl, .inr (.inl rfl)⟩
  have jump : X.jump = asymptoticUnitVec 2 := one_smul ..
  constructor
  · intro f b c p
    have t := (sent.recover c (p.restrict plus)).plus false
    rw [← jump]
    exact (t.restrict back h.op.isOpen .rfl).mono
      (by trop [price, p.nonneg])
  · intro hc f b c i p m r w
    rw [← jump] at p
    have t := sent (.blow w hc d) c i (p.restrict plus X.op.isOpen .rfl)
    exact ((t.plus false).tab.restrict back).mono
      (by simp only [Deck.Wind.blow]; trop [price, p.nonneg, w.nonneg, h₁])

end Kernel
end

theorem gateTheory [NearlyInternal.ColKernelTheory] [Projection] :
    WStep (HarmonicTransfer.FarApart) (: GateTheory) :=
  Filter.Eventually.of_forall fun _ _ _ =>
    { fitted := by intro _ _ h _ ht; exact Kernel.day_fitted h ht
      across := by intro _ _ _ h _ ht; exact Kernel.across h ht
      fruit := Kernel.orchard }

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
