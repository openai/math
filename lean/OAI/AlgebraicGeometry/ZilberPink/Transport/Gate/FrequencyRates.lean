module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Gate.Variation
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ModeEstimates.Rates
import OAI.NumberTheory.Transcendence.VolumeComparison.Concentration.RateKit
import all OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.DetSquare
import all OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ModeEstimates.RatesProof
import all OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Counter

/-!
Settlement: gate sale, price and rate lemmas on the trilling frequency grid.
Extends *Arithmetic estimates*; adapts especially ModeEstimates.StaveProof (caps, rates),
CompositeHeights.Counter.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Adapter

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights Jet VolumeComparison Puiseux Grid
open OAI.NumberTheory.Transcendence.Schanuel Presentation
open Filter Real
open scoped Matrix.Norms.L2Operator _root_.Topology Alphabet
open FourierGates Port Arith

namespace Pool

variable (p : Pool) (o : Extras) (l : ℕ)

structure ShearRoutes (d : ℕ) {X : Type} [Fintype X] [DecidableEq X] (g : Air Bool qbar X) : Prop where
  splice : Splice (p.bits o d) l g
  det : g.val.det = 1

variable {K : Type} [Field K] (φ : K →+* qbar) (k η : ℝ)

/-- Universal gate certificate through replica number n,
for fleets already descended. -/
def Strike (n : ℕ) (X : Reg ℕ) (g : Fleet Bool K X) : Prop :=
  ∀ i, p.ShearRoutes o l (TensorBand.tone k η n i) (upU φ (g i))

/-- N will be standard. X the height budget.
The rest: ModeEstimates.Fit with D=N. -/
structure Charged (X : ℝ) (N : ℕ) : Prop where
  rate : p.cutback l ≤ N
  budget : 1 ≤ X
  low : Emb.mean qbar p.w.s.val ≤ N * X

def fee (N : ℕ) : ℕ :=
  let z := N + 2*N + 2
  max (max (z*(z*(z+1))) (z + z + z*(z+1))) (2*N*N+1)

variable {p o φ k η l} {X : ℝ} {N : ℕ}

lemma rise [NumberField K] {d} {Y} [Fintype Y] [DecidableEq Y]
    {g : Air Bool qbar Y} (h : p.ShearRoutes o l d g)
    (cover : ↑o.2.1 ⊆ Set.range φ) :
    upU φ (downU φ g) = g :=
  (downU_spec φ g (MeshSubfield.fixed h.splice.1 φ cover) (MeshSubfield.fixed h.splice.2 φ cover)).1

private lemma store [NumberField K] (h : p.Charged l X N)
    (o : Extras) (φ : K →+* qbar) :
    ∃ (w : Wage K), w.total ≤ N*X ∧
      ∀ d {Y} [Fintype Y] [DecidableEq Y] (g : Air Bool K Y),
        p.ShearRoutes o l d (upU φ g) →
        (w.paid p.e (N*d + (p.fare o l).1)).Carries g := by
  obtain ⟨b, nn, sm, top⟩ := (p.fare o l).2.envelope
  refine ⟨CompositeHeights.mint p.w φ b nn sm,minted_total.trans h.low,?_⟩
  intro d Y _ _ g hg
  have cap : 2 * (p.rate l * d) ≤ N*d := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right d h.rate
  have go (j : Air Bool K Y) (hj : p.MeshSubfield o l d (upU φ j).val) := by
    have on : OnM φ (upU φ j).val := (onM_iff ..).mpr fun x y => ⟨_,rfl⟩
    have m := minted (nn := nn) (sm := sm) hj.tag on top cap
    rw [upU_val,downM_up] at m
    exact m
  exact ⟨go g hg.splice.1, go _ (by rw [map_inv]; exact hg.splice.2)⟩

open OAI.NumberTheory.Transcendence
open scoped BigOperators

lemma setup [NumberField K] (h : p.Charged l X N) {n M : ℕ} {j : Job K}
    (hf : ModeEstimates.Fit k η j.S N) (hs : 0 < j.S true) (he : j.d = p.e)
    (on : j.Both (p.Strike o l φ k η n)) (hM : fee N ≤ M) (form : j.Form k n M) :
    j.Setup k n M (fee N * X / j.S true) := by
  obtain ⟨w,low,paid⟩ := store h o φ
  let A := max (∑' v, (𝔼 σ, w.b v σ)) (p.fare o l).1
  let z := ModeEstimates.tip N N
  have two := ModeEstimates.two_le_tip N N
  have one : 1 ≤ z := one_le_two.trans two
  have hb : (Fintype.card Bool : ℝ) ≤ z := by simpa
  have hx : 0 ≤ X := zero_le_one.trans h.budget
  have depths := hf.depths (ModeEstimates.d_tip N N)
  refine ⟨form,fun b => hs.trans_le (depths b).1,?_⟩
  filter_upwards [pole_width (N := N) hf n, Concentration.eventually_tick_mul A hf.two n]
    with i hi ha
  let d := TensorBand.tone k η n i
  let sale (E) := w.paidOn p.e E (N * d + (p.fare o l).1)
  refine ⟨sale j.e, ?_, ?_⟩
  · refine on.imp fun _ _ hg => ?_
    rw [j.e_eq_mesh,he]
    exact paid _ _ (hg i)
  rw [j.e_eq_mesh,he]
  have cap : Concentration.Cap (tickLevel hf.two n i) z X (j.S true) A (mesh p.e) j.S
      (sale (mesh p.e)) := {
    depths := depths
    offset := le_max_left _ _
    slope _ := low.trans (mul_le_mul_of_nonneg_right (ModeEstimates.n_tip N N) hx)
    pole b := (base_pole p.e (N * d + (p.fare o l).1) b).trans (by
      rw [Nat.cast_add,Nat.cast_mul]
      exact add_le_add hi (le_max_right ..))
  }
  constructor
  · refine (cap.pit_le one hs hb ha).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (signal_pos hf.k_gt _).le
    refine le_trans ?_ (Nat.cast_le.mpr hM)
    simp only [Concentration.bar, z,ModeEstimates.tip,fee]
    push_cast
    exact (le_max_left ..).trans (le_max_left ..)
  · refine (cap.total_le one h.budget hs (depths true).2 hb ha).trans ?_
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simp only [z,ModeEstimates.tip,fee]
    push_cast
    exact (le_max_right ..).trans (le_max_left ..)

variable {σ : qbar →+* ℂ} {ℓ : PrescribedBranch K} {S : Bool → ℝ}

lemma reading (o : Extras) (r : p.cutback l ≤ N)
    (a : p.Aired σ S) (hf : ModeEstimates.Fit k η S N) (n : ℕ) :
    ∀ᶠ i in atTop,
      ∀ {Y : Type} [Fintype Y] [DecidableEq Y] {g : Matrix Y Y PuiseuxField},
        p.MeshSubfield o l (TensorBand.tone k η n i) g →
        ∀ θ, AbsoluteM σ (p.tint S θ) g ∧
        ‖evalM σ (p.tint S θ) g‖ ≤ exp (fee N * η * signal k n / VolumeComparison.tick i) := by
  have ps := signal_pos hf.k_gt n
  have kp := hf.k_pos
  have ep := hf.pos
  let c := (N:ℝ)*k
  have t := VolumeComparison.tick_tendsto.mul_const (p.loss o σ l c)
  rw [zero_mul] at t
  filter_upwards [t.eventually (ge_mem_nhds (mul_pos ep ps)), ModeEstimates.tones_step hf.k_gt hf.pos n]
    with i hi d Y _ _ g hg θ
  have pit : p.pit (p.tint S θ) ≤ c := pit_tint θ ▸ (hf.depths le_rfl false).2
  obtain ⟨abs,v,-⟩ := hg.read (a.lake θ) pit
  refine ⟨abs,v.trans (exp_le_exp.mpr ?_)⟩
  rw [le_div_iff₀' (VolumeComparison.tick_pos i),mul_add,← mul_assoc]
  calc
    _ ≤ η * signal k n + (2 * η * (signal k n / k)) * (c * N) :=
      add_le_add hi (mul_le_mul d.2.le
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr r) (by positivity))
        (by positivity) (by positivity))
    _ = (2*N*N+1)*η*signal k n := by unfold c; field_simp; ring
    _ ≤ _ := by gcongr; simp [fee]

lemma sturdy (o : Extras) (r : p.cutback l ≤ N) (φ : K →+* qbar)
    (hl : ℓ.d = p.e) (a : p.Aired σ ℓ.S) (hf : ModeEstimates.Fit k η ℓ.S N) (n : ℕ) :
    ∀ᶠ i in atTop,
      ∀ {Y : Type} [Fintype Y] [DecidableEq Y] {g : Air Bool K Y},
        p.ShearRoutes o l (TensorBand.tone k η n i) (upU φ g) →
        ℓ.Sturdy (σ.comp φ) (VolumeComparison.tick i) (fee N * η * signal k n) g := by
  filter_upwards [reading o r a hf n] with i hi Y _ _ g hg θ
  have f := hi hg.splice.1 θ
  have b := hi hg.splice.2 θ
  have w := DetSquare.evaluate (by rw [hg.det,one_pow]) f.1
  rw [← map_inv] at b
  unfold tint at f b w
  rw [← hl, ← ℓ.e_eq_mesh, upU_val, evalM_up] at f b w
  rw [absoluteM_up] at f b
  exact ⟨⟨⟨⟨f.1,.top⟩, ValuationType.on_arch.mpr f.2⟩,
          ⟨⟨b.1,.top⟩, ValuationType.on_arch.mpr b.2⟩⟩, w⟩

variable [OperatorBounds] {F : Pod ℕ}

lemma chime (o : Extras) (l : ℕ) (φ : K →+* qbar)
    (hl : ℓ.d = p.e) (a : p.Aired σ ℓ.S) (hf : ModeEstimates.Fit k η ℓ.S N)
    (t : F.b.t = VolumeComparison.tick) (free : (F.b.U : Filter ℕ) ≤ atTop) (M : ℕ)
    {ε : ℝ} (e : 0 < ε) :
    ∃ δ > 0, ∀ n,
      Reverb M ε δ (signal k n) ℓ (σ.comp φ) F (p.Strike o l φ k η n) := by
  have ep := hf.pos
  have kp := hf.k_pos
  obtain ⟨δ,d,h⟩ := stepVariation o φ F l hl a
    (div_pos ep kp) (div_pos (mul_pos zero_lt_two ep) kp) M e
  refine ⟨δ,d,fun n => (h (d := TensorBand.tone k η n) ⟨signal_pos hf.k_gt _,?_⟩).weaken ?_⟩
  · rw [t]
    filter_upwards [free (ModeEstimates.tones_step hf.k_gt hf.pos n)] with i hi
    constructor
    · rw [← mul_div_assoc,div_le_iff₀' (VolumeComparison.tick_pos i),div_mul_eq_mul_div,mul_div_assoc]
      exact hi.1
    · rw [← mul_div_assoc,le_div_iff₀' (VolumeComparison.tick_pos i),div_mul_eq_mul_div,mul_div_assoc]
      exact hi.2.le
  · exact fun _ _ hg => Eventually.of_forall fun i => (hg i).splice

-- adapted ModeEstimates.Travel
lemma view {M n : ℕ} {j : Job K}
    (hl : j.d = p.e) (a : p.Aired σ j.S) (hf : ModeEstimates.Fit k η j.S N)
    (t : F.b.t = VolumeComparison.tick) (free : (F.b.U : Filter ℕ) ≤ atTop)
    (on : j.Both (p.Strike o l φ k η n)) (ref : j.D.gates = [])
    (r : p.cutback l ≤ N) (hM : fee N ≤ M) :
    j.View k n M F (σ.comp φ) := by
  refine ⟨?_,?_,?_⟩
  · filter_upwards [free (sturdy o r φ hl a hf n)] with i hi
    refine on.imp fun _ _ hg => (hi (hg i)).mono (VolumeComparison.tick_pos i) ?_
    refine mul_le_mul_of_nonneg_right ?_ (signal_pos hf.k_gt _).le
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hf.one).trans (Nat.cast_le.mpr hM)
  · intro Y s g x
    obtain ⟨δ, -, rv⟩ := chime o l φ hl a hf t free 0 zero_lt_one
    exact (rv n).wave.fluid s
      (Script.all_iff.mpr fun h hm => Seed.all_iff.mp on.1 h (g hm)) x
  · intro Y s g x θ θ'
    unfold FourierGates.PrescribedBranch.action
    congr 1
    refine Script.eval_congr (Script.all_iff.mpr fun h hm => False.elim ?_)
    simpa [ref] using g hm

end Pool
end OAI.AlgebraicGeometry.ZilberPink.Transport.Adapter
