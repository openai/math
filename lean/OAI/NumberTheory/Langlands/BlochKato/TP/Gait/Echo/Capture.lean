module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.HeardAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Packet
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Tuning
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Frequency

/-!
# Capturing combs in a Zoom
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Analysis.Langlands

open Studio Pixel _root_.Filter Scale

section

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {I : ℕ → Type} {D : Dial K I} {J : Type} [Fintype J]
  {r : Radar K J} {l : LieQuotient K}

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma upgrade {A T T' P} {X : J → TimeGroup K → ℝ} (f : Fits l A T P X)
    (le : T ≤ T') : Fits l A T' P X := by
  have q := Real.exp_le_exp.mpr le
  refine ⟨f.high.trans le, f.bound.mono le_rfl le_rfl le, f.cost.trans q, fun j => ?_⟩
  obtain ⟨C, h, c⟩ := f.cap j
  exact ⟨C, h, c.trans q⟩

variable [Burst]

/-- Comb calibration at arbitrary Dial: eventually all rows
succeed with a uniform quasi-polynomial price bound. -/
lemma capture (rate : Rated r l) (ok : D.OK) : Heard r D := by
  have top : Tendsto D.p uf.f atTop := tendsto_atTop.mpr ok.juiced.large
  have topR : Tendsto (fun n => (D.p n : ℝ)) uf.f atTop :=
    tendsto_natCast_atTop_atTop.comp top
  let T := fun n i => intensity (D.p n) (D.e n i)
  have p := ok.draw.qp
  have tq : RowQP T := by
    refine (p.pow 10).of_abs_le ?_
    filter_upwards [topR.eventually (eventually_ge_atTop 1),
      (Real.tendsto_log_atTop.comp topR).eventually (eventually_ge_atTop 1)]
      with n hp hl i using intensity_hi hp hl
  obtain ⟨c, dab⟩ := ok.dab
  let := rate.valid
  obtain ⟨m, hm⟩ := (allow_fit r.R (fun ij : J × J => rate.letter ij.1 ij.2)
    dab.nonneg dab.short).exists
  obtain ⟨A, h⟩ := hm.exists

  let s := fun n i => scrip r.R m (A n) (T n i) (sticker r.S (D.p n))
  have small : RowQP s := by
    simp only [s, scrip, sticker_width]
    have a := A.rows (I := I)
    exact (toll_rows r.R m a
      ((RowQP.const 2).mul (((RowQP.const 2).mul a).mul a))
      ((RowQP.const 10).mul tq)).add ((RowQP.const _).mul (p.pow _))

  have good : ∀ᶠ n in uf.f, ∀ i, |D.span r n i| ≤ s n i + 1 ∧
      r.Reads (D.p n) (D.e n i) (r.comb (D.p n) (D.e n i)) := by
    filter_upwards [ok.edge.eventually, (ok.draw.pow 2).eventually, dab, h,
      ok.juiced.min, top.eventually gain_sq, top.eventually (packet rate m)] with
      n edge pay sash fit hn sq paid i
    have t : gain n ≤ T n i := calc
      _ ≤ gain (10 * D.p n) := by unfold gain; gcongr
      _ ≤ _ := sq.trans intensity_lo
    obtain ⟨P, pr, f⟩ := fit i
    have he := sash i
    rw [pay] at he
    rw [edge] at he pr
    obtain ⟨_, read, eq⟩ := paid he pr (upgrade f t)
    rw [abs_of_nonneg (r.span_nonneg ..)]
    exact ⟨read.span.trans (le_of_eq (congrArg (· + 1) eq)), read.sharp.1⟩
  exact ⟨(small.add RowQP.one).of_abs_le (good.mono fun _ g i => (g i).1),
    good.mono fun _ g i => (g i).2⟩

end

/-! ## Specialize to a fixed seam -/

/-- If an increasing sequence of tests eventually succeeds (at
some fixed index) at every Epoch, a test succeeds at infinity. -/
private lemma finish (P : ℕ → ℕ → Prop)
    (mono : ∀ᶠ p in atTop, ∀ m n, m ≤ n → P p m → P p n)
    (each : ∀ [Epoch ()], ∃ m, ∀ᶠ p in uf.f, P p m) :
    ∃ m, ∀ᶠ p in atTop, P p m := by
  by_contra! h
  have bad (n) : ∃ p ≥ n, ¬P p n := (frequently_atTop.mp (h n)) n
  choose p pn fail using bad
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let f : Filter ℕ := u
  have t : f ≤ atTop := Ultrafilter.of_le _
  have top : Tendsto p f atTop := tendsto_atTop_mono pn (tendsto_id'.mpr t)
  let : Epoch () := ⟨⟨u.map p⟩, top⟩
  obtain ⟨m, hm⟩ := each
  have a : ∀ᶠ n in f, P (p n) m := eventually_map.mp hm
  have b : ∀ᶠ n in f, m ≤ n := t (eventually_ge_atTop m)
  obtain ⟨n, ok, le, step⟩ := (a.and (b.and (top.eventually mono))).exists
  exact fail n (step m n le ok)

private lemma qp_bound {i : Unit} [Epoch i] {f : ℕ → ℝ} (h : QP' f) :
    ∃ m : ℕ, ∀ᶠ p in uf.f, f p ≤ Real.exp ((Real.log p)^m) := by
  have hl : Huge N.log := by growth [huge_N]
  obtain ⟨m, hm⟩ := hl.moderate_iff.mp h
  refine ⟨m, (uf.cls_le ..).mp ?_⟩
  change uf.cls f ≤ (N.log ^ m).exp
  growth [hm]

variable [Burst]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {J : Type} [Fintype J] {r : Radar K J} {l : LieQuotient K}

lemma calibrate (rate : Rated r l) {e : Seam K} {c b : ℝ}
    (he : e.Sash (c-0.06) (c+0.06) b) :
    ∃ m : ℕ, ∀ᶠ p in atTop, r.Reads p e (r.comb p e) ∧
      r.span p e ≤ Real.exp ((Real.log p)^m) := by
  refine finish (fun p m => r.Reads p e (r.comb p e) ∧
    r.span p e ≤ Real.exp ((Real.log p)^m)) ?_ ?_
  · filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)] with p hp m n mn ok
    exact ⟨ok.1, ok.2.trans (Real.exp_le_exp.mpr (pow_le_pow_right₀ hp mn))⟩
  intro epoch
  let I := fun _ : ℕ => Unit
  let D : Dial K I := ⟨0, 1, id, HB.natScale, fun _ _ => e, HS.const I e⟩
  have ok : D.OK := by
    refine ⟨Nat.zero_ne_one, ⟨1, .of_forall ?_⟩, HB.draw_natScale, HS.draw_const _,
      _, (HS.Dab.const he).grow ?_⟩
    · intro n
      change n ≤ 10 * n ∧ n ≤ n ^ 1
      rw [pow_one]
      omega
    · apply ((HB.draw_const b).le (HB.draw_natScale.pow 2)).mpr
      have t : Tendsto (fun n : ℕ => (n : ℝ)^2) uf.f atTop :=
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).mono_left uf_le
      exact (t.eventually (eventually_ge_atTop b)).mono fun _ h _ => h
  obtain ⟨⟨f, qp, bound⟩, read⟩ := capture rate ok
  obtain ⟨m, hm⟩ := qp_bound qp
  refine ⟨m, ?_⟩
  filter_upwards [read, bound, hm] with p rd le v
  exact ⟨rd (), (le_abs_self _).trans ((le ()).trans v)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
