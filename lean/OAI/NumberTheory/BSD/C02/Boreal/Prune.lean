module
public import OAI.NumberTheory.BSD.C02.Boreal.Growth
import OAI.NumberTheory.BSD.C02.Boreal.ClimateTools
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Trimming a Gaussian upgrade

We require finite-height generic points dense in the output.
Trim (restrict to their closure) at the end of `Growth`.
To show factorization properties of the core pass down, use
proximal approximants: finite-height points in the core,
at least as symmetric as the input. When they split, their
centered factors (or roots) have finite height and are near
the respective factors (or roots) before approximation.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Boreal
namespace Prune

open HeckeWeil G AR Web Filter

variable {P : Type} {ν : P → ℝ} {S T : Stage ν}

/-! ## Trimming witnessed height -/

lemma test_in_trim {A : S.F} {m : S.X A} (h : S.Testable m) :
    ∃ x : S.trim.X A, S.trim.Testable x ∧ x.val = m := by
  induction h with
  | anchor A t => exact ⟨_, .anchor (S := S.trim.toBare) A t, rfl⟩
  | act g _ ih =>
    obtain ⟨_, hx, rfl⟩ := ih
    exact ⟨_, .act (S := S.trim.toBare) g hx, rfl⟩
  | ten _ _ ih ik =>
    obtain ⟨_, hx, rfl⟩ := ih
    obtain ⟨_, hy, rfl⟩ := ik
    exact ⟨_, .ten hx hy, rfl⟩
  | stack I _ ih =>
    choose x hx ex using ih
    exact ⟨_, .stack I hx, congrArg (stack I) (funext ex)⟩
  | mix I g _ ih =>
    obtain ⟨_, hx, rfl⟩ := ih
    exact ⟨_, .mix I g hx, rfl⟩

lemma witnessed (h : Witnessed S.tests S.h) :
    Witnessed S.trim.tests S.trim.h where
  lower := by
    rintro A x s _ m z ⟨hm, rfl⟩
    exact S.trim.arith.fee s x m (hm.height S.trim.isHeight)
  witness x a ha := by
    obtain ⟨n, hn, B, y, s, hs, m, z, ⟨hm, ez⟩, w⟩ := h.witness x.val a ha
    have fy := (WithTop.add_ne_top.mp w.ne_top).2
    obtain ⟨m', hm', rfl⟩ := test_in_trim hm
    refine ⟨n, hn, B, ⟨y, S.mem_trimSet fy⟩, s, hs, m', z, ⟨hm', ez⟩, ?_⟩
    rwa [← Subweb.val_powPt] at w

/-! ## Trimming inclusions and optimizers -/

section

variable (a : Step S T) (ht : S.Trimmed)

include ht in
lemma lands {A} {x : S.X A} (hx : Center x) :
    a.gen.pt x ∈ T.trimSet (a.r A) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨y, hy, d⟩ := Metric.mem_closure_iff.mp (ht _ x) ε hε
  refine ⟨a.gen.pt (dev y), ne_top_of_le_ne_top ?_ (a.height (center_dev y)), ?_⟩
  · rwa [S.h_dev]
  · rw [a.gen.dist hx (center_dev y), ← hx.dev]
    exact lt_of_le_of_lt (dist_dev_le ..) d

def land {A} (x : S.X A) : T.trim.X (a.r A) :=
  ⟨a.gen.pt (dev x), lands a ht (center_dev x)⟩

lemma landed {A} {x : S.X A} (hx : Center x) :
    (land a ht x).val = a.gen.pt x :=
  congrArg _ hx.dev

abbrev step : Step S T.trim where
  r := a.r
  gen := {
    pt := land a ht
    zero A := Region.ext ((landed a ht center_zero).trans (a.gen.zero _))
    center _ := a.gen.center (center_dev _)
    dist {A x y} hx hy := by
      change dist (land _ _ _).val (land _ _ _).val = _
      rw [landed _ _ hx, landed _ _ hy, a.gen.dist hx hy]
    act g x hx := Region.ext (by
      change _ = a.r.map g ▷ᵍ (land _ _ _).val
      rw [landed _ _ (hx.act g), landed _ _ hx, a.gen.act g hx])
    ten hx hy := Region.ext (by
      change _ = a.r.zip _ _ ▷ᵍ ((land _ _ _).val ⊗ᵍ (land _ _ _).val)
      rw [landed _ _ (hx.ten hy), landed _ _ hx, landed _ _ hy, a.gen.ten hx hy])
  }
  loc := a.loc
  solar v _ hx := (a.solar v hx).trans (congrArg (T.R v) (landed a ht hx).symm)
  height hx := (congrArg T.h (landed a ht hx)).le.trans (a.height hx)

end

lemma optimizer {A : T.F} (μ : P → ℝ) (hμ : 0 ≤ μ) (hle : μ ≤ ν)
    (s : Finset P) (z) (x : T.trim.X A) :
    (hn (aug μ T.trim.R T.trim.h s z x)).val = hn (aug μ T.R T.h s z x.val) := by
  have cg := (T.arith (A := A)).restrict hμ hle
  let p : T.trim.X A :=
    ⟨_, T.mem_trimSet ((cg.hn_value s z x.val).trans_ne WithTop.coe_ne_top)⟩
  refine congrArg Region.val (a₂ := p) ?_
  exact ((T.trim.arith.restrict hμ hle).aug_cost s z x).unique
    (fun y => (cg.aug_cost s z x.val).isHN y.val)

/-! ## Proximal approximation -/

section
variable {A : T.F}

/-- Cost defining the proximal point of x. -/
def fee (t : ℝ) (x y : T.X A) : WithTop ℝ :=
  ↑t * T.h y + ↑(-pair y x : ℝ)

variable {t : ℝ} (x : T.X A)

lemma good (ht : 0 < t) : ConeCost (fee t x) :=
  (T.arith.coneCost.mul ht.le).add (neg_pair_cost _)

lemma finite (ht : 0 < t) : T.h (hn (fee t x)) ≠ ⊤ := by
  have h := (good x ht).value
  rw [fee] at h
  intro e
  rw [e, WithTop.mul_top (WithTop.coe_pos.mpr ht).ne', WithTop.top_add] at h
  exact WithTop.coe_ne_top h.symm

lemma fixed (ht : 0 < t) (g : A ⟶ᵍ A) (hg : g ▷ᵍ x = x) :
    g ▷ᵍ hn (fee t x) = hn (fee t x) := by
  let y := hn (fee t x)
  have e : pair (g ▷ᵍ y) x = pair y x := by
    calc pair (g ▷ᵍ y) x
      _ = pair (g ▷ᵍ y) (g ▷ᵍ x) := by rw [hg]
      _ = _ := pair_act ..
  have h : objective (fee t x) (g ▷ᵍ y) = objective (fee t x) y := by
    simp only [objective, fee, T.h_act, e, size_act]
  exact ((good x ht).unique fun z => h.trans_le ((good x ht).isHN z)).symm

lemma gap (ht : 0 < t) (z : T.X A) {c : ℝ} (hc : T.h z = c) :
    dist (hn (fee t x)) x ^ 2 ≤ dist z x ^ 2 + 2 * (t * c) := by
  let y := hn (fee t x)
  have h₁ : ↑(-pair y x + size y ^ 2 / 2 : ℝ) ≤ objective (fee t x) y := by
    rw [objective, fee, WithTop.coe_add, add_assoc]
    exact le_add_of_nonneg_left (WT.mul_nonneg ht.le (T.h_nonneg y))
  have h := h₁.trans ((good x ht).isHN z)
  rw [objective, fee, hc, ← WithTop.coe_mul, ← WithTop.coe_add, ← WithTop.coe_add,
    WithTop.coe_le_coe] at h
  change dist y x ^ 2 ≤ _
  rw [dist_sq_eq, dist_sq_eq]
  cash only [h]

-- As in HW.G.Spike.prox_eq.
lemma scale (ht : 0 < t) (z : ∀ v, T.Y v A) :
    hn (fee t x) = dil t (hn (aug ν T.R T.h ∅ z (dil t⁻¹ x))) := by
  rw [← (T.arith.aug_cost ..).hn_mul ht.le]
  refine congrArg hn (funext fun y => ?_)
  simp only [fee, aug, reward, Finset.sum_empty, add_zero]
  rw [WT.mul_add, ← WithTop.coe_mul, pair_dil_right (inv_nonneg.mpr ht.le),
    mul_neg, mul_inv_cancel_left₀ ht.ne']

lemma approach (w : T.trim.X A) {ε : ℝ} (hε : 0 < ε)
    (d : dist w.val x < ε / 4) :
    ∃ t, 0 < t ∧ dist w.val (hn (fee t x)) < ε := by
  obtain ⟨z, fz, dz⟩ := Metric.mem_closure_iff.mp w.mem (ε / 4) (by positivity)
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp fz
  have cd : dist z x ^ 2 < (ε / 2) ^ 2 := by
    have : dist z x < ε / 2 := by cash [dist_triangle z w.val x, dist_comm z w.val]
    exact pow_lt_pow_left₀ this dist_nonneg (by decide)
  have c0 : 0 ≤ c := WithTop.coe_nonneg.mp (hc.symm ▸ T.h_nonneg z)
  let t := (ε / 2) ^ 2 / (2 * (c + 1))
  have ht : 0 < t := by unfold t; positivity
  have tc : t * (2 * (c + 1)) = (ε / 2) ^ 2 :=
    div_mul_cancel₀ _ (by positivity)
  refine ⟨t, ht, (dist_triangle _ x _).trans_lt ?_⟩
  have : dist (hn (fee t x)) x < ε * (3 / 4) := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    have g := gap x ht z hc.symm
    cash -zeta only [g, tc, ht, cd, hε]
  rw [dist_comm x]
  cash -zeta only [this, d]

end

variable (U : Upgrade S)

/-- Approximate within the trimmed core preserving gate symmetries
relative to a nearby core point. -/
lemma approx {A} (x : U.T.trim.X (U.step.r A)) {ε : ℝ} (hε : 0 < ε)
    {y} (hy : y ∈ U.X.set A) (d : dist x.val y < ε / 4) :
    ∃ z ∈ U.X.set A, U.T.h z ≠ ⊤ ∧ dist x.val z < ε ∧
      ∀ g : U.step.r A ⟶ᵍ U.step.r A, g ▷ᵍ y = y → g ▷ᵍ z = z := by
  obtain ⟨t, ht, dt⟩ := approach y x hε d
  refine ⟨_, ?_, finite y ht, dt, fixed y ht⟩
  rw [scale y ht (fun v => U.T.R v y)]
  exact U.cone (U.optim _ _ (fun v => (U.T.pos v).le) le_rfl ∅ _
    (fun v => U.solar v hy) _ (U.cone hy _)) _

/-! ## Trimmed core -/

def part (A : S.F) : Set (U.T.trim.X (U.step.r A)) :=
  {x | x.val ∈ U.X.set A}

lemma tail_fixed (A : S.F) :
    part U A ⊆ closure {x ∈ part U A | ∀ᶠ n in atTop, U.flips.gate n A ▷ᵍ x = x} := by
  intro x hx
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨y, ⟨hy, ey⟩, dy⟩ :=
    Metric.mem_closure_iff.mp (U.X.tail_fixed A hx) (ε / 4) (by positivity)
  obtain ⟨z, hz, fz, dz, ez⟩ := approx U x hε hy dy
  exact ⟨⟨z, U.T.mem_trimSet fz⟩, ⟨hz, ey.mono fun _ hn => Region.ext (ez _ hn)⟩, dz⟩

lemma factor (A B : S.F) {x} (hx : x ∈ part U (A ▣ B))
    (ex : ∀ᶠ n in atTop, U.flips.part n A B ▷ᵍ x = x) :
    ∃ y ∈ part U A, ∃ z ∈ part U B, U.step.r.zip A B ▷ᵍ (y ⊗ᵍ z) = x := by
  have e : ∀ᶠ n in atTop, U.flips.part n A B ▷ᵍ x.val = x.val :=
    ex.mono fun _ hn => congrArg Region.val hn
  obtain ⟨y, hy, z, hz, ey⟩ := U.X.factor A B hx e
  have near (ε : ℝ) (hε : 0 < ε) :
      (∃ v, U.T.h v ≠ ⊤ ∧ dist y v < ε) ∧
      (∃ w, U.T.h w ≠ ⊤ ∧ dist z w < ε) := by
    obtain ⟨p, hp, fp, dp, ep⟩ := approx U x hε hx (by rw [dist_self]; positivity)
    obtain ⟨v, hv, w, _, rfl⟩ := U.X.factor A B hp (e.mono fun _ hn => ep _ hn)
    rw [U.T.h_act, U.T.h_ten, WithTop.add_ne_top] at fp
    rw [← ey, dist_act] at dp
    have d := pow_lt_pow_left₀ dp dist_nonneg (by decide : 2 ≠ 0)
    rw [(U.X.center hy).dist_sq_ten (U.X.center hv)] at d
    exact ⟨⟨v, fp.1, lt_of_pow_lt_pow_left₀ 2 hε.le
        ((le_add_of_nonneg_right (sq_nonneg _)).trans_lt d)⟩,
      ⟨w, fp.2, lt_of_pow_lt_pow_left₀ 2 hε.le
        ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt d)⟩⟩
  exact ⟨⟨y, Metric.mem_closure_iff.mpr fun _ h => (near _ h).1⟩, hy,
    ⟨z, Metric.mem_closure_iff.mpr fun _ h => (near _ h).2⟩, hz,
    Region.ext ey⟩

variable (ht : S.Trimmed)

abbrev core : Core (step U.step ht).gen U.flips where
  set := part U
  center hx := U.X.center hx
  closed A := (U.X.closed A).preimage Region.isometry_val.continuous
  convex hx hy t := by
    change Region.val (chord _ _ _) ∈ U.X.set _
    rw [Region.val_chord]
    exact U.X.convex hx hy t
  act g _ hx := U.X.act g hx
  ten hx hy := U.X.ten hx hy
  incl _ := U.X.incl (center_dev _)
  flip_set n _ _ hx := U.X.flip_set n hx
  flip_input n _ _ _ := Region.ext (U.X.flip_input n (center_dev _))
  tail_fixed := tail_fixed U
  flip_part n A B _ hx := U.X.flip_part n A B hx
  factor := factor U

lemma roots (A : S.F) (n : ℕ) (hn : 0 < n) :
    ∃ (B : U.T.F) (g : powReg B n ⟶ᵍ U.step.r A), ∀ x ∈ part U A,
      ∃ y, Center y ∧ Normal y ∧ g ▷ᵍ powPt y n = x := by
  obtain ⟨B, g, h⟩ := U.refine_all A n hn
  refine ⟨B, g, fun x hx => ?_⟩
  obtain ⟨y, cy, ny, e⟩ := h x.val hx
  have ty : y ∈ U.T.trimSet B := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨p, hp, fp, dp, -⟩ := approx U x hε hx (by rw [dist_self]; positivity)
    obtain ⟨z, cz, _, rfl⟩ := h _ hp
    rw [← e, dist_act, cy.dist_pow cz] at dp
    have hn' : (1 : ℝ) ≤ Real.sqrt n :=
      Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_le_of_lt hn)
    refine ⟨z, ?_, (le_mul_of_one_le_left dist_nonneg hn').trans_lt dp⟩
    cases n with
    | zero => contradiction
    | succ n =>
      rw [U.T.h_act, powPt_succ, U.T.h_ten] at fp
      exact (WithTop.add_ne_top.mp fp).1
  refine ⟨⟨y, ty⟩, cy, ny, Region.ext ?_⟩
  change g ▷ᵍ (powPt (W := U.T.trimX) (A := B) ⟨y, ty⟩ n).val = _
  rw [Subweb.val_powPt]
  exact e

abbrev trim (r : Robust U.T.trim) : Upgrade S where
  T := U.T.trim
  robust := r
  step := step U.step ht
  flips := U.flips
  X := core U ht
  Y := U.Y
  cone hx t := U.cone hx t
  solar v _ hx := U.solar v hx
  optim A μ hμ le s z hz p hp := by
    change Region.val _ ∈ U.X.set A
    rw [optimizer μ hμ le s z p]
    exact U.optim A μ hμ le s z hz _ hp
  normal hx := U.normal hx
  refine_all := roots U

end Prune

open HeckeWeil G AR

public section

variable [RescaleAPI.{1}] [ResetAPI]
  [RecognitionAPI.{1}] [CutAPI.{1}] [ScoreAPI.{1}] [StrikeAPI] [DisplAPI.{1}]

theorem cultivated {P : Type} {ν : P → ℝ} {p : Stage ν → Prop}
    (stable : BorealStable p) {S : Stage ν} {s : Ent.Scale}
    {r : Recode (Ent.frame s) S.F} {L : Temps r S.X}
    (ok : p S) (w : Weather S r L) (ht : S.Trimmed) :
    ∃ U : Upgrade S, p U.T ∧ U.T.Trimmed ∧ Witnessed U.T.tests U.T.h ∧
      Weather U.T (r.trans U.step.r) (fun A t => U.step.gen.pt (L A t)) := by
  obtain ⟨U, h, wit, weather⟩ := grow stable ok w
  have wit' := Prune.witnessed wit
  have rb : Robust U.T.trim := ResetAPI.robust _ _ wit'
  let V := Prune.trim U ht rb
  have e (A t) : (V.step.gen.pt (L A t)).val = U.step.gen.pt (L A t) :=
    Prune.landed _ ht (w.gen.center _ trivial)
  exact ⟨V, stable.trim h, U.T.trim_trimmed, wit', {
    gen := weather.gen.pull (.sub U.T.X U.T.trimSet) trivial le_rfl
      (fun A t _ => e A t)
    loc v := (weather.loc v).pull (.refl _) trivial le_rfl
      (fun A t _ => congrArg (U.T.R v) (e A t))
    free A t := (congrArg U.T.h (e A t)).trans (weather.free A t)
  }⟩

end
end OAI.NumberTheory.BSD.C02.Boreal
