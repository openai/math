module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Roll
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Slide.Check.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Coupled
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.PropagationEstimates
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Blades
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Stage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Bands

/-!
# Fund — Propagation and moving budgets
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P4.Proxy
open Interp Interp.Propagation Hol P2 Filter CategoryTheory Common

open Slide

def param (n : ℕ) := Check.choose (N n) (N n)

def J (n : ℕ) := N n ^ 80
def η (n : ℕ) := ((N n : ℝ)^6)⁻¹
def depth (n : ℕ) := (N n : ℝ)^8

lemma η_pos (n) : 0 < η n := by
  have := N_pos n
  unfold η
  positivity

local macro "tune" : tactic => `(tactic|
  (simp only [param, wD, depth, η, Slide.Check.choose, Slide.rate, Slide.radius, Slide.precision, Slide.extra, J, duration, slack,
     Nat.cast_pow, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_natCast]
   roll_size))

lemma valid {K : ℝ} (hK : 0 < K) : ∀ᶠ n in atTop, (param n).Valid K := by
  filter_upwards [
    show ∀ᶠ n in atTop, (param n).ρ ≤ 1 by tune,
    show ∀ᶠ n in atTop, η n ≤ 1/3 by tune,
    show ∀ᶠ n in atTop, 1 ≤ depth n by tune,
    show ∀ᶠ n in atTop, 100 ≤ (param n).L by tune,
    show ∀ᶠ n in atTop, 100 * (param n).L ≤ J n * η n * wD n by tune,
    show ∀ᶠ n in atTop, 4 ≤ (param n).q by tune,
    show ∀ᶠ n in atTop, K ≤ (param n).q by tune,
    show ∀ᶠ n in atTop, 4 * (param n).q * K * depth n^2 * wD n ≤ 1 by tune
  ] with n a b c d e f g h
  refine ⟨wD_pos n, ?_, a, η_pos n, b, c, pow_pos (N_pos n) _, d, e, f, g, h⟩
  have := N_pos n
  dsimp [param,Check.choose,radius]
  positivity

lemma triangle : ∀ᶠ n in atTop,
    1/(param n).r + 1/(1+η n) + duration n / (param n).L < 1 := by
  have h : ∀ᶠ n in atTop,
      1/(param n).r + duration n / (param n).L < η n/(1+η n) := by tune
  filter_upwards [h] with n hn
  have hb := η_pos n
  rw [add_right_comm]
  exact (add_lt_add_left hn _).trans_eq (by field_simp; ring)

variable {A : Blades} {Y : Sch ℚ} {f : A.T.O ⟶ Y.bc (algebraMap ℚ (AlgebraicClosure ℚ))}
variable (P : Package A.S A.table f)

abbrev bridge (A : Blades) (n : ℕ) (m : ℕ+) :=
  A.bridge m (wD n) (wD_pos n)

/-- Abstract resources to convert probes into the moving/coupling criteria.
One first-table at a time; output loss at rate `slack`. -/
structure Fund (n₀ n : ℕ) (m : ℕ+) : Prop where
  couple (σ : Bool) (e : Emb)
    {s bad} (light : Check.Light (param n) (S := A.S) (n := m) bad)
    {u v}
    (a : P.Probe e (J n) s bad (i := .first σ) u)
    (b : P.Probe e (J n) s bad (i := .last) v) :
    ((bridge A n m).A σ).CoupledOver (bridge A n m).B e u v (duration n) 1 (slack n)
  move (σ : Bool) (γ : ArchSector)
    {bad} (light : Check.Light (param n) (S := A.S) (n := m) bad)
    {c u v}
    (a : Check.Accurate (param n) P γ.emb.toRingHom (i := .first σ) bad c u)
    (b : Check.Accurate (param n) P γ.emb.toRingHom (i := .last) bad c v) :
    ((bridge A n m).A σ).Slides (bridge A n m).B γ.emb.toRingHom u v
      (N n₀) (duration n₀) (slack n₀)

lemma cost_width (A : Blades) :
    ∀ᶠ n in atTop, ∀ m, window n m → (A.cost m).width ≤ D n ^ 2 := by
  have := Pole.width_nonneg A.nonneg
  have : ∀ᶠ n in atTop, (A.b.width+1) + 2 * (A.D+1 : ℝ) * D n ≤ D n ^ 2 := by roll_size
  filter_upwards [this] with n hn m hm
  rw [Stand.cost, levelCost, Pole.width_add, Pole.width_smul, width_negPart_growth,
    hgt_natCast]
  apply le_trans _ hn
  have := D_pos n
  gcongr
  all_goals first | exact hm.2 | linarith

lemma charged (A : Blades) :
    ∀ᶠ n in atTop, ∀ m, window n m → Charged (bridge A n m) n := by
  obtain ⟨C,hC,h⟩ := A.b.exists_bound
  have := constant_pos A.M
  filter_upwards [cost_width A,
    show ∀ᶠ n in atTop, constant A.M * wD n * D n ^ 2 ≤ slack n by tune,
    show ∀ᶠ n in atTop, constant A.M * wD n * (C+1) ≤ slack n by tune]
    with n hc a b m hm
  have := wD_pos n
  constructor
  · rw [bridge, Blades.bridge_fee, Stand.fee, Pole.width_smul]
    apply le_trans _ a
    gcongr
    exact hc m hm
  · intro x hx
    rw [bridge, Blades.bridge_fee, Stand.fee_arch _ _ _ x hx]
    apply le_trans _ b
    gcongr
    exact (le_abs_self _).trans ((h _).trans (by linarith))

/-- Smaller index can use the same probe radius as larger one. This
is what lets us use **one** patch simultaneously for tags and for
the marker leap even when the two scales are very different. -/
private lemma transition {K : ℝ} (hK : 0 < K) {n₀ n : ℕ} (le : N n₀ ≤ N n)
    (inner : (param n₀).Valid K) (outer : (param n).Valid K) :
    let p := Check.choose (N n₀) (N n)
    p.Valid K ∧ (param n).ρ ≤ p.ρ ∧ (param n).η ≤ p.η := by
  have := N_pos n₀
  have hρ : (param n).ρ ≤ (param n₀).ρ := by
    dsimp [param,Check.choose,radius]
    gcongr
  have hη : (param n).η ≤ (param n₀).η := by
    dsimp [param,Check.choose,extra]
    gcongr
  refine ⟨⟨outer.w, inner.ρ, inner.ρ1, inner.η, inner.η1, inner.r, outer.probe, inner.L,
    ?_, inner.q, inner.log, ?_⟩, hρ, hη⟩
  · apply le_trans _ (outer.gain.trans _)
    · dsimp [param,Check.choose,rate]
      gcongr
    · have hw : (0:ℝ) ≤ (param n).w := by exact_mod_cast outer.w.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη (by positivity)) hw
  · refine le_trans ?_ outer.cost
    dsimp [param,Check.choose,precision]
    gcongr

theorem fund :
    ∀ᶠ n₀ in atTop, ∀ n ≥ n₀, ∀ m, Fund P n₀ n m := by
  have hk := zero_lt_one.trans_le P.ge
  have loss : ∀ᶠ n in atTop, 16 * η n ≤ slack n := by tune
  have rate : ∀ᶠ n in atTop,
      3*P.K*wD n + 2*(duration n+2*1) < J n * η n * wD n / P.K := by tune
  filter_upwards [eventually_forall_ge_atTop.mpr (((valid hk).and loss).and rate),
    triangle, eventually_ge_atTop 1] with n₀ bets tri pos n le m
  obtain ⟨⟨h₀,loss₀⟩,-⟩ := bets n₀ le_rfl
  obtain ⟨⟨h,loss⟩,gain⟩ := bets n le
  constructor
  · intro σ e s bad hb u v a b
    refine Package.coupled a b h.w h.probe (η_pos n) hb ?_ ?_
    · rw [max_eq_left (by unfold duration; positivity)]
      exact gain
    · linarith only [η_pos n,loss]
  · intro σ γ bad hb c u v a b
    have mono : N n₀ ≤ N n := by
      have pos' : (1:ℝ) ≤ n₀ := by exact_mod_cast pos
      unfold N D
      gcongr
    obtain ⟨valid', hρ, hη⟩ := transition hk mono h₀ h
    have promote {i w} (acc : Check.Accurate (param n) P γ.emb.toRingHom (i := i) bad c w) :
        Check.Accurate (Check.choose (N n₀) (N n)) P γ.emb.toRingHom bad c (i := i) w := by
      intro j
      obtain ⟨g,f,cal,t,e⟩ := acc j
      exact ⟨g,f,⟨cal.lift,cal.hol,fun x hx => (cal.bound x hx).trans hρ,cal.eqn⟩,t,e⟩
    have hb' : Check.Light (Check.choose (N n₀) (N n)) bad := by
      exact le_trans hb (mul_le_mul_of_nonneg_right hη (by positivity))
    intro _ _ _ _ _ _ _ _ hm
    exact Check.moving P _ _ _ valid' hb' (promote a) (promote b) tri loss₀ hm

end BSD.P4.Proxy

end

/-!
# Patches — Short probes

At the low table centers of a fixed propagating scene, we reader-tag
the high table positions via a patch. Short poses are prefixed by deck
paths determined by *differences* of tags. In particular, there are
few possibilities even across sectors.
-/

@[expose] public noncomputable section

namespace BSD.P4.Proxy
open Interp Interp.Propagation Hol Filter
open Common TruncPath
open scoped Analytic

variable {X : Sch ℚ} [X.IsAffineCurve] {d : ℕ} {a b : X.pts ℚ}
  (S : Slice X d a b) (L : Gauge (Loop (cx X a)))

abbrev Rig := Package S.B.S S.B.table S.proj
variable (P : Rig S)

def hop (n : ℕ) := D n ^ 162
def reach (n : ℕ) := D n ^ 180

lemma hop_pos (n : ℕ) : 0 < hop n := pow_pos (D_pos n) _
lemma reach_pos (n : ℕ) : 0 < reach n := pow_pos (D_pos n) _

lemma tag_card : ∃ k : ℕ, ∀ m, Nat.card (S.Tag m) ≤ m.val ^ k := by
  obtain ⟨k,h⟩ := Image.card_le d (cx X a) (cx X a)
  exact ⟨k, fun m => by simpa [Nat.card_eq_fintype_card] using h (ZMod m)⟩

lemma tag_bits :
    ∀ᶠ n in atTop, ∀ m, window n m → Nat.card (S.Tag m) ≤ 2 ^ (N n ^ 2) := by
  obtain ⟨k,hk⟩ := tag_card S
  have : 0 < Real.log 2 := by positivity
  have : ∀ᶠ n in atTop, ((k:ℝ)+1) * D n ≤ (N n:ℝ)^2 * Real.log 2 := by roll_size
  filter_upwards [this] with n h m hm
  refine (hk m).trans ?_
  have hr : (m.val:ℝ) ^ k ≤ 2 ^ (N n ^ 2) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Nat.cast_pow]
    refine (mul_le_mul_of_nonneg_left hm.2 (by positivity)).trans (le_trans ?_ h)
    exact mul_le_mul_of_nonneg_right (by linarith) (D_pos n).le
  exact_mod_cast hr

lemma separates :
    ∃ e : ℕ, ∀ᶠ n in atTop, ∀ m : ℕ+, D n ^ e ≤ m.val → Separates L d m.val (reach n + hop n) := by
  obtain ⟨k,h⟩ := separates_poly L d
  have : ∃ e : ℕ, ∀ᶠ n in atTop, 2 * (reach n + hop n)^k < D n ^ e := by
    unfold reach hop
    apply Size.below_power
    roll_size
  obtain ⟨e,b⟩ := this
  refine ⟨e,?_⟩
  have : ∀ᶠ n in atTop, 2 ≤ reach n + hop n := by unfold reach hop; roll_size
  filter_upwards [this,b] with n hn hb m hm
  exact h _ _ (by rw [max_eq_right hn]; exact hb.trans_le hm)

lemma turns :
    ∀ᶠ n in atTop, ∀ (e) (l : (P.back e).scene.Word),
      l.length ≤ P.K * J n ^ 2 → L.size (S.turn l) ≤ hop n := by
  have := zero_lt_one.trans_le P.ge
  have : Finite (Set.range P.back) := P.back_finite
  have : ∀ᶠ n in atTop, ∀ (b : Set.range P.back) (l : b.val.scene.Word),
      l.length ≤ P.K * J n ^ 2 → L.size (S.turn l) ≤ hop n := by
    refine eventually_all.mpr fun b => ?_
    obtain ⟨c,hc,h⟩ := S.turn_bound L b.val.scene
    have : ∀ᶠ n in atTop, (c+1) * (P.K * J n ^ 2) ≤ hop n := by
      unfold J hop; push_cast; roll_size
    filter_upwards [this] with n hn l hl
    refine (h l).trans (le_trans ?_ hn)
    gcongr
    linarith
  exact this.mono fun n h e => h ⟨_,Set.mem_range_self e⟩

/-- Sectorwise patch data. -/
structure Patch (e : Emb) (n : ℕ) (m : ℕ+) where
  f : S.Tag m → S.Tag m
  bound (u) : L.size (S.short L f u) ≤ reach n
  bad : Set (S.B.S.Index m)
  light : Slide.Check.Light (param n) bad
  safe (j) : j ∉ bad → (S.tagSize L m).Safe (hop n) f (S.pos e (P.back e).source j)
  sep : Separates L d m.val (reach n + hop n)
  turn (l : (P.back e).scene.Word) :
    l.length ≤ P.K * J n ^ 2 → L.size (S.turn l) ≤ hop n

lemma exists_patch :
    ∃ k : ℕ, ∀ᶠ n in atTop, ∀ m, window n m → D n ^ k ≤ m.val →
      ∀ e, Nonempty (Patch S L P e n m) := by
  obtain ⟨k,sep⟩ := separates L (d := d)
  refine ⟨k,?_⟩
  classical
  have : ∀ᶠ n in atTop, 2 * hop n * (N n:ℝ)^6 * ((N n:ℝ)^2 + 1) ≤ reach n := by
    unfold hop reach; roll_size
  filter_upwards [tag_bits S, sep, turns S L P, this]
    with n bits sep turn bound m hm hk e
  let := Fintype.ofFinite (S.Tag m)
  let pos := S.pos e (P.back e).source (n := m)
  obtain ⟨f,hf,cost⟩ := (S.tagSize L m).patches (hop_pos n).le
    (pow_pos (N_pos n) 6) (bits m hm) pos (fun j => j.mult) (fun _ => Nat.cast_nonneg _)
  let bad := {j | ¬ (S.tagSize L m).Safe (hop n) f (pos j)}
  refine ⟨⟨f, ?_, bad, ?_, fun j h => not_not.mp h, sep m hk, turn e⟩⟩
  · intro u; rw [S.short_size]; exact (hf u).trans (by push_cast; exact bound)
  · rw [← Nat.cast_sum, ← Nat.cast_sum, DivTable.sum_mult_index] at cost
    push_cast at cost
    unfold Slide.Check.Light
    simpa [Set.indicator, bad, Finset.sum_filter, param, Slide.Check.choose, Slide.extra] using cost

lemma agree (e : Emb) : S.Agree (P.access e) := P.agree e

namespace Patch
variable {S L P} {e : Emb} {n : ℕ} {m : ℕ+}
variable (p : Patch S L P e n m) {u : Entry}

/-- Patch tag. -/
def tag (i : S.B.Index u m) := p.f (S.pos e ((P.back e).dest u) i)
def srcTag (j : S.B.S.Index m) := p.f (S.pos e (P.back e).source j)

/-- Prefix loop to pose at the target. -/
def loop (i : S.B.Index u m) := S.short L p.f (S.pos e ((P.back e).dest u) i)
def srcLoop (j : S.B.S.Index m) := S.short L p.f (S.pos e (P.back e).source j)

lemma loop_bound (i : S.B.Index u m) : L.size (p.loop i) ≤ reach n := p.bound _

/-- Safe probes from target to source preserve patch tag and carry
prefix loop to prefix loop in truncation. -/
lemma hike (i : S.B.Index u m) :
    ∃ g, (P.access e).Lift g ∧
      g (((P.back e).dest u).d i.base 0) = (S.B.T.X m).map e rfl i.pt ∧
      ∀ l : (P.back e).scene.Word, l.length ≤ P.K * J n ^ 2 →
        ∀ j : S.B.S.Index m,
          g ((P.back e).scene.act l ((P.back e).source.d j.base 0)) =
            (S.B.T.X m).map e rfl j.pt →
          j ∉ p.bad → p.tag i = p.srcTag j ∧
            cls ℂ d (Loop.arc (p.loop i * S.turn l)) = cls ℂ d (Loop.arc (p.srcLoop j)) := by
  obtain ⟨W, hi⟩ := Slice.Lift.exists_through (S := S) (A := P.access e) i (P.visits e u _)
  refine ⟨_, W.lift, hi.2, ?_⟩
  intro l hl j hj safe
  have hit : W.Hits j ((P.back e).scene.act l ((P.back e).source.d j.base 0)) :=
    ⟨by rw [Scene.Access.act]; exact P.visits_src e _, hj⟩
  have next := Slice.pos_next (agree S P e) (P.visits e u) (P.visits_src e) W l hi hit
  exact S.short_next L p.bound p.sep _ (p.turn l hl) next (p.safe j safe)

lemma probe (s : Set (S.Tag m)) :
    P.Probe e (J n) (p.srcTag ⁻¹' s) p.bad (i := u) (p.tag ⁻¹' s) := by
  intro i
  obtain ⟨g,a,b,h⟩ := p.hike i
  refine ⟨g,a,b, fun l hl j hj hj' => ?_⟩
  rw [Set.mem_preimage, Set.mem_preimage, (h l hl j hj hj').1]

def mark (P : Rig S) (e : Emb) (i : S.B.Index u m) :=
  ((P.back e).dest u).d i.base 0

lemma mem_mark (P : Rig S) (e : Emb) (i : S.B.Index u m) :
    mark P e i ∈ (P.back e).scene.core :=
  ((P.back e).dest u).core i.base (Metric.mem_ball_self ((P.back e).dest u).pos)

lemma mark_at (P : Rig S) (e : Emb) (i : S.B.Index u m)
    (c : X.pts ℚ) (hc : S.At c i.base) :
    cx X c = S.mark (P.back e).scene (mark P e i) :=
  (hc.ends e).unique ((agree S P e).center (P.visits e u) _)

/-- Short pose recast at specified anchor. -/
def pose (i : S.B.Index u m) (c : X.pts ℚ) : RatArc X a c :=
  S.poseAt (p.loop i) (mark P e i) _

lemma valid (i : S.B.Index u m) (c : X.pts ℚ) (hc : S.At c i.base) :
    S.Valid e i (S.deck L (p.tag i) • p.pose i c) :=
  Slice.valid_poseAt L (agree S P e) (P.visits e u) i (hc.ends e) p.f

variable {σ : Bool}

/-- Actual long pair path. -/
def path (i : S.Start σ m) (j : S.Last m) : RatArc X a b :=
  (S.deck L (p.tag i.1) • p.pose i.1 a).symm.trans
    (S.deck L (p.tag j) • p.pose j b)

lemma path_move (i : S.Start σ m) (j : S.Last m) :
    RatFinite.move X d m a b baseEmb e (cls _ d (S.pair i j)) = cls _ d (p.path i j) :=
  S.pair_move i j (p.valid i.1 a (S.at_first _ _ i.2))
    (p.valid j b (S.at_last _))

end Patch
end BSD.P4.Proxy

end
end OAI.NumberTheory.BirchSwinnertonDyer
