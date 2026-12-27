module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Packets
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Arith.ShiftAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RelativeTower
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Coprm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.Discrim


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open Filter Topology Set Film SharedCat H

set_option autoImplicit false

open Real

namespace Tape.K10.Far

def low (n : ℝ) : TimeAxis := ⟨-n,1⟩
@[simp] lemma low_t (n) : (low n).t = -n := rfl
@[simp] lemma low_g (n) : (low n).g = 1 := rfl

lemma tendsto_low : Tendsto (fun n => (low n).R) atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero

/-- Cost scaling. -/
def tick (p : Nat.Primes) : ℝ := logPeriod p / p

lemma tick_pos (p : Nat.Primes) : 0 < tick p :=
  div_pos (logPeriod_pos p) (by exact_mod_cast p.prop.pos)

end Tape.K10.Far
open Tape.K10.Far

variable {F : Level}

/-- Matching point. -/
def Level.θ (F : Level) (n : ℝ) (v : FPlace F) : F.Time :=
  F.resTime (low n) * F.jump v 1

lemma Level.θ_t (F : Level) (n) (v) :
    (F.θ n v).t = logPeriod v.p - n := by
  simp [Level.θ, sub_eq_add_neg, add_comm]

lemma Level.θ_g (F : Level) (n) (v) :
    (F.θ n v).g = v.frobOver ℚ := by
  simp [Level.θ]

namespace Level

variable (F : Level) (A : Arith) [Shifts A]

/-- Reduction at scaled duration b. -/
def slice (v : FPlace F) (b : ℝ) : Depth A :=
  A.shiftAt F (.finite v) (tick v.p * b)

lemma slice_mono (v : FPlace F) : Monotone (F.slice A v) :=
  fun {_ _} h => Shift.monotone _ (mul_le_mul_of_nonneg_left h (tick_pos _).le)

lemma slice_add (v : FPlace F) {b c} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    F.slice A v (b+c) = F.slice A v b + F.slice A v c := by
  unfold slice
  rw [mul_add, Shift.map_add _ (mul_nonneg (tick_pos _).le hb) (mul_nonneg (tick_pos _).le hc)]

@[simp] lemma slice_zero (v : FPlace F) : F.slice A v 0 = 0 := by simp [slice]

lemma slice_cost (v : FPlace F) {b} (hb : 0 ≤ b) :
    (F.slice A v b).cost = b * (F.mass (.finite v) * tick v.p) := by
  unfold slice
  rw [Shift.cost_apply _ (mul_nonneg (tick_pos _).le hb), A.weight_shiftAt]
  ring

lemma slice_coprm {v v' : FPlace F} (h : v ≠ v') (b c) :
    (F.slice A v b).Coprm (F.slice A v' c) :=
  A.shiftAt_finite_coprm F h _ _

end Level

namespace Tape.K10.Far

/-- Fix finite Galois levels cofinal with p; might as well arrange
that p itself is unramified for all sufficiently large p. -/
lemma levels :
    ∃ L : Nat.Primes → Level, Tendsto L cofinite atTop ∧ ∀ᶠ p in cofinite, (L p).Unram p := by
  classical
  obtain ⟨F,hF⟩ := exists_seq_tendsto (atTop : Filter Level)
  let r (p : Nat.Primes) := Nat.findGreatest (fun i => (F i).Unram p) p
  refine ⟨F ∘ r, hF.comp ?_, ?_⟩
  · have t : Tendsto (fun p : Nat.Primes => (p : ℕ)) cofinite atTop :=
      Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite
    apply tendsto_atTop.2
    intro i
    filter_upwards [(F i).eventually_unram, t.eventually (eventually_ge_atTop i)] with p hu h
    exact Nat.le_findGreatest h hu
  · filter_upwards [(F 0).eventually_unram] with p hu
    exact Nat.findGreatest_spec (P := fun i => (F i).Unram p) (Nat.zero_le _) hu

def level : Nat.Primes → Level := levels.choose

lemma tendsto_level : Tendsto level cofinite atTop := levels.choose_spec.1
lemma unram_level : ∀ᶠ p in cofinite, (level p).Unram p := levels.choose_spec.2

structure Chair where
  p : Nat.Primes
  v : FPlace (level p)
  over : v.p = p

namespace Chair
variable (s : Chair)

def σ : ℝ := (level s.p).mass (.finite s.v) * tick s.v.p

lemma σ_pos : 0 < s.σ := mul_pos ((level _).mass_pos _) (tick_pos _)

/-- Matching point (galois coordinate lifted arbitrarily). -/
def θ (n : ℝ) : TimeAxis :=
  ⟨logPeriod s.p - n, ((level _).surjective_res (s.v.frobOver ℚ)).choose⟩

lemma θ_t (n) : (s.θ n).t = logPeriod s.p - n := rfl

lemma θ_g (n) : (level s.p).res (s.θ n).g = s.v.frobOver ℚ :=
  ((level _).surjective_res _).choose_spec

variable (A : Arith) [Shifts A]

def slice (b : ℝ) := (level _).slice A s.v b

lemma slice_cost {b} (hb : 0 ≤ b) : (s.slice A b).cost = b * s.σ :=
  (level _).slice_cost A s.v hb

lemma slice_mono : Monotone (s.slice A) := (level _).slice_mono A s.v

lemma slice_add {b c} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    s.slice A (b+c) = s.slice A b + s.slice A c := (level _).slice_add A s.v hb hc

@[simp] lemma slice_zero : s.slice A 0 = 0 := (level _).slice_zero A s.v

lemma coprm_shiftP (p : Nat.Primes) (h : s.p ≠ p) (b c) :
    (s.slice A b).Coprm (A.shiftP p c) :=
  A.shiftAt_coprm_shiftP (level _) (s.over.trans_ne h) _ _

lemma slice_coprm {s t : Chair} (h : s ≠ t) (b c) :
    (s.slice A b).Coprm (t.slice A c) := by
  by_cases e : s.p = t.p
  · rcases s with ⟨p,v,hv⟩
    rcases t with ⟨_,w,hw⟩
    cases e
    exact (level p).slice_coprm A (fun h' => h (by cases h'; rfl)) b c
  · exact (s.coprm_shiftP A t.v.p (by rw [t.over]; exact e) b _).of_le_right (A.shiftAt_le_shiftP _ t.v _)

end Chair

lemma Chair.tendsto_p : Tendsto Chair.p cofinite cofinite := by
  rw [Tendsto, le_cofinite_iff_eventually_ne]
  intro p
  rw [eventually_map, eventually_cofinite]
  let S := {v : FPlace (level p) | v.p = p}
  have hf : S.Finite := by
    simpa using eventually_cofinite.mp ((FPlace.tendsto_p (K := (level p))).eventually
      (le_cofinite_iff_eventually_ne.mp le_rfl p))
  let g : S → Chair := fun v => ⟨p, v, v.2⟩
  have := hf.to_subtype
  refine (finite_range g).subset ?_
  rintro ⟨q,v,hv⟩ h
  have : q = p := not_ne_iff.mp h
  subst q
  exact ⟨⟨v,hv⟩,rfl⟩

lemma Chair.tendsto_t (n : ℝ) :
    Tendsto (fun s : Chair => (s.θ n).t) cofinite atTop := by
  apply tendsto_atTop_add_const_right
  exact tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
    ((Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite).comp tendsto_p))

/-- Ultrafilter on (time, sector), equivalently on triples (time, prime, endpoint).
The last condition excludes even negligibility measured along this particular
time ultrafilter. Only finite slices needed, by localization near θ. -/
structure Germ where
  ultra : Ultrafilter (ℝ × Chair)
  high : Tendsto Prod.fst ultra.toFilter atTop
  θ : TimeAxis
  tendsto : Tendsto (fun i => i.2.θ i.1) ultra.toFilter (𝓝 θ)
  avoid (B : ℝ → Finset Chair) :
    Tendsto (fun n => ∑ s ∈ B n, s.σ) (ultra.map Prod.fst).toFilter (𝓝 0) →
    ∀ᶠ i in ultra.toFilter, i.2 ∉ B i.1

abbrev Germ.ω (G : Germ) := G.ultra.map Prod.fst

lemma Germ.ω_top (G : Germ) : G.ω.toFilter ≤ atTop := G.high

end Tape.K10.Far

namespace TimeCell
variable (C : TimeCell)

lemma finite_sectors (n) : {s : Chair | s.θ n ∈ C.set}.Finite := by
  refine (eventually_cofinite.mp ((Chair.tendsto_t n).eventually
    (eventually_ge_atTop C.b))).subset ?_
  exact fun s h => not_le.mpr (((C.mem_set _).mp h).1.2)

/-- Finite window at time n. -/
def sectors (n) := (C.finite_sectors n).toFinset

lemma mem_sectors (n) (s : Chair) :
    s ∈ C.sectors n ↔ s.θ n ∈ C.set :=
  Set.Finite.mem_toFinset _

lemma sectors_avoid (p : Nat.Primes) :
    ∀ᶠ n in atTop, ∀ s ∈ C.sectors n, s.p ≠ p := by
  filter_upwards [eventually_gt_atTop (logPeriod p - C.a)] with n hn s hs e
  have hx := ((C.mem_set _).mp ((C.mem_sectors _ _).mp hs)).1.1
  rw [Chair.θ_t, e] at hx
  linarith

lemma sectors_eventually {P : Chair → Prop} (h : ∀ᶠ s in cofinite, P s) :
    ∀ᶠ n in atTop, ∀ s ∈ C.sectors n, P s := by
  have e : ∀ᶠ n in atTop, ∀ s ∈ {s | ¬P s}, ∀ t ∈ C.sectors n, t.p ≠ s.p :=
    (eventually_cofinite.mp h).eventually_all.mpr fun s _ => C.sectors_avoid s.p
  filter_upwards [e] with n hn s hs
  by_contra h'
  exact hn s h' s hs rfl

lemma sectors_sum_vanish {f : Chair → ℝ} (hf : Summable f) :
    Tendsto (fun n => ∑ v ∈ C.sectors n, f v) atTop (𝓝 0) := by
  intro S hS
  obtain ⟨s,hs⟩ := summable_iff_vanishing.mp hf S hS
  rw [mem_map]
  have hc : ∀ᶠ n in atTop, ∀ v ∈ s, ∀ u ∈ C.sectors n, u.p ≠ v.p :=
    s.eventually_all.mpr fun v _ => C.sectors_avoid v.p
  filter_upwards [hc] with n hn
  exact hs _ (Finset.disjoint_right.mpr fun v hv hv' => hn v hv v hv' rfl)

variable (A : Arith) [Shifts A]

def depth (b : ℝ) (n : ℝ) : Depth A := ∑ s ∈ C.sectors n, s.slice A b

lemma slice_pairwise (b n) :
    (C.sectors n : Set Chair).Pairwise fun s s' => (s.slice A b).Coprm (s'.slice A b) :=
  fun _ _ _ _ h => Chair.slice_coprm A h _ _

end TimeCell

namespace Film.Stripe

variable (W : Stripe F)

abbrev sectors := W.cell.sectors

lemma mem_sectors (n) (s : Chair) :
    s ∈ W.sectors n ↔ s.θ n ∈ W.set := W.cell.mem_sectors ..

lemma sectors_avoid (p : Nat.Primes) :
    ∀ᶠ n in atTop, ∀ s ∈ W.sectors n, s.p ≠ p :=
  W.cell.sectors_avoid p

section
variable (A : Arith) [Shifts A]

abbrev depth := W.cell.depth A

lemma depth_coprm {K : Level} {W : Stripe F} {U : Stripe K}
    (h : Disjoint W.set U.set) (b c n) :
    (W.depth A b n).Coprm (U.depth A c n) := by
  refine Depth.coprm_sum_right fun s hs =>
    Depth.Coprm.symm (Depth.coprm_sum_right fun t ht =>
      Chair.slice_coprm A ?_ _ _)
  rintro rfl
  exact Set.disjoint_left.mp h ((W.mem_sectors _ _).mp ht) ((U.mem_sectors _ _).mp hs)

lemma depth_coprm_p (p : Nat.Primes) {n} (h : ∀ s ∈ W.sectors n, s.p ≠ p) (b c) :
    (W.depth A b n).Coprm (A.shiftP p c) :=
  Depth.Coprm.symm (Depth.coprm_sum_right fun s hs =>
    (s.coprm_shiftP A p (h s hs) _ _).symm)

lemma eventually_depth_coprm {K : Level} (U : Stripe K) (m) :
    ∀ᶠ n in atTop, ∀ b c, (W.depth A b n).Coprm (U.depth A c m) := by
  have e : ∀ᶠ n in atTop, ∀ t ∈ U.sectors m, ∀ s ∈ W.sectors n, s.p ≠ t.p :=
    (U.sectors m).eventually_all.mpr fun t _ => W.sectors_avoid t.p
  filter_upwards [e] with n h b c
  refine Depth.coprm_sum_right fun t ht =>
    Depth.Coprm.symm (Depth.coprm_sum_right fun s hs =>
      Chair.slice_coprm A ?_ _ _)
  rintro rfl
  exact h _ ht _ hs rfl

lemma depth_mono {b c} (h : b ≤ c) (n) :
    W.depth A b n ≤ W.depth A c n :=
  Finset.sum_le_sum fun s _ => s.slice_mono A h

lemma depth_add {b c} (hb : 0 ≤ b) (hc : 0 ≤ c) (n) :
    W.depth A (b+c) n = W.depth A b n + W.depth A c n := by
  simp [depth, TimeCell.depth, Chair.slice_add _ _ hb hc, Finset.sum_add_distrib]

end

lemma disjoint_atSet {W U : Stripe F} :
    Disjoint W.atSet U.atSet ↔ Disjoint W.set U.set := by
  rw [Set.disjoint_left, Set.disjoint_left, F.surjective_resTime.forall]
  simp

/-! ## Geometry of windows -/

variable (J I : Stripe F)

-- Here J is low and I high.

/-- Focus I: match the entire high stripe, using some of J. -/
def Sends : Prop :=
  ∀ θ ∈ W.atSet, I.shift θ⁻¹ ≤ J

/-- Match the entire low stripe to some of I. -/
def Receives : Prop :=
  ∀ θ ∈ W.atSet, J.shift θ ≤ I

/-- Window for matching the narrower of a low and a high stripe
(if their lengths differ). -/
def window : Stripe F :=
  if h : I.len < J.len then
    { x := I.y - J.y
      y := I.x - J.x
      g := J.g⁻¹ * I.g
      xy := by unfold len at h; linarith only [h]
      len_le := by linarith only [I.xy, J.len_le] }
  else if h : J.len < I.len then
    { x := I.x - J.x
      y := I.y - J.y
      g := J.g⁻¹ * I.g
      xy := by unfold len at h; linarith only [h]
      len_le := by linarith only [J.xy, I.len_le] }
  else I

variable {J I}

lemma window_sends (h : I.len < J.len) : (J.window I).Sends J I := by
  intro θ hθ
  rw [window, _root_.dite_eq_left h] at hθ
  change ((I.y - J.y ≤ θ.t ∧ θ.t < I.x - J.x) ∧ θ.g = J.g⁻¹ * I.g) at hθ
  simp [le_iff, hθ.2]
  constructor <;> linarith only [hθ.1]

lemma window_receives (h : J.len < I.len) : (J.window I).Receives J I := by
  intro θ hθ
  rw [window, _root_.dite_eq_right h.not_gt, _root_.dite_eq_left h] at hθ
  change ((I.x - J.x ≤ θ.t ∧ θ.t < I.y - J.y) ∧ θ.g = J.g⁻¹ * I.g) at hθ
  simp [le_iff, hθ.2]
  constructor <;> linarith only [hθ.1]

lemma window_sends_κ (h : I.len < J.len) : (J.window I).κ = J.κ - I.κ := by
  rw [window, _root_.dite_eq_left h]
  simp only [κ, len]
  ring

lemma window_receives_κ (h : J.len < I.len) : (J.window I).κ = I.κ - J.κ := by
  rw [window, _root_.dite_eq_right h.not_gt, _root_.dite_eq_left h]
  simp only [κ, len]
  ring

variable {W} {U J' I' : Stripe F}

lemma Sends.disjoint (h : W.Sends J I) (h' : U.Sends J' I) (hd : Disjoint J.set J'.set) :
    Disjoint W.set U.set := by
  rw [← disjoint_atSet, Set.disjoint_left]
  intro θ hW hU
  obtain ⟨x,hx⟩ := (I.shift θ⁻¹).nonempty_set
  exact Set.disjoint_left.mp hd (h _ hW hx) (h' _ hU hx)

lemma Receives.disjoint (h : W.Receives J I) (h' : U.Receives J I')
    (hd : Disjoint I.set I'.set) : Disjoint W.set U.set := by
  rw [← disjoint_atSet, Set.disjoint_left]
  intro θ hW hU
  obtain ⟨x,hx⟩ := (J.shift θ).nonempty_set
  exact Set.disjoint_left.mp hd (h _ hW hx) (h' _ hU hx)

end Film.Stripe

namespace Tape.K10.Far

open Level

def lower {L : Level} (h : F ≤ L) (v : FPlace L) : FPlace F :=
  letI : Algebra F L := (Level.incl h).toAlgebra
  v.below F

lemma lower_p {L : Level} (h : F ≤ L) (v : FPlace L) :
    (lower h v).p = v.p :=
  letI : Algebra F L := (Level.incl h).toAlgebra
  v.p_below F

lemma lower_frob {L : Level} (h : F ≤ L) (v : FPlace L) (hu : F.Unram v.p) :
    restr h (v.frobOver ℚ) = (lower h v).frobOver ℚ := by
  let : Algebra F L := (Level.incl h).toAlgebra
  have hb : (lower h v).inertiaOver ℚ = ⊥ := by
    rw [← Subgroup.card_eq_one, FPlace.card_inertiaOver, ← unram_iff_ramificationIdx, lower_p]
    exact hu
  rw [← mul_inv_eq_one, ← Subgroup.mem_bot, ← hb]
  exact v.restrictNormal_frobOver ℚ F

lemma Chair.lower_θ (s : Chair) (h : F ≤ level s.p) (hu : F.Unram s.p) (n) :
    F.resTime (s.θ n) = F.θ n (lower h s.v) := by
  ext
  · simp [θ_t, Level.θ_t, lower_p, s.over]
  · rw [Level.θ_g, ← lower_frob _ _ (by rw [s.over]; exact hu),
      ← Chair.θ_g s n, restr_res]
    rfl

lemma Chair.eventually_lower (F : Level) (A : Arith) [Shifts A] :
    ∀ᶠ s : Chair in cofinite, ∃ v : FPlace F, v.p = s.p ∧ F.Unram v.p ∧
      (∀ n, F.resTime (s.θ n) = F.θ n v) ∧ ∀ b, s.slice A b ≤ F.slice A v b := by
  filter_upwards [(tendsto_level.comp tendsto_p).eventually (eventually_ge_atTop F),
    tendsto_p.eventually F.eventually_unram] with s h hu
  change F ≤ level s.p at h
  refine ⟨lower h s.v, (lower_p ..).trans s.over, ?_, s.lower_θ h hu, fun b => ?_⟩
  · rwa [lower_p, s.over]
  · unfold slice Level.slice
    rw [lower_p]
    exact A.shiftAt_le h _ _

end Tape.K10.Far
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
