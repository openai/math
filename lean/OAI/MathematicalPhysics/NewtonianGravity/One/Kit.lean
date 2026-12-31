module

public import OAI.MathematicalPhysics.NewtonianGravity.One.LayoutSetup
public import OAI.MathematicalPhysics.NewtonianGravity.BasisLeg

/-!
# Blueprint from period modes and central seed

We first build a `Kit`, containing parameters, a pair of modes,
and a central seed, at a single design. Here we define kits and the
corresponding witness blueprint `Kit.plan`, and begin proofs of
its properties.

The period length is global; the choice of tempo (step in bits `l`) is
design dependent. In addition to arranging large gains we must have
sufficiently mild decay of *all leading modes*, including relative to
design-dependent power requirements. The rates are fixed before we
choose `l`, so this is possible.
-/

@[expose] public section
noncomputable section

set_option maxSynthPendingDepth 3

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Layout

open Filter Topology Set

structure Kit (p r : ℕ) [NeZero p] where
  T : Theme r
  [period : NeZero T.P]
  m : Mass (SplitIx p)
  mode : Side → HalfModes p T.P (Fin (r + 1))
  first : SiteRow (Fin p)
  σ : ℝ
  η : ℝ
  hp : 2 ≤ p
  pos : m.Pos
  seed : (mode .future).Seed (mode .past) m first
  regular (s) : (mode s).Regular m
  gain (s) : (mode s).gain = T.gain
  same (s) : (mode s).rate = (mode .future).rate
  η_pos : 0 < η
  ample : 2 ≤ T.R ^ σ
  wide : 2 ≤ T.R ^ (η / 4)
  room (s i) : ((mode s).rate i)⁻¹ ≤ T.R ^ (η / 4)

attribute [instance] Kit.period

namespace Kit

variable {p r : ℕ} [NeZero p] (K : Kit p r)

lemma valid (s) : (K.mode s).Valid K.m :=
  (K.regular s).valid.self_of_nhds

/-! ## Decay rates -/

def second : ℝ := (K.mode .future).rate 1
def rate : ℝ := max 2⁻¹ (K.second ^ (K.T.P : ℝ)⁻¹)
def h (c : ℕ) : ℝ := 2⁻¹ ^ c
/-- Decay at the second rate, through all *completed* periods on this half. -/
def decay (e : Edge) : ℝ := K.second ^ (e.i / K.T.P)

lemma period_pos : 0 < K.T.P := NeZero.pos _

lemma zero_lt_one_fin (hp : 2 ≤ p) : (0 : Fin p) < 1 := by
  change 0 < 1 % p
  rw [Nat.mod_eq_of_lt hp]
  decide

lemma second_pos : 0 < K.second := (K.valid _).rate_pos _

lemma second_lt : K.second < 1 := by
  rw [← (K.valid .future).rate_zero]
  exact (K.valid _).rate_anti (zero_lt_one_fin K.hp)

lemma rate_ref (s) : (K.mode s).rate 1 = K.second :=
  congrFun (K.same s) 1

lemma half_le : 2⁻¹ ≤ K.rate := le_max_left _ _

lemma rate_pow : K.second ≤ K.rate ^ K.T.P :=
  calc
    _ = (K.second ^ (K.T.P : ℝ)⁻¹) ^ K.T.P :=
      (Real.rpow_inv_natCast_pow K.second_pos.le K.period_pos.ne').symm
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg K.second_pos.le _) (le_max_right _ _) _

lemma rate_pos : 0 < K.rate := (inv_pos.mpr zero_lt_two).trans_le K.half_le

lemma rate_lt : K.rate < 1 :=
  max_lt (inv_lt_one_of_one_lt₀ one_lt_two)
    (Real.rpow_lt_one K.second_pos.le K.second_lt (inv_pos.mpr (Nat.cast_pos.mpr K.period_pos)))

lemma decay_eq (e : Edge) (s) :
    K.decay e = ((K.mode s).rate 1) ^ (e.i / K.T.P) := by rw [decay, K.rate_ref]

lemma decay_pos (e : Edge) : 0 < K.decay e := pow_pos K.second_pos _

lemma decay_le (e : Edge) : K.decay e ≤ K.second⁻¹ * K.rate ^ e.i := by
  rw [le_inv_mul_iff₀ K.second_pos, decay, ← pow_succ']
  refine (pow_le_pow_left₀ K.second_pos.le K.rate_pow _).trans ?_
  rw [← pow_mul, Nat.mul_comm]
  exact pow_le_pow_of_le_one K.rate_pos.le K.rate_lt.le
    ((Nat.div_lt_iff_lt_mul K.period_pos).mp (Nat.lt_succ_self _)).le

lemma width (c) :
    h c ∈ Icc (((2 : ℝ) ^ (K.T.l * c)) ^ (-K.σ)) (K.rate ^ c) := by
  refine ⟨?_, pow_le_pow_left₀ (inv_pos.mpr zero_lt_two).le K.half_le _⟩
  rw [pow_mul, ← Theme.R, ← Real.rpow_natCast_mul K.T.R_pos.le,
    mul_comm, Real.rpow_mul_natCast K.T.R_pos.le, Real.rpow_neg K.T.R_pos.le]
  exact pow_le_pow_left₀ (inv_nonneg.mpr (Real.rpow_nonneg K.T.R_pos.le _))
    (inv_anti₀ zero_lt_two K.ample) _

lemma h_pos (c) : 0 < h c := pow_pos (inv_pos.mpr zero_lt_two) _

lemma h_le (c) : h c ≤ 1 :=
  pow_le_one₀ (inv_pos.mpr zero_lt_two).le (inv_le_one_of_one_le₀ one_le_two)

variable {w : Song r} (hw : w.toTheme = K.T)
include hw

/-- Combined loss from one power of the central width and
the decay of any leading mode through `n` periods. -/
lemma loss (k : ℤ) {n : ℕ} (hn : n ≤ k.natAbs) (s) (j) :
    (h w.c)⁻¹ * (((K.mode s).rate j) ^ n)⁻¹ ≤ w.L k ^ (K.η / 4) := by
  rw [Song.L_eq, hw, ← Real.rpow_natCast_mul K.T.R_pos.le,
    mul_comm _ (K.η / 4), Real.rpow_mul_natCast K.T.R_pos.le, Song.h, pow_add,
    h, ← inv_pow, inv_inv, ← inv_pow]
  have hr := one_le_two.trans K.wide
  have rp : 0 ≤ ((K.mode s).rate j)⁻¹ := (inv_pos.mpr ((K.valid s).rate_pos j)).le
  exact mul_le_mul (pow_le_pow_left₀ zero_lt_two.le K.wide _)
    ((pow_le_pow_left₀ rp (K.room s j) _).trans (pow_le_pow_right₀ hr hn))
    (pow_nonneg rp _) (pow_nonneg (zero_le_one.trans hr) _)

lemma width_edge (e : Edge) (s) :
    w.L (e.enc s) ^ (-(K.η / 4)) ≤ h w.c * K.decay e := by
  rw [Real.rpow_neg (w.L_pos _).le]
  have hn : e.i / K.T.P ≤ (e.enc s).natAbs := (Nat.div_le_self ..).trans (e.le_natAbs_enc _)
  have he : (h w.c * K.decay e)⁻¹ ≤ w.L (e.enc s) ^ (K.η / 4) := by
    rw [mul_inv]
    exact K.loss hw _ hn .future 1
  simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (mul_pos (h_pos _) (K.decay_pos _))) he

end Kit
end OAI.MathematicalPhysics.NewtonianGravity.One.Layout

/-! ## Normalized transfer kernels

After any number of periods the outward scalar transfer is the
leading channel plus a residual kernel (second component of `weight`) multiplied by the
second rate to that number of periods. The possible kernels have a
compact closure: we include one limit point.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.HalfModes

variable {p P : ℕ} [NeZero p] {A : Type}

local notation "Row" => SiteRow (Fin p)

abbrev Weight (p) := ℝ × RowEnd p

variable (M : HalfModes p P A)

def coeff (j : Fin p) : Row →L[ℝ] ℝ :=
  (EuclideanSpace.proj j).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp M.base.inverse)

def channel (j : Fin p) : RowEnd p :=
  (M.coeff j).smulRight (M.base.col j)

def combine (w : Weight p) : RowEnd p :=
  M.channel 0 + w.1 • w.2

def slow (n : ℕ) (i : Fin p) : ℝ :=
  if i = 0 then 0 else (M.rate i / M.rate 1) ^ n

def fast (n : ℕ) (χ : ℝ) (i : Fin p) : ℝ :=
  χ / (M.rate i * M.rate 1) ^ n

def weight (n : ℕ) (χ : ℝ) : Weight p :=
  (M.rate 1 ^ n,
   M.base * RowEnd.diag (M.slow n) (M.fast n χ) * M.base.inverse)

def limit : Weight p := (0, M.channel 1)

def weights : Set (Weight p) :=
  insert M.limit (Set.range fun w : (Σ n, Fin n → A) => M.weight w.1 (M.prodChi w.2))

lemma combine_eq (w : Weight p) (x) :
    M.combine w x = M.coeff 0 x • M.base.col 0 + w.1 • w.2 x := rfl

lemma combine_limit (x) :
    M.combine M.limit x = M.coeff 0 x • M.base.col 0 := by
  rw [M.combine_eq, limit]
  simp only [zero_smul, add_zero]

lemma limit_mem : M.limit ∈ M.weights := Set.mem_insert ..

/-- Split off one distinguished column to cancel the leading mode. -/
lemma combine_decomp {r} (hr : M.coeff 0 r ≠ 0) (w : Weight p) (x) :
    let c := (M.coeff 0 r)⁻¹ * M.coeff 0 x
    M.combine w x = c • M.combine w r + w.1 • w.2 (x - c • r) := by
  intro c
  have hz : M.coeff 0 (x - c • r) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, mul_comm c]
    exact sub_eq_zero.mpr (mul_inv_cancel_left₀ hr _).symm
  have he : M.combine w (x - c • r) = w.1 • w.2 (x - c • r) := by
    rw [M.combine_eq, hz, zero_smul, zero_add]
  rw [← he, map_sub, map_smul, add_sub_cancel]

end OAI.MathematicalPhysics.NewtonianGravity.One.HalfModes

/-! ## Building the blueprint -/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Layout

open HalfModes (Weight)

def orient {p} : Side → RowEnd p
  | .future => 1
  | .past => SiteRow.rev

namespace Kit

variable {p r : ℕ} [NeZero p] (K : Kit p r)

local notation "Row" => SiteRow (Fin p)
local notation "Letter" => Fin (r + 1)
local notation "Masses" => Mass (SplitIx p)

def firstOut (s) := orient s K.first

/-- A central frame path (affine). -/
structure Path (B E : RowEnd p) : Prop where
  first : B.col 0 = K.first
  zero : E.col 0 = 0
  central (u : ℝ) (hu : |u| ≤ 1) :
    (K.mode .future).Central (K.mode .past) K.m (B + u • E)
  nc : NC.NCConst B
  nc' : NC.NCConst E

def fits (y v : Row) (w : RowEnd p × RowEnd p) : Prop :=
  K.Path w.1 w.2 ∧ w.1.col 1 = y ∧ w.2.col 1 = v

def choice (y v : Row) := select (K.fits y v)

def arc (y v : Row) (u : ℝ) : RowEnd p :=
  (K.choice y v).1 + u • (K.choice y v).2

def main (s : Side) : Row →L[ℝ] ℝ :=
  let c := (K.mode s).coeff 0
  (c (K.firstOut s))⁻¹ • c.comp (orient s)

/-- Subtract multiple of first row to cancel leading mode. Also converts to outward data. -/
def rest (s : Side) : RowEnd p :=
  orient s - (K.main s).smulRight (K.firstOut s)

/-- Phase within a period, specified also by side and letter. -/
abbrev Slot := (Side × Letter × Fin K.T.P)

namespace Slot

variable {K} (q : K.Slot)

abbrev side := q.1
abbrev letter := q.2.1
abbrev phase := q.2.2

abbrev half := K.mode q.side

def out : Leg p := q.half.route q.phase

def gainOut : Gain := q.half.gain q.letter

def dur (m : Masses) : ℝ := q.half.dur m q.letter q.phase

def before (m : Masses) : RowEnd p :=
  q.half.pre m q.letter q.phase.castSucc

def after (m : Masses) : RowEnd p :=
  q.half.pre m q.letter q.phase.succ

/-- Physical leg. -/
def leg : Leg p :=
  if q.side = .future then q.out else q.out.reverse

def time (m : Masses) : ℝ :=
  if q.side = .future then q.dur m else q.dur m / q.gainOut.time

def row (m : Masses) (s : Side) : RowEnd p :=
  orient q.side * if s = q.side then q.before m else q.after m

def vel (m : Masses) (s : Side) : Row →L[ℝ] ℝ :=
  q.side.time 1 •
    (if s = q.side then q.out.splitVS m (q.dur m)
      else q.gainOut.2⁻¹ • q.out.endVS (q.dur m)).comp (q.before m)

/-- Output operator from period-start outward data, at the physical tip. -/
def tip (m : Masses) (s : Side) : Row →L[ℝ] TipRow p :=
  (q.row m s).prod (q.vel m s)

/-- Tip output at a weight in the compactification, input in
central physical time. -/
def full (m : Masses) (s : Side) (w : Weight p) : Row →L[ℝ] TipRow p :=
  (q.tip m s).comp (q.half.combine w * orient q.side)

def tail (m : Masses) (s : Side) (w : Weight p) : Row →L[ℝ] TipRow p :=
  (q.tip m s).comp (w.2 * K.rest q.side)

def periodic (m : Masses) (s : Side) : TipRow p :=
  q.full m s q.half.limit K.first

end Slot

def phase (i : ℕ) : Fin K.T.P :=
  ⟨i % K.T.P, Nat.mod_lt i K.period_pos⟩

def slot (t : Tape r) (e : Edge) : K.Slot :=
  (e.side, t e.side (e.i / K.T.K), K.phase e.i)

def leg (e : Edge) : Leg p :=
  (K.slot (fun _ _ => 0) e).leg

/-- One letter per completed period; schedule letters last two periods each. -/
def word (t : Tape r) (e : Edge) : Fin (e.i / K.T.P) → Letter :=
  fun j => t e.side (j.val / 2)

def weight (t : Tape r) (e : Edge) : Weight p :=
  let M := K.mode e.side
  M.weight (e.i / K.T.P) (M.prodChi (K.word t e))

def times (m : Masses) (s : Side) (i : ℕ) (a : Letter) : ℝ :=
  Slot.time (K := K) (s, a, K.phase i) m

/-- Candidate blueprint. -/
def plan : Blueprint p r where
  leg := K.leg
  site i := (K.leg (edge i)).src
  time m t e := (K.slot t e).time m
  full m t e s := (K.slot t e).full m s (K.weight t e)
  tail m t e s := (K.slot t e).tail m s (K.weight t e)
  main := K.main
  first := K.first
  h := h
  decay := K.decay
  space := (RowEnd.Ω p K.first).ker
  frame y v := ∃ w, K.fits y v w
  z y v u := if 2 < p then (K.arc y v u).col 2 else 0
  periodic s a i := Slot.periodic (K := K) (s, a, K.phase i) K.m
  rate := K.rate

/-! ## Period phases -/

lemma phase_mod (i) : K.phase (i % K.T.P) = K.phase i :=
  Fin.ext (Nat.mod_mod ..)

lemma phase_block (i) : K.phase (i % K.T.K) = K.phase i := by
  have h : K.T.P ∣ K.T.K := dvd_mul_left ..
  exact Fin.ext (Nat.mod_mod_of_dvd i h)

lemma phase_zero : K.phase 0 = 0 :=
  Fin.ext (Nat.zero_mod _)

lemma tick (i) :
    ((K.phase i).succ = (K.phase (i + 1)).castSucc ∧
      (i + 1) / K.T.P = i / K.T.P) ∨
    ((K.phase i).succ = Fin.last _ ∧ K.phase (i + 1) = 0 ∧
      (i + 1) / K.T.P = i / K.T.P + 1) := by
  set p := K.T.P
  let r := (K.phase i).val
  have h : i + 1 = (r + 1) + p * (i / p) := by
    rw [Nat.add_right_comm]
    rw [show r = i % p by rfl, Nat.mod_add_div]
  rcases Nat.lt_or_eq_of_le (show r + 1 ≤ p from (K.phase i).isLt) with e | e
  · left
    rw [h]
    refine ⟨Fin.ext ?_, ?_⟩
    · change r + 1 = _ % p
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt e]
    · rw [Nat.add_mul_div_left _ _ K.period_pos, Nat.div_eq_of_lt e, zero_add]
  · right
    rw [h, e]
    refine ⟨Fin.ext e, Fin.ext ?_, ?_⟩
    · change _ % p = 0
      rw [Nat.add_mul_mod_self_left, Nat.mod_self]
    · rw [Nat.add_mul_div_left _ _ K.period_pos, Nat.div_self K.period_pos, add_comm]

def out (s : Side) (i : ℕ) := (K.mode s).route (K.phase i)

lemma out_src (s) (i) :
    (K.out s i).src = (K.mode s).route.station (K.phase i).castSucc := by
  rw [Route.station, Fin.lastCases_castSucc]
  rfl

lemma out_start (s) : (K.out s 0).src = none := by
  rw [K.out_src, K.phase_zero, Fin.castSucc_zero, (K.valid s).round.start]

lemma out_dst (s) (i) : (K.out s i).dst = (K.out s (i + 1)).src := by
  rw [K.out_src, out, (K.valid s).round.arrives]
  rcases K.tick i with ⟨e, _⟩ | ⟨e, f, _⟩
  · rw [e]
  · rw [e, f, Fin.castSucc_zero, (K.valid s).round.start,
      Route.station, Fin.lastCases_last]

lemma site_eq (s : Side) (i) :
    K.plan.site (s.enc i) = (K.out s i).src := by
  cases s
  · rfl
  · cases i with
    | zero => exact (K.out_start .future).trans (K.out_start .past).symm
    | succ i => exact (K.out .past i).reverse_src.trans (K.out_dst ..)

lemma src (e) :
    (K.plan.leg e).src = K.plan.site e.src := by
  change _ = (K.plan.leg (edge _)).src
  rw [e.edge_src]

lemma dst : ∀ e, (K.plan.leg e).dst = K.plan.site e.dst
  | ⟨.future, i⟩ => K.out_dst _ i
  | ⟨.past, i⟩ => (K.out .past i).reverse_dst.trans (K.site_eq .past i).symm

lemma site_periodic (s : Side) (i) :
    K.plan.site (s.enc i) = K.plan.site (s.enc (i % K.T.P)) := by
  rw [K.site_eq, K.site_eq, out, out, K.phase_mod]

open Filter in
lemma visits (s : Side) (i : StationIx p) :
    ∃ᶠ n in atTop, K.plan.site (s.enc n) = i := by
  have single : ∃ n, (K.out s n).src = i := by
    match i with
    | none => exact ⟨_, K.out_start s⟩
    | some k =>
      obtain ⟨j, hj⟩ := (K.valid s).visits k
      have phase : K.phase j = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
      have leaf : (K.out s j).leaf = k := by rw [out, phase, hj]
      by_cases h : (K.out s j).back = true
      · exact ⟨j, by rw [Leg.src, ite_eq_left h, leaf]⟩
      · exact ⟨j.val + 1, by rw [← K.out_dst, Leg.dst, ite_eq_right h, leaf]⟩
  obtain ⟨n, hn⟩ := single
  refine frequently_atTop.mpr fun m =>
    ⟨n + K.T.P * m, (Nat.le_mul_of_pos_left m K.period_pos).trans (Nat.le_add_left ..), ?_⟩
  rw [K.site_periodic, Nat.add_mul_mod_self_left, ← K.site_periodic, K.site_eq]
  exact hn

lemma periodic_eq (s a i) :
    K.plan.periodic s a i = K.plan.periodic s a (i % K.T.P) := by
  simp only [plan, phase_mod]

lemma agree {t t' : Tape r} {e : Edge}
    (ht : ∀ i ≤ e.i / K.T.K, t e.side i = t' e.side i) :
    K.plan.full K.m t e = K.plan.full K.m t' e := by
  have hw : K.word t e = K.word t' e := by
    funext j
    apply ht
    rw [Theme.K, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right j.isLt.le
  simp only [plan, slot, weight, hw, ht _ (le_refl _)]

/-- Conditions valid at nearby masses too. -/
structure Accept (m : Masses) : Prop where
  pos : m.Pos
  valid (s) : (K.mode s).Valid m

lemma accept : K.Accept K.m := ⟨K.pos, K.valid⟩

namespace Slot
variable {K} (q : K.Slot)

lemma gain_pos : q.gainOut.Pos := (K.valid q.side).gain_pos _

lemma dur_pos {m} (hm : K.Accept m) : 0 < q.dur m :=
  (hm.valid q.side).duration_pos _ _

lemma time_pos {m} (hm : K.Accept m) : 0 < q.time m := by
  rw [time]
  split
  · exact q.dur_pos hm
  · exact div_pos (q.dur_pos hm) q.gain_pos.time_pos

end Slot

lemma timetable :
    ∃ C : ℝ, 0 < C ∧ ∃ f : Side → ℕ → Letter → ℝ,
      (∀ s i a, f s i a ∈ Set.Icc C⁻¹ C) ∧
      ∀ (w : Song r), w.toTheme = K.T → ∀ e, K.plan.time K.m w.tape e =
        f e.side (e.i % w.K) (w.entry e) := by
  obtain ⟨c, hc⟩ := Finite.exists_le fun q : K.Slot => max (q.time K.m)⁻¹ (q.time K.m)
  have hp : 0 < max c 1 := lt_max_of_lt_right zero_lt_one
  have hb (q : K.Slot) : q.time K.m ∈ Set.Icc (max c 1)⁻¹ (max c 1) := by
    obtain ⟨h1, h2⟩ := max_le_iff.mp ((hc q).trans (le_max_left c 1))
    exact ⟨(inv_le_comm₀ hp (q.time_pos K.accept)).mpr h1, h2⟩
  refine ⟨_, hp, K.times K.m, fun s i a => hb (s, a, K.phase i), ?_⟩
  intro w hw e
  rw [times, Song.entry, hw, K.phase_block]
  rfl

/-! ## Frame paths -/

lemma frames {U : Set Row} (ho : IsOpen U) (hu : ∃ y ∈ U, y ∈ K.plan.space) :
    ∃ y ∈ U, ∀ F : Row →L[ℝ] ℝ, (∃ x ∈ K.plan.space, F x ≠ 0) →
      ∃ v, K.plan.frame y v ∧ F v ≠ 0 := by
  obtain ⟨B, -, nc, hfirst, hsec, h⟩ := K.seed.room U ho hu
  refine ⟨_, hsec, fun F hF => ?_⟩
  obtain ⟨E, nc', h0, -, he, hc⟩ := h F hF
  have path : K.Path B E := ⟨hfirst, h0, hc, nc, nc'⟩
  exact ⟨E.col 1, ⟨(B, E), path, rfl, rfl⟩, he⟩

lemma has_frame : ∃ y v, K.plan.frame y v := by
  obtain ⟨y, _, hy⟩ := K.frames isOpen_univ ⟨0, trivial, Submodule.zero_mem _⟩
  -- To use `hy`, take a slope functional: nonzero on our space by surjectivity.
  obtain ⟨x, hx, h1, -⟩ := K.seed.slopes 0 0 1 0
  obtain ⟨v, hv, -⟩ := hy ((K.mode .future).slope K.m 0 K.first)
    ⟨x, hx, by rw [h1]; exact one_ne_zero⟩
  exact ⟨_, _, hv⟩

section
variable {y v : SiteRow (Fin p)} (h : K.plan.frame y v)
include h

lemma chosen : K.fits y v (K.choice y v) :=
  select_spec h

lemma central_arc {u} (hu : |u| ≤ 1) :
    (K.mode .future).Central (K.mode .past) K.m (K.arc y v u) :=
  (K.chosen h).1.central u hu

lemma frame_arc (s) {u} (hu : |u| ≤ 1) :
    (K.mode s).Frame K.m (orient s * K.arc y v u) := by
  cases s
  · rw [orient, one_mul]
    exact (K.central_arc h hu).future
  · exact (K.central_arc h hu).past

omit h in
lemma arc_col (u) (j : Fin p) :
    (K.arc y v u).col j =
      (K.choice y v).1.col j + u • (K.choice y v).2.col j := rfl

lemma arc_zero (u) :
    (K.arc y v u).col 0 = K.first := by
  rw [K.arc_col, (K.chosen h).1.first, (K.chosen h).1.zero, smul_zero, add_zero]

lemma arc_one (u) :
    (K.arc y v u).col 1 = y + u • v := by
  rw [K.arc_col, (K.chosen h).2.1, (K.chosen h).2.2]

end

lemma z_eq (y v : Row) (u) :
    K.plan.z y v u = if 2 < p then (K.arc y v u).col 2 else 0 := rfl

lemma affine (y v : Row) (u) :
    K.plan.z y v u = K.plan.z y v 0 + u • (K.plan.z y v 1 - K.plan.z y v 0) := by
  rw [K.z_eq, K.z_eq, K.z_eq]
  split
  · rw [K.arc_col, K.arc_col, K.arc_col,
      zero_smul, one_smul, add_zero, add_sub_cancel_left]
  · rw [sub_self, smul_zero, add_zero]

lemma continuous_arc (y v : Row) : Continuous (K.arc y v) :=
  continuous_const.add (continuous_id'.smul continuous_const)

/-- Leading projection coefficient of the physical first row. -/
lemma coeff_pos (s) : 0 < (K.mode s).coeff 0 (K.firstOut s) := by
  obtain ⟨y, v, h⟩ := K.has_frame
  have he := (K.frame_arc h s (u := 0) (by simp)).leading.positive
  change 0 < (K.mode s).coeff 0 (orient s ((K.arc y v 0).col 0)) at he
  rw [K.arc_zero h] at he
  exact he

/-! ## Splitting off the first channel -/

lemma rest_eq (s) (x) :
    K.rest s x = orient s x - K.main s x • K.firstOut s := rfl

/-- First-column term plus a controlled-width residual: rank-one decomposition
before transport to a tip. -/
lemma combine_orient (s) (w : Weight p) (x) :
    (K.mode s).combine w (orient s x) =
      K.main s x • (K.mode s).combine w (orient s K.first) +
        w.1 • w.2 (K.rest s x) :=
  (K.mode s).combine_decomp (K.coeff_pos s).ne' w (orient s x)

lemma weight_mem (t e) : K.weight t e ∈ (K.mode e.side).weights :=
  Set.mem_insert_of_mem _ ⟨⟨_, K.word t e⟩, rfl⟩

lemma weight_fst (t e) : (K.weight t e).1 = K.decay e :=
  (K.decay_eq e e.side).symm

namespace Slot
variable {K} (q : K.Slot)

lemma full_eq (m s w x) :
    q.full m s w x = q.tip m s (q.half.combine w (orient q.side x)) := rfl

lemma tail_eq (m s w x) :
    q.tail m s w x = q.tip m s (w.2 (K.rest q.side x)) := rfl

lemma full_decomp (m s w x) :
    q.full m s w x =
      K.main q.side x • q.full m s w K.first + w.1 • q.tail m s w x := by
  rw [q.full_eq, q.full_eq, q.tail_eq, K.combine_orient, map_add, map_smul, map_smul]

lemma full_diff (m s w) :
    q.full m s w K.first - q.periodic m s =
      w.1 • q.tip m s (w.2 (K.firstOut q.side)) := by
  rw [q.full_eq, periodic, q.full_eq, ← map_sub,
    q.half.combine_limit, q.half.combine_eq, add_sub_cancel_left, map_smul]
  rfl

end Slot

lemma decomp (m t e s x) :
    K.plan.full m t e s x = K.plan.main e.side x • K.plan.R m t e s +
      K.plan.decay e • K.plan.tail m t e s x := by
  have h := (K.slot t e).full_decomp m s (K.weight t e) x
  rw [K.weight_fst] at h
  exact h

/-! ## Layout definitions in terms of slots -/

lemma plan_leg (t e) :
    K.plan.leg e = (K.slot t e).leg := rfl

lemma plan_time (m t e) :
    K.plan.time m t e = (K.slot t e).time m := rfl

lemma plan_full (m t e s) :
    K.plan.full m t e s = (K.slot t e).full m s (K.weight t e) := rfl

lemma plan_tail (m t e s) :
    K.plan.tail m t e s = (K.slot t e).tail m s (K.weight t e) := rfl

lemma plan_R (m t e s) :
    K.plan.R m t e s = (K.slot t e).full m s (K.weight t e) K.first := rfl

lemma plan_periodic (t : Tape r) (e : Edge) (s) :
    K.plan.periodic e.side (t e.side (e.i / K.T.K)) e.i s =
      (K.slot t e).periodic K.m s := rfl

lemma slot_side (t e) : (K.slot t e).side = e.side := rfl

lemma slot_letter (t e) : (K.slot t e).letter = t e.side (e.i / K.T.K) := rfl

lemma slot_phase (t e) : (K.slot t e).phase = K.phase e.i := rfl

lemma slot_gain {w : Song r} (hw : w.toTheme = K.T) (e) :
    (K.slot w.tape e).gainOut = w.out e := by
  rw [Slot.gainOut, Slot.half, K.gain, K.slot_letter, Song.out, Song.entry, hw]

end Kit
end OAI.MathematicalPhysics.NewtonianGravity.One.Layout
