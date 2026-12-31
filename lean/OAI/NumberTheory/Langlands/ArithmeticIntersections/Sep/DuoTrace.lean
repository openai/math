module

public import OAI.NumberTheory.Langlands.LMS.TitsAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Comparison
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.BlendAPI
public import OAI.NumberTheory.Langlands.LMS.TitsSystem.TitsTracks
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.LMS.Solar.SolarOrder
import OAI.NumberTheory.Langlands.LMS.TestGeometry
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.Tits.BusemannPairing

/-!
# Rescaled limit relation and seeds at infinity

One sheet at a time (geometric or local). Seeds are the directions at infinity
of limits of rays.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
open LMS _root_.Filter Topology

variable {C : Ac.{0}} [Tensor C] [Rows C]

/-- Strong representation after rescaling, with the properties we need. We apply
only to ultralimits over ℕ. -/
structure Blow (S : Step → LMS C) (s : ℕ → Step) (l : Filter ℕ) where
  sys : LMS C
  rep {A} : (∀ i, S (s i) A) → sys A → Prop
  zero (A) : rep (fun _ => 0) (0 : sys A)
  act {A B} {x} {a : sys A} (hx : rep x a) (e : A.Iso B) :
    rep (fun i => (S (s i)).act e (x i)) (sys.act e a)
  shift {A} {x} {a : sys A} (hx : rep x a) (r : ℝ) :
    rep (fun i => BT.shift (x i) (Step.rate i * r)) (BT.shift a r)
  sum {A B} {x y} {a : sys A} {b : sys B} (hx : rep x a) (hy : rep y b) (h : A.Same B) :
    rep (fun i => (S (s i)).sum h (x i) (y i)) (sys.sum h a b)
  mul {A B} {x y} {a : sys A} {b : sys B} (hx : rep x a) (hy : rep y b) :
    rep (fun i => (S (s i)).mul (x i) (y i)) (sys.mul a b)
  sup {A} {x y} {a b : sys A} (hx : rep x a) (hy : rep y b) :
    rep (x ⊔ y) (a ⊔ b)
  inf {A} {x y} {a b : sys A} (hx : rep x a) (hy : rep y b) :
    rep (x ⊓ y) (a ⊓ b)
  proj {A B} (h : Row.Same A B) {x} {a : sys h.sum} (hx : rep x a) :
    rep (fun i => (S (s i)).proj h (x i)) (sys.proj h a)
  metric {A} {x y} {a b : sys A} (hx : rep x a) (hy : rep y b) :
    Tendsto (fun i => dist (x i) (y i) / Step.rate i) l (𝓝 (dist a b))
  rank {A} {x} {a : sys A} (hx : rep x a) :
    Tendsto (fun i => rk (x i) / Step.rate i) l (𝓝 (rk a))
  surj {A} (a : sys A) : ∃ x, rep x a
  of_bound {A} (x : ∀ i, S (s i) A) (r : ℝ)
    (hx : ∀ i, BT.shift 0 (-(Step.rate i * r)) ≤ x i ∧ x i ≤ BT.shift 0 (Step.rate i * r)) :
    ∃ a, rep x a
  infy : sys.TitsSystem

namespace Blow

variable {S : Step → LMS C} {s : ℕ → Step} {l : Filter ℕ}
  (B : Blow S s l) {A D : Row C}

lemma test (m : Test A) (t : ℝ) :
    B.rep (fun i => m.path (S (s i)) (Step.rate i * t)) (m.path B.sys t) := by
  induction m with
  | zero => exact B.zero _
  | act e _ ih => exact B.act ih e
  | sum h _ _ i j => exact B.sum i j h
  | shift _ r i =>
    simp only [Test.path_shift, mul_assoc]
    exact B.shift i (t * r)

/-- Exact tracking of a seed along a ray at infinity. -/
def Seed (x : ∀ j, ℝ → S j A) (p : B.infy.space A) : Prop :=
  ∀ t : ℝ, 0 ≤ t → B.rep (fun i => x (s i) (Step.rate i * t)) ((B.infy.iso p).ray 0 t)

theorem seed_test (m : Test A) :
    B.Seed (fun j => m.path (S j)) (m.eval B.infy.space) := by
  intro t ht
  rw [← B.infy.eval, m.dilate_eval _ ht, Test.path, B.infy.solar.map_test]
  exact B.test m t

variable {B}

theorem Seed.mul {x y} {p : B.infy.space A} {q : B.infy.space D}
    (hp : B.Seed x p) (hq : B.Seed y q) :
    B.Seed (fun j t => (S j).mul (x j t) (y j t)) (B.infy.space.mul p q) := by
  intro t ht
  rw [← B.infy.eval, ← B.infy.space.mul_dilate, B.infy.solar.map_mul, B.infy.eval, B.infy.eval]
  exact B.mul (hp t ht) (hq t ht)

theorem Seed.dilate {x} {p : B.infy.space A} (hp : B.Seed x p)
    {a : ℝ} (ha : 0 ≤ a) : B.Seed (fun j t => x j (a * t)) (Langlands.dilate a p) := by
  intro t ht
  rw [← B.infy.eval, dilate_dilate _ ht ha, B.infy.eval]
  refine (show (fun i => x (s i) (a * (Step.rate i * t))) =
    (fun i => x (s i) (Step.rate i * (t * a))) by funext; congr 1; ring) ▸ ?_
  exact hp (t * a) (mul_nonneg ht ha)

private lemma cen_shift_iff (T : LMS C) (x : T A) :
    T.Centered (BT.shift x (-rk x)) ↔
      dist (T.mul x x) 0 ^ 2 = 2 * dist x 0 ^ 2 + 2 * rk x ^ 2 := by
  rw [Centered, T.shift_mul, T.mul_shift, shift_shift, T.dist_shift_zero_sq,
    T.dist_shift_zero_sq, T.rk_mul]
  constructor <;> intro <;> linarith

variable (B) [l.NeBot]

lemma rep_unique {x y} {a b : B.sys A}
    (hx : B.rep x a) (hy : B.rep y b) (he : ∀ᶠ i in l, x i = y i) : a = b := by
  apply dist_eq_zero.mp
  refine tendsto_nhds_unique (B.metric hx hy) (tendsto_const_nhds.congr' ?_)
  filter_upwards [he] with i hi
  rw [hi, dist_self, zero_div]

lemma centered_shift {x} {a : B.sys A} (hx : B.rep x a)
    (hc : ∀ i, (S (s i)).Centered (BT.shift (x i) (-rk (x i)))) :
    B.sys.Centered (BT.shift a (-rk a)) := by
  rw [cen_shift_iff]
  refine tendsto_nhds_unique ((B.metric (B.mul hx hx) (B.zero _)).pow 2) ?_
  refine ((((B.metric hx (B.zero _)).pow 2).const_mul 2).add
    (((B.rank hx).pow 2).const_mul 2)).congr' (.of_forall fun i => ?_)
  simp only [div_pow, (cen_shift_iff _ _).mp (hc i)]
  ring

theorem pure (h : ∀ i, (S (s i)).Pure) : B.sys.Pure := by
  constructor
  intro A x hr
  obtain ⟨_, hx⟩ := B.surj x
  simpa [hr] using B.centered_shift hx (fun i => LMS.centered_shift _ _)

theorem seed_centered {x} {p : B.infy.space A}
    (hp : B.Seed x p) (hx : Candidate S x) :
    B.infy.space.Centered (BT.shift p (-rk p)) := by
  rw [← B.infy.solar.centered_iff, B.infy.solar.map_shift, ← B.infy.solar.rk_map]
  have h := hp 1 zero_le_one
  rw [← B.infy.eval, one_dilate] at h
  exact B.centered_shift h fun i => hx.centered _ _ (mul_nonneg (Step.rate_pos i).le zero_le_one)

theorem exists_seed {x : ∀ j, ℝ → S j A} (hx : Candidate S x) :
    ∃ p, B.Seed x p := by
  have he (t : ℝ) : ∃ z, 0 ≤ t → B.rep (fun i => x (s i) (Step.rate i * t)) z := by
    by_cases ht : 0 ≤ t
    · simp only [ht, forall_const]
      obtain ⟨H, hH⟩ := hx.bounded
      exact B.of_bound _ (t * H) fun i => by
        simpa only [mul_assoc] using hH (s i) _ (mul_nonneg (Step.rate_pos i).le ht)
    · exact ⟨0, fun h => (ht h).elim⟩
  choose f hf using he
  have h0 : f 0 = 0 := B.rep_unique (hf 0 le_rfl) (B.zero _) (by simp [hx.zero])
  have hgeo : IsGeoRay f := by
    intro u t hu ht
    refine tendsto_nhds_unique (B.metric (hf u hu) (hf t ht)) ?_
    refine ((B.metric (hf 1 zero_le_one) (hf 0 le_rfl)).const_mul _).congr'
      (.of_forall fun i => ?_)
    have hi := Step.rate_pos i
    beta_reduce
    rw [hx.ray _ (mul_nonneg hi.le hu) (mul_nonneg hi.le ht),
      hx.ray _ (mul_nonneg hi.le zero_le_one) (mul_nonneg hi.le le_rfl),
      mul_one, mul_zero, sub_zero, ← mul_sub, abs_mul]
    ring
  refine ⟨B.infy.iso.symm (titsEnd f), fun t ht => ?_⟩
  rw [B.infy.iso.apply_symm_apply, ← h0, hgeo.titsEnd_ray ht]
  exact hf t ht

end Blow
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
end
end

/-!
# Charge comparison on seeds
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
open LMS _root_.Filter Topology
variable {C : Ac.{0}} [Tensor C] [Rows C] {A : Row C}
  {S : Step → LMS C} {x : ∀ j, ℝ → S j A}

private lemma Q_eq {X : Type*} [MetricSpace X] [Zero X]
    (p : Tits X) (z : X) {t : ℝ} (ht : 0 ≤ t) :
    p.Q 0 z t = (dist z (p.ray 0 t)^2 - dist 0 (p.ray 0 t)^2) / (2 * t) := by
  rw [dist_comm 0, p.dist_ray_base 0 ht, mul_pow]
  rfl

private lemma dir_ray (hx : Candidate S x) (j : Step) {t : ℝ} (ht : 0 ≤ t) :
    (titsEnd (x j)).ray 0 t = x j t := by
  have hg : IsGeoRay (x j) := by
    intro r s hr hs
    rw [hx.ray j hr hs, hx.zero]
  simpa only [hx.zero] using hg.titsEnd_ray ht

private lemma dir_buse (hx : Candidate S x) (j : Step) (z : S j A) :
    buse (x j) z = (titsEnd (x j)).busemann 0 z := by
  apply Tendsto.limUnder_eq
  refine ((titsEnd (x j)).tendsto_Q 0 z).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [Q_eq _ _ ht, dir_ray hx j ht]

lemma Flow.comparison {w : ℝ} (F : Flow S w) {c} (hx : F.cap x c) (m : Test A) :
    Comparison (fun j t => buse (x j) (m.path (S j) t)) (c / w) where
  nonneg := div_nonneg (F.nonneg hx) F.pos.le
  secant j u v hu huv := by
    have hv := hu.trans_le huv
    simp only [dir_buse (F.candidate hx)]
    rw [div_le_iff₀ hu, ← (m.isGeoRay (S j)).interp_zero hu.le huv, Test.path_at_zero]
    refine (Tits.busemann_interp_le _ _ _ _ (by positivity) ((div_le_one hv).mpr huv)).trans ?_
    rw [Tits.busemann_self]
    exact le_of_eq (by ring)
  down i {u} _ := (F.budget hx (m.scale u) i).1
  up i {u} _ := (F.budget hx (m.scale u) i).2

namespace Blow

variable {s : ℕ → Step} {l : Filter ℕ} (B : Blow S s l)

theorem tendsto_buse {p} (hp : B.Seed x p) (hx : Candidate S x)
    {z a} (hz : B.rep z a) :
    Tendsto (fun i => buse (x (s i)) (z i) / Step.rate i) l
      (𝓝 ((B.infy.iso p).busemann 0 a)) := by
  let η := B.infy.iso p
  let q i := titsEnd (x (s i))
  have hq (t : ℝ) (ht : 0 < t) :
      Tendsto (fun i => (q i).Q 0 (z i) (Step.rate i * t) / Step.rate i)
        l (𝓝 (η.Q 0 a t)) := by
    rw [Q_eq _ _ ht.le]
    have h := ((B.metric hz (hp t ht.le)).pow 2).sub ((B.metric (B.zero _) (hp t ht.le)).pow 2)
    refine (h.div_const _).congr fun i => ?_
    have hi := mul_pos (Step.rate_pos i) ht
    dsimp only [q]
    rw [Q_eq _ _ hi.le, dir_ray hx _ hi.le]
    ring
  simp only [dir_buse hx]
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have he : Tendsto (fun t => η.Q 0 a t - dist 0 a ^ 2 / (2*t))
        atTop (𝓝 (η.busemann 0 a)) := by
      simpa using (η.tendsto_Q 0 a).sub (tendsto_const_nhds.div_atTop
        (tendsto_id.const_mul_atTop (show (0 : ℝ) < 2 by norm_num))
        (a := dist 0 a ^ 2))
    obtain ⟨t, ht, ht'⟩ := ((eventually_gt_atTop 0).and (he.eventually (lt_mem_nhds hb))).exists
    have h := (hq t ht).sub (((B.metric (B.zero _) hz).pow 2).div_const (2*t))
    filter_upwards [h.eventually (lt_mem_nhds ht')] with i hi
    refine hi.trans_le ?_
    have hq' := (q i).Q_le 0 (z i) (mul_pos (Step.rate_pos i) ht)
    refine sub_le_iff_le_add.mpr ((div_le_div_of_nonneg_right hq' (Step.rate_pos i).le).trans ?_)
    exact le_of_eq (by dsimp only [q]; ring)
  · intro b hb
    obtain ⟨t, ht, ht'⟩ :=
      ((eventually_gt_atTop 0).and ((η.tendsto_Q 0 a).eventually (gt_mem_nhds hb))).exists
    filter_upwards [(hq t ht).eventually (gt_mem_nhds ht')] with i hi
    exact lt_of_le_of_lt
      (div_le_div_of_nonneg_right ((q i).busemann_le_Q _ _ (mul_pos (Step.rate_pos i) ht))
        (Step.rate_pos i).le) hi

def charge (p : B.infy.space A) (m : Test A) (t : ℝ) : ℝ :=
  (B.infy.iso p).busemann 0 (m.path B.sys t)

private lemma dist_iso_zero (p : B.infy.space A) :
    dist (B.infy.iso p) 0 = dist p 0 := by
  simpa only [B.infy.iso_zero] using B.infy.iso.dist_eq p 0

lemma tendsto_charge (p : B.infy.space A) (m : Test A) :
    Tendsto (fun t => B.charge p m t / t) atTop (𝓝 (-pairing p (m.eval B.infy.space))) := by
  have h := (B.infy.iso p).tendsto_pairing (B.infy.iso (m.eval B.infy.space)) 0
  unfold pairing at *
  rw [B.infy.iso.dist_eq, dist_iso_zero, dist_iso_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [← B.infy.eval, m.dilate_eval _ ht, Test.path, B.infy.solar.map_test]
  rfl

lemma J_eq (p : B.infy.space A) (m : Test A) :
    B.infy.solar.J p (m.eval B.sys) = -B.charge p m 1 := by
  rw [charge, Test.path_one]
  apply Tendsto.limUnder_eq
  refine ((B.infy.iso p).tendsto_Q _ _).neg.congr fun t => ?_
  rw [Tits.Q, B.infy.eval, dist_iso_zero, dist_comm]
  ring

end Blow

/-- Pair of blow-ups used for synchronization. Geometric step one index
later than the local step, both rescaled using the local index. -/
structure Duo (S : Step → LMS C) where
  l : Filter ℕ
  [neBot : l.NeBot]
  large : l ≤ atTop
  geo : Blow S (fun i => Step.geo (i+1)) l
  loc : Blow S Step.loc l

attribute [instance] Duo.neBot

namespace Duo

variable (D : Duo S) {w : ℝ} (F : Flow S w)

/-- Pairings at infinity agree; local Busemann correction is in budget. -/
theorem reconcile {c} (hx : F.cap x c) {p q} (hp : D.geo.Seed x p) (hq : D.loc.Seed x q)
    (m : Test A) :
    pairing p (m.eval _) = pairing q (m.eval _) ∧
      w * (D.loc.infy.solar.J q (m.eval _) - pairing p (m.eval _)) ≤ c := by
  have hbill := (F.comparison hx m).bill D.large
    (G := D.geo.charge p m) (L := D.loc.charge q m)
    (fun _ _ => D.geo.tendsto_buse hp (F.candidate hx) (D.geo.test m _))
    (fun _ _ => D.loc.tendsto_buse hq (F.candidate hx) (D.loc.test m _))
  have hg : -pairing p (m.eval _) = D.geo.charge p m 1 := by
    refine tendsto_nhds_unique (D.geo.tendsto_charge p m) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [(hbill t ht).1, mul_comm, mul_div_cancel_right₀ _ ht.ne']
  constructor
  · apply neg_injective
    have he : Tendsto (fun t => (c / w) / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    apply le_antisymm
    · have h := (D.loc.tendsto_charge q m).add he
      rw [add_zero] at h
      apply le_of_tendsto_of_tendsto (D.geo.tendsto_charge p m) h
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [← add_div]
      exact div_le_div_of_nonneg_right (hbill t ht).2.2 ht.le
    · apply le_of_tendsto_of_tendsto (D.loc.tendsto_charge q m) (D.geo.tendsto_charge p m)
      filter_upwards [eventually_gt_atTop 0] with t ht
      exact div_le_div_of_nonneg_right (hbill t ht).2.1 ht.le
  · rw [D.loc.J_eq, ← le_div_iff₀' F.pos]
    linarith [(hbill 1 zero_lt_one).2.2]

end Duo
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
end
end

/-!
# Trace to geometric directions

Generic metric read by zooming near zero at geometric indices. We first
rescale by inverse rate, then move out to infinity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Duo
open LMS _root_.Filter Topology

variable {C : Ac.{0}} [Tensor C] [Rows C]
  {S : Step → LMS C} (D : Duo S) {A : Row C}

def tracks (x : ∀ j, ℝ → S j A) (p : D.geo.infy.space A) : Prop :=
  ∃ f, D.geo.infy.Follows f p ∧ ∀ t : ℝ, 0 ≤ t →
    D.geo.rep (fun i => x (.geo (i+1)) (Step.rate i * t)) (f t)

def zoom : Filter (ℕ × ℝ) :=
  (atTop : Filter ℝ).bind fun t => D.l.map fun i => (i+1, Step.rate i * t)

lemma eventually_zoom {P : ℕ × ℝ → Prop} :
    (∀ᶠ z in D.zoom, P z) ↔ ∀ᶠ t in atTop, ∀ᶠ i in D.l, P (i+1, Step.rate i * t) := by
  simp only [zoom, eventually_bind, eventually_map]

instance : D.zoom.NeBot := by
  constructor
  intro h
  have h' : ∀ᶠ _ in D.zoom, False := by simp [h]
  obtain ⟨_, h⟩ := (D.eventually_zoom.mp h').exists
  exact h.exists.choose_spec

lemma small : Tendsto Prod.snd D.zoom (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · intro U hU
    refine D.eventually_zoom.mpr (.of_forall fun t => ?_)
    exact ((Step.tendsto_rate.mono_left D.large).mul_const t) (by simpa)
  · rw [D.eventually_zoom]
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact .of_forall fun i => mul_pos (Step.rate_pos i) ht

lemma tendsto_zoom (d : ℕ × ℝ → ℝ) {F : ℝ → ℝ} {a : ℝ}
    (h : Tendsto F atTop (𝓝 a))
    (hd : ∀ t : ℝ, 0 ≤ t → Tendsto (fun i => d (i+1, Step.rate i * t)) D.l (𝓝 (F t))) :
    Tendsto d D.zoom (𝓝 a) := by
  intro U hU
  change ∀ᶠ z in D.zoom, d z ∈ U
  rw [D.eventually_zoom]
  filter_upwards [eventually_ge_atTop 0, h.eventually (eventually_eventually_nhds.mpr hU)]
    with t ht ht'
  exact hd t ht ht'

def tr : Trace S D.geo.infy.space where
  gives := D.tracks
  zero A := ⟨_, D.geo.infy.follows_zero A, fun _ _ => D.geo.zero A⟩
  act := by
    rintro _ _ _ _ ⟨_, hx, h⟩ e
    exact ⟨_, hx.act e, fun t ht => D.geo.act (h t ht) e⟩
  shift := by
    rintro _ _ _ ⟨_, hx, h⟩ r
    refine ⟨_, hx.shift r, fun t ht => ?_⟩
    simpa only [mul_assoc] using D.geo.shift (h t ht) (t * r)
  sum := by
    rintro _ _ _ _ _ _ ⟨_, hx, h⟩ ⟨_, hy, k⟩ s
    exact ⟨_, hx.sum hy s, fun t ht => D.geo.sum (h t ht) (k t ht) s⟩
  mul := by
    rintro _ _ _ _ _ _ ⟨_, hx, h⟩ ⟨_, hy, k⟩
    exact ⟨_, hx.mul hy, fun t ht => D.geo.mul (h t ht) (k t ht)⟩
  sup := by
    rintro _ _ _ _ _ ⟨_, hx, h⟩ ⟨_, hy, k⟩
    exact ⟨_, hx.sup hy, fun t ht => D.geo.sup (h t ht) (k t ht)⟩
  inf := by
    rintro _ _ _ _ _ ⟨_, hx, h⟩ ⟨_, hy, k⟩
    exact ⟨_, hx.inf hy, fun t ht => D.geo.inf (h t ht) (k t ht)⟩
  proj := by
    rintro _ _ s _ _ ⟨_, hx, h⟩
    exact ⟨_, hx.proj, fun t ht => D.geo.proj s (h t ht)⟩
  lim := D.zoom
  small := D.small
  metric := by
    rintro _ _ _ _ _ ⟨_, hx, h⟩ ⟨_, hy, k⟩
    refine D.tendsto_zoom _ (hx.tendsto hy) fun t ht => ?_
    simpa only [div_div] using (D.geo.metric (h t ht) (k t ht)).div_const t

lemma gives_of_seed {x : ∀ j, ℝ → S j A} {p} (hp : D.geo.Seed x p) :
    D.tr.gives x p :=
  ⟨_, D.geo.infy.follows_ray p 0, hp⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Duo
end
end
