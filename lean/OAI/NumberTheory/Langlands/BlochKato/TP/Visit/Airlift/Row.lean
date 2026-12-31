module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift.Guard
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Flight
public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Gust

/-! Single row estimate from a boarding license. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift

open Gait

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

open Studio Filter

variable {D : Cadre K} {dye : D.Pigment}
  (B : Braid D dye) (T : TanShift D.E)

open Real

lemma gust_one (k : ℕ) : 1 ≤ gust k :=
  Real.one_le_exp_iff.mpr (by positivity)

namespace Trip

variable (t : Trip K)

/-- Bounds at one coordinate, on two big prefixes and their rounding data. -/
structure Check (n : ℕ)
    (x : B.Plot T (t.Xt (depth n))) (y : B.Plot T (t.Yt (depth n)))
    (gx : Form D T (t.Xt (depth n))) (gy : Form D T (t.Yt (depth n))) : Prop where
  crude : Within B T t.R (t.captain B T x)
  tail : Within B T (t.r/t.s) (t.slit.clip B T (t.captain B T x))
  dues (i : Fin (depth n)) : Within B T (t.a*t.r*gust (i.val+1))
    ((t.pref t.y (depth n) (i.val+1)).clip B T y)
  guard : t.Guard B T (pitch n) x y gx gy

variable (D) in
def pilot {l} (g : Form D T (t.Xt l)) :=
  t.port.mirror D T ((t.pref t.x l t.h).mirror D T g)

def θ (n : ℕ) : ℝ := pitch n * t.r

def budget : ℝ := boost B.loudness t.a


variable {B T t} (ok : B.Endorsed T) (sane : dye.OK)
  (vld : t.Valid D.b) {n : ℕ} (hi : t.Height B.loudness n)
  {x y gx gy} (b : t.Check B T n x y gx gy)

include hi vld

private lemma low (T : TanShift D.E)
    {v} (m : ℕ) [NeZero m] {c : ℝ} (c₀ : t.r/t.s ≤ c)
    {x : B.Plot T v} {gx}
    (small : Within B T (t.a*c) x)
    (err : Within B T (noise B (depth n)) (diff B T (pitch n) x gx)) :
    1 ≤ t.budget B * (pitch n*c) ∧
    ∀ᶠ σ in T.env, send D T m gx σ ∈ dye.low m v (t.budget B * (pitch n*c)) := by
  have cc := mul_nonneg (zero_le_one.trans vld.growth)
    ((div_nonneg vld.r0.le (zero_le_one.trans vld.unit)).trans c₀)
  have unit := hi.fit.unit (loud B) vld.growth c₀
  rw [within_iff cc] at small
  rw [within_iff (noise_nonneg ..)] at err
  refine ⟨unit,?_⟩
  filter_upwards [hi.fit.below (adequate B v) vld.growth c₀ le_rfl small err] with σ h
  exact (B.bass_ok v).proj m unit h


include ok

lemma pilot_diff (x : B.Plot T (t.Xt (depth n))) (gx) (p) :
    diff B T p (t.captain B T x) (t.pilot D T gx) =
      t.captain B T (diff B T p x gx) := by
  rw [captain, pilot, captain, Stair.clip_diff ok (vld.pref _ hi.le),
    Stair.clip_diff ok vld.port]

include b in
private lemma penny (m) [NeZero m] (i : Fin (depth n)) :
    ∀ᶠ σ in T.env, ∃ u ∈ dye.low m (t.Yt (i.val+1))
      (t.budget B*t.θ n*gust (i.val+1)),
      send D T m gy σ - u ∈ D.X (Coef.pair m) (t.pref t.y (depth n) (i.val+1)).shadow := by
  have s := vld.pref t.y i.isLt
  have d := b.dues i
  rw [mul_assoc] at d
  have e := b.guard.2.2 i
  rw [Stair.clip_diff ok s] at e
  have le := hi.fit.right.trans (le_mul_of_one_le_right vld.r0.le (gust_one (i.val+1)))
  filter_upwards [Stair.sent ok s m gy, (low vld hi T m le d e).2] with σ a c
  rw [θ,mul_assoc,mul_assoc]
  exact ⟨_,c,a⟩


private lemma bit (m) [NeZero m] (gx : Form D T (t.Xt (depth n))) :
    ∀ᶠ σ in T.env, ∃ z,
      send D T m gx σ - z ∈ D.X (Coef.pair m) (t.pref t.x (depth n) t.h).shadow ∧
      (z = send D T m (t.pilot D T gx) σ ∨ (t.μ < 1 ∧
        z - send D T m (t.pilot D T gx) σ ∈ D.X (Coef.pair m) t.port.shadow)) := by
  filter_upwards [Stair.sent ok (vld.pref _ hi.le) m gx,
    Stair.sent ok vld.port m ((t.pref t.x (depth n) t.h).mirror D T gx)] with σ a c
  refine ⟨_,a,?_⟩
  rcases vld.m1.lt_or_eq with l|e
  · exact .inr ⟨l,c⟩
  · exact .inl (Stair.sent_eq t.port (vld.full e).symm m _ σ)

include sane b in
private lemma cent (m) [NeZero m] :
    ∀ᶠ σ in T.env, ∃ u ∈ dye.low m t.τ (t.budget B*t.θ n/t.s),
      send D T m (t.pilot D T gx) σ - u ∈ D.X (Coef.pair m) t.slit.shadow := by
  have e := b.guard.1.2.2
  rw [← pilot_diff ok vld hi, Stair.clip_diff ok vld.slit] at e
  have d := b.tail.mono (le_mul_of_one_le_left
    (div_nonneg vld.r0.le (zero_le_one.trans vld.unit)) vld.growth)
  obtain ⟨one,lo⟩ := low vld hi T m le_rfl d e
  filter_upwards [Stair.sent ok vld.slit m (t.pilot D T gx), lo] with σ a c
  obtain ⟨_,_,_,q⟩ := vld.slit
  rw [θ,mul_div_assoc,mul_div_assoc]
  exact ⟨_,(sane.choose_spec m).larger q.high q.le one c,a⟩

variable {J : Type} [Fintype J]

include sane in
lemma board {x : J → _} {y : J → _} {gx : J → _} {gy : J → _}
    (b : ∀ j, t.Check B T n (x j) (y j) (gx j) (gy j))
    (m) [NeZero m] :
    ∀ᶠ σ in T.env, Peel.Boarding D dye t.d t.x t.y n t.h t.μ (t.budget B) (t.θ n) m
      (fun j => send D T m (gx j) σ)
      (fun j => send D T m (gy j) σ)
      (fun j => send D T m (t.pilot D T (gx j)) σ) := by
  filter_upwards [
    eventually_all.mpr fun j => bit ok vld hi m (gx j),
    eventually_all.mpr fun j => eventually_all.mpr (penny ok vld hi (b j) m),
    eventually_all.mpr fun j => cent ok sane vld hi (b j) m
  ] with σ a d e
  refine ⟨vld.match_b,vld.valid,vld.ne,vld.pos,vld.m0,vld.m1,hi.launch,?_,?_,e⟩
  · rintro j (_|i) ki le
    · omega
    obtain ⟨u,s,h⟩ := d j ⟨i,le⟩
    exact ⟨u,s,depth n,h⟩
  · intro j
    obtain ⟨z,h,q⟩ := a j
    exact ⟨z,⟨depth n,h⟩,q⟩

omit hi ok vld

def coins (n : ℕ) : ℕ := 2^(20*n)

open Scale (dg)

local instance (n : ℕ) : NeZero (dg n) := ⟨(Scale.dg_pos n).ne'⟩

variable (B T t n) in
/-- Standing license at a row: equipped to apply the finite peel whenever
Boarding is shown on these inputs. -/
def License
    (gx : J → Form D T (t.Xt (depth n)))
    (gy : J → Form D T (t.Yt (depth n))) : Prop :=
  ∀ᶠ σ in T.env, ∀ z,
    Peel.Boarding D dye t.d t.x t.y n t.h t.μ (t.budget B) (t.θ n) (dg n)
      (fun j => send D T (dg n) (gx j) σ) (fun j => send D T (dg n) (gy j) σ) z →
    D.E.Force (t.levy D.b) (fun a => ∀ j,
      a • (coins n • z j) ∈ dye.low (dg n) t.τ
        (coins n * peeled (t.θ n) t.s t.C t.H))

variable (B) in
private lemma refill {w m} [NeZero m] (f : ℕ) (g : Form D T w)
    (σ) (a : D.E.M) {r : ℝ} (one : 1 ≤ r)
    (paid : a • (f • send D T m g σ) ∈ dye.low m w r) :
    ∃ y ∈ (B.bass w).ball r, ∃ z, f • a • T.rep g σ - y = m • z := by
  have low : (D.tower w).proj m (f • a • T.rep g σ) ∈ dye.banks w m r := by
    rw [smul_comm, act_map, map_nsmul]
    exact paid
  rw [← (B.bass_ok w).image m one] at low
  obtain ⟨y,hy,e⟩ := low
  refine ⟨y,hy,((B.bass_ok w).ker m _).mp ?_⟩
  rw [map_sub,e,sub_self]

lemma levy_nonneg (D : Cadre K) (t : Trip K) : 0 ≤ t.levy D.b :=
  mul_nonneg (mul_nonneg (by positivity) (capacity_nonneg D.pos _)) (exp_pos _).le

include vld in
lemma estimate_nonneg (k : ℕ) : 0 ≤ t.estimate k := by
  have u := vld.unit
  have r := vld.r0
  unfold estimate offer
  positivity

include ok sane vld hi

lemma row {x : J → _} {y : J → _} {gx : J → _} {gy : J → _}
    (b : ∀ j, t.Check B T n (x j) (y j) (gx j) (gy j))
    (w : t.License B T n gx gy) :
    T.target.Force (Fintype.card J * t.levy D.b) (fun a =>
      ∀ j, Within B T (t.estimate B.loudness) (a • t.captain B T (x j))) := by
  apply pay_many
  intro j
  simp only [within_iff (estimate_nonneg vld _)]
  have f : 0 < coins n := by unfold coins; positivity
  have crumb := (within_iff (vld.r0.le.trans vld.le) _).mp (b j).crude
  have e := (b j).guard.1.2.1
  rw [← pilot_diff ok vld hi, within_iff (noise_nonneg ..)] at e
  refine hi.fit.pass (pitch_pos _) (adequate B _) f hi.depth_lt vld.le crumb e
    (levy_nonneg D t) ?_
  filter_upwards [board ok sane vld hi b (dg n),w] with σ ba h
  have ge : 1 ≤ coins n * peeled (t.θ n) t.s t.C t.H :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast f)
      (hi.fit.pad.trans (hi.fit.peel_ge _ _))
  exact (h _ ba).imp fun a paid => refill B _ _ σ a ge (paid j)
end Trip

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift
