module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Rig
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Pages

/-!
# Pens: natural symbols on the patch

* Stencil: a pairing on pages for each step (`Coin`); associative.
* Evaluating pens at a geometry (`Node`) and step yields pages.
  Thus for natural symbols we can work with equations at page level,
  such as product rules. `Mark`: for a fixed geometry, page-valued
  symbol in the step variable; extracts two-term expansion.
* Operations on pens: no manual tracking of step margins.
  In particular stencil product and elliptic inversion (via Picard).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false
open scoped Accelerate FastAdditive FastComplex

@[expose] public section
noncomputable section

open scoped Dominance Est Pad.Q Price

open ER PS Pad
open scoped Matrix.Norms.Elementwise

-- Fast aliases for this development: same Prop instances, restated
-- with FastComplex paths as in our page-algebra operations.

section
variable {i j k : Type} [Fintype i] [Fintype j] [Fintype k]

scoped instance (priority := 2000) fastMat : Join.OK (Mx i j) (Mx j k) (Mx i k) :=
  inferInstance

scoped instance (priority := 2000) fastVec : Join.OK (Mx i j) (j → ℂ) (i → ℂ) :=
  inferInstance

scoped instance (priority := 2000) fastScale : Join.OK (Mx i j) ℂ (Mx i j) :=
  inferInstance
end

variable {S : Scope} {P : Patch S} {m n d w w' : ℝ}

section Stencil

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup C] [NormedSpace ℂ C]
  [Join A B C] [Join.OK A B C]

/-! ## Stencil product on pages

Internally we use a slimmer stencil in frequency to build symbols with
semiclassical parameter: this allows the parameter to range over a large
disk (all the way to growth exponent `.88 * r`). For smaller parameters,
the public plan realizes the same operation.
-/

def Scope.slim (S : Scope) : Plan := ⟨S.K, 0.04 * S.r⟩

/-- Step parameter on the public disk. -/
structure Coin (P : Patch S) where
  val : ℋ ℝ
  ok : S.K.Bd S.radius val

instance : Zero (Coin P) := ⟨⟨0, by dominance⟩⟩
instance : One (Coin P) := ⟨⟨1, by dominance [P.radius]⟩⟩

def Coin.down (P : Patch S) (r : Pad.Ray) : Coin P where
  val := S.K.val ^ r.val
  ok := by dominance [P.radius, r.property]

theorem Coin.outer (c : Coin P) : S.K.Bd S.outer c.val := c.ok.mono P.outer

section
variable {h : ℋ ℝ} {e : ℝ} {z : ℋ Z4}
  {f : ℋ (Z4 → A)} {g : ℋ (Z4 → B)}

theorem Pad.OK.slim' (hf : P.pad.OK m f) (hz : P.box z) (he : e ≤ S.outer) :
    S.slim.S e f z P.d (-P.ℓ) m :=
  ((show P.Sym m f from hf).atBox hz).on_plan (d := 0.04 * S.r)
    (by price [P.pos]) (by unfold Scope.outer at he; price [P.pos])

theorem Pad.OK.slim (hf : P.pad.OK m f) (hz : P.box z) :
    S.slim.S S.outer f z P.d (-P.ℓ) m :=
  hf.slim' hz le_rfl

theorem Pad.OK.wide (hf : P.pad.OK m f) (hz : P.box z) :
    S.plan.S (0.23 * S.r) f z P.d (-P.ℓ) m :=
  ((show P.Sym m f from hf).atBox hz).stencil le_rfl

lemma Patch.x_ok (P : Patch S) : P.d < S.slim.d := by
  change P.d < 0.04 * S.r
  price [P.small, P.pos]

lemma Patch.k_ok' (P : Patch S) (he : e ≤ S.outer) : -P.ℓ < -(S.slim.d + e) := by
  change -P.ℓ < -(0.04 * S.r + e)
  unfold Scope.outer at he
  price [P.lower, P.pos]

lemma Patch.k_ok (P : Patch S) : -P.ℓ < -(S.slim.d + S.outer) := P.k_ok' le_rfl

theorem Patch.ok_of_plan {d : ℝ}
    (hf : ∀ z : ℋ Z4, P.box z → (Plan.mk S.K d).S e f z P.d (-P.ℓ) m) : P.pad.OK m f := by
  intro z hz
  change S.K.ASym P.cap m f z
  unfold Scale.ASym
  rw [P.slope_eq]
  exact (hf z hz).sym

theorem Pad.OK.prod (hf : P.pad.OK m f) (hg : P.pad.OK n g) (hh : S.K.Bd S.outer h) :
    P.pad.OK (m + n) (S.slim.prod h f g) :=
  Patch.ok_of_plan fun _ hz => (hf.slim hz).prod (hg.slim hz) hh

theorem Pad.OK.prod_wide (hf : P.pad.OK m f) (hg : P.pad.OK n g)
    (hh : S.K.Bd (0.23 * S.r) h) :
    P.pad.OK (m + n) (S.plan.prod h f g) :=
  Patch.ok_of_plan fun _ hz => (hf.wide hz).prod (hg.wide hz) hh

namespace Coin

variable (D : Coin P)

def star : Pad.Pairing P.pad A B C P.pad P.pad where
  fn := S.slim.prod D.val
  ok := fun hf hg => hf.prod hg D.outer
  diff_left := fun _ _ _ => funext fun _ => Plan.prod_sub_left ..
  diff_right := fun _ _ _ => funext fun _ => Plan.prod_sub_right ..
  scale_left := fun t f g => funext fun x => S.slim.prod_smul_left _ f g x t
  scale_right := fun t f g => funext fun x => S.slim.prod_smul_right _ f g x t

end Coin

scoped notation:70 a:70 " ⋆[" d "] " b:71 => Coin.star d a b

variable (D : Coin P) {a : P.pad.Q A} {b : P.pad.Q B}

theorem Coin.has_wide (hd : S.K.Bd (0.23 * S.r) D.val) (ha : a.Has f) (hb : b.Has g) :
    (a ⋆[D] b).Has (S.plan.prod D.val f g) := by
  obtain ⟨_, hf⟩ := ha.modt
  obtain ⟨_, hg⟩ := hb.modt
  apply (D.star.has ha hb).switch (hf.prod_wide hg hd).modt
  intro z hz
  have he : 0.23 * S.r ≤ S.outer := by unfold Scope.outer; price [P.pos]
  exact (hf.slim' hz he).equiv (hg.slim' hz he) (hf.wide hz) (hg.wide hz)
    rfl hd P.x_ok (P.k_ok' he)
    (by change P.d < 0.7 * S.r; price [P.pos, P.small])
    (by change -P.ℓ < -(0.7 * S.r + 0.23 * S.r); price [P.pos, P.lower])

theorem Coin.has_one (ha : a.Has f) (hb : b.Has g) :
    (a ⋆[1] b).Has (S.plan.prod 1 f g) :=
  Coin.has_wide _ (show S.K.Bd (0.23 * S.r) 1 by dominance [P.pos]) ha hb

theorem Coin.pd (i : Fin 4 ⊕ Fin 3) :
    Q.D i (a ⋆[D] b) = Q.D i a ⋆[D] b + a ⋆[D] Q.D i b := by
  obtain ⟨_, hf⟩ := a.modt
  obtain ⟨_, hg⟩ := b.modt
  pages
  exact Like.of_eq fun _ hz => (hf.slim hz).pd_prod (hg.slim hz) D.outer i

section

variable {U V W : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [Join B U V] [Join.OK B U V]
    [Join C U W] [Join.OK C U W]
    [Join A V W] [Join.OK A V W]

theorem star_assoc [Assoc A B U C V W] {u : P.pad.Q U} :
    a ⋆[D] b ⋆[D] u = a ⋆[D] (b ⋆[D] u) := by
  obtain ⟨_, hf⟩ := a.modt
  obtain ⟨_, hg⟩ := b.modt
  obtain ⟨_, hu⟩ := u.modt
  pages
  exact fun _ hz => (hf.slim hz).assoc (hg.slim hz) (hu.slim hz) D.outer P.x_ok P.k_ok Assoc.law

end

private theorem Coin.fixed_left (ha : a.Has f)
    (h : ∀ [Cur] z t, f (S.slim.left D.val z t) = f z) : a ⋆[D] b = a ⋅₀ b := by
  obtain ⟨_, hf⟩ := ha.modt
  obtain ⟨_, hg⟩ := b.modt
  pages
  intro z hz
  have hm := (hf.cost z hz).modt
  simpa only [Coin.star, Q.point, Plan.prod_eq, h] using!
    (hg.slim hz).const_left D.outer P.x_ok hm

@[simp]
theorem Coin.zero_star (a : P.pad.Q A) (b : P.pad.Q B) : a ⋆[0] b = a ⋅₀ b := by
  apply Coin.fixed_left _ a.has_get
  intro _ z t
  change a.get (S.slim.left 0 z t) = _
  simp [Plan.left]

theorem Coin.slow_left {f : ℋ (X 4 → A)}
    (ha : a.Has (fun z => f z.1)) : a ⋆[D] b = a ⋅₀ b :=
  D.fixed_left ha (by intros; rfl)

theorem Coin.fast_right {g : ℋ (X 3 → B)}
    (hb : b.Has (fun z => g z.2)) : a ⋆[D] b = a ⋅₀ b := by
  obtain ⟨_, hf⟩ := a.modt
  obtain ⟨_, hg⟩ := hb.modt
  pages
  intro z hz
  simpa only [Coin.star, Q.point, Plan.prod_eq, Plan.right] using!
    (hf.slim hz).const_right D.outer P.k_ok (hg.cost z hz).modt

theorem Coin.const_left (x : A) :
    Q.const P.pad x ⋆[D] b = Q.const P.pad x ⋅₀ b :=
  D.slow_left (f := fun _ => x) (Q.has_const x)

theorem Coin.const_right (y : B) :
    a ⋆[D] Q.const P.pad y = a ⋅₀ Q.const P.pad y :=
  D.fast_right (g := fun _ => y) (Q.has_const y)

theorem unit_star [DecidableEq ι] {a : P.pad.Q (Mx ι κ)} :
    unitMx P.pad ι ⋆[D] a = a :=
  (D.const_left _).trans unit_point

theorem star_unit [DecidableEq κ] {a : P.pad.Q (Mx ι κ)} :
    a ⋆[D] unitMx P.pad κ = a :=
  (D.const_right _).trans point_unit

end

/-! ## Expansion for stencil products -/

/-- First-order contraction term in the left convention. -/
def leftTerm (a : P.pad.Q A) (b : P.pad.Q B) : P.pad.Q C :=
  Q.const P.pad (-Complex.I) ⋅₀ ∑ i, Q.D (.inr i) a ⋅₀ Q.D (.inl i.succ) b

theorem Patch.expand {a : P.pad.Q A} {b : P.pad.Q B} (ha : a.Bd m) (hb : b.Bd n)
    (r : Pad.Ray) :
    (a ⋆[Coin.down P r] b - (a ⋅₀ b + boost r.val (leftTerm a b))).Bd
      (m + n + 2 * (r.val + P.d + -P.ℓ)) := by
  unfold leftTerm
  pages
  dsimp only [Q.point, boost, push, Q.D]
  have he : r.val ≤ S.outer := by unfold Scope.outer; price [r.property, P.pos]
  have hd : S.K.Bd r.val (Coin.down P r).val := by simp only [Coin.down]; dominance
  apply Patch.ok_of_plan (d := S.slim.d) (e := r.val)
  intro z hz
  have hu := ((a.has_get.ok ha).slim' hz he).expansion ((b.has_get.ok hb).slim' hz he)
    hd P.x_ok (P.k_ok' he) 2
  simpa only [PS.approx_two, Join.m_scalar, Coin.down, mul_smul,
      smul_comm (-Complex.I), Nat.cast_ofNat] using! hu

@[est 2100]
theorem Pad.Track.star {a : Pad.Ray → P.pad.Q A} {b : Pad.Ray → P.pad.Q B}
    {u u' : P.pad.Q A} {v v' : P.pad.Q B}
    (ha : Track a u u') (hb : Track b v v') :
    Track (fun r => a r ⋆[Coin.down P r] b r)
      (u ⋅₀ v) (u' ⋅₀ v + u ⋅₀ v' + leftTerm u v) := by
  obtain ⟨_, hc⟩ : ∃ w, Track (fun r => leftTerm (a r) (b r)) (leftTerm u v) w := by
    unfold leftTerm
    constructor
    est
  have h := (Track.pair Q.point ha hb).add hc.twist
  rw [add_zero] at h
  obtain ⟨m, hm⟩ := ha.bound
  obtain ⟨n, hn⟩ := hb.bound
  exact h.error (m + n) fun r => (Patch.expand (hm r) (hn r) r).mono
    (by price [P.pos, P.small, P.lower])

section
variable [DecidableEq ι]

theorem left_scalarUnit (x : P.pad.Q ℂ) (a : P.pad.Q (Mx ι κ)) :
    leftTerm (x ⋅₀ unitMx _ ι) a = leftTerm x a := by
  simp only [leftTerm, D_scalarUnit, scalarUnit_point]

theorem right_scalarUnit (a : P.pad.Q (Mx κ ι)) (x : P.pad.Q ℂ) :
    leftTerm a (x ⋅₀ unitMx _ ι) = leftTerm a x := by
  simp only [leftTerm, D_scalarUnit, point_scalarUnit, point_scalar]

theorem both_scalarUnit (x y : P.pad.Q ℂ) :
    leftTerm (x ⋅₀ unitMx _ ι) (y ⋅₀ unitMx _ ι) = leftTerm x y ⋅₀ unitMx _ ι := by
  rw [left_scalarUnit]; unfold leftTerm
  rw [point_assoc (a := Q.const _ _) (b := ∑ _, _) (u := unitMx _ _), Pairing.sum_left]
  simp only [D_scalarUnit, point_assoc]

end

/-! ## Naturality of stencil -/

@[est]
theorem Rig.Bold.join {R : Rig P} {a : ℋ (ℝ → Z4 → A)} {b : ℋ (ℝ → Z4 → B)}
    (ha : R.Bold w m a) (hb : R.Bold w' n b) :
    R.Bold (w + w') (m + n) (fun t z => Join.m (a t z) (b t z)) := by
  simpa only [joinB_apply] using ha.bilinear hb joinB

@[est]
theorem Rig.Bold.csmul {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {R : Rig P} {a : ℋ (ℝ → Z4 → ℂ)} {b : ℋ (ℝ → Z4 → U)}
    (ha : R.Bold w m a) (hb : R.Bold w' d b) :
    R.Bold (w + w') (m + d) (fun t z => a t z • b t z) := ha.join hb

section Lines

variable {u : ℋ (ℝ → Z4 → A)} {v : ℋ (ℝ → Z4 → B)} {p : ℋ (ℝ → ℝ)}

theorem Pad.Line.prod (hu : P.pad.Line m u) (hv : P.pad.Line n v)
    (hp : S.K.Plot .arc p) (hb : ∀ t : ℋ ℝ, S.K.Bd 0 t → S.K.Bd S.outer (p t)) :
    P.pad.Line (m + n) (fun t => S.slim.prod (p t) (u t) (v t)) where
  ok t ht := (hu.ok t ht).prod (hv.ok t ht) (hb t ht)
  plot z hz := by
    apply Scale.Plot.of_approx
    intro e
    have hd : 0 < -(S.outer + P.d + -P.ℓ) := by price [P.x_ok, P.k_ok]
    obtain ⟨N, _, hN⟩ := late (m + n) e hd 0
    refine ⟨_, plot_approx hu hv hp N hz, fun t ht => ?_⟩
    exact (((hu.ok t ht).slim hz).expansion ((hv.ok t ht).slim hz)
      (hb t ht) P.x_ok P.k_ok N).bd.mono (by price)

end Lines

theorem Pose.pull_prod [Cur] (s : Plan) (p : Pose) (h : ℝ) (hp : 0 < p.rad)
    (f : Z4 → A) (g : Z4 → B) :
    p.pull (w + w') (s.prod h f g) =
    s.prod (p.rad⁻¹ * h) (p.pull w f) (p.pull w' g) := by
  funext z
  unfold pull
  rw [Plan.prod_eq, Plan.prod_eq]
  have hl (t : X 3) : p.tr (s.left (p.rad⁻¹ * h) z t) = s.left h (p.tr z) t := by
    have hc : p.rad * (s.K.val ^ s.d * (p.rad⁻¹ * h)) = s.K.val ^ s.d * h := by
      rw [mul_left_comm, ← mul_assoc p.rad, mul_inv_cancel₀ hp.ne', one_mul]
    simp only [Plan.left, tr, smul_add, smul_smul, hc]
  have hr (t : X 3) : p.tr (s.right z t) = s.right (p.tr z) t := by
    exact Prod.ext (add_right_comm ..) rfl
  unfold PS.expect
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_comm]
  simp only [hl, hr, neg_add, Real.rpow_add hp, ← joinB_apply]
  rw [map_smul joinB, smul_apply, map_smul, smul_smul]

@[est]
theorem Rig.Bold.prod {R : Rig P} {u : ℋ (ℝ → Z4 → A)}
    {v : ℋ (ℝ → Z4 → B)} {p : ℋ (ℝ → ℝ)}
    (hu : R.Bold w m u) (hv : R.Bold w' n v) (hp : R.Step S.outer p) :
    R.Bold (w + w') (m + n) (fun t => S.slim.prod (p t) (u t) (v t)) := by
  apply (hu.line.prod hv.line hp.plot hp.norm).congr
  intro t ht z _
  evt [(R.nice t ht).pos] with hpos
  exact congrFun (Pose.pull_prod _ _ _ hpos ..) z

end Stencil

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Ink and marks -/

/-- A fitting geometry, for reading symbols. -/
structure Node (P : Patch S) where
  g : ℋ Glass
  fits : P.Fits g

namespace Pad

variable {K : Scale} {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Axes X ι] [Fintype ι] {R : Pad K X ι}

/-- Add a growth bound to a representative; yields a page. -/
structure Ink (R : Pad K X ι) (m : ℝ) (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] where
  rep : ℋ (X → E)
  ok : R.OK m rep

def Ink.q (I : Ink R m E) : R.Q E := Q.make _ I.rep

@[est] theorem Ink.has (I : Ink R m E) : I.q.Has I.rep := Q.has_make I.ok.modt

@[est] theorem Ink.bd (I : Ink R m E) : I.q.Bd m := I.has.bd I.ok

end Pad

/-- Symbol on the step disk (for fixed geometry). -/
structure Mark (P : Patch S) (m : ℝ) (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] where
  rep : ℋ (ℝ → Z4 → E)
  disk : P.pad.Disk S.radius m rep

namespace Mark

variable (M : Mark P m E)

def eval (c : Coin P) : P.pad.Q E := Q.make _ (M.rep c.val)
instance : CoeFun (Mark P m E) (fun _ => Coin P → P.pad.Q E) := ⟨eval⟩

@[est] theorem has (c : Coin P) : (M c).Has (M.rep c.val) :=
  Q.has_make (M.disk.ok c.ok).modt

@[est] theorem bd (c : Coin P) : (M c).Bd m :=
  (M.has c).bd (M.disk.ok c.ok)

def prime : P.pad.Q E := Q.make _ (S.K.pcoeff .arc M.rep 1)

@[est] theorem has_prime : M.prime.Has (S.K.pcoeff .arc M.rep 1) :=
  Q.has_make (M.disk.coeff_one P.radius).modt

@[est] theorem bd_prime : M.prime.Bd (m - S.radius) :=
  M.has_prime.bd (M.disk.coeff_one P.radius)

@[est] theorem track : Track (fun r => M (Coin.down P r)) (M 0) M.prime :=
  (M.disk.line P.radius).track (fun _ => M.has _) (M.has _) M.has_prime

theorem lip (c : Coin P) (hc : S.K.Bd d c.val) (hd : d ≤ S.radius) :
    (M c - M 0).Bd (m - S.radius + d) := by
  pages; exact (M.disk.lip hc hd).mono (by price)

theorem one_sub : (M 1 - M 0).Bd (m - S.radius) := by
  simpa using M.lip 1 (show S.K.Bd 0 1 from by dominance) P.radius

theorem twoTerm {p q : ℋ (Z4 → E)} (hp : (M 0).Has p) (hq : M.prime.Has q) :
    P.TwoTerm m M.rep p q :=
  M.disk.twoTerm hp.modt hq.modt (M.has 0 |>.like hp rfl) (M.has_prime.like hq rfl)

theorem principal {p : ℋ (Z4 → E)} (hp : (M 0).Has p) : P.Principal m M.rep p :=
  M.disk.principal hp.modt (M.has 0 |>.like hp rfl)

end Mark

namespace Coin

def push (c : Coin P) : Arr P.pad E E P.pad S.radius := Pad.push c.ok

@[simp] theorem push_zero (u : P.pad.Q E) : push 0 u = 0 := by
  leafwise; exact zero_smul ..

@[simp] theorem push_one (u : P.pad.Q E) : push 1 u = u := by
  leafwise; exact one_smul ..

@[est high] theorem track_push {a : Pad.Ray → P.pad.Q E} {u u' : P.pad.Q E}
    (ha : Track a u u') : Track (fun r => (down P r).push (a r)) 0 u := by
  have he : (fun r => (down P r).push (a r)) = fun r => boost r.val (a r) := by
    funext r; leafwise; rfl
  exact he.symm ▸ ha.twist

end Coin

/-! ## Pen operations -/

-- Overestimate the cost slightly to get small normalized higher slots.

def Scope.slot (S : Scope) := 0.012 * S.r

/-- Verify arithmetic of exponents on patches. -/
scoped macro "cash " p:term:max : tactic =>
  `(tactic| (
    (try dsimp only [Scope.outer, Scope.radius,
      Scope.slot, Pose.deg, Patch.cap, Patch.pad, Sum.elim_inl, Sum.elim_inr]) <;>
    price [Patch.pos $p, Patch.lower $p, Patch.upper $p, Patch.nonneg $p, Patch.small $p]))

namespace Pen

variable (a : Pen S w E) (N : Node P) (c : Coin P)

def mark : Mark P (w * P.ℓ) E :=
  ⟨_, a.disk N.fits⟩

def q := a.mark N c
def prime := (a.mark N).prime

@[est] theorem has_q : (a.q N c).Has (a.fn N.g c.val) := (a.mark N).has c

@[est] theorem bd_q : (a.q N c).Bd (w * P.ℓ) := (a.mark N).bd c

@[est] theorem track : Track (fun t => a.q N (Coin.down P t)) (a.q N 0) (a.prime N) :=
  (a.mark N).track

def point {f : Glass → Z4 → E} (hf : Glass.OfPoint w f) : Pen S w E where
  margin := .full
  fn G _ := f G
  law hg _ := hg.point hf

def const (x : E) : Pen S 0 E where
  margin := .full
  fn _ _ _ := x
  law _ _ := by simpa using Rig.Bold.const x

@[simp] theorem const_q (x : E) : (const x).q N c = Q.const P.pad x := by leafwise; rfl

instance : Add (Pen S w E) where
  add a b := {
    margin := .meet a.margin b.margin
    fn G h z := a.fn G h z + b.fn G h z
    law hg hh :=
      (a.law hg (hh.mono (min_le_left ..))).add (b.law hg (hh.mono (min_le_right ..)))
  }

@[simp] theorem add_q (b : Pen S w E) : (a + b).q N c = a.q N c + b.q N c := by leafwise; rfl

instance : Neg (Pen S w E) where
  neg a := {
    margin := a.margin
    fn G h z := -a.fn G h z
    law hg hh := (a.law hg hh).neg
  }

@[simp] theorem neg_q : (-a).q N c = -a.q N c := by leafwise; rfl

instance : Sub (Pen S w E) where
  sub a b := {
    margin := .meet a.margin b.margin
    fn G h z := a.fn G h z - b.fn G h z
    law hg hh :=
      (a.law hg (hh.mono (min_le_left ..))).sub (b.law hg (hh.mono (min_le_right ..)))
  }

@[simp] theorem sub_q (b : Pen S w E) : (a - b).q N c = a.q N c - b.q N c := by leafwise; rfl

def pair (b : Pen S w F) : Pen S w (E × F) where
  margin := .meet a.margin b.margin
  fn G h z := (a.fn G h z, b.fn G h z)
  law hg hh :=
    (a.law hg (hh.mono (min_le_left ..))).prodMk (b.law hg (hh.mono (min_le_right ..)))

def clm (A : E →L[ℝ] F) : Pen S w F where
  margin := a.margin
  fn G h z := A (a.fn G h z)
  law hg hh := (a.law hg hh).clm A

@[simp] theorem clm_q (A : E →L[ℝ] F) :
    (a.clm A).q N c = Q.clm A (a.q N c) := by leafwise; rfl

def dt : Pen S (1 + w) E where
  margin := a.margin
  fn G h z := h • pd (.inl 0) (a.fn G h) z
  law {P _ _ _} hg hh := by
    est [a.law hg hh, (hh.mono (a.margin.upper P)).bold] <;> cash P

@[simp] theorem dt_q : a.dt.q N c = c.push (Q.D (.inl 0) (a.q N c)) := by leafwise; rfl

variable {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup C] [NormedSpace ℂ C]
  [Join A B C] [Join.OK A B C]

def prod (a : Pen S w A) (b : Pen S w' B) (v : ℝ) (e : w + w' = v := by norm_num) :
    Pen S v C where
  margin := .meet a.margin b.margin
  fn G h := S.slim.prod h (a.fn G h) (b.fn G h)
  law {P _ _ _} hg hh := by
    simpa only [← e, add_mul] using
      (a.law hg (hh.mono (min_le_left ..))).prod (b.law hg (hh.mono (min_le_right ..)))
        (hh.mono ((a.margin.meet b.margin).upper P))

@[simp] theorem prod_q (a : Pen S w A) (b : Pen S w' B) (v : ℝ) (e : w + w' = v) :
    (a.prod b v e).q N c = a.q N c ⋆[c] b.q N c := by leafwise; rfl

def unit (ι : Type) [Fintype ι] [DecidableEq ι] : Pen S 0 (Mx ι ι) := const 1

@[simp] theorem unit_q {ι : Type} [Fintype ι] [DecidableEq ι] : (unit ι).q N c = unitMx _ ι :=
  const_q ..

end Pen

-- Convenient weight-normalized product: give the resulting weight in brackets.

scoped notation:70 a:70 " ◆[" d "] " b:71 => (Pen.prod a b d)

theorem Picard.fix_zero [CompleteSpace E] (I : Picard S w E) (N : Node P) :
    I.fix.q N 0 = 0 :=
  (I.fix.has_q N 0).zero_iff.mpr (I.zero N.fits)

/-! ## Inversion -/

namespace Pen

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

/-- Principally inverse. -/
structure InversePair (a : Pen S w (Mx ι κ)) (b : Pen S w' (Mx κ ι)) : Prop where
  weight : w + w' = 0
  right {P : Patch S} (N : Node P) : a.q N 0 ⋅₀ b.q N 0 = unitMx _ _
  left {P : Patch S} (N : Node P) : b.q N 0 ⋅₀ a.q N 0 = unitMx _ _

namespace InversePair

variable {a : Pen S w (Mx ι κ)} {b : Pen S w' (Mx κ ι)} (h : a.InversePair b)
  (N : Node P) (c : Coin P)

def defect (h : a.InversePair b) : Pen S 0 (Mx ι ι) :=
  unit ι - a.prod b 0 h.weight

lemma defect_q : h.defect.q N c = unitMx _ _ - a.q N c ⋆[c] b.q N c := by simp [defect]

-- Geometric series in the defect (minus unit).

def geom (h : a.InversePair b) : Picard S 0 (Mx ι ι) where
  run G s u := S.slim.prod s (h.defect.fn G s) (fun z => 1 + u z)
  margin := h.defect.margin
  closure {P _ _ _ _} hg hs hu := by
    have hb := ((Rig.Bold.const 1).mono (by price)).add hu
    exact ((h.defect.law hg hs).prod hb (hs.mono (h.defect.margin.upper P))).weaken
      (by price) (by price)
  bare {P g u d} hg _ hu := by
    let I : Ink P.pad _ _ := ⟨_, hu⟩
    let N : Node P := ⟨g, hg⟩
    have he : (h.defect.q N 0 ⋆[0] (unitMx _ _ + I.q)).Bd (0 * P.ℓ - 2 * d) := by
      have hz : h.defect.q N 0 = 0 := by rw [defect_q, Coin.zero_star, h.right, sub_self]
      rw [hz, Pairing.zero_left]
      exact Q.bd_zero
    pages at he
    exact he

def inv (h : a.InversePair b) : Pen S w' (Mx κ ι) :=
  b.prod (unit ι + h.geom.fix) w' (add_zero _)

theorem inv_zero : h.inv.q N 0 = b.q N 0 := by
  simp [inv, Picard.fix_zero, point_unit]

theorem prod_inv : a.q N c ⋆[c] h.inv.q N c = unitMx _ _ := by
  have he : h.geom.fix.q N c =
      h.defect.q N c ⋆[c] (unitMx _ _ + h.geom.fix.q N c) := by
    pages
    exact h.geom.fixed N.fits c.ok
  rw [defect_q, Pairing.sub_left, unit_star, star_assoc] at he
  rw [inv, prod_q, add_q, unit_q]
  exact add_left_cancel ((eq_sub_iff_add_eq.mp he).trans (add_comm ..))

-- The new pen itself has a right inverse, hence is also a left inverse.

theorem turn : h.inv.InversePair a where
  weight := (add_comm _ _).trans h.weight
  right N := by rw [inv_zero]; exact h.left N
  left N := by rw [inv_zero]; exact h.right N

theorem inv_prod : h.inv.q N c ⋆[c] a.q N c = unitMx _ _ := by
  have he : a.q N c = h.turn.inv.q N c := by
    rw [← star_unit c (a := a.q N c), ← h.turn.prod_inv N c, ← star_assoc,
      h.prod_inv, unit_star]
  rw [he, h.turn.prod_inv]

end InversePair
end Pen

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
