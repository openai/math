module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.ShortStep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Fabric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore

/-!
# Channels in the pilot

Short zones and Cauchy estimates for various fields in the Penrose
frame. The full boost (price `-shrink`) is available near and far;
its metric cost is controlled by thinness. In the core, a much milder
boost is affordable by plane contact. And any boost works for the
plane itself. This file fits the chamber budget in these cases.

First applications:
* `rapid`: tangential solutions can locally widen, when forcing
  already has the width.
* `Trail`: the retarded short solver (pitch caps). Raw gap
  version and the core plume (where we use another, closer
  cutoff in pitch).
* `teeth`: low angular end of gap solves.
* Provider of `Brief`. Includes wheel preservation for the plume
  (scalar stability under the roll and differential-polynomial
  operations suffices, via pilot Taylor approximation).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Cauchy

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped XPay

section

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom]

section

variable {a p : ℝ} {x y z : K}

theorem price_disc (hx : Price p x) (le : p ≤ a) (hy : y ∈ disc a x) : Price p y := by
  simpa only [sub_add_cancel] using ((High.price hy).mono le).add hx

theorem price_inter (hx : Price p x) (hy : Price p y) (hz : z ∈ Set.uIcc x y) : Price p z := by
  simpa only [sub_add_cancel] using
    ((hy.sub hx).of_abs_le (Set.abs_sub_left_of_mem_uIcc hz)).add hx

theorem high_inter (hx : High p x) (hy : High p y) (hz : z ∈ Set.uIcc x y) : High p z := by
  simpa only [sub_add_cancel] using
    ((hy.sub hx).of_abs_le (Set.abs_sub_left_of_mem_uIcc hz)).add hx

theorem disc_inter (hy : y ∈ disc p x) (hz : z ∈ Set.uIcc x y) : z ∈ disc p x :=
  High.of_abs_le hy (Set.abs_sub_left_of_mem_uIcc hz)

def bow (p : ℝ) (x : K) : K :=
  K.smoothTransition (2 - (mon (-p) * x)^2)

theorem price_bow (p : ℝ) : Price 0 (bow p) := fun _ => .smoothTransition _

theorem bow_one (h : High p x) : bow p x = 1 := by
  have h₀ := (Price.mon (-p)).mul_high h
  rw [neg_add_cancel] at h₀
  obtain ⟨hl,hr⟩ := abs_lt.mp (show |mon (-p)*x| < 1 from by simpa using h₀.abs_lt_mon)
  exact K.smoothTransition.one_of_one_le (by linarith only [sq_lt_sq' hl hr])

theorem bow_support (h : bow p x ≠ 0) : Price p x := by
  have h₀ : (mon (-p) * x)^2 < 2 :=
    lt_of_not_ge fun e => h (K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr e))
  have h₁ : |mon (-p)*x| ≤ |(2 : K)| := sq_le_sq.mp (h₀.le.trans (by norm_num))
  have h₂ := (Price.ofNat 2).of_abs_le h₁
  simpa only [zero_sub, neg_neg, mul_div_cancel_left₀ _ (mon_pos (-p)).ne'] using
    h₂.div (ExactPrice.mon (-p)).low

theorem uniform_bow [ElemTheory] (p : ℝ) : UniformZ p (bow p) := by
  refine ⟨((LiftsOn.const _).sub (((LiftsOn.const _).mul .id).pow _)).smoothTransition,
    fun x => ?_⟩
  by_cases h : Price p x
  · refine (hol_smoothTransition (2 - (mon (-p)*x)^2)).comp
      ((Hol.const _).sub (((Hol.const _).mul .id).pow _)) ?_
    intro y hy
    change High 0 (2 - (mon (-p)*y)^2 - (2 - (mon (-p)*x)^2))
    rw [sub_sub_sub_cancel_left, sq_sub_sq, ← mul_add, ← mul_sub]
    exact (((Price.mon (-p)).mul (h.add (price_disc h le_rfl hy))).mul_high
      ((Price.mon (-p)).mul_high (High.sub_symm hy))).mono (by simp)
  · refine (Hol.const 0).congr fun y hy => Eq.symm ?_
    exact not_ne_iff.mp fun h' => h (price_disc (bow_support h') le_rfl (High.sub_symm hy))

end

section

variable {p : ℝ} {x : K}

def ball (p : ℝ) : Set K := {t | Price p t}
def innerBall (p : ℝ) : Set K := {t | High p t}

theorem star_of_inter {S : Set K} (h : ∀ x ∈ S, Set.uIcc 0 x ⊆ S) :
    ∀ x ∈ S, ∀ a, 0 ≤ a → a ≤ 1 → a*x ∈ S := by
  intro x hx a h₀ h₁
  apply h _ hx
  rcases le_total 0 x with hx | hx
  · exact Set.mem_uIcc.mpr (.inl ⟨mul_nonneg h₀ hx, (mul_le_of_le_one_left hx h₁)⟩)
  · exact Set.mem_uIcc.mpr (.inr ⟨by
      simpa only [one_mul] using mul_le_mul_of_nonpos_right h₁ hx, mul_nonpos_of_nonneg_of_nonpos h₀ hx⟩)

theorem slab_ball (p) : Slab (ball p) where
  zero := show Price p (0:K) from .zero
  disc _ hx := ⟨p, fun _ hy => price_disc hx le_rfl hy⟩
  star := star_of_inter fun _ hx _ => price_inter Price.zero hx

theorem slab_innerBall (p) : Slab (innerBall p) where
  zero := High.zero
  disc _ hx := ⟨p, fun y hy => by
    change High _ y
    simpa only [sub_add_cancel] using High.add hy hx⟩
  star := star_of_inter fun _ hx _ => high_inter High.zero hx

end

/-- The background and the label are cheap at a certain boost
and tangential width. -/
structure Air (G : Rest) (l : Label) (k w : ℝ) : Prop where
  width : 0 ≤ w
  nonneg : 0 ≤ k
  gaussian : G.Gaussian
  coat : G.Coat (w-k) w
  cost (X : K4) : Price 0 (X 2) → (G.pen (mon (-k))).CostAt w 0 X
  b : Price (k-w) l.b
  q : Price (2*k-w) l.q

/-- Dial for solver construction. -/
abbrev channel (σ : K → K) (r : K) (k w d z : ℝ) : Dial :=
  ⟨σ,r,ball (d-k),w,z,d,k,d-w⟩

namespace Air

variable {σ : K → K} {k w d z : ℝ} {G : Rest} {l : Label} {r : K}

theorem good (h : Air G l k w) : Good G :=
  ⟨h.coat.toValid,h.gaussian⟩

theorem b' (h : Air G l k w) : Price (-w) l.b :=
  h.b.mono (by linarith only [h.nonneg])

theorem q' (h : Air G l k w) : Price (-w) l.q :=
  h.q.mono (by linarith only [h.nonneg])

theorem chamber {D : Dial} (h : Air G l D.k D.w) (v : D.Valid) : D.Chamber G l := by
  refine ⟨v,h.good,fun X hx => h.cost X ?_,h.b,h.q⟩
  have hx' : Price (D.g-D.k) (D.a • X 2) := v.size_x hx
  exact (from_price_smul D.exact.low hx').mono (by linarith only [v.g])

theorem channel_chamber (h : Air G l k w) (g : Grid σ w) (hr : Price (d-k) r)
    (wd : w < d) (z) :
    (channel σ r k w d z).Chamber G l :=
  chamber h {
    grid := g
    k := h.nonneg
    g := sub_pos.mpr wd
    wd := (add_sub_cancel w d).le
    mem := hr
    inter := fun ht _ => price_inter hr ht
    size := fun ht => Price.mono ht (sub_le_sub_right (sub_le_self d h.width) k)
    length := fun ht => Price.sub ht hr }

variable [ProfileTheory] [ArcTheory]

theorem run (h : Air G l k w) (g : Grid σ w) {t}
    (ht : Price (-k) t) (hz : w-k ≤ z) :
    RunsTube G σ w w t z :=
  runsTube_of_coat h.coat g hz (.inl (ht.mono (by linarith only)))

theorem launch (h : Air G l k w) (g : Grid σ w) (hr : Price (d-k) r)
    {u : K → K} {e : ℝ} (e0 : 0 ≤ e) (margin : 2*e < d-w)
    (hz : d-k+e ≤ z)
    (pu : Price 0 u) (hu : UniformZ (d-k+e) u)
    (su : Function.support u ⊆ ball (d-k)) :
    (channel σ r k w d z).Launch u e G l := by
  have wd : w < d := by linarith only [margin,e0]
  have dz : d-k ≤ z := (le_add_of_nonneg_right e0).trans hz
  exact ⟨h.channel_chamber g hr wd z,e0,margin,hz,pu,hu,su,
    fun ht _ => price_disc ht dz, fun ht =>
    h.run g (Price.mono ht (by linarith only [wd,h.width])) ((sub_le_sub_right wd.le _).trans dz)⟩

theorem launch_bow [ElemTheory] (h : Air G l k w) (g : Grid σ w)
    (hr : Price (d-k) r) (wd : w < d) (hz : d-k ≤ z) :
    (channel σ r k w d z).Launch (bow (d-k)) 0 G l :=
  h.launch g hr le_rfl (by simpa only [mul_zero] using sub_pos.mpr wd)
    (by rwa [add_zero]) (price_bow _) (by rw [add_zero]; exact uniform_bow _) fun _ => bow_support

end Air

section

variable {σ : K → K} {G : Rest} {l : Label} {k w z ℓ p : ℝ} {S : Set K} {h : MF}

theorem slab_inter (slab : Slab S) {x} (hx : x ∈ S) : Set.uIcc 0 x ⊆ S := by
  rw [← segment_eq_uIcc, segment_eq_image_lineMap]
  rintro _ ⟨a,ha,rfl⟩
  simpa [AffineMap.lineMap_apply_module] using slab.star x hx a ha.1 ha.2

variable [ProfileTheory] [Surface] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
variable [GenericTheory] [IntegrationTheory]

theorem Air.estimate_pitch (air : Air G l k w) (grid : Grid σ w)
    (slab : Slab S) (size : S ⊆ ball ℓ) (margin : w-k < ℓ)
    (rh : Reg h) (fh : Flo l h) (th : NormalF h)
    (wh : ∀ t ∈ S, Cone σ w t z h)
    (hi : JetPrice p h)
    (hf : ∀ X, slope σ X ∈ S → Price p (keepOff 2 (G.L h) X)) :
    ∀ X, slope σ X ∈ S → Price (p-6*k) (h X) := by
  let D : Dial := ⟨σ, 0, S, w, z, ℓ+k, k, ℓ+k-w⟩
  have v : D.Valid := {
    grid := grid
    k := air.nonneg
    g := sub_pos.mpr (sub_lt_iff_lt_add.mp margin)
    wd := (add_sub_cancel w (ℓ+k)).le
    mem := slab.zero
    inter := slab_inter slab
    size := fun ht => Price.mono (size ht) (show ℓ+k-w-k ≤ ℓ by linarith only [air.width])
    length := by
      intro t ht
      change Price (ℓ+k-k) (t-0)
      rw [sub_zero, add_sub_cancel_right]
      exact size ht }
  have c := Air.chamber (D := D) air v
  have init : D.Init p h := fun X hx =>
    hi X (by rw [← grid.slope_mul X, show slope σ X = 0 from hx, zero_mul])
  exact c.estimate ⟨rh,fh,th,fun ht => c.wide fh (wh _ ht)⟩ init hf

theorem Air.estimate (air : Air G l k w)
    (slab : Slab S) (size : S ⊆ ball ℓ) (margin : w-k < ℓ)
    (rh : Reg h) (fh : Flo l h) (th : NormalF h)
    (wh : Shell w z h) (hi : JetPrice p h)
    (hf : ∀ X, X 2 ∈ S → Price p (keepOff 2 (G.L h) X)) :
    ∀ X, X 2 ∈ S → Price (p-6*k) (h X) := by
  simpa only [slope_one] using air.estimate_pitch (Grid.one air.width)
    slab size margin rh fh th (fun t _ => shell_iff.mp wh t) hi
    (by simpa only [slope_one] using hf)

end

theorem hol_coat {G : Rest} {r w} (c : G.Coat r w) (rw' : r ≤ w) (X) :
    Hol G.g (disc w X) :=
  Shell.hol_still c.sleeve.hol c.still le_rfl rw' X

section

variable {k p : ℝ} {a : K}

theorem shrink_F {A : Type} [Prices A] [SMul K A] [PriceSMul K A]
    {f : K4 → Matrix (Fin 4) (Fin 4) A}
    (hk : 0 ≤ k) (ha : ExactPrice k a)
    {X} (h : Price p (f (dil a X))) :
    Price (p-2*k) (penF a f X) := by
  have a0 := ha.price.mono hk
  have hw (i) : Price 0 (dilWeight a i) := by
    fin_cases i
    · exact a0
    · exact (a0.pow 2).mono (by simp)
    · exact a0
    · exact Price.one
  intro i j
  exact ((((hw i).mul (hw j)).div (ha.low.pow 2)).smul (h.entry i j)).mono
    (by push_cast; linarith only)

theorem shrink_den {A : Type} [Prices A] [SMul K A] [PriceSMul K A]
    {f : K4 → Matrix (Fin 4) (Fin 4) A}
    (hk : 0 ≤ k) (ha : ExactPrice k a)
    {X} (h : Price p (f (dil a X))) :
    Price p (penDen a f X) := by
  have hw (i) : Low (2*k) (dilWeight a i) := by
    fin_cases i
    · exact ha.low.mono (by linarith only [hk])
    · exact (ha.low.pow 2).mono (by simp)
    · exact ha.low.mono (by linarith only [hk])
    · exact ExactPrice.one.low.mono (by linarith only [hk])
  intro i j
  exact (((ha.price.pow 4).div ((hw i).mul (hw j))).smul (h.entry i j)).mono
    (by push_cast; linarith only)

end

variable [Request] [Design] [Forecast]

abbrev mild (s : Stage) := 10*collar s

theorem collar_pos (s : Stage) : 0 < collar s := by xpay s.weight_pos []

theorem mild_pos (s : Stage) : 0 < mild s := mul_pos (by norm_num) (collar_pos s)

variable {s : Stage} {G H : Rest} {l : Label} {w k : ℝ} {i : Beat}

theorem pilot (h : Calm s G) (t : Thin s G w) :
    Pilot s.toPlane w (shrink s) G :=
  { h.timber with uniform := t.1 }

theorem pen_boost :
    (pen s G).pen (mon (-k)) = G.pen (mon (shrink s - k)) :=
  (G.pen_mul _ _).symm.trans (congrArg G.pen (mon_add (shrink s) (-k)).symm)

variable [ProfileTheory]

theorem good_pen (h : Calm s G) : Good (pen s G) :=
  Good.pen ⟨h.timber.valid,h.timber.gaussian⟩ (alpha_pos s).ne'

theorem coat_pen (h : Calm s G) (t : Thin s G w) :
    (pen s G).Coat (w - shrink s) w :=
  t.2.fieldTape.coat_pen (pilot h t) (exactPrice_alpha s)

/-- Full-boost atmosphere. -/
theorem full (h : Calm s G) (t : Thin s G w)
    (b : Price (shrink s - w) l.b) (q : l.q = 0) :
    Air (pen s G) l (shrink s) w := by
  refine ⟨t.nonneg,(shrink_pos s).le,(good_pen h).gaussian,coat_pen h t,
    fun X _ => ?_,b, q.symm ▸ Price.zero⟩
  rw [pen_boost,sub_self,mon_zero,G.pen_one]
  exact ⟨t.1.hol _,fun Y _ => by rw [neg_zero]; exact h.timber.g_price Y,
    by rw [neg_zero]; exact h.timber.lam_price⟩

theorem full_tick (hs : s.Valid) (h : Calm s G) (hi : Tick s i)
    (w₀ : s.fy (24*s.b') ≤ w) :
    Air (pen s G) (lab s i) (shrink s) w :=
  full h ((h.thin_min hs).mono (le_trans (by xpay s.weight_pos []) w₀))
    ((lab_price hs hi).2.mono (sub_le_sub_left w₀ _)) (lab_q ..)

theorem full_band (hs : s.Valid) (h : Calm s G) (hi : Tick s i) :
    Air (pen s G) (lab s i) (shrink s) s.bandN :=
  full_tick hs h hi (by xpay s.weight_pos [])

/-- Cheap atmosphere on the core. -/
theorem mild_air (hs : s.Valid) (h : Calm s G) (hi : Tick s i) :
    Air (pen s G) (lab s i) (mild s) s.bandN := by
  have t := h.thin hs
  have A := full_band hs h hi
  have kb : mild s ≤ shrink s := by xpay s.weight_pos []
  refine ⟨t.nonneg,(mild_pos s).le,A.gaussian,A.coat.mono (sub_le_sub_left kb _) le_rfl,
    ?_, A.b.mono (sub_le_sub_right kb _), by rw [lab_q]; exact .zero⟩
  rw [pen_boost]
  intro X hx
  have tape := t.2.fieldTape
  have e := ExactPrice.mon (shrink s - mild s)
  have bridge {X : K4} (hx : Price 0 (X 2)) :=
    tape.tape_pen (pilot h t) e (sub_le_self _ (mild_pos s).le)
      (le_refl 0) (by xpay s.weight_pos []) (X := X) (by rwa [neg_zero])
  refine ⟨hol_coat (tape.coat_pen (pilot h t) e)
      (sub_le_self _ (sub_nonneg.mpr kb)) X,
    fun Y hy => ?_, by rw [neg_zero]; exact (bridge hx).lam.plus⟩
  have q := bridge (price_disc hx t.nonneg (y := Y 2) ((show High _ _ from hy).apply 2))
  exact q.g.plus.mono (by simp)

omit [ProfileTheory] in
theorem plane_freq (hs : s.Valid) : s.toPlane.Valid (freqLow s) :=
  plane_valid_mono hs.frame.plane (by xpay s.weight_pos [])

theorem plane_air [PlaneTheory] (hs : s.Valid) (i) (hk : 0 ≤ k) :
    Air s.rest (tint s i) k (freqLow s) := by
  have v := plane_freq hs
  refine ⟨v.nonneg,hk,v.geometry.gaussian,v.fieldTape.coat _,?_,
    show Price _ (0:K) from .zero,show Price _ (0:K) from .zero⟩
  rw [Plane.pen_rest _ (mon_pos _).ne']
  intro X hx
  refine ⟨v.geometry.metric_uniform.hol _,fun Y hy => ?_, show Price _ (0:K) from .zero⟩
  have p := price_disc hx v.nonneg (y := Y 2) ((show High _ _ from hy).apply 2)
  exact (v.fieldTape.tape (le_refl 0) (X := Y) (by rwa [neg_zero]) 0).g.center.mono (by simp)

/-! ### Geometry comparisons -/

abbrev bulk (s : Stage) := s.fy 2

omit [ProfileTheory] in
theorem bulk_pos (s : Stage) : 0 < bulk s := mul_pos s.weight_pos (by norm_num)

omit [ProfileTheory] in
theorem lam_pen (h : Calm s G) : Price 0 (pen s G).lam :=
  ((((exactPrice_alpha s).price.mono (shrink_pos s).le).pow 2).mul h.timber.lam_price).mono (by simp)

omit [ProfileTheory] in
theorem price_pen (h : Calm s G) : Price (-bulk s) (pen s G).g :=
  fun _ => (shrink_F (f := G.g) (shrink_pos s).le (exactPrice_alpha s) (h.timber.g_price _)).mono
    (by xpay s.weight_pos [])

theorem hol_pen (hs : s.Valid) (h : Calm s G) (X) :
    Hol (pen s G).g (disc s.bandN X) :=
  hol_coat (coat_pen h (h.thin hs)) (sub_le_self _ (shrink_pos s).le) _

theorem bulk_cost (hs : s.Valid) (h : Calm s G) (X) :
    (pen s G).CostAt (bulk s) (bulk s) X where
  hol := (hol_pen hs h X).mono (disc_anti (by xpay s.weight_pos []))
  value Y _ := price_pen h Y
  lam := (lam_pen h).mono (neg_nonpos.mpr (bulk_pos s).le)

theorem bulk_near (hs : s.Valid) (g : Calm s G) (h : Calm s H)
    {δ} (d : ClosePilot G H δ) (X) :
    NearPair (pen s G) (pen s H) (bulk s) (δ-2*shrink s) X where
  nonneg := (bulk_pos s).le
  left := bulk_cost hs g _
  right := bulk_cost hs h _
  close Y _ := by
    have p := shrink_F (f := G.g-H.g) (shrink_pos s).le (exactPrice_alpha s) (X := Y) (d.1 _)
    rw [penF_sub] at p
    exact p
  lam := by
    change Price _ (s.α ^ 2 * G.lam - s.α ^ 2 * H.lam)
    rw [← mul_sub]
    exact (((exactPrice_alpha s).price.pow 2).mul d.2).mono
      (by push_cast; linarith only [shrink_pos s])

/-- A pilot is very close to the plane on the core. We record this
on a slightly larger slab (`collar` cost). -/
theorem near_plane (hs : s.Valid) (h : Calm s G) {X}
    (hx : Price (-collar s) (X 2)) :
    NearPair (pen s G) s.rest (mild s) (s.fy 0.48) X := by
  have t := h.thin hs
  have t' := t.mono (show s.bandN ≤ mild s by xpay s.weight_pos [])
  have tape {X : K4} (hx : Price (-collar s) (X 2)) :=
    t.2.fieldTape.tape_pen (pilot h t) (exactPrice_alpha s) le_rfl
      (collar_pos s).le (by xpay s.weight_pos []) hx
  have disc_tape {Y} (hy : Y ∈ disc (mild s) X) :=
    tape (X := Y) (price_disc hx
      ((neg_nonpos.mpr (collar_pos s).le).trans (mild_pos s).le)
      ((show High _ _ from hy).apply 2))
  have r : -mild s ≤ -6*collar s := by xpay s.weight_pos []
  have z := neg_nonpos.mpr (mild_pos s).le
  exact {
    nonneg := (mild_pos s).le
    left := ⟨hol_coat (coat_pen h t') (sub_le_self _ (shrink_pos s).le) _,
      fun _ hy => (disc_tape hy).g.plus.mono r, (tape hx).lam.plus.mono z⟩
    right := ⟨hol_coat (t'.2.fieldTape.coat _) le_rfl _,
      fun _ hy => (disc_tape hy).g.center.mono r, (tape hx).lam.center.mono z⟩
    close := fun _ hy => (disc_tape hy).g.gap.mono (by xpay s.weight_pos [])
    lam := (tape hx).lam.gap.mono (by xpay s.weight_pos []) }

/-! ## Radial width upgrade -/

theorem rapid
    [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] [GenericTheory]
    [IntegrationTheory] [PlaneTheory] [Surface]
    (hs : s.Valid) (hg : Calm s G) : Rapid s G where
  speed {i h f t v} hi rh fh sh ht hv wf rf ff sf wh th eqn := by
    replace ht := (price_alpha_mul s).mp ht
    have air := full_band hs hg hi
    have flat' (X) (hx : lane s X ∈ disc v t) : keepOff 2 h X = h X :=
      flat_eq ⟨sh X,th _ hx⟩
    suffices Fine s (keepOff 2 h) t v from this.congr hs flat'
    rw [fine_iff]
    apply cone_exhaust
    intro z hz
    have g := grid hs
    let d := z + shrink s
    let gain := min (d-s.bandN) (s.fy (0.01*s.w))
    have pay : 0 < s.fy (0.01*s.w) := by xpay s.weight_pos []
    let D : Dial := ⟨s.ξ,t,disc z t,s.bandN,s.bandN,d,shrink s,gain⟩
    have da : s.bandN < d := sub_lt_iff_lt_add.mp (hv.trans_lt hz)
    have gd : s.bandN + gain ≤ d := add_le_of_le_sub_left (min_le_left ..)
    have len : D.len = z := add_sub_cancel_right ..
    have small := (le_add_of_nonneg_left g.nonneg).trans gd
    have size : gain - shrink s ≤ z := sub_le_iff_le_add.mpr small
    have valid : D.Valid := {
      grid := g
      k := air.nonneg
      g := lt_min (sub_pos.mpr da) pay
      wd := gd
      mem := mem_disc_self
      inter := fun hy _ => disc_inter hy
      size := fun hy => price_disc (ht.mono (sub_le_sub_right (min_le_right ..) _)) size hy
      length := fun hy => len.symm ▸ High.price hy }
    have c := Air.chamber (D := D) air valid
    have run := air.run g (ht.mono (by linarith only [pay])) (hv.trans hz.le)
    have m : D.Member (lab s i) (keepOff 2 h) :=
      ⟨rh.keepOff _,fh.keepOff _,sh.keepOff _,fun hy =>
        ((wh _ (disc_anti hz.le hy)).keepOff 2).tube hs hi (fh.keepOff _)⟩
    refine (c.upgrade rfl run m rf ff sf ((wf.mono hz.le).tube hs hi ff) ?_).cone g
    intro X hx
    have hx' : lane s X ∈ disc v t := disc_anti hz.le hx
    calc
      _ = flat ((pen s G).L h X) := congrArg flat (L_congr _
        ((g.eventually_pitch X v).mono fun Y hy => flat' _ (High.sub_trans hy hx')))
      _ = _ := eqn X hx'

end

/-! ## Retarded short solvers -/

section

open Filter ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]

omit [Request] [Design] [Forecast] in
theorem price_sign {o} (ho : Sign o) : Price 0 o :=
  ho.elim (fun h => h.symm ▸ Price.one) (fun h => h.symm ▸ Price.one.neg)

/-- A retarded prescription. `o` the side from which to start.
Expect forcing supported at radius cost `p`, integrate from
`r` outside this support, and cut at cost `d-k`. The additional
`seam` permits a cutoff right near the core for the probe plume. -/
structure Trail (s : Stage) where
  o : K
  p : ℝ
  k : ℝ
  w : ℝ
  d : ℝ
  seam : K → K
  e : ℝ

variable {s : Stage}

namespace Trail

variable (T : Trail s)

abbrev len := T.d - T.k
abbrev r := T.o * mon T.len
abbrev dial := channel s.ξ T.r T.k T.w T.d s.bandN

def u (t : K) := bow T.len t * T.seam t

def solve (G : Rest) (_i : Beat) (f : MF) : MF :=
  T.dial.solve T.u (pen s G) f 0

structure Valid : Prop where
  stage : s.Valid
  sign : Sign T.o
  grid : Grid s.ξ T.w
  w : T.w ≤ s.bandN
  k : T.k ≤ shrink s
  p : T.p ≤ 0
  input : T.len < T.p
  e : 0 ≤ T.e
  margin : 2*T.e < T.d - T.w
  z : T.len + T.e ≤ s.bandN
  price : Price 0 T.seam
  width : UniformZ (T.len + T.e) T.seam
  hol {t v} : Admits s t v → Hol T.seam (disc v t)
  plateau {t} : -2 ≤ T.o * t → ∀ y ∈ disc 0 t, T.seam y = 1
  air {G i} : Calm s G → Tick s i → Air (pen s G) (lab s i) T.k T.w

structure Cargo (i : Beat) (f : MF) : Prop where
  tick : Tick s i
  reg : Reg f
  flo : Flo (lab s i) f
  sym : SymF f
  wide : LowPitch s T.w f
  support : Function.support f ⊆ bank T.p

namespace Valid

variable {T} (v : T.Valid) {G H : Rest} {i : Beat} {f : MF}
include v

theorem len : T.len ≤ 0 := v.input.le.trans v.p

theorem far : Far T.o T.p T.r := Far.mon v.sign v.input

theorem bound : -shrink s ≤ T.len :=
  sub_nonneg.mp (by unfold Trail.len; linarith only [v.k,v.e,v.margin,v.grid.nonneg])

theorem late (hf : T.Cargo i f) : Late T.o T.p f :=
  fun _ hx => not_ne_iff.mp fun e => hx.not_price v.sign (hf.support e)

variable [ProfileTheory] [ArcTheory] [ElemTheory]

theorem launch (g : Calm s G) (hi : Tick s i) :
    T.dial.Launch T.u T.e (pen s G) (lab s i) :=
  (v.air g hi).launch v.grid
    (by simpa only [zero_add] using (price_sign v.sign).mul (Price.mon T.len))
    v.e v.margin v.z
    (fun t => by simpa only [u,zero_add] using (price_bow T.len t).mul (v.price t))
    (((uniform_bow T.len).mono' (le_add_of_nonneg_right v.e)).mul' v.width)
    (fun _ hx => bow_support (left_ne_zero_of_mul hx))

theorem pack (g : Calm s G) (hf : T.Cargo i f) :
    T.dial.Pack (lab s i) f :=
  ⟨⟨hf.reg,hf.flo,hf.sym,fun t => (v.launch g hf.tick).wide hf.flo (hf.wide t)⟩,
    fun _ hx => v.grid.price_slope_iff.mpr (Price.mono (hf.support hx) v.input.le)⟩

variable [Surface] [TransferTheory] [FilterTheory] [GenericTheory] [IntegrationTheory]

theorem load (g : Calm s G) (hf : T.Cargo i f) :
    T.dial.Load (lab s i) (T.solve G i f) :=
  (v.launch g hf.tick).solve_load (v.pack g hf) .zero

theorem linear (ok : Beat → MF → Prop) (cargo : ∀ ⦃i f⦄, ok i f → T.Cargo i f)
    (g : Calm s G) {loss} (le : 6*T.k ≤ loss) :
    LinearOps (T.solve G) ok bar revF loss where
  zero _ := Dial.solve_zero (good_pen g) _ _
  add hf hk := by
    simpa only [solve,add_zero] using
      (v.launch g (cargo hf).tick).add (v.pack g (cargo hf)) .zero (v.pack g (cargo hk)) .zero
  smul c hf := by
    simpa only [solve,smul_zero] using
      (v.launch g (cargo hf).tick).smul (v.pack g (cargo hf)) .zero c
  conjugate hf := by
    simpa only [solve,bar_zero] using
      (v.launch g (cargo hf).tick).conjugate (v.pack g (cargo hf)) .zero
  rev hf := by
    simpa only [solve,revF_zero] using
      (v.launch g (cargo hf).tick).rev (v.pack g (cargo hf)) .zero (g.reversible.pen _)
  price hf pf :=
    ((v.launch g (cargo hf).tick).price (v.pack g (cargo hf)) .zero pf .zero).mono
      (sub_le_sub_left le _)
  rows _ rf ok := by
    unfold solve
    refine Dial.rows_solve (e := T.e) (g := fun _ => 0) rf (LiftsOn.const 0) ?_
    intro a ha
    rcases ok a ha with hf|e
    · exact ⟨_, v.launch g (cargo hf).tick, v.pack g (cargo hf),.zero⟩
    · rw [e]
      exact ⟨_, v.launch g tick_zero,.zero,.zero⟩

theorem lip (g : Calm s G) (h : Calm s H) {δ} (dh : ClosePilot G H δ)
    (hf : T.Cargo i f) {p} (pf : Price p f) :
    Price (p+δ-localToll s) (T.solve G i f - T.solve H i f) := by
  have bill : T.dial.bill ≤ bulk s :=
    (add_le_add (max_le v.w le_rfl) v.k).trans (by xpay s.weight_pos [])
  apply ((v.launch g hf.tick).lip (v.pack g hf) .zero pf .zero (v.launch h hf.tick)
    bill (fun X _ => bulk_near v.stage g h dh X)).mono
  have hk : T.dial.k ≤ shrink s := v.k
  have : 14*shrink s + 230*bulk s ≤ localToll s := by xpay s.weight_pos []
  linarith only [this,hk]

theorem equation (g : Calm s G) (hf : T.Cargo i f)
    {X} (hx : Price T.p (lane s X))
    (seam : ∀ y ∈ disc 0 (lane s X), T.seam y = 1) :
    surface s G (T.solve G i f) X = keepOff 2 f X := by
  refine ((v.launch g hf.tick).plateau (v.pack g hf) .zero
    ((v.grid.eventually_pitch X 0).mono ?_)).1
  intro Y hy
  change bow T.len (lane s Y) * T.seam (lane s Y) = 1
  rw [seam (lane s Y) hy, mul_one]
  exact bow_one ((price_disc hx v.p hy).high v.input)

theorem verge_eq (g : Calm s G) (hf : T.Cargo i f)
    {X} (hx : X ∈ verge s T.o) :
    surface s G (T.solve G i f) X = keepOff 2 f X := by
  have two : Price T.p (-2:K) := (Price.ofNat 2).neg.mono v.p
  rcases Far.or_price v.sign two hx with far|hx'
  · exact (v.launch g hf.tick).far (v.pack g hf) v.sign v.far (v.late hf)
      ((Far.slope_iff v.grid).mp far)
  · exact v.equation g hf hx' (v.plateau hx)

theorem solve_bank (g : Calm s G) (hf : T.Cargo i f) :
    Function.support (T.solve G i f) ⊆ bank T.len :=
  fun _ hx => v.grid.price_slope_iff.mp ((v.load g hf).support hx)

theorem band (g : Calm s G) (hf : T.Cargo i f) : Band s i (T.solve G i f) :=
  ⟨(v.load g hf).profile (v.launch g hf.tick).valid,
    fun t => fine_iff.mpr ((((v.load g hf).wide t).cone v.grid).mono v.w le_rfl)⟩

theorem no_rougher [PlaneTheory] (g : Calm s G) (hf : T.Cargo i f) :
    NoRougher s f (T.solve G i f) := by
  intro t z adm tf
  by_cases ht : Price T.len t
  · have hz : T.len ≤ z := by
      rcases (admits_iff.mp adm).2 with hz|hz
      · exact v.len.trans hz
      · exact ht.le hz
    have cut : Hol T.u (disc z t) :=
      (((uniform_bow T.len).mono' hz).hol t).mul (v.hol adm)
    have run := (full_band v.stage g hf.tick).run (v.grid.mono v.w) (ht.mono v.bound) adm.cost
    exact fine_iff.mpr (((v.launch g hf.tick).wider (v.pack g hf) .zero v.w run cut
      (tf.tube v.stage hf.tick hf.flo) .zero).cone (v.grid.mono v.w))
  · refine Fine.zero.congr v.stage fun X hx => (not_ne_iff.mp fun h => ht ?_).symm
    exact (adm.price_iff hx v.len).mp ((v.load g hf).support h)

end Valid
end Trail

section
variable {d d' w : ℝ}

theorem gap_costs (e : Ease s d d') (wl : s.fy d' < w) :
    s.fy (24*s.b') ≤ w ∧ s.fy d ≤ s.bandN :=
  ⟨le_trans (by xpay s.weight_pos []) (((fy_strict s).monotone e.outer).trans wl.le),
    ((fy_strict s).monotone e.inner).trans (by xpay s.weight_pos [])⟩

variable [ProfileTheory] [Surface] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
variable [GenericTheory] [IntegrationTheory]
variable [PlaneTheory]

/-- Low part of gap solve: integrate from the edge and taper
just inside the output gap. -/
theorem teeth (hs : s.Valid) {o} (ho : Sign o)
    (e : Ease s d d') (wl : s.fy d' < w) (wu : w < s.fy d) :
    ∃ op, Teeth true s o d d' w op := by
  obtain ⟨b,wb,bd⟩ := exists_between wu
  obtain ⟨w₀,d₁⟩ := gap_costs e wl
  let T : Trail s := ⟨o,s.fy d - shrink s,shrink s,w,b,fun _ => 1,0⟩
  have v : T.Valid := {
    stage := hs
    sign := ho
    grid := Grid.ξ (plane_valid_mono hs.frame.plane
      (le_trans (by xpay s.weight_pos []) w₀))
    w := wu.le.trans d₁
    k := le_rfl
    p := sub_nonpos.mpr (d₁.trans (by xpay s.weight_pos []))
    input := sub_lt_sub_right bd _
    e := le_rfl
    margin := (mul_zero (2:ℝ)).trans_lt (sub_pos.mpr wb)
    z := by
      change b - shrink s + 0 ≤ _
      linarith only [bd,d₁,shrink_pos s]
    price := fun _ => Price.one
    width := ⟨LiftsOn.const _, fun _ => Hol.const _⟩
    hol := fun _ => Hol.const _
    plateau := fun _ _ _ => rfl
    air := fun g hi => full_tick hs g hi w₀ }
  have cargo : ∀ ⦃i f⦄, TeethIn true s d w i f → T.Cargo i f := fun _ _ hf =>
    ⟨hf.tick,hf.reg,hf.flo,hf.sym,hf.zone,hf.bank⟩
  have le : 6*T.k ≤ localToll s := show 6*shrink s ≤ _ by xpay s.weight_pos []
  have lin {G} (g : Calm s G) := v.linear _ cargo g le
  refine ⟨T.solve,⟨⟨?_,fun g => (lin g).price,
    fun g h δ hf => v.lip g h δ (cargo hf)⟩,?_⟩⟩
  · exact fun g => {
      add := (lin g).add
      smul := (lin g).smul
      rows := fun li rf hf _ => (lin g).rows li rf (fun _ ha => .inl (hf _ ha)) }
  · intro G i f g hf
    have c := cargo hf
    have support : Function.support (T.solve G i f) ⊆ gap s d' :=
      fun _ hx => mem_gap.mpr <| Price.mono (v.solve_bank g c hx)
        (sub_le_sub_right (wl.trans wb).le _)
    refine ⟨⟨v.band g c,support⟩,(v.load g c).normal,v.no_rougher g c,?_⟩
    rintro X (hx|hx)
    · exact v.verge_eq g c hx
    · exact v.equation g c ((mem_gap_lane hs).mp hx) (fun _ _ => rfl)

end

/-! ### The plume -/

section
omit [Request] [Design] [Forecast]

variable {o t y : K}

def shadeEdge (o x : K) : K :=
  K.smoothTransition (3+o*x)

theorem edge_one (ho : Sign o) (ht : -2 ≤ o*t) (hy : y ∈ disc 0 t) :
    shadeEdge o y = 1 := by
  rcases le_total 1 (3 + o*y) with le|le
  · exact K.smoothTransition.one_of_one_le le
  · apply K.smoothTransition.one_of_small
    have h := (price_sign ho).mul_high (High.sub_symm hy)
    rw [zero_add,mul_sub] at h
    apply h.of_abs_le
    rw [abs_of_nonneg (sub_nonneg.mpr le)]
    exact le_trans (by linarith only [ht]) (le_abs_self _)

theorem edge_left (h : shadeEdge o y ≠ 0) : -3 < o*y :=
  lt_of_not_ge fun e => h (K.smoothTransition.zero_of_nonpos (by linarith only [e]))

theorem uniform_edge [ElemTheory] (ho : Sign o) : UniformZ 0 (shadeEdge o) := by
  refine ⟨((LiftsOn.const _).add ((LiftsOn.const _).mul .id)).smoothTransition, fun t => ?_⟩
  refine (hol_smoothTransition (3+o*t)).comp ((Hol.const _).add ((Hol.const _).mul .id)) ?_
  intro y hy
  have h := (price_sign ho).mul_high hy
  change High 0 (3+o*y-(3+o*t))
  rw [add_sub_add_left_eq_sub,←mul_sub]
  rwa [zero_add] at h

end

theorem hol_edge [ElemTheory] {o t} {z} (ho : Sign o) (adm : Admits s t z) :
    Hol (shadeEdge o) (disc z t) := by
  rcases le_or_gt 0 z with hz|hz
  · exact ((uniform_edge ho).mono' hz).hol t
  have low := (admits_iff.mp adm).2.resolve_left hz.not_ge
  have err {y} (hy : y ∈ disc z t) : |o*y - o*t| < |o*t| := by
    rw [← mul_sub, abs_mul, abs_mul]
    have : |o| = 1 := by rcases ho with rfl|rfl <;> simp
    rw [this,one_mul,one_mul]
    exact High.abs_lt hy low
  rcases le_total 0 (o*t) with pos|neg
  · refine (Hol.const 1).congr fun y hy => (K.smoothTransition.one_of_one_le ?_).symm
    have h := err hy
    rw [abs_of_nonneg pos] at h
    linarith only [(abs_lt.mp h).1]
  · refine (Hol.const 0).congr fun y hy => Eq.symm (not_ne_iff.mp fun h => hz.not_ge ?_)
    apply (adm.center hy).nonneg
    have e := err hy
    rw [abs_of_nonpos neg] at e
    have lt := edge_left h
    have yn : o*y < 0 := by linarith only [(abs_lt.mp e).2]
    refine (Price.ofNat 3).of_abs_le (le_trans ?_ (le_abs_self _))
    rcases ho with rfl|rfl <;> apply abs_le.mpr <;> constructor <;> linarith only [lt,yn]

/-- Ambient trail for the plume solver. -/
abbrev plumeTrail (s : Stage) (o : K) : Trail s :=
  ⟨o,-s.bandR,mild s,s.bandN,mild s - collar s,shadeEdge o,collar s⟩

variable {o : K}

theorem plume_len : (plumeTrail s o).len = -collar s := by
  change mild s - collar s - mild s = _
  ring

namespace Plume

theorem valid [ProfileTheory] [ArcTheory] [IntegrationTheory] [PlaneTheory] [ElemTheory]
    (hs : s.Valid) (ho : Sign o) : (plumeTrail s o).Valid := by
  have z : (plumeTrail s o).len + (plumeTrail s o).e = 0 := by rw [plume_len]; exact neg_add_cancel _
  exact {
    stage := hs
    sign := ho
    grid := grid hs
    w := le_rfl
    k := show mild s ≤ _ by xpay s.weight_pos []
    p := neg_nonpos.mpr (bandR_pos s).le
    input := by
      rw [plume_len]
      exact show -collar s < -s.bandR by xpay s.weight_pos []
    e := (collar_pos s).le
    margin := show 2*collar s < mild s - collar s - s.bandN by xpay s.weight_pos []
    z := z.trans_le (bandN_pos s).le
    price := fun _ => Price.smoothTransition _
    width := by rw [z]; exact uniform_edge ho
    hol := hol_edge ho
    plateau := fun ht _ hy => edge_one ho ht hy
    air := fun g hi => mild_air hs g hi }

variable (v : (plumeTrail s o).Valid) {i : Beat} {G : Rest}

theorem cargo {f : MF} (hf : PlumeIn s i f) : (plumeTrail s o).Cargo i f :=
  ⟨hf.tick,hf.reg,hf.flo,hf.sym,fun t => hf.fine t,hf.support⟩

include v

theorem late {f : K4 → KC} (hf : Belt s i f) : Late o (plumeTrail s o).p f :=
  fun _ hx => not_ne_iff.mp fun e => hx.not_price v.sign (hf.support e)

theorem inside {X} (hu : shadeEdge o (lane s X) ≠ 0)
    (hx : ¬Far o (plumeTrail s o).p (X 2)) : X ∈ core s := by
  have three : Price (plumeTrail s o).p (-3:K) := (Price.ofNat 3).neg.mono v.p
  rcases Far.or_price v.sign three (edge_left hu).le with far|price
  · exact (hx ((Far.slope_iff v.grid).mp far)).elim
  · exact v.grid.price_slope_iff.mp price

variable [ProfileTheory] [Surface] [ArcTheory] [ElemTheory] [IntegrationTheory]
variable [TransferTheory] [FilterTheory] [PlaneTheory] [GenericTheory]

theorem output (g : Calm s G) {f : MF} (hf : PlumeIn s i f) :
    let h := (plumeTrail s o).solve G i f
    Belt s i h ∧ NormalF h ∧ NoRougher s f h ∧
    Set.EqOn (surface s G h) (keepOff 2 f) (verge s o) := by
  have c := cargo (o := o) hf
  refine ⟨⟨v.band g c,?_⟩,(v.load g c).normal,v.no_rougher g c,fun _ => v.verge_eq g c⟩
  intro X hx
  refine inside v ?_ (fun e => hx
    ((v.launch g c.tick).late (v.pack g c) v.sign v.far (v.late c) e))
  intro h
  refine hx ?_
  rw [Trail.solve,Dial.solve,Dial.response,Dial.crop_apply]
  have cut : (plumeTrail s o).dial.χ (plumeTrail s o).u X = 0 := mul_eq_zero_of_right _ h
  rw [cut,zero_smul]

omit [PlaneTheory] in
theorem tools : Tools s (plumeTrail s o).solve (PlumeIn s) bar revF (fee s) where
  linear g := v.linear _ (fun _ _ => cargo) g
    (show 6*mild s ≤ _ by xpay s.weight_pos [])
  lip g h hf d pf := (v.lip g h d (cargo hf) pf).mono
    (sub_le_sub_left (by xpay s.weight_pos []) _)

end Plume

end

open ZoomCalc
open Function (update)
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

/-! ## Taylor out of the waist

In several applications (including the plume wheel argument),
holomorphy on a radial disc suffices to approximate on a smaller
one by polynomials in x with controlled angular coefficients. -/

section

variable [Zoom] {A : Type} [AddCommGroup A] [Module K A] [Prices A]
variable {f : K4 → A}

/-- n-fold x derivative. -/
def radialD (n : ℕ) (f : K4 → A) (X : K4) : A :=
  iterZ n f X (fun _ => Pi.single 2 1)

theorem radialD_zero : radialD 0 f = f := by
  funext X; rw [radialD,iterZ_zero]

theorem radialD_succ [Arcs A] [Cart A] (n) : radialD (n+1) f = Cal.D 2 (radialD n f) := by
  funext X; rw [radialD,iterZ_succ,Cal.D_zoom]; rfl

def radialTaylor (n : ℕ) (f : K4 → A) (X : K4) : A :=
  ∑ i ∈ Finset.range n, X 2 ^ i • (i.factorial : K)⁻¹ • radialD i f (update X 2 0)

variable {m w z : ℝ}

theorem price_radialTaylor [ArcTheory] [Arcs A] [Cart A] (hw : 0 ≤ w)
    (tf : Tube 1 m w 0 z f)
    {p : ℝ} (hp : ∀ X, High z (X 2) → Price p (f X))
    {b} (lt : z < b) (n : ℕ) {X : K4} (hx : Price b (X 2)) :
    Price (p + n*(b-z)) (f X - radialTaylor n f X) := by
  let X₀ := update X 2 0
  have d : X - X₀ = X 2 • Pi.single 2 1 := by
    unfold X₀
    rw [sub_eq_iff_eq_add, add_comm, shift_normal, zero_add, Function.update_eq_self]
  have base : NearZ X₀ (shadowBox 1 m w 0 z X₀) := by
    apply ((Grid.one hw).wide _).near
    apply mem_shadowBox
    rw [slope_one, show X₀ 2 = 0 from rfl]
    exact mem_disc_self
  have bound (Y) (hy : Y ∈ shadowBox 1 m w 0 z X₀) : Price p (f Y) := by
    apply hp
    have h : High z (slope 1 Y - 0) := hy.2.2.1
    rwa [slope_one,sub_zero] at h
  have line (t) (ht : t ∈ delta) :
      X₀ + t • mon (-(b-z)) • (X-X₀) ∈ shadowBox 1 m w 0 z X₀ := by
    rw [d, smul_smul (mon _) (X 2), smul_smul, shift_normal, zero_add]
    refine ⟨mem_disc_self,mem_disc_self,?_,mem_disc_self⟩
    rw [slope_one,Function.update_self]
    rw [mem_disc, sub_zero]
    exact (High.mul_price (show High 0 t from ht) ((Price.mon _).mul hx)).mono (by linarith only)
  have expansion := (tf X₀).price_taylor_scaled base bound line (sub_pos.mpr lt) n
  convert expansion using 2
  apply Finset.sum_congr rfl
  intro i _
  rw [d, ((tf X₀).atZ base).iterZ_dir_const_smul, smul_comm]
  rfl

theorem approx_radialTaylor [ArcTheory] [GenericTheory] [IntegrationTheory] [Arcs A] [Cart A]
    {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    [SMul KC A] [PriceSMul KC A]
    (hw : 0 ≤ w) (tf : Tube 1 m w 0 z f)
    {l} (lf : Lifts f) (ff : Flo l f)
    {b} (lt : z < b) (p : ℝ) :
    ∃ n, ∀ X, Price b (X 2) → Price p (f X - radialTaylor n f X) := by
  obtain ⟨q,hq⟩ := exists_price_on_width z lf ff
  obtain ⟨n,hn⟩ := exists_nat_gt ((p-q)/(b-z))
  have hi := (div_lt_iff₀ (sub_pos.mpr lt)).mp hn
  exact ⟨n,fun X hx => (price_radialTaylor hw tf (fun Y hy => hq Y hy.price) lt n hx).mono
    (by linarith only [hi])⟩

end

section

variable [Zoom]

theorem section_shift_angle (x u k : K) :
    section4 x (u+2*K.pi*k) = section4 x u + shift4 0 0 k := by
  funext i
  rw [Pi.add_apply]
  fin_cases i
  · exact (add_zero _).symm
  · exact (add_zero _).symm
  · exact (add_zero _).symm
  · rfl

variable {A R : Type} {w z : ℝ} {g : K4 → A}

theorem periodic_slice (hs : Still g) (x) :
    Periodic (fun u => g (section4 x u)) :=
  fun u k hk => by dsimp only; rw [section_shift_angle]; exact hs _ _ _ k hk

theorem uniform_slice [Arcs A] [Reps A R] (hl : Lifts g)
    (hs : Shell w z g) (x) :
    UniformZ w (fun u => g (section4 x u)) where
  lifts := (liftsOn_section (.const _) .id).post hl
  hol u := (hs x u).comp ((Hol.const x).pair .id)
    fun _ hy => ⟨mem_disc_self,hy⟩

end

/-! ## The plume preserves wheels

A coefficient multiplier with a broad shell preserves the
drum: approximate on the core by polynomials in x via the
radial Taylor lemma. Thus all the coefficients in the
acceleration preserve it. The integration step is, entrywise,
two rolls along with radial multiplication.
-/

namespace Plume

variable [Zoom] [Request] [Design] [Forecast] {s : Stage} {i : Beat} {o : K}

local notation "CF" => (K4 → KC)

structure Member (s : Stage) (i : Beat) (P : CF → Prop) (f : CF) : Prop where
  belt : Belt s i f
  drum : P f

variable {f g : CF}

def byX (f : CF) : CF := fun X => X 2 • f X

theorem belt_byX [ArcTheory] [IntegrationTheory] [PlaneTheory]
    (hs : s.Valid) (hf : Belt s i f) : Belt s i (byX f) :=
  hf.still_smul (Reg.id.apply 2) (fun X _ _ _ _ => add_zero (X 2))
    fun _ => fine_iff.mpr ((Tube.coord (m := s.bandN) 2).cone (grid hs))

section

variable {P : CF → Prop} {w : ℝ} (d : Drum s o i w P)
include d

theorem zero : Member s i P 0 :=
  ⟨Belt.zero,d.zero⟩

theorem add (hf : Member s i P f) (hg : Member s i P g) :
    Member s i P (f+g) :=
  ⟨hf.belt.add hg.belt,d.add hf.belt hg.belt hf.drum hg.drum (hf.belt.add hg.belt)⟩

theorem sum (f : ℕ → CF) (hf : ∀ j, Member s i P (f j)) (n : ℕ) :
    Member s i P (fun X => ∑ j ∈ Finset.range n, f j X) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact zero d
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact add d ih (hf n)

theorem scalar (hf : Member s i P f) (c : KC) :
    Member s i P (c • f) :=
  ⟨hf.belt.const_smul _, d.angle (fun _ => c) (.const _) (fun _ _ _ => rfl)
    hf.belt hf.drum (hf.belt.const_smul c)⟩

theorem sub (hf : Member s i P f) (hg : Member s i P g) :
    Member s i P (f-g) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using add d hf (scalar d hg (-1))

theorem scalarK (hf : Member s i P f) (c : K) :
    Member s i P (c • f) := by
  simpa only [one_smul] using
    (show Member s i P (c • (1:KC) • f) from
      smul_assoc c (1:KC) f ▸ scalar d hf (c • (1:KC)))

variable [ArcTheory] [IntegrationTheory] [PlaneTheory] (hs : s.Valid)
include hs

theorem x (hf : Member s i P f) :
    Member s i P (byX f) :=
  ⟨belt_byX hs hf.belt, d.x hf.belt hf.drum (belt_byX hs hf.belt)⟩

theorem pow (hf : Member s i P f) (j : ℕ) :
    Member s i P (fun X => X 2 ^ j • f X) := by
  induction j with
  | zero => simpa only [pow_zero,one_smul]
  | succ j ih =>
    simp only [pow_succ', mul_smul]
    exact x d hs ih

theorem angle (hf : Member s i P f) (hw : w ≤ s.bandN)
    {a : K → KC} (ha : UniformZ w a) (pa : Periodic a) :
    Member s i P (fun X => a (X 3) * f X) := by
  have belt : Belt s i (fun X => a (X 3) • f X) :=
    hf.belt.still_smul
      ((show Reg a from ⟨_,ha⟩).pre_linear (LinearMap.proj 3 : K4 →ₗ[K] K))
      (fun _ _ _ k hk => pa _ k hk)
      (fun _ => fine_iff.mpr ((Tube.angle (m := s.bandN) (ha.mono' hw).hol).cone (grid hs)))
  exact ⟨belt,d.angle _ ha pa hf.belt hf.drum belt⟩

variable [ElemTheory]

theorem limit (h : Approach f (Member s i P)) : Member s i P f := by
  have hf := Belt.limit hs (h.mono (fun _ => Member.belt))
  refine ⟨hf, d.limit hf ?_⟩
  intro p
  obtain ⟨g,hg,e⟩ := h p
  exact ⟨_,hg.belt,hg.drum,e⟩

variable [TransferTheory] [FilterTheory]

theorem D (hf : Member s i P f) (j : Fin 4) :
    Member s i P (Cal.D j f) := by
  have h := hf.belt.D hs
  revert j
  apply Plane.byFour
  · rw [funext hf.belt.flo.D_Y]
    exact scalar d hf _
  · rw [funext hf.belt.flo.D_U]
    exact scalar d hf _
  · exact ⟨h _,d.D2 hf.belt hf.drum (h _)⟩
  · exact ⟨h _,d.D3 hf.belt hf.drum (h _)⟩

variable [GenericTheory]

theorem by_coeff (hf : Member s i P f) (w0 : 0 ≤ w) (hw : w ≤ s.bandN)
    {a : CF} (ha : J.Sleeve (w-shrink s) w a) :
    Member s i P (fun X => a X * f X) := by
  let z := w - shrink s
  have rd (j) : J.Sleeve z w (radialD j a) := by
    induction j with
    | zero => rw [radialD_zero]; exact ha
    | succ j ih => rw [radialD_succ]; exact ih.D 2
  have term j : Member s i P (fun X => radialD j a (update X 2 0) * f X) := by
    have high := angle d hs hf hw (uniform_slice (rd j).lifts (rd j).hol 0)
      (periodic_slice (rd j).still 0)
    have eq (X : K4) : radialD j a (update X 2 0) = radialD j a (section4 0 (X 3)) :=
      ((rd j).still.section_eq (update X 2 0)).symm
    simpa only [eq]
  have stage (n) : Member s i P (fun X => radialTaylor n a X * f X) := by
    simp only [radialTaylor, Finset.sum_mul, smul_mul_assoc]
    exact sum d _ (fun j => pow d hs (scalarK d (term j) _) _) n
  obtain ⟨p,pf⟩ := hf.belt.exists_price
  refine limit d hs fun q => ?_
  have lt : z < -s.bandR :=
    lt_of_le_of_lt (sub_le_sub_right hw _) (by xpay s.weight_pos [])
  have ta : Tube 1 w w 0 z a :=
    (cone_one.mpr (ha.hol 0)).tube_still (Grid.one w0) ha.still
  obtain ⟨n,hn⟩ := approx_radialTaylor w0 ta ha.lifts ha.still.flo lt (q-p)
  refine ⟨_,stage n,fun X => ?_⟩
  change Price _ (radialTaylor n a X * f X - a X * f X)
  rw [← sub_mul]
  by_cases hx : f X = 0
  · rw [hx,mul_zero]; exact .zero
  exact ((hn X (hf.belt.support hx)).sub_symm.mul (pf X)).mono (by simp)

theorem rides [ProfileTheory] {G} (g : Calm s G) (hw : w ≤ s.bandN) (h : Thin s G w) :
    Ride (pen s G) (Member s i P) where
  zero := zero d
  add := add d
  scalar c _ hf := scalar d hf c
  base j _ hf := by_coeff d hs hf h.nonneg hw ((coat_pen g h).field.base.apply j)
  mu_inv hf := by_coeff d hs hf h.nonneg hw (coat_pen g h).field.mu_inv
  D j _ hf := D d hs hf j

end

section

variable (v : (plumeTrail s o).Valid)
variable [ArcTheory] [IntegrationTheory] [TransferTheory] [FilterTheory]
include v

theorem roll_seam (hf : Belt s i f) (X) :
    roll s o f X = shadeEdge o (lane s X) • stitch s.ξ (plumeTrail s o).r f X := by
  refine congrArg (_ • ·) ((late v hf).rebase hf.reg v.grid v.far X ?_)
  rw [← plume_len (o := o)]
  exact v.far

theorem roll_core (hf : Belt s i f) :
    Function.support (roll s o f) ⊆ core s := by
  intro X hx
  change roll s o f X ≠ 0 at hx
  rw [roll_seam v hf] at hx
  exact inside v (fun e => hx (by rw [e,zero_smul]))
    (fun far => hx (by rw [(late v hf).stitch_late v.grid v.far far,smul_zero]))

theorem roll_eq (hf : Belt s i f) (X) :
    roll s o f X =
      (plumeTrail s o).u (lane s X) • stitch s.ξ (plumeTrail s o).r f X := by
  change _ = (bow _ _ * shadeEdge o _) • _
  rw [mul_smul, ← roll_seam v hf]
  by_cases h : roll s o f X = 0
  · rw [h,smul_zero]
  have px : Price (plumeTrail s o).p (lane s X) :=
    v.grid.price_slope_iff.mpr (roll_core v hf h)
  rw [bow_one (px.high v.input), one_smul]

variable [ProfileTheory] [ElemTheory] [PlaneTheory] {G : Rest}

theorem belt_roll (g : Calm s G) (hi : Tick s i) (hf : Belt s i f) :
    Belt s i (roll s o f) := by
  let T := plumeTrail s o
  let k := stitch s.ξ T.r f
  let χ := T.dial.χ T.u
  have e : roll s o f = fun X => χ X • k X := funext (roll_eq v hf)
  have b := v.launch g hi
  refine Belt.of_fine v.stage ?_ (roll_core v hf) ?_ ?_ <;> rw [e]
  · exact b.reg_χ.lifts.smul (lifts_stitch v.grid.uniform.lifts T.r hf.reg.lifts)
  · have fk : Flo (lab s i) k := stitch_flo v.grid T.r hf.flo
    have st : Still χ := b.still_χ
    intro X y u j hj
    change χ _ • k _ = _
    rw [st _ _ _ _ hj,fk _ _ _ _ hj,smul_comm]
  · intro t
    have wf := hf.tube v.stage hi
    have wk := (wf t).stitch_any v.grid hf.reg.lifts wf T.r
    exact fine_iff.mpr ((((b.tube_χ t).mono le_rfl le_rfl v.z).smul wk).cone v.grid)

variable {P : CF → Prop} {w : ℝ} (d : Drum s o i w P)
include d

theorem rolled (g : Calm s G) (hi : Tick s i) (hf : Member s i P f) :
    Member s i P (roll s o f) :=
  let br := belt_roll v g hi hf.belt
  ⟨br,d.roll hf.belt hf.drum br⟩

theorem double_roll (g : Calm s G) (hi : Tick s i) (hf : Member s i P f) :
    let T := plumeTrail s o
    Member s i P (fun X =>
      T.u (lane s X) • stitch s.ξ T.r (stitch s.ξ T.r f) X) := by
  intro T
  have hxf := x d v.stage hf
  convert sub d (x d v.stage (rolled v d g hi hf)) (rolled v d g hi hxf) using 1
  funext X
  rw [stitch_twice hf.belt.reg v.grid,smul_sub, smul_comm,Pi.sub_apply,
    byX, roll_eq v hf.belt,roll_eq v hxf.belt]
  rfl

theorem response (g : Calm s G) (hi : Tick s i)
    {q} (hq : Entrywise (Member s i P) q) :
    let T := plumeTrail s o
    Entrywise (Member s i P) (T.dial.response T.u 0 q) := by
  intro T j k
  convert double_roll v d g hi (hq j k) using 1
  funext X
  rw [Dial.response,zero_add,Dial.crop_apply,Dial.double_eq,
    Matrix.smul_apply]
  simp_rw [stitch_entry]
  rfl

end

variable [ProfileTheory] [Surface] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
variable [GenericTheory] [IntegrationTheory]
variable [PlaneTheory]

theorem plume_spec (hs : s.Valid) (ho : Sign o) :
    PlumeSpec s o (plumeTrail s o).solve := by
  have v := valid hs ho
  refine ⟨tools v, fun g hf => output v g hf, ?_⟩
  intro G i f g hf w hw thin P d pf
  have inf₀ : Entrywise (Member s i P) f :=
    fun j k => ⟨hf.entry j k,pf j k⟩
  suffices Entrywise (Member s i P) ((plumeTrail s o).solve G i f) from
    fun j k => (this j k).drum
  refine (v.launch g hf.tick).transfer (v.pack g (cargo hf)) .zero _
    (fun _ _ => zero d) ?_
    (fun _ hh h => (rides d hs g hw thin).accelerate (good_pen g).valid inf₀ h hh.reg)
    (fun _ _ => response v d g hf.tick)
  intro r _ hr q _ hq j k
  refine limit d hs fun p => ?_
  obtain ⟨n,hn⟩ := (hq p).exists
  exact ⟨_,hr n j k,fun X => (hn X).entry j k⟩

end Plume

variable [ProfileTheory] [Surface] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
variable [GenericTheory] [IntegrationTheory]
variable [PlaneTheory]

theorem brief : Brief where
  plume_spec hs ho :=
    Classical.epsilon_spec ⟨_, Plume.plume_spec hs ho⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Soft.Cauchy.brief

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Cauchy
