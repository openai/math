module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Exact.Rays
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Caustic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigNRoundProof

/-!
# Passage between the chambers

* Integration in E. A transverse ray reaches prescribed walls
  in finite time. This works even starting at the double root.
* Tools to splice through the overlap, tracking levels, angles,
  energy and angular momentum in physical coordinates.
* Central rays through walls in the E chamber: exact angular
  formula for all intermediate endpoints; lens condition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Exact

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

section
open scoped DecArith

open _root_.Set _root_.Filter Bichar Geometry Cyl
open Real (exp)
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {s t : ℝ} {e : Phase}

def slopeR (g : Met) (s : ℝ) (e : Phase) :=
  dir e.1 ⬝ᵥ sp (vec g s e)

/-! ## Reaching prescribed radius

An open stationary shell. The radial derivative of all rays is nonzero
at all radii from start to target except possibly at the starting radius,
where we require the particular ray to have nonzero radial derivative.
Then this ray reaches the target in finite time. Maximize progress in the
closure of attainable projective phases; if we're short, any such limit
point can be improved, by a local step.
-/

section
variable {g : Met} {A : Set ℝ} {a : ℝ}

private lemma critical (ho : IsOpen A) (he : (s, e) ∈ domain g)
    (hne : e.1 ≠ 0) (ha : rad e.1 ∈ A) (σ : ℝ) (hn : σ ≠ 0)
    (h : ∀ t, Through g (belt A) s e t → σ * rad (ray g s e t).1 ≤ σ * rad e.1) :
    slopeR g s e = 0 := by
  have ht := through_refl he (belt_tx.mpr ha)
  have hl : IsLocalMax (fun t => σ * rad (ray g s e t).1) s := by
    filter_upwards [through_near (open_belt ho) ht] with t ht
    simpa using h t ht
  have hd := rad_deriv ht.lives (by simpa)
  rw [ray_self] at hd
  exact (mul_eq_zero.mp (hl.hasDerivAt_eq_zero (hd.const_mul σ))).resolve_left hn

lemma advance {b : ℝ} (ho : IsOpen A) (hb : A ⊆ Ioc 0 b) (hg : SteadyMetric g)
    (hr : ∀ z ∈ belt A, Regular g z)
    (he : e.2 ≠ 0) (hs : uIcc (rad e.1) a ⊆ A) (hd : slopeR g s e ≠ 0)
    (hreg : ∀ x : Phase, (0, x) ∈ domain g → rad x.1 ∈ uIcc (rad e.1) a → rad e.1 ≠ rad x.1 →
      slopeR g 0 x ≠ 0) :
    ∃ t, Through g (belt A) s e t ∧ rad (ray g s e t).1 = a := by
  have ha := hs left_mem_uIcc
  have hdom : (s, e) ∈ domain g := ⟨hr _ (belt_tx.mpr ha), he⟩
  have start := through_refl hdom (belt_tx.mpr ha)
  by_contra! bad
  let D := {z : Phase | ∃ t, Through g (belt A) s e t ∧ pRay g s e t = z}
  let K := {x : V 3 | rad x ≤ b} ×ˢ {x : V 3 | rad x = 1}
  have ck : IsCompact K := (isCompact_rad_le _).prod (isCompact_rad_eq _)
  have sub : closure D ⊆ K := by
    refine closure_minimal ?_ ck.isClosed
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨(hb (belt_tx.mp ht.finish)).2, ht.lives.rad_pRay⟩
  obtain ⟨σ, hσ⟩ : ∃ σ:ℝ, (σ = 1 ∧ rad e.1 ≤ a) ∨ (σ = -1 ∧ a ≤ rad e.1) :=
    (le_total (rad e.1) a).elim (fun h => ⟨1, .inl ⟨rfl, h⟩⟩) fun h => ⟨_, .inr ⟨rfl, h⟩⟩
  have ne : σ ≠ 0 := by rcases hσ with ⟨rfl, _⟩|⟨rfl, _⟩ <;> simp
  let f (x : Phase) := σ * rad x.1
  have cf : Continuous f := continuous_const.mul (continuous_rad.comp continuous_fst)
  obtain ⟨x, hx, hm⟩ := (ck.of_isClosed_subset isClosed_closure sub).exists_isMaxOn
    ⟨_, subset_closure (show pRay g s e s ∈ D from ⟨_, start, rfl⟩)⟩ cf.continuousOn
  have high (t) (ht : Through g (belt A) s e t) : σ * rad (ray g s e t).1 ≤ f x :=
    hm (a := pRay g s e t) (subset_closure (show pRay g s e t ∈ D from ⟨_, ht, rfl⟩))
  have hab : σ * rad e.1 < σ * rad x.1 :=
    lt_of_not_ge fun h => hd (critical ho hdom (rad_pos_iff.mp (hb ha).1) ha σ ne
      (fun t ht => (high t ht).trans h))
  have hi : σ * rad x.1 ≤ σ * a := by
    refine closure_minimal (t := {z | f z ≤ σ*a}) ?_ (isClosed_le cf continuous_const) hx
    rintro _ ⟨t, ht, rfl⟩
    change σ * rad (ray g s e t).1 ≤ _
    by_contra! h
    have c : ContinuousOn (fun u => rad (ray g s e u).1) (uIcc s t) :=
      fun _ hu => (continuous_rad.continuousAt.comp
        (ht.lives.sub hu).deriv.continuousAt.fst).continuousWithinAt
    have mem : a ∈ uIcc (rad (ray g s e s).1) (rad (ray g s e t).1) := by
      rw [ray_self]
      rcases hσ with ⟨rfl, g⟩|⟨rfl, g⟩
      · exact mem_uIcc_of_le g (by rarith [h])
      · rw [uIcc_comm]
        exact mem_uIcc_of_le (by rarith [h]) g
    obtain ⟨u, hu, eq⟩ := intermediate_value_uIcc c mem
    exact bad u (ht.sub hu) eq
  have mem : rad x.1 ∈ uIcc (rad e.1) a := by
    rcases hσ with ⟨rfl, _⟩|⟨rfl, _⟩
    · exact mem_uIcc_of_le (by rarith [hab]) (by rarith [hi])
    · rw [uIcc_comm]
      exact mem_uIcc_of_le (by rarith [hi]) (by rarith [hab])
  have dz : (0, x) ∈ domain g :=
    ⟨hr _ (belt_tx.mpr (hs mem)), rad_pos_iff.mp (by rw [show rad x.2 = _ from (sub hx).2]; simp)⟩
  refine hreg x dz mem (ne_of_apply_ne (σ * ·) hab.ne)
    (critical ho dz (rad_pos_iff.mp (hb (hs mem)).1) (hs mem) σ ne ?_)
  intro u hu
  by_contra! h
  have ct : ContinuousAt (fun y => f (ray g 0 y u)) x :=
    cf.continuousAt.comp ((hu.lives.cd1.continuousAt.comp
      (f := fun y => (0, y, u)) (continuousAt_const.prodMk
        (continuousAt_id.prodMk continuousAt_const))) :)
  have ev : ∀ᶠ y in 𝓝 x, Through g (belt A) 0 y u :=
    (continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)).eventually
      (hu.eventually (open_belt ho))
  obtain ⟨_, ⟨t, ht, rfl⟩, h1, h2⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually
    (ev.and (ct.eventually (lt_mem_nhds (show f x < _ from h))))).exists
  rw [pRay, through_normed] at h1
  change f x < f (ray g 0 (pRay g s e t) u) at h2
  rw [pRay, normed, ray_rescale (inv_pos.mpr (rad_pos_iff.mpr ht.lives.finish.2))] at h2
  have subu : Through g (belt A) t (ray g s e t) (u+t) := by
    have ha : Through (Bichar.shift t g) (belt A) 0 (ray g s e t) u := by rw [hg]; exact h1
    simpa only [zero_add] using
      (through_shift (W := belt A) t (by simp [belt, sp_add])).mp ha
  have eq := ray_shift t g 0 (ray g s e t) u
  rw [hg, zero_add, ht.lives.comp (ht.trans subu).lives] at eq
  rw [eq] at h2
  exact h2.not_ge (high _ (ht.trans subu))

end

lemma slope_pos {g : Met} (he : (s, e) ∈ domain g) (hne : e.1 ≠ 0)
    (h : (Cone.ofSlice (g (tx s e.1))).temporal (tx 0 e.1)) :
    0 < slopeR g s e := by
  have hv := h (vec g s e) (tang_causal he.1.sliced he.2)
    (fun he => one_ne_zero (congrFun he 0))
  rw [dotProduct_comm, Bichar.dot_tx, mul_zero, zero_add, dotProduct_comm] at hv
  rw [slopeR, dir, smul_dotProduct]
  exact mul_pos (inv_pos.mpr (rad_pos_iff.mpr hne)) hv

variable {S : Stage} {n : ℕ} {rho gap : ℝ} {x j : V 3} {a u : ℝ}

abbrev Pass (S : Stage) (b : ℝ) := Through (ge S.g) (belt (Ioo 0.112 b))
abbrev tail (S : Stage) := ray (ge S.g)

abbrev beltE := Ioo (0.112:ℝ) 0.2

lemma enpos {r} (h : r ∈ beltE) : 0 < r := lt_trans (by norm_num) h.1

lemma enz (h : rad x ∈ beltE) : x ≠ 0 := rad_pos_iff.mp (enpos h)

lemma enwide {r} (h : r ∈ beltE) : r ∈ Ioo 0.112 0.3 :=
  ⟨h.1, h.2.trans (by norm_num)⟩

structure March (S : Stage) (s : ℝ) (e : Phase) (t : ℝ) : Prop where
  pass : Pass S 0.2 s e t
  rising : ∀ u ∈ uIcc s t, 0 < slopeR (ge S.g) u (tail S s e u)

namespace March

variable (m : March S s e t)
include m

lemma runs : Pass S 0.3 s e t := m.pass.mono (fun _ => enwide)

lemma start : rad e.1 ∈ beltE := belt_tx.mp m.pass.start

lemma here : rad (tail S s e t).1 ∈ beltE := belt_tx.mp m.pass.finish

lemma sub (hu : u ∈ uIcc s t) : March S s e u :=
  ⟨m.pass.sub hu, fun v hv => m.rising v (uIcc_subset_uIcc_left hu hv)⟩

lemma slope : 0 < deriv (fun t => rad (tail S s e t).1) t := by
  rw [(rad_deriv m.pass.lives (enz m.here)).deriv]
  exact m.rising t right_mem_uIcc

lemma mono : StrictMonoOn (fun t => rad (tail S s e t).1) (uIcc s t) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ hu => (continuous_rad.continuousAt.comp
      (m.pass.lives.sub hu).deriv.continuousAt.fst).continuousWithinAt)
    (fun _ hu => (m.sub (interior_subset hu)).slope)

lemma order : rad e.1 < rad (tail S s e t).1 ↔ s < t := by
  simpa [tail] using m.mono.lt_iff_lt left_mem_uIcc right_mem_uIcc

lemma order' : rad (tail S s e t).1 < rad e.1 ↔ t < s := by
  simpa [tail] using m.mono.lt_iff_lt right_mem_uIcc left_mem_uIcc

lemma range (hu : u ∈ uIcc s t) :
    rad (tail S s e u).1 ∈ uIcc (rad e.1) (rad (tail S s e t).1) := by
  simpa [tail] using m.mono.monotoneOn.mapsTo_uIcc hu

end March

namespace Light

variable (H : Light rho gap S n)
include H

lemma high (h : rad x ∈ beltE) : S.c < y S x :=
  (H.radius_lt (enpos h)).mp (H.radius_c.trans_lt (lt_trans (by norm_num) h.1))

lemma y_high (h : rad x ∈ beltE) : y S x ∈ Icc (-7) (top S) :=
  ⟨(H.c_lower.trans (H.high h)).le, H.height_mono.monotoneOn
    (enpos h) (show (0:ℝ)<0.2 by norm_num) h.2.le⟩

private lemma dh {r} (h : r ∈ beltE) : deriv S.e.height r < 0 := by
  have hr := H.sound_e.radius_height (enpos h)
  have hy := H.tv_e ((le_trans (by norm_num : (0.111:ℝ)≤0.112) h.1.le).trans hr.ge)
  have d := (H.ok_e hy).deriv_mul
  rw [hr] at d
  by_contra! he
  rarith [d, mul_nonpos_of_nonneg_of_nonpos he (H.dradius_e_neg hy).le]

lemma litE (he : (s, e) ∈ domain (ge S.g)) (hr : rad e.1 ∈ beltE) :
    (west S).Lit (ge S.g) s e :=
  ⟨(chamber_e H.toValid).fits (enwide hr) (enz hr), he⟩

lemma rootE (hx : rad x = 0.17) : (west S).Q x = 0 := by
  change S.qE (S.e.height (rad x)) = 0
  rw [hx, H.height_zero, H.qE_zero, H.double_eq]

private lemma rising (he : (s, e) ∈ domain (ge S.g)) (hr : rad e.1 ∈ beltE)
    (hp : rad e.1 = 0.17 → 0 < energy (ge S.g) s e) :
    0 < slopeR (ge S.g) s e := by
  by_cases hx : rad e.1 = 0.17
  · have h := H.litE he hr
    have hk := mul_pos h.positive (hp hx)
    rw [h.time, H.rootE hx, mul_zero, zero_mul, sub_zero] at hk
    change 0 < -1 * (deriv S.e.height _ * slopeR _ _ _) at hk
    rw [← mul_assoc] at hk
    exact (mul_pos_iff_of_pos_left (by rarith [H.dh hr])).mp hk
  · exact slope_pos he (enz hr) (H.temporal_e_double (u := tx s e.1) H.double_eq
      ⟨le_trans (by norm_num) hr.1.le, hr.2.le.trans (by norm_num)⟩ hx)

private lemma reach {b : ℝ} (hb : b ≤ 0.2)
    (hr : rad e.1 ∈ Ioo 0.112 b) (he : e.2 ≠ 0)
    (hp : 0.17 < b → rad e.1 = 0.17 ∧ 0 < energy (ge S.g) s e)
    (ha : a ∈ Ioo 0.112 b) :
    ∃ t, March S s e t ∧ rad (tail S s e t).1 = a := by
  have c := chamber_e H.toValid
  have sub : Ioo 0.112 b ⊆ beltE := Ioo_subset_Ioo_right hb
  have he' : (s, e) ∈ domain (ge S.g) :=
    ⟨c.regular (enwide (sub hr)), he⟩
  have hs : uIcc (rad e.1) a ⊆ Ioo 0.112 b :=
    ordConnected_Ioo.uIcc_subset hr ha
  obtain ⟨t, ht, ht'⟩ := advance (b := b) isOpen_Ioo (fun _ h => ⟨enpos (sub h), h.2.le⟩)
    c.steady (fun _ h => c.regular (enwide (sub h))) he hs
    (H.rising he' (sub hr) (fun h => (hp (h ▸ hr.2)).2)).ne'
    (fun x hz hx hn => (H.rising hz (sub (hs hx)) (fun h => False.elim
      (hn ((hp (h ▸ (hs hx).2)).1.trans h.symm)))).ne')
  refine ⟨t, ⟨ht.mono (fun _ h => sub h), fun u hu => ?_⟩, ht'⟩
  have hru := belt_tx.mp (ht.mem u hu)
  have h := ht.lives.sub hu
  exact H.rising h.finish (sub hru) (fun hx =>
    (hp (hx ▸ hru.2)).2.trans_eq (energy_const c.steady h).symm)

lemma reach_first (hr : rad e.1 ∈ Ioo 0.112 0.17) (he : e.2 ≠ 0)
    (ha : a ∈ Ioo 0.112 0.17) :
    ∃ t, March S s e t ∧ rad (tail S s e t).1 = a :=
  H.reach (by norm_num) hr he (fun h => (lt_irrefl _ h).elim) ha

lemma reach_pin (hr : rad e.1 = 0.17) (he : e.2 ≠ 0) (hp : 0 < energy (ge S.g) s e)
    (ha : a ∈ beltE) :
    ∃ t, March S s e t ∧ rad (tail S s e t).1 = a :=
  H.reach le_rfl (by rw [hr]; constructor <;> norm_num) he (fun _ => ⟨hr, hp⟩) ha

lemma mark_e (m : March S s e t) (hf : Flux (ge S.g) s e j) :
    mark S 1 j (tail S s e t).1 = mark S 1 j e.1 := by
  rw [const_uIcc (f := fun t => mark S 1 j (tail S s e t).1) (s := s) ?_, tail, ray_self]
  intro u hu
  have r := m.sub hu
  have h := H.litE r.pass.lives.finish r.here
  have d := h.speed_deriv r.pass.lives
  have d' : HasDerivAt (fun u => y S (tail S s e u).1)
      (-(west S).speed (ge S.g) u (tail S s e u)) u := by
    refine (d.const_sub S.Y).congr_of_eventuallyEq (.of_forall fun u => ?_)
    change y S _ = S.Y - (S.Y - y S _)
    rw [sub_sub_cancel]
  have neg : (west S).speed (ge S.g) u (tail S s e u) < 0 :=
    mul_neg_of_neg_of_pos (H.dh r.here) (m.rising u hu)
  exact h.ink_deriv r.pass.lives (hf.through (chamber_e H.toValid) r.runs)
    H.range (H.y_high r.here) (profile_e (H.high r.here)) d'
    (by rw [abs_of_neg neg, one_mul])

end Light

/-! ## Streams in physical coordinates -/

def position (q : ℝ) (x : V 3) := sp (toI (tx q x))

def here (q : ℝ) (e : Phase) := position q e.1

def level (q : ℝ) (e : Phase) := rad (here q e)

lemma dir_here (h : tx s e.1 ∈ domI) : dir e.1 = dir (here s e) := by
  have hp := sp_ofI (toI (tx s e.1))
  rw [ofI_toI h, sp_tx] at hp
  conv_lhs => rw [hp, dir_smul (Real.exp_pos _)]
  rfl

abbrev physical (S : Stage) := ray (met S.g)

/-- A segment in physical coordinates throughout which a given
control holds. Designed for chaining. -/
structure Stream (S : Stage) (P : ℝ → Phase → Prop) (b s : ℝ) (e : Phase) (t : ℝ) : Prop where
  lives : Lives (met S.g) s e t
  all (u : ℝ) : u ∈ uIcc s t → tx u (physical S s e u).1 ∈ domI ∧
    level u (physical S s e u) ≤ b ∧ P u (physical S s e u)

variable {P : ℝ → Phase → Prop} {b : ℝ}

lemma Stream.trans (h : Stream S P b s e t)
    (g : Stream S P b t (physical S s e t) u) : Stream S P b s e u := by
  have l := h.lives.trans g.lives
  refine ⟨l, fun v hv => ?_⟩
  rcases uIcc_subset_uIcc_union_uIcc (b := t) hv with hv'|hv'
  · exact h.all v hv'
  have hh := g.all v hv'
  unfold physical at *
  rwa [h.lives.comp (l.sub hv)] at hh

lemma Stream.sub (h : Stream S P b s e t) (hu : u ∈ uIcc s t) :
    Stream S P b s e u :=
  ⟨h.lives.sub hu, fun v hv => h.all v (uIcc_subset_uIcc_left hu hv)⟩

lemma cap_cut (hb : 0.14 ≤ b) : World.radiusAt (1/2) ≤ b :=
  (World.radiusAt_strictMono.monotone (by norm_num)).trans (radiusAt_upper.le.trans hb)

lemma lat_eq (hb : 0.14 ≤ b) (hz : tx s e.1 ∈ domI) :
    lat (tx s e.1) = cut b ↔ level s e = b := by
  conv_lhs => rw [← ofI_toI hz]
  rw [le_antisymm_iff, lat_ofI_le (cap_cut hb), le_lat_ofI (cap_cut hb), ← le_antisymm_iff]
  rfl

lemma Stream.through (h : Stream S P b s e t) (ha : 0.14 ≤ a) (hb : b ≤ a) :
    Through (met S.g) (Sector.stage a) s e t := by
  refine ⟨h.lives, fun u hu => ?_⟩
  obtain ⟨hx, hr, _⟩ := h.all u hu
  refine ⟨domI_subset_X hx, ?_⟩
  have cut := (lat_ofI_le (u := toI (tx u (physical S s e u).1)) (cap_cut ha)).mpr (hr.trans hb)
  rwa [ofI_toI hx] at cut

def region (b : ℝ) := domI ∩ {z | rad (sp (toI z)) < b}

lemma stage_region (ha : 0.14 ≤ a) (hb : a < b) : Sector.stage a ⊆ region b := by
  intro z hz
  have hx := mem_domI_of_lat hz.1 (hz.2.trans_lt (cut_lt_one (by darith [ha])))
  exact ⟨hx, ((lat_ofI_le (cap_cut ha)).mp (by rw [ofI_toI hx]; exact hz.2)).trans_lt hb⟩

lemma region_open (b : ℝ) : IsOpen (region b) :=
  isOpen_iff_mem_nhds.mpr fun _ hz =>
    inter_mem (isOpen_domI.mem_nhds hz.1)
      ((continuous_rad.continuousAt.comp (continuous_sp.continuousAt.comp
        (contDiffAt_toI hz.1).continuousAt)) (Iio_mem_nhds hz.2))

def Front (S : Stage) (P : ℝ → Phase → Prop) (b s : ℝ) (e : Phase) :=
  ∃ t, Stream S P b s e t ∧ s < t ∧ level t (physical S s e t) = b

lemma Front.exit (h : Front S P b s e) (hb : 0.14 ≤ b) : Sector.Exit S.g b s e :=
  let ⟨t, ht, lt, hr⟩ := h
  ⟨t, lt, ht.through hb le_rfl, (lat_eq hb (ht.all _ right_mem_uIcc).1).mpr hr⟩

lemma Front.control (h : Front S P b s e) (hst : s ≤ t)
    (ht : Through (met S.g) (region b) s e t) : P t (physical S s e t) := by
  obtain ⟨v, hv, lt, hr⟩ := h
  refine (hv.all t (mem_uIcc_of_le hst (le_of_not_gt fun g => ?_))).2.2
  exact hr.not_lt (ht.mem v (mem_uIcc_of_le lt.le g.le)).2

lemma diff_pos (hz : tx s x ∈ domI) : DifferentiableAt ℝ (position s) x :=
  (((contDiffAt_toI hz).differentiableAt (by simp)).comp x
    ((differentiableAt_const s).tx differentiableAt_id)).sp

/-! ## Chart change -/

structure Represents (C : Change) (g : Met) (s : ℝ) (e : Phase) (q : ℝ) (d : Phase) : Prop where
  time : C.time (tx s e.1) = q
  phase : C.phase g s e = d

variable {C : Change} {g : Met} {q : ℝ} {d : Phase}

lemma Represents.eq (h : Represents C g s e q d) :
    C.f (tx s e.1) = tx q d.1 := by rw [← h.time, ← h.phase]; exact (tx_sp _).symm

lemma Represents.push (h : Represents C g s e q d) :
    C.push g (tx s e.1) e.2 = d.2 := congrArg Prod.snd h.phase

/-- Carry a through segment in chamber coordinates to physical coordinates,
with control throughout if every represented point satisfies that control. -/
lemma Represents.stream [ChangeAPI] (h : Represents C g s e q d)
    (hs : C.σ = 1) {U} (ha : ∀ z ∈ U, C.At g (met S.g) z) (ht : Through g U s e t)
    (hp : ∀ u ∈ uIcc s t, ∀ r e', Represents C g u (ray g s e u) r e' →
      tx r e'.1 ∈ domI ∧ level r e' ≤ b ∧ P r e') :
    ∃ r, Represents C g t (ray g s e t) r (physical S q d r) ∧
      Stream S P b q d r ∧ (s < t → q < r) ∧ (t < s → r < q) := by
  let f u := C.time (tx u (ray g s e u).1)
  have e0 : f s = q := by rw [← h.time]; simp [f]
  have mono := ht.strictMono_time ha
  simp only [hs, one_mul] at mono
  change StrictMonoOn f _ at mono
  have rep (u) (hu : u ∈ uIcc s t) :
      Represents C g u (ray g s e u) (f u) (physical S q d (f u)) := by
    rw [← h.time, ← h.phase]
    exact ⟨rfl, ((ht.sub hu).ray_map ha).symm⟩
  refine ⟨f t, rep t right_mem_uIcc, ⟨?_, ?_⟩,
    e0 ▸ mono left_mem_uIcc right_mem_uIcc,
    e0 ▸ mono right_mem_uIcc left_mem_uIcc⟩
  · rw [← h.time, ← h.phase]
    exact (ht.map ha).lives
  · have ct : ContinuousOn f (uIcc s t) := by
      intro u hu
      exact ((continuous_apply _).continuousAt.comp
        ((ha _ (ht.mem u hu)).cd.continuousAt.comp (f := fun x => tx x (ray g s e x).1)
          (continuousAt_id.tx (ht.lives.sub hu).deriv.continuousAt.fst))).continuousWithinAt
    intro r hr
    rw [← e0] at hr
    obtain ⟨u, hu, rfl⟩ := intermediate_value_uIcc ct hr
    exact hp u hu _ _ (rep u hu)

abbrev EI (S : Stage) := Represents (atlas .i) (gi S.g)
abbrev EE (S : Stage) := Represents (atlas .e) (ge S.g)

def value (S : Stage) (q : ℝ) (d : Phase) := cov (met S.g) q d ⬝ᵥ tx q d.1

namespace Represents

lemma i_dom (h : EI S s e q d) : tx q d.1 ∈ domI := h.eq ▸ ofI_mem _
lemma e_dom (h : EE S s e q d) : tx q d.1 ∈ domI := h.eq ▸ ofE_mem _

lemma i_here (h : EI S s e q d) : here q d = e.1 := by
  rw [here, position, ← h.eq, show (atlas .i).f = ofI from rfl, toI_ofI, sp_tx]

lemma e_here (h : EE S s e q d) : here q d = e.1 := by
  rw [here, position, ← h.eq, show (atlas .e).f = ofE from rfl, ofE, toI_ofI, World.sp_switch, sp_tx]

lemma i_level (h : EI S s e q d) : level q d = rad e.1 := congrArg rad h.i_here
lemma e_level (h : EE S s e q d) : level q d = rad e.1 := congrArg rad h.e_here

abbrev Inner (x : V 3) := rad x ≤ 0.117

lemma clock (h : EI S s e q d) (hr : Inner e.1) : q = qTime s :=
  h.time.symm.trans (inside_time (inside_117 (x := tx s e.1) hr))

lemma pair [ChangeAPI] (h : Represents C g s e q d)
    (hs : C.σ = 1) (ha : C.At g (met S.g) (tx s e.1)) (v : V 4) :
    cov g s e ⬝ᵥ v = cov (met S.g) q d ⬝ᵥ (C.jac (tx s e.1) *ᵥ v) := by
  rw [cov, change_dot ha, hs, one_mul, h.push, h.eq]
  rfl

lemma freq [ChangeAPI] {c : Ch} (h : Represents (atlas c) g s e q d)
    (ha : (atlas c).At g (met S.g) (tx s e.1)) :
    energy g s e = c.sgn * value S q d := by
  have hh := h.pair rfl ha (tx 1 0)
  have hj : (atlas c).jac (tx s e.1) *ᵥ tx 1 0 = c.sgn • tx q d.1 := by
    rw [← h.eq]
    exact (jac_place_time _ _ _).trans (by rw [mul_one]; rfl)
  rwa [Bichar.dot_tx, dotProduct_zero, add_zero, mul_one, hj, dotProduct_smul] at hh

end Represents

local infixl:74 " ×₃ " => crossProduct

private lemma dot_spin (g : Met) (t : ℝ) (e : Phase) (v : V 3) :
    cov g t e ⬝ᵥ tx 0 (v ×₃ e.1) = -(v ⬝ᵥ J e) := by
  rw [J, dotProduct_neg, neg_neg, cov, Bichar.dot_tx, mul_zero, zero_add, sp_wav,
    triple_product_permutation]

private lemma jac_spin {x : V 3} (s : ℝ) (hx : rad x ∈ beltE) (v : V 3) :
    jacmat ofE (tx s x) *ᵥ tx 0 (v ×₃ x) = tx 0 (v ×₃ sp (ofE (tx s x))) := by
  rw [jacmat_mulVec]
  have d : HasDerivAt (fun t : ℝ => tx s (spin (t • v) x)) (tx 0 (v ×₃ x)) 0 := by
    have h := spin_orbit 0 v x
    rw [zero_smul, spin_zero] at h
    exact (hasDerivAt_const _ _).tx h
  refine (((contDiff_ofE.differentiable (by simp) (tx s x)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 d (by rw [zero_smul, spin_zero]))).unique ?_
  have form (y) (hy : rad y = rad x) :
      ofE (tx s y) = exp (-(rI x - s)) • tx (qI (rI x)) y := by
    have h : 1/32 ≤ rad y := hy.symm ▸ le_trans (by norm_num) hx.1.le
    rw [ofE, World.switch_tx, ofI, tx_zero, sp_tx, radClock_eq h, rI, hy]
    rfl
  simp only [Function.comp_def, form _ (rad_spin _ _)]
  refine (((hasDerivAt_const _ (qI (rI x))).tx (spin_orbit 0 v x)).const_smul (exp (-(rI x - s)))).congr_deriv ?_
  rw [form _ rfl, sp_smul, sp_tx, map_smul, ← tx_smul, mul_zero, zero_smul, spin_zero]

/-- Normalized angular momentum `j` and similarity frequency `w`. -/
structure Coin (S : Stage) (j : V 3) (w q : ℝ) (d : Phase) : Prop where
  value_eq : value S q d = w
  impulse : J d = |w| • j

structure Wage (M : Met) (j : V 3) (w s : ℝ) (e : Phase) : Prop where
  value_eq : energy M s e = w
  impulse : J e = |w| • j

variable {w : ℝ}

lemma Wage.flux (h : Wage g j w s e) (hw : w ≠ 0) (hj : Safe j) :
    Flux g s e j :=
  ⟨h.value_eq.trans_ne hw, by rw [h.value_eq, h.impulse], hj⟩

lemma Wage.through (h : Wage g j w s e)
    {p : Polar} {A} (c : p.Chamber g A) (ht : Through g (belt A) s e t) :
    Wage g j w t (ray g s e t) :=
  ⟨(energy_const c.steady ht.lives).trans h.value_eq, (c.J_const ht).trans h.impulse⟩

open Represents

namespace Light

variable (H : Light rho gap S n)
include H

lemma live : Live S.g := H.base.good.live (cd H.toValid)

variable [ChangeAPI]

lemma atE (z) (hz : z ∈ belt beltE) : (atlas .e).At (ge S.g) (met S.g) z :=
  H.live.atlas_at _ (H.base.face_e hz.1.le)

lemma atI (z) (hz : z ∈ inside) : (atlas .i).At (gi S.g) (met S.g) z :=
  H.live.atlas_at _ (H.base.face_i (le_of_lt hz))

omit H in
private lemma rep {z} (ha : C.At g (met S.g) z)
    (hz : C.f z = tx q d.1) (hne : d.2 ≠ 0) :
    ∃ s e, Represents C g s e q d ∧ e.2 ≠ 0 := by
  refine ⟨z 0, (sp z, C.back (met S.g) z d.2), ⟨?_, ?_⟩, ha.back_ne hne⟩
  · rw [Change.time]
    dsimp only
    rw [tx_sp, hz, tx_zero]
  · simp [Change.phase, hz, ha.push_back]

lemma chooseE (hd : tx q d.1 ∈ domI) (hr : level q d ∈ beltE) (hne : d.2 ≠ 0) :
    ∃ s e, EE S s e q d ∧ e.2 ≠ 0 := by
  refine rep (H.atE (toE (tx q d.1)) ?_) (ofE_toE hd) hne
  simpa [belt, toE, level, here, position] using hr

lemma chooseI (hd : tx q d.1 ∈ domI) (hr : level q d < 0.14) (hne : d.2 ≠ 0) :
    ∃ s e, EI S s e q d ∧ e.2 ≠ 0 :=
  rep (H.atI (toI (tx q d.1)) hr) (ofI_toI hd) hne

lemma resize_eq (h : EI S s e q d) (hr : Inner e.1) : d = resize s e :=
  h.phase.symm.trans (inside_phase H.live (inside_117 hr))

lemma angle_mom (h : EI S s e q d) (hr : Inner e.1) : dir d.2 = dir e.2 := by
  rw [H.resize_eq h hr]
  exact dir_smul (Real.exp_pos _) _

lemma e_freq (h : EE S s e q d) (hr : rad e.1 ∈ beltE) :
    energy (ge S.g) s e = value S q d :=
  (h.freq (H.atE _ (belt_tx.mpr hr))).trans (one_mul _)

lemma coin_e (h : EE S s e q d) (hr : rad e.1 ∈ beltE) :
    Coin S j w q d ↔ Wage (ge S.g) j w s e := by
  have jj : J e = J d := by
    refine dot_inj fun v => neg_injective ?_
    rw [← dot_spin (ge S.g) s e v, ← dot_spin (met S.g) q d v,
      h.pair rfl (H.atE _ (belt_tx.mpr hr)),
      show (atlas .e).jac (tx s e.1) *ᵥ _ = _ from jac_spin s hr v,
      show ofE _ = _ from h.eq, sp_tx]
  exact ⟨fun c => ⟨(H.e_freq h hr).trans c.value_eq, jj.trans c.impulse⟩,
    fun c => ⟨(H.e_freq h hr).symm.trans c.value_eq, jj.symm.trans c.impulse⟩⟩

lemma coin_i (h : EI S s e q d) (hr : Inner e.1) :
    Coin S j w q d ↔ Wage (gi S.g) j (-w) s e := by
  have jj : J d = J e := by
    rw [H.resize_eq h hr]
    simp [J, resize, smul_smul, ← Real.exp_add]
  have val : energy (gi S.g) s e = -value S q d :=
    (h.freq (inside_at H.live (inside_117 hr))).trans (neg_one_mul _)
  exact ⟨fun c => ⟨by rw [val, c.value_eq], by rw [← jj, c.impulse, abs_neg]⟩,
    fun c => ⟨neg_injective (val.symm.trans c.value_eq), by rw [jj, c.impulse, abs_neg]⟩⟩

end Light

/-! ## Central rays through the overlap -/

def carry (S : Stage) (q : ℝ) (d : Phase) (t : ℝ) (e : Phase) :=
  Report S 1 (q/t-1) (here q d) (-dir d.2) (here t e) ∧
  ∃ w < 0, Coin S (charge S (here q d) d.2) w t e

private lemma charge_safe {x p} (hx : rad (spot S x) < 1/100) (hp : p ≠ 0) :
    Safe (charge S x p) :=
  impact_safe hx (unit hp).le

private lemma pass_angle {x p z y₁ : V 3} {k}
    (h : Report S 1 k x (-dir p) z) (hz : Outer S z)
    (he : mark S 1 (charge S x p) y₁ = mark S 1 (charge S x p) z) :
    (1:ℝ) • dir y₁ = arcAt S 1 (y S y₁) x (-dir p) := by
  rw [one_smul]
  change dir y₁ = spin ((1 * travel (profile S) (charge S x p) _) • _) _
  rw [← ink_eq]
  apply he.trans
  rw [mark, ink_eq]
  exact (one_smul ℝ _).symm.trans (h.angle hz)

namespace Light

variable (H : Light rho gap S n)
include H

private lemma outer (hr : rad x ∈ beltE) : Outer S x :=
  H.base_lt.le.trans ((by norm_num : (0.1:ℝ)≤0.112).trans hr.1.le)

variable [ChangeAPI]

private lemma second {c : Phase} (hb : b ∈ Ioo 0.14 0.17)
    (hc : tx s c.1 ∈ domI) (hr : level s c = 0.113) (hne : c.2 ≠ 0)
    (hp : carry S q d s c) (hj : Safe (charge S (here q d) d.2)) :
    Front S (carry S q d) b s c := by
  obtain ⟨rep, w, hw, hcst⟩ := hp
  have ha : level s c ∈ beltE := by rw [hr]; constructor <;> norm_num
  obtain ⟨u, e, start, en⟩ := H.chooseE hc ha hne
  rw [start.e_level] at hr ha
  have hz : rad e.1 < b := hr.trans_lt (lt_trans (by norm_num) hb.1)
  obtain ⟨t, m, mt⟩ := H.reach_first (s := u) ⟨ha.1, hz.trans hb.2⟩ en ⟨ha.1.trans hz, hb.2⟩
  have cost := (H.coin_e start ha).mp hcst
  refine (start.stream (P := carry S q d) (b := b) rfl H.atE m.pass ?_).elim fun r ⟨end_, stream, lt, _⟩ =>
    ⟨r, stream, lt (m.order.mp (hz.trans_eq mt.symm)), end_.e_level.trans mt⟩
  intro v hv r c' end_
  have n := m.sub hv
  have lim := m.range hv
  rw [mt, uIcc_of_le hz.le] at lim
  refine ⟨end_.e_dom, end_.e_level.trans_le lim.2, ?_, w, hw,
    (H.coin_e end_ n.here).mpr (cost.through (chamber_e H.toValid) n.runs)⟩
  rw [start.e_here] at rep
  rw [end_.e_here]
  refine ⟨lim.2.trans hb.2.le, fun hh => False.elim ?_,
    fun _ => pass_angle rep (H.outer ha) (H.mark_e n (cost.flux hw.ne hj))⟩
  exact (H.closer hh).not_ge (le_trans (by norm_num) n.here.1.le)

variable [Sheet.CSSAPI] [Sheet.RayAPI] [Sheet.BasinAPI]

private lemma seam (s) (hx : Small e.1) (hp : e.2 ≠ 0) :
    ∃ t, Run S s e t ∧ s < t ∧ rad (endpt S s e t) = 0.113 := by
  have lim : rad e.1 < 0.113 := hx.trans (by norm_num)
  have ho : hI.defect s (normed e) ≠ 0 :=
    fun h => (base_gap hx s).ne (congrArg Prod.fst h)
  obtain ⟨t, le, ht, hr, _⟩ := H.home.escape (base_rad hx) hp ho
  have c := H.crosses hx (shell_run ht)
  obtain ⟨u, hu, ru⟩ := intermediate_value_uIcc c.cont (mem_uIcc_of_le
    (by rw [endpt, fly, ray_self]; exact lim.le)
    (le_trans (by norm_num [Sector.R] : (0.113:ℝ)≤Sector.R) hr.ge))
  refine ⟨u, (shell_run ht).sub hu, ?_, ru⟩
  rw [uIcc_of_le le] at hu
  exact hu.1.lt_of_ne (by rintro rfl; beta_reduce at ru; rw [endpt, fly, ray_self] at ru; exact lim.ne ru)

private lemma central (hb : b ∈ Ioo 0.14 0.17)
    (hz : tx q d.1 ∈ Sector.tube rho) (hp : d.2 ≠ 0) :
    Front S (carry S q d) b q d := by
  have small : Small (here q d) := H.tiny hz.2
  obtain ⟨s, e, start, en⟩ := H.chooseI hz.1 (show level q d < _ from
    small.trans (by norm_num)) hp
  have hx := start.i_here ▸ small
  have hi : Inner e.1 := hx.le.trans (by norm_num)
  obtain ⟨t, ht, lt, hr⟩ := H.seam s hx en
  refine (start.stream (P := carry S q d) (b := b) rfl H.atI ht ?_).elim ?finish
  case finish =>
    rintro r ⟨end_, h, order, _⟩
    obtain ⟨hd, _, hc⟩ := h.all r right_mem_uIcc
    obtain ⟨u, g, lt', eq⟩ := H.second hb hd (end_.i_level.trans hr) h.lives.finish.2 hc
      (charge_safe (H.minuscule small) hp)
    exact ⟨_, h.trans g, (order lt).trans lt', by
      rwa [physical, h.lives.comp ((h.trans g).lives)] at eq⟩
  intro u hu r c end_
  have hlt : rad (endpt S s e u) < 0.117 :=
    (H.crosses hx ht).below_of_end (H.base_lt.le.trans (by norm_num))
      (hr.trans_lt (by norm_num)) hu
  have wu := H.positive_energy s hx en
  refine ⟨end_.i_dom, end_.i_level.trans_le (hlt.le.trans (le_trans (by norm_num) hb.1.le)),
    ?_, -energy (gi S.g) s e, neg_lt_zero.mpr wu, ?_⟩
  · have eq : q/r-1 = lapse s u := by
      rw [start.clock hi, end_.clock hlt.le, qTime, qTime, neg_div_neg_eq]; rfl
    rw [eq, start.i_here, end_.i_here, H.angle_mom start hi]
    exact H.report hx (ht.sub hu) ((ahead lt.le).sub hu)
  · rw [start.i_here, charge, H.angle_mom start hi, H.coin_i end_ hlt.le, neg_neg]
    exact Wage.through ⟨rfl, (H.launch s hx en).eq⟩ (chamber_i H.toValid) (ht.sub hu)

lemma central_end (hb : b ∈ Ioo 0.14 0.17) (hz : tx q d.1 ∈ Sector.tube rho)
    (hle : q ≤ t) (ht : Through (met S.g) (Sector.stage b) q d t) :
    carry S q d t (physical S q d t) := by
  obtain ⟨c, hc, hc'⟩ := exists_between hb.2
  exact (H.central ⟨hb.1.trans hc, hc'⟩ hz ht.lives.start.2).control hle
    (ht.mono (stage_region hb.1.le hc))

omit H [ChangeAPI] [Sheet.CSSAPI] [Sheet.RayAPI] [Sheet.BasinAPI] in
private lemma elapsed (hlt : q < t) : q/t-1 ≠ 0 := by
  by_cases h : t = 0
  · simp [h]
  · exact sub_ne_zero.mpr fun e => hlt.ne ((div_eq_one_iff_eq h).mp e)

lemma cone (hb : b ∈ Ioo 0.14 0.17) :
    Sector.Cone rho (fun _ _ => 0) ∅ b S.g where
  exit h := (H.central hb h.mem h.ne).exit hb.1.le
  avoids _ _ _ _ h := h.2
  lens {q} {d} h {t} hlt ht := by
    obtain ⟨c, hc, hc'⟩ := exists_between hb.2
    have up := ht.mono (stage_region hb.1.le hc)
    refine H.lens (x := here q d) h.mem.2 abs_one (elapsed hlt) ht.lives
      (diff_pos up.finish.1) ?_
    filter_upwards [(continuousAt_const.prodMk ((continuousAt_const.prodMk
      continuousAt_id).prodMk continuousAt_const)).eventually
        (up.eventually (region_open c))] with p hp
    exact ((H.central (d := (d.1, p)) ⟨hb.1.trans hc, hc'⟩
      h.mem hp.lives.start.2).control hlt.le hp).1
  inj {q} {d d'} h h' hx {t} hlt ht ht' eq := by
    have e₁ : here q d = here q d' := congrArg (position q) hx
    have e₂ : here t (physical S q d t) = here t (physical S q d' t) :=
      congrArg (position t) eq
    exact neg_injective (H.inj (x := here q d) h.mem.2 abs_one (elapsed hlt)
      (H.central_end hb h.mem hlt.le ht).1
      (by rw [e₁, e₂]; exact (H.central_end hb h'.mem hlt.le ht').1) (unit h.ne) (unit h'.ne))

end Light
end

/-!
# Finish exact sphere optics

Construct through rays and angle control for transverse pin rays from
the double root itself. All rays here have negative I energy, unlike
the central rays. Thus after entering chamber I they can never
reach the .1 horizon at finite parameter; we can track their angle right
to their past limit.

At radial beams show past label rank as well as lens rank in both
directions: the angular momentum derivative has rank two and the net
signed angular travel factor is nonzero.

Also finish the wall clearance and momentum tests, the round sky,
and package the results in `Exact.API`.
-/

section

open _root_.Set _root_.Filter Bichar Geometry Cyl
open Real (exp)
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {rho gap s t q w : ℝ} {x j : V 3} {S : Stage} {n : ℕ} {e d : Phase}

lemma Polar.Lit.nonneg {p : Polar} {g : Met} (h : p.Lit g s e)
    (hz : p.Q e.1 = 0) : 0 ≤ energy g s e := by
  have hs := h.dom.1.sliced
  have ht : (Cone.ofSlice (g (tx s e.1))).causal T :=
    hs.causal_iff.mpr ⟨by rw [fits_tt h.toFits, hz, mul_zero, mul_zero], zero_le_one⟩
  have hf := mul_nonneg_of_nonpos_of_nonpos h.aff.le
    (hs.good.bil_causal (tang_causal hs h.dom.2) ht)
  dsimp only [Cone.ofSlice] at hf
  rwa [← wav_dot hs h.dom.2, T, Bichar.dot_tx, mul_one, dotProduct_zero, add_zero] at hf

/-! ## Past stretch in I -/

namespace Light

variable (H : Light rho gap S n)
include H

private lemma above (hx : 0.1 < rad e.1)
    (hn : energy (gi S.g) s e < 0) (ht : Run S s e t) :
    0.1 < rad (endpt S s e t) := by
  by_contra! hle
  have c : ContinuousOn (fun u => rad (endpt S s e u)) (uIcc s t) :=
    fun _ hu => (continuous_rad.continuousAt.comp
      (ht.lives.sub hu).deriv.continuousAt.fst).continuousWithinAt
  obtain ⟨u, hu, hit⟩ := intermediate_value_uIcc c
    (show (0.1:ℝ) ∈ uIcc _ _ by
      rw [uIcc_comm]
      exact mem_uIcc_of_le hle (by simpa [endpt, fly] using hx.le))
  have h := ht.sub hu
  rw [← energy_const (chamber_i H.toValid).steady h.lives] at hn
  exact hn.not_ge ((H.lit h (H.base_lt.le.trans hit.ge)).nonneg ((ring_i H.toValid).at_zero hit))

private lemma rising_i (ht : Run S s e t) (ha : 0.1 < rad (endpt S s e t)) :
    0 < slopeR (gi S.g) t (fly S s e t) :=
  slope_pos ht.lives.finish (H.nz ((H.base_lt.trans ha).le))
    (H.temporal_i (u := tx t _) ⟨ha, ht.rad_lt.le.trans (by norm_num)⟩)

private lemma range_i (hx : 0.1 < rad e.1)
    (hn : energy (gi S.g) s e < 0) (ht : Run S s e t) (le : t ≤ s) :
    rad (endpt S s e t) ∈ Ioc 0.1 (rad e.1) := by
  have h : StrictMonoOn (fun u => rad (endpt S s e u)) (uIcc s t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun _ hu => (continuous_rad.continuousAt.comp
        (ht.lives.sub hu).deriv.continuousAt.fst).continuousWithinAt) ?_
    intro u hu
    have h := ht.sub (interior_subset hu)
    have ha := H.above hx hn h
    rw [(rad_deriv h.lives (H.nz ((H.base_lt.trans ha).le))).deriv]
    exact H.rising_i h ha
  refine ⟨H.above hx hn ht, ?_⟩
  simpa [endpt, fly] using h.monotoneOn right_mem_uIcc left_mem_uIcc le

private lemma mark_past (hx : 0.1 < rad e.1)
    (hn : energy (gi S.g) s e < 0) (ht : Run S s e t) (hf : Flux (gi S.g) s e j) :
    mark S 1 j (endpt S s e t) = mark S 1 j e.1 := by
  rw [const_uIcc (f := fun u => mark S 1 j (endpt S s e u)) (s := s) ?_,
    endpt, fly, ray_self]
  intro u hu
  have h : Run S s e u := ht.sub hu
  have ha := H.above hx hn h
  have ho := (H.base_lt.trans ha).le
  have hpos : 0 < rateI S s e u :=
    mul_pos (dh_i H.toValid (lt_trans (by norm_num) ha) (H.zone_i ho h.rad_lt))
      (H.rising_i h ha)
  exact H.mark_i h ho hf (by rw [one_mul, abs_of_pos hpos])

variable [Sheet.RayAPI] [Sheet.BasinAPI] [Sheet.CSSAPI] [Sheet.LabelAPI]

lemma past_label (hx : rad e.1 ∈ Ioc 0.1 Sector.R) (hp : e.2 ≠ 0)
    (hn : energy (gi S.g) s e < 0) (hf : Flux (gi S.g) s e j) :
    ink (profile S) 1 j S.c (Legacy S s e) = mark S 1 j e.1 := by
  have l := H.limit (H.home.approaches s hx.2 hp)
  have lt : Tendsto (fun t => travel (profile S) j (y S (endpt S s e t))) atBot
      (𝓝 (travel (profile S) j S.c)) :=
    ((H.toY.cd_travel H.c_mem hf.safe).continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds l.fst_nhds) :)
  have lt' := tendsto_spin (((lt.const_mul 1).neg).smul_const j) l.snd_nhds
  exact tendsto_nhds_unique lt' (tendsto_const_nhds.congr' ((eventually_le_atBot s).mono fun t ht =>
    (H.mark_past hx.1 hn (shell_run (H.home.through_past hx.2 hp t ht)) hf).symm))

end Light

/-! ## Two-sided flow from the pin -/

structure Spark (S : Stage) (q : ℝ) (d : Phase) (j : V 3) (w : ℝ) : Prop where
  loc : tx q d.1 ∈ domI
  at_pin : level q d = 0.17
  ne : d.2 ≠ 0
  pos : 0 < w
  coin : Coin S j w q d
  safe : Safe j

structure Shines (S : Stage) (q : ℝ) (d : Phase) (j : V 3) (w t : ℝ) (e : Phase) : Prop where
  coin : Coin S j w t e
  eq : mark S 1 j (here t e) = mark S 1 j (here q d)
  high : 0.1 < level t e
  time_eq : level t e = 0.17 → t = q

open Represents
variable {a b : ℝ}

lemma pin_mem : (0.17:ℝ) ∈ beltE := by constructor <;> norm_num

namespace Light

variable (H : Light rho gap S n) [ChangeAPI]
include H

private lemma ignite (h : Spark S q d j w) (hb : 0.17 ≤ b)
    (ha : a ∈ beltE) (hle : a ≤ b) :
    ∃ t, Stream S (Shines S q d j w) b q d t ∧ level t (physical S q d t) = a ∧
      (a < 0.17 → t < q) ∧ (0.17 < a → q < t) := by
  have hr := h.at_pin
  have mem : level q d ∈ beltE := hr.symm ▸ pin_mem
  obtain ⟨s, e, start, en⟩ := H.chooseE h.loc mem h.ne
  rw [start.e_level] at hr mem
  have wage := (H.coin_e start mem).mp h.coin
  obtain ⟨t, m, eq⟩ := H.reach_pin hr en (wage.value_eq.symm ▸ h.pos) ha
  refine (start.stream (P := Shines S q d j w) (b := b) rfl H.atE m.pass ?_).elim
    fun r ⟨last, stream, lt, gt⟩ =>
      ⟨r, stream, last.e_level.trans eq,
       fun hz => gt (m.order'.mp (by rw [hr, eq]; exact hz)),
       fun hz => lt (m.order.mp (by rw [hr, eq]; exact hz))⟩
  intro u hu r e' end_
  have k := m.sub hu
  have hz := m.range hu
  rw [hr, eq] at hz
  refine ⟨end_.e_dom, end_.e_level.trans_le (ordConnected_Iic.uIcc_subset hb hle hz),
    (H.coin_e end_ k.here).mpr (wage.through (chamber_e H.toValid) k.runs), ?_,
    (lt_trans (by norm_num) k.here.1).trans_eq end_.e_level.symm, ?_⟩
  · rw [end_.e_here, start.e_here]
    exact H.mark_e k (wage.flux h.pos.ne' h.safe)
  · rw [end_.e_level]
    intro eq
    obtain rfl : u = s := m.mono.injOn hu left_mem_uIcc (by simpa [tail, hr] using eq)
    rw [← end_.time, ← start.time, ray_self]

lemma lit_front (h : Spark S q d j w) (hb : b ∈ Ioo 0.17 0.2) :
    Front S (Shines S q d j w) b q d :=
  let ⟨_, stream, hit, _, lt⟩ :=
    H.ignite h hb.1.le ⟨pin_mem.1.trans hb.1, hb.2⟩ le_rfl
  ⟨_, stream, lt hb.1, hit⟩

lemma lit_slice (h : Spark S q d j w) :
    ∃ t < q, Stream S (Shines S q d j w) 0.17 q d t ∧
      level t (physical S q d t) = 0.113 :=
  let ⟨_, stream, hit, lt, _⟩ :=
    H.ignite h le_rfl (show (0.113:ℝ) ∈ beltE by constructor <;> norm_num) (by norm_num)
  ⟨_, lt (by norm_num), stream, hit⟩

variable [Sheet.RayAPI] [Sheet.BasinAPI] [Sheet.CSSAPI]

lemma lit_past (h : Spark S q d j w) (hle : t ≤ q) :
    Stream S (Shines S q d j w) 0.17 q d t := by
  obtain ⟨r, lt, stream, hr⟩ := H.lit_slice h
  obtain ⟨hd, _, shine⟩ := stream.all r right_mem_uIcc
  obtain ⟨s, e, start, ne⟩ := H.chooseI hd (hr.trans_lt (by norm_num)) stream.lives.finish.2
  rw [start.i_level] at hr
  have hx : 0.1 < rad e.1 := hr.symm ▸ (by norm_num)
  have hi : Inner e.1 := hr.trans_le (by norm_num)
  have wage := (H.coin_i start hi).mp shine.coin
  have hn := wage.value_eq.trans_lt (neg_lt_zero.mpr h.pos)
  have lim : Tendsto qTime atBot atBot :=
    tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)
  obtain ⟨u, hu, hu'⟩ := ((eventually_le_atBot s).and (lim.eventually (eventually_le_atBot t))).exists
  have run := shell_run (H.home.through_past (s := s)
    (hr.trans_le (by norm_num [Sector.R])) ne u hu)
  refine (start.stream (P := Shines S q d j w) (b := 0.17) rfl H.atI run ?_).elim ?finish
  case finish =>
    rintro r' ⟨end_, stream', _, _⟩
    have eq := end_.clock ((H.range_i hx hn run hu).2.trans hi)
    exact (stream.trans stream').sub (by rw [uIcc_comm, eq]; exact mem_uIcc_of_le hu' hle)
  intro v hv t' e' end_
  have seg := run.sub hv
  have lim := H.range_i hx hn seg ((uIcc_of_ge hu ▸ hv).2)
  have low : level t' e' < 0.17 :=
    end_.i_level.trans_lt (lim.2.trans_lt (hr.trans_lt (by norm_num)))
  refine ⟨end_.i_dom, low.le,
    (H.coin_i end_ (lim.2.trans hi)).mpr (wage.through (chamber_i H.toValid) seg),
    ?_, lim.1.trans_eq end_.i_level.symm, fun he => (low.ne he).elim⟩
  rw [← shine.eq, start.i_here, end_.i_here]
  exact H.mark_past hx hn seg (wage.flux (neg_ne_zero.mpr h.pos.ne') h.safe)

abbrev canopy := region 0.196

omit H [ChangeAPI] [Sheet.RayAPI] [Sheet.BasinAPI] [Sheet.CSSAPI] in
lemma stage_canopy : Sector.stage 0.195 ⊆ canopy :=
  stage_region (by norm_num) (by norm_num)

lemma lit_at (h : Spark S q d j w)
    (ht : Through (met S.g) canopy q d t) :
    Shines S q d j w t (physical S q d t) :=
  (le_total t q).elim
    (fun hle => ((H.lit_past h hle).all t right_mem_uIcc).2.2)
    (fun hle => (H.lit_front h (by constructor <;> norm_num)).control hle ht)

end Light

structure Return (S : Stage) (q : ℝ) (d : Phase) (j : V 3) (s : ℝ) : Prop where
  small : rad (Sector.enter S.g s q d).1 < 0.114
  diff : DifferentiableAt ℝ (Legacy S s ∘ Sector.enter S.g s q) d
  eq : ink (profile S) 1 j S.c (Legacy S s (Sector.enter S.g s q d)) = mark S 1 j (here q d)

namespace Light

variable (H : Light rho gap S n) [ChangeAPI]
include H

lemma lit_return [Sheet.RayAPI] [Sheet.BasinAPI] [Sheet.CSSAPI] [Sheet.LabelAPI]
    (h : Spark S q d j w) (ht : Through (met S.g) canopy q d (qTime s))
    (hr : level (qTime s) (physical S q d (qTime s)) < 0.114) :
    Return S q d j s := by
  obtain ⟨t, e, start, ne⟩ := H.chooseI ht.finish.1 (hr.trans (by norm_num)) ht.lives.finish.2
  rw [start.i_level] at hr
  have hi : Inner e.1 := hr.le.trans (by norm_num)
  obtain rfl : s = t := qTime_strictMono.injective (start.clock hi)
  have hs := H.lit_at h ht
  have wage := (H.coin_i start hi).mp hs.coin
  have he : Sector.enter S.g s q d = e := by
    change Sector.inPhase s (physical S q d (qTime s)) = _
    rw [physical, H.resize_eq start hi]
    simp [Sector.inPhase, resize, smul_smul, ← Real.exp_add]
  have hx : rad e.1 ∈ Ioc 0.1 Sector.R :=
    ⟨hs.high.trans_eq start.i_level, hr.le.trans (by norm_num [Sector.R])⟩
  refine ⟨by rwa [he], DifferentiableAt.comp d (he.symm ▸
    H.label_diff (H.home.approaches s hx.2 ne)) ?_, ?_⟩
  · have hu := (phaseD_deriv ht.lives.cd1).differentiableAt
    exact (hu.fst.const_smul (exp s)).prodMk (hu.snd.const_smul (exp (-s)))
  · rw [he, ← hs.eq, start.i_here]
    exact H.past_label hx ne (wage.value_eq.trans_lt (neg_lt_zero.mpr h.pos))
      (wage.flux (neg_ne_zero.mpr h.pos.ne') h.safe)

lemma enters (h : Spark S q d j w) :
    ∃ s, qTime s < q ∧ Through (met S.g) (Sector.stage 0.195) q d (qTime s) ∧
      level (qTime s) (physical S q d (qTime s)) < 0.114 := by
  obtain ⟨r, lt, stream, hr⟩ := H.lit_slice h
  obtain ⟨s, e, start, _⟩ := H.chooseI (stream.all r right_mem_uIcc).1
    (hr.trans_lt (by norm_num)) stream.lives.finish.2
  refine ⟨s, ?_⟩
  rw [← start.clock (start.i_level.symm.trans_le (hr.trans_le (by norm_num)))]
  exact ⟨lt, stream.through (by norm_num) (by norm_num), hr.trans_lt (by norm_num)⟩

end Light

/-! ## The radial beam -/

structure Beam (S : Stage) (q : ℝ) (d : Phase) : Prop where
  loc : tx q d.1 ∈ domI
  at_pin : level q d = 0.17
  ne : d.1 ≠ 0
  line : d.2 = d.1 ∨ d.2 = -d.1
  pos : 0 < value S q d
  sliced : Sliced (met S.g (tx q d.1))

lemma val_pair (hx : x ≠ 0) (h : Sliced (met S.g (tx q x)))
    (hp : value S q (x, x) = 0) (hn : value S q (x, -x) = 0) : False := by
  dsimp only [value, cov] at hp hn
  rw [Bichar.dot_tx, sp_wav] at hp hn
  by_cases hz : q = 0
  · rw [hz, mul_zero, zero_add] at hp
    exact hx (dotProduct_self_eq_zero.mp hp)
  let G := met S.g (tx q x)
  have neg : wav G x + wav G (-x) = 0 := by
    rw [← tx_sp (_ + _), sp_add, sp_wav, sp_wav, add_neg_cancel]
    have e : wav G x 0 + wav G (-x) 0 = 0 := by
      rw [neg_dotProduct] at hn
      exact (mul_eq_zero.mp (show (wav G x 0 + wav G (-x) 0) * q = 0 by
        unfold G; rarith [hp, hn])).resolve_right hz
    rw [Pi.add_apply, e, tx_zero_zero]
  have ht : aff G x + aff G (-x) < 0 := add_neg (aff_neg h hx) (aff_neg h (neg_ne_zero.mpr hx))
  rw [aff, aff, ← Pi.add_apply, ← Matrix.mulVec_add, neg, Matrix.mulVec_zero] at ht
  exact lt_irrefl _ ht

namespace Light

variable (H : Light rho gap S n) [ChangeAPI]
include H

lemma val_nonneg (hd : tx q d.1 ∈ domI) (hr : level q d = 0.17)
    (hne : d.2 ≠ 0) : 0 ≤ value S q d := by
  have hm : level q d ∈ beltE := hr.symm ▸ pin_mem
  obtain ⟨s, e, start, en⟩ := H.chooseE hd hm hne
  rw [start.e_level] at hr hm
  rw [← H.e_freq start hm]
  exact (H.litE ⟨(chamber_e H.toValid).regular (enwide hm), en⟩ hm).nonneg (H.rootE hr)

lemma beam (hd : tx q x ∈ domI) (hr : rad (position q x) = 0.17) :
    ∃ p, Beam S q (x, p) := by
  have slice := (H.live _ (domI_subset_X hd)).sliced
  have hx : x ≠ 0 := by
    have e := sp_ofI (toI (tx q x))
    rw [ofI_toI hd, sp_tx] at e
    exact e.trans_ne (smul_ne_zero (Real.exp_pos _).ne' (rad_pos_iff.mp
      ((by norm_num : (0:ℝ)<0.17).trans_eq hr.symm)))
  rcases (H.val_nonneg (d := (x, x)) hd hr hx).lt_or_eq with h|h
  · exact ⟨x, hd, hr, hx, .inl rfl, h, slice⟩
  · exact ⟨-x, hd, hr, hx, .inr rfl,
      (H.val_nonneg (d := (x, -x)) hd hr (neg_ne_zero.mpr hx)).lt_of_ne'
        (val_pair hx slice h.symm), slice⟩

end Light

def tip (S : Stage) (q : ℝ) (d : Phase) :=
  (value S q d)⁻¹ • J d

abbrev vary (d : Phase) (v : V 3) (u : ℝ) : Phase :=
  (d.1, lift d.2 v u)

@[simp]
lemma vary_zero (d v) : vary d v 0 = d := by simp [vary]

variable {v : V 3}

lemma vary_tendsto : Tendsto (vary d v) (𝓝 0) (𝓝 d) := by
  simpa using (dvert d v).continuousAt.tendsto

namespace Beam

variable (h : Beam S q d)
include h

lemma far : d.2 ≠ 0 := by
  rcases h.line with e|e
  · exact e.trans_ne h.ne
  · exact e.trans_ne (neg_ne_zero.mpr h.ne)

lemma radial : J d = 0 := by
  rcases h.line with e|e <;> simp [J, e, cross_self]

lemma zero : tip S q d = 0 := by rw [tip, h.radial, smul_zero]

lemma dval (v) : DifferentiableAt ℝ (fun u => value S q (vary d v u)) 0 := by
  have g := cd_wav (n := 1) h.sliced h.far
  rw [← lift_zero d.2 v] at g
  have cd := g.differentiableAt_one.comp 0
    ((differentiableAt_const (met S.g (tx q d.1))).prodMk (dlift d.2 v).differentiableAt)
  exact cd.dotProduct (differentiableAt_const (tx q d.1))

local infixl:74 " ×₃ " => crossProduct

lemma slope (v) : HasDerivAt (fun u => tip S q (vary d v u))
    ((value S q d)⁻¹ • (v ×₃ d.1)) 0 := by
  have hd : HasDerivAt (fun u => J (vary d v u)) (v ×₃ d.1) 0 :=
    (hasDerivAt_cross (hasDerivAt_const 0 d.1) (dlift d.2 v)).neg.congr_deriv
      (by rw [zero_cross, zero_add, cross_anticomm])
  refine (((h.dval v).inv (by simpa using h.pos.ne')).hasDerivAt.smul hd).congr_deriv ?_
  simp [h.radial]

lemma sparks (v) : ∀ᶠ u in 𝓝 0, Spark S q (vary d v u)
    (tip S q (vary d v u)) (value S q (vary d v u)) := by
  filter_upwards [(h.dval v).continuousAt.eventually
    (lt_mem_nhds (by simpa using h.pos)),
    (vary_tendsto (v := v)).snd_nhds.eventually (eventually_ne_nhds h.far),
    (h.slope v).continuousAt.eventually (isOpen_safe.mem_nhds (by
      change Safe _
      simpa [h.zero] using safe_zero))] with u hu hn hs
  have hp : 0 < value S q (vary d v u) := hu
  exact ⟨h.loc, h.at_pin, hn, hp, ⟨rfl, by rw [abs_of_pos hp, tip, smul_smul,
    mul_inv_cancel₀ hp.ne', one_smul]⟩, hs⟩

lemma spark : Spark S q d (tip S q d) (value S q d) := by
  simpa using (h.sparks 0).self_of_nhds

lemma free (hv : d.2 ⬝ᵥ v = 0) (hz : v ×₃ d.1 ×₃ dir d.1 = 0) :
    v = 0 := by
  have hx := rad_pos_iff.mpr h.ne
  have perp : d.1 ⬝ᵥ v = 0 := by
    rcases h.line with e|e
    · rwa [e] at hv
    · rwa [e, neg_dotProduct, neg_eq_zero] at hv
  rw [cross_cross_eq_smul_sub_smul, dotProduct_comm d.1, Polar.dir_x, dir,
    dotProduct_comm v, smul_dotProduct, perp, smul_zero, zero_smul, zero_sub, neg_eq_zero] at hz
  exact (smul_eq_zero.mp hz).resolve_left hx.ne'

lemma rank (H : Light rho gap S n) (hv : d.2 ⬝ᵥ v = 0)
    {B : ℝ → ℝ} {θ : ℝ → V 3} (hb : B 0 ∈ Icc (-7) (top S)) (hne : B 0 ≠ S.Y)
    (db : DifferentiableAt ℝ B 0) (dt : HasDerivAt θ 0 0)
    (he : ∀ᶠ u in 𝓝 0, let j := tip S q (vary d v u)
      ink (profile S) 1 j (B u) (θ u) = mark S 1 j (here q d)) :
    v = 0 := by
  let f u := tip S q (vary d v u)
  have f0 : f 0 = 0 := by simp [f, h.zero]
  have df : DifferentiableAt ℝ f 0 := (h.slope v).differentiableAt
  let T := travel (profile S)
  let k u := T (f u) (B u) + -(T (f u) S.Y)
  have ytop : S.Y ∈ Icc (-7) (top S) :=
    ⟨(H.c_lower.trans H.c_hi).le, top_bound H.toDry⟩
  have dk : DifferentiableAt ℝ k 0 :=
    have sf : Safe (f 0) := f0.symm ▸ safe_zero
    ((H.range.cd_travel hb sf).differentiableAt_one.comp 0 (df.prodMk db)).add
      (((H.range.cd_travel ytop sf).differentiableAt_one.comp 0
        (df.prodMk (differentiableAt_const S.Y))).neg)
  have ds : HasDerivAt (fun u => k u • f u)
      ((B 0 - S.Y) • ((value S q d)⁻¹ • (v ×₃ d.1))) 0 := by
    refine (dk.hasDerivAt.smul (h.slope v)).congr_deriv ?_
    dsimp only [k, f, T]
    rw [vary_zero, h.zero, travel_zero, travel_zero, smul_zero, add_zero,
      ← sub_eq_add_neg, add_sub_add_right_eq_sub]
  have dx := spin_linear ds (hasDerivAt_const 0 (dir d.1)) (by rw [f0, smul_zero])
  have e : y S (here q d) = S.Y := by
    rw [y, show rad _ = _ from h.at_pin, H.height_Y]
  have du : HasDerivAt (fun u => spin (k u • f u) (dir d.1)) 0 0 := by
    refine dt.congr_of_eventuallyEq ?_
    filter_upwards [he] with u hu
    simp only [ink_eq, mark, e] at hu
    rw [hu, ink, one_mul, one_mul, spin_spin, dir_here h.loc]
  have de := dx.unique du
  rw [add_zero, smul_cross, smul_cross, smul_smul] at de
  exact h.free hv ((smul_eq_zero.mp de).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr hne) (inv_ne_zero h.pos.ne')))

end Beam

/-! ## Pin probe -/

namespace Light

private lemma open_ray (ht : Through (met S.g) canopy q d t) (v) :
    ∀ᶠ u in 𝓝 0, Through (met S.g) canopy q (vary d v u) t :=
  (tendsto_const_nhds.prodMk_nhds (vary_tendsto.prodMk_nhds tendsto_const_nhds)).eventually
    (ht.eventually (region_open _))

variable (H : Light rho gap S n) [ChangeAPI] [Sheet.RayAPI] [Sheet.BasinAPI] [Sheet.CSSAPI]
include H

private lemma pin_lens (h : Beam S q d) (ht : Through (met S.g) canopy q d t) (ne : t ≠ q) :
    Lens (met S.g) q d t := by
  intro v hv hz
  let b u := here t (physical S q (vary d v u) t)
  have db : HasDerivAt b 0 0 := still (f := position t)
    (by rw [vary_zero]; exact diff_pos ht.finish.1) (dpos ht.lives hz)
  have hs := H.lit_at h.spark ht
  have eb : b 0 = here t (physical S q d t) := by simp [b]
  have hr : 0.1 < rad (b 0) := eb.symm ▸ hs.high
  have hp := lt_trans (by norm_num : (0:ℝ)<0.1) hr
  have hb : y S (b 0) ∈ Icc (-7) (top S) :=
    ⟨(H.radius_le hp).mp (H.base_lt.trans hr).le,
      H.height_mono.monotoneOn hp (show (0:ℝ)<0.2 by norm_num)
        (by rw [eb]; exact ht.finish.2.le.trans (by norm_num))⟩
  have he : y S (b 0) ≠ S.Y := by
    intro eq
    apply ne (hs.time_eq _)
    rw [level, ← eb]
    exact H.height_mono.injOn hp (show (0:ℝ)<0.17 by norm_num) (eq.trans H.height_Y.symm)
  have nz := rad_pos_iff.mp hp
  refine h.rank H hv (B := fun u => y S (b u)) hb he
    ((H.diff_y nz).comp 0 db.differentiableAt)
    (still (differentiableAt_dir nz) db) ?_
  filter_upwards [open_ray ht v, h.sparks v] with u hu h'
  exact (H.lit_at h' hu).eq

variable [Sheet.LabelAPI]

private lemma pin_rank (h : Beam S q d)
    (ht : Through (met S.g) canopy q d (qTime s))
    (hr : level (qTime s) (physical S q d (qTime s)) < 0.114)
    (hv : d.2 ⬝ᵥ v = 0)
    (hz : fderiv ℝ (Legacy S s ∘ Sector.enter S.g s q) d (0, v) = 0) : v = 0 := by
  have c : ContinuousAt (fun x => level (qTime s) (physical S q x (qTime s))) d :=
    continuous_rad.continuousAt.comp ((diff_pos ht.finish.1).continuousAt.comp
      (f := fun x => (ray (met S.g) q x (qTime s)).1)
      (phaseD_deriv ht.lives.cd1).continuousAt.fst)
  have hs := H.lit_return h.spark ht hr
  have hb : S.c ∈ Icc (-7) (top S) := ⟨H.c_lower.le, H.c_hi.le.trans (top_bound H.toDry)⟩
  refine h.rank H hv (B := fun _ => S.c) hb H.c_hi.ne (differentiableAt_const _)
    ((hs.diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 (dvert d v) (by simp)).congr_deriv hz) ?_
  filter_upwards [open_ray ht v, h.sparks v,
    (vary_tendsto (v := v)).eventually (c.eventually (gt_mem_nhds hr))] with u hu h' hr'
  exact (H.lit_return h' hu hr').eq

lemma pin : Sector.Pin rho {x | rad x = 0.17} 0.195 S.g hI (gi S.g) := by
  intro z hz
  obtain ⟨p, h⟩ := H.beam (q := z 0) (x := sp z) (by simpa using hz.1)
    (by rw [position, tx_sp]; exact hz.2)
  obtain ⟨s, lt, ht, hr⟩ := H.enters h.spark
  have up := ht.mono stage_canopy
  exact ⟨s, p, {
    exit := (H.lit_front h.spark (by constructor <;> norm_num)).exit (by norm_num)
    lens := fun ne hu => H.pin_lens h (hu.mono stage_canopy) ne
    avoids := fun hu he =>
      (H.lit_at h.spark (hu.mono stage_canopy)).high.not_ge
        (he.2.trans (H.small.le.trans (by norm_num)))
    past := lt
    through := ht
    small := (H.lit_return h.spark up hr).small
    rank := fun _ => H.pin_rank h up hr }⟩

end Light
end

section

open _root_.Set _root_.Filter Bichar Geometry Cyl
open Real (exp)
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Wall tests -/

variable {S : Stage} {n : ℕ} {rho gap : ℝ}

namespace Light

variable {x p : V 3}

def impulse (S : Stage) (x p : V 3) := -charge S x p

def heading (S : Stage) (b : ℝ) (x p : V 3) :=
  arcAt S 1 (S.height b) x (-dir p)

private lemma nz_p (hp : rad p = 1) : p ≠ 0 :=
  rad_pos_iff.mp (hp.symm ▸ zero_lt_one)

variable (H : Light rho gap S n)
include H

private lemma impulse_cd (hx : rad x ≤ rho) (hp : p ≠ 0) :
    ContDiffAt ℝ 1 (Function.uncurry (impulse S)) (x, p) :=
  ((impact_cd (H.minuscule (H.tiny hx)) (unit hp).le).comp (x,p)
    (f := fun z => (spot S z.1, -dir z.2))
    ((contDiffAt_fst.const_smul S.Y⁻¹).prodMk
      ((contDiffAt_dir hp).comp (x,p) contDiffAt_snd).neg)).neg

private lemma momentum {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in 𝓝 (0.17 : ℝ), ∀ e ∈ {x | rad x ≤ rho} ×ˢ {p | rad p = 1},
      (0.17-b) * (‖impulse S e.1 e.2‖ + ‖fderiv ℝ (impulse S e.1) e.2‖) < ε := by
  let f (e : Phase) := ‖impulse S e.1 e.2‖ + ‖fderiv ℝ (impulse S e.1) e.2‖
  refine ((isCompact_rad_le _).prod (isCompact_rad_eq _)).eventually_all fun e he => ?_
  have cd := H.impulse_cd he.1 (nz_p he.2)
  have d : ContDiffAt ℝ 0 (fun z : Phase => fderiv ℝ (impulse S z.1) z.2) e :=
    ContDiffAt.fderiv (n := 1) (cd.comp (f := fun z => (z.1.1,z.2)) (e,e.2) (contDiffAt_fst.fst.prodMk
      contDiffAt_snd)) contDiffAt_snd le_rfl
  have cf : ContinuousAt f e := cd.continuousAt.norm.add d.continuousAt.norm
  have de : Tendsto (fun z : ℝ × Phase => (0.17-z.1) * f z.2) (𝓝 0.17 ×ˢ 𝓝 e) (𝓝 0) :=
    (by simpa using ((tendsto_fst.const_sub 0.17).mul (cf.tendsto.comp tendsto_snd) :
      Tendsto _ (𝓝 (0.17:ℝ) ×ˢ 𝓝 e) _))
  exact de.eventually (gt_mem_nhds hε)

variable [ChangeAPI] [Sheet.CSSAPI] [Sheet.RayAPI] [Sheet.BasinAPI]

lemma wall : Wall rho (ok gap) gap S.g := by
  intro ε hε
  have tail : Tendsto (fun b => 1 * (S.Y⁻¹ * S.height b)) (𝓝 0.17) (𝓝 1) := by
    simpa [H.height_Y, inv_mul_cancel₀ H.Y_pos.ne'] using
      (((H.height_cd (show (0:ℝ)<0.17 by norm_num)).continuousAt.tendsto.const_mul
        S.Y⁻¹).const_mul 1)
  have near : ∀ᶠ b in 𝓝 (0.17:ℝ), 0.17-b < ε :=
    (continuousAt_const.sub continuousAt_id).eventually (gt_mem_nhds (by simpa))
  obtain ⟨b, hb, hc, hi, hn⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsLT (by norm_num : (0.162:ℝ)<0.17))).and
    (((tail.eventually (cleared Sector.axis rho H.positive)).and
      ((H.momentum hε).and near)).filter_mono nhdsWithin_le_nhds)).exists
  have hm : b ∈ Ioo 0.14 0.17 := ⟨lt_trans (by norm_num) hb.1, hb.2⟩
  have bp : 0 < b := lt_trans (by norm_num) hb.1
  have hy : S.height b ∈ Icc (-7) S.Y :=
    ⟨(H.radius_le bp).mp (H.base_lt.trans_le (le_trans (by norm_num) hm.1.le)).le,
      (H.height_mono bp (show (0:ℝ)<0.17 by norm_num) hb.2).le.trans H.height_Y.le⟩
  refine ⟨b, hb, hn, H.cone hm, fun x hx => ?_⟩
  have hc' := H.fine.clear hx hy abs_one
  refine ⟨heading S b x, impulse S x, ⟨?_, fun p hp => ?_, fun p hp => ?_,
    fun p hp => hi (x,p) ⟨hx, hp⟩, fun p hp h => ?_⟩⟩
  · intro z p hp t hlt ht e u hu
    have here_x : here (z 0) (sp z,p) = x := by simp only [here, position, z, tx_sp, toI_ofI, sp_tx]
    have tz : tx (z 0) (sp z) ∈ Sector.tube rho :=
      ⟨by rw [tx_sp]; exact ofI_mem _, show rad (here (z 0) (sp z,p)) ≤ _ by rwa [here_x]⟩
    have carry := H.central_end hm (d := (sp z,p)) tz hlt.le ht
    obtain ⟨rep, w, hw, coin⟩ := carry
    rw [here_x] at rep coin
    change Coin S (charge S x p) w t e at coin
    have dom := (stage_region hm.1.le hb.2 ht.finish).1
    have r : rad (here t e) = b := (lat_eq hm.1.le dom).mp hu
    change 0 < -value S t e ∧ heading S b x p = dir e.1 ∧
      crossProduct e.1 e.2 = (-value S t e) • impulse S x p
    rw [coin.value_eq]
    refine ⟨neg_pos.mpr hw, ?_, ?_⟩
    · have angle := rep.angle (H.base_lt.le.trans (le_trans (by norm_num) (hm.1.le.trans r.ge)))
      rw [heading, ← r, dir_here dom]
      exact angle.symm.trans (one_smul ℝ _)
    · rw [impulse, smul_neg, ← abs_of_neg hw, ← coin.impulse, J, neg_neg]
  · exact ⟨(H.dArc hy (H.tiny hx) (unit hp) 1).comp p (differentiableAt_dir hp).neg,
      (H.impulse_cd hx hp).differentiableAt_one.comp (f := fun p => (x,p)) p
        ((differentiableAt_const _).prodMk differentiableAt_id)⟩
  · refine ⟨(norm_le_rad _).trans_lt ?_, hc'.aim hp⟩
    rw [heading, dir_eq hp, ← sub_neg_eq_add]
    exact (hc'.close ((rad_neg p).trans hp)).trans (by norm_num)
  · rw [heading, dir_eq hp]
    have u := (rad_neg p).trans hp
    exact lt_min_iff.mp (hc x hx (-p) u h _ (H.fine.predict hx hy abs_one u))

end Light

/-! ## Round sky in tube -/

namespace Light

private def diagonal (S : Stage) : Mat 4 4 :=
  Matrix.diagonal (fun i => if i = 0 then 1 else S.Y⁻¹)

variable (H : Light rho gap S n) {u : V 4}
include H

private lemma diagonal_value (hx : Small (sp u)) :
    S.mink u = diagonal S *ᵥ ofI u := by
  rw [inside_place (inside_117 (hx.le.trans (by norm_num)))]
  conv_lhs => rw [← tx_sp u, mink, H.ball_spot hx, spot, ← tx_smul]
  funext i
  rw [diagonal, Matrix.mulVec_diagonal]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [qTime]
  · simp
    exact mul_left_comm ..

private lemma diagonal_jac (hx : Small (sp u)) :
    jacmat S.mink u = diagonal S * jacmat ofI u := by
  have e : S.mink =ᶠ[𝓝 u] mulVecB (diagonal S) ∘ ofI :=
    ((continuous_rad.comp continuous_sp).continuousAt.eventually
      (gt_mem_nhds hx)).mono fun v hv => H.diagonal_value hv
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [jacmat_mulVec, e.fderiv_eq, fderiv_comp _ (mulVecB _).differentiableAt
    (contDiff_ofI.differentiable (by simp) _), ContinuousLinearMap.fderiv,
    ← Matrix.mulVec_mulVec, jacmat_mulVec]
  rfl

private lemma tube_metric (hx : Small (sp u)) :
    met S.g (ofI u) = S.CI^2 • pull (eta 4) (diagonal S) := by
  refine (pull_eq_iff (frame_det .i u)).mp ?_
  change gi S.g u = _
  rw [H.mink_eq (H.head hx), H.diagonal_jac hx, pull_mul, smul_pull, frame, pull_smul,
    scaleLog, show Ch.i.sgn = -1 from rfl, neg_one_mul, neg_neg, smul_smul, mul_pow]

omit H in
private lemma tube_diagonal (S : Stage) :
    S.CI^2 • pull (eta 4) (diagonal S) =
      Matrix.diagonal (fun i => if i = 0 then -(S.CI^2) else S.CI^2 * (S.Y⁻¹)^2) := by
  rw [pull, eta, diagonal, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases he : i = j
  · subst j
    by_cases hi : i = 0 <;> simp [hi, sq]
  · simp [he]

lemma round : Sector.Round rho S.g := by
  intro z hz
  rw [← ofI_toI hz.1, H.tube_metric (H.tiny hz.2), tube_diagonal]
  have := H.CI_pos
  have := H.Y_pos
  exact isRound_diagonal (by positivity) (by positivity) zero_lt_one (by positivity)

end Light

/-! ## Assembly -/

variable [Sheet.CSSAPI] [Sheet.RayAPI] [Sheet.BasinAPI] [Sheet.LabelAPI]
  [Damping.CycleAPI] [FrostAPI] [FlashLensAPI] [ChangeAPI]

lemma Light.dusk (H : Light rho gap S n) : Dusk rho (ok gap) gap S where
  css := (ring_i H.toValid).css
  wind := (ring_i H.toValid).wind
  grav := (ring_i H.toValid).grav
  strict := (round_i H.toValid).2
  arena := arena H.toValid
  release := release H.toValid
  wide := H.wide
  round := H.round
  sector := H.sector
  wall := H.wall
  pin := H.pin
  calm_i := calm_i H.toValid
  calm_d := calm_d H.toValid H.double_eq

theorem makeAPI [Lor.PathTheory] [EdgeFacts] [ClearanceAPI] : API where
  stage hδ :=
    let ⟨_, _, h, b, good⟩ := light hδ
    ⟨_, _, _, h, b, good.mono fun _ e _ _ H hm hs ht => (e H hm hs ht).dusk⟩
  anchor {_ _} H {_ _} hm hC hs hb :=
    let s := split H hm hC hs hb
    ⟨s.1.dawn, s.2⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sphere.Exact.makeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Exact
