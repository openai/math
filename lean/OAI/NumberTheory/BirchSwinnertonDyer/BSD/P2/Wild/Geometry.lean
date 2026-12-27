module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.ProfileApprox
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Law
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DisplacementBasic

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TimeCell.Cell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass

/-!
# Time tubes and comparison geometry
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild

open Filter Topology Real
open scoped Pointwise

variable {F E : Level}

variable {X Y I J : Set F.Time} {x y : F.Time} {r s h k : ℝ}

/-- Central compact neighborhoods of the identity, at a fixed level. -/
def wind (r : ℝ) : Set F.Time :=
  {x | x.t ∈ Set.Icc (-r) r ∧ x.g = 1}

lemma mem_wind : x ∈ wind r ↔ x.t ∈ Set.Icc (-r) r ∧ x.g = 1 := .rfl

lemma wind_mono (hrs : r ≤ s) : wind r ⊆ (wind s : Set F.Time) :=
  fun _ h => ⟨Set.Icc_subset_Icc (neg_le_neg hrs) hrs h.1, h.2⟩

lemma wind_one (hr : 0 ≤ r) : (1 : F.Time) ∈ wind r := ⟨⟨neg_nonpos.mpr hr,hr⟩,rfl⟩

lemma wind_image :
    wind r = (fun t => (⟨t,1⟩ : F.Time)) '' Set.Icc (-r) r := by
  ext x
  refine ⟨fun h => ⟨_,h.1,TimeType.ext rfl h.2.symm⟩,?_⟩
  rintro ⟨_,h,rfl⟩
  exact ⟨h,rfl⟩

lemma wind_compact : IsCompact (wind r : Set F.Time) := by
  rw [wind_image]
  exact isCompact_Icc.image (by fun_prop)

lemma wind_zero : wind 0 = (1 : Set F.Time) := by rw [wind_image]; simp; rfl

lemma wind_mul (hx : x ∈ wind r) (hy : y ∈ wind s) : x*y ∈ wind (r+s) :=
  ⟨⟨by simpa [add_comm] using add_le_add hx.1.1 hy.1.1, add_le_add hx.1.2 hy.1.2⟩,
    by simp [hx.2, hy.2]⟩

lemma wind_comm (hx : x ∈ wind r) (y : F.Time) : x*y = y*x :=
  TimeType.ext (add_comm _ _) (by simp [hx.2])

lemma inv_wind : (wind r : Set F.Time)⁻¹ = wind r := by
  ext
  simp [Set.mem_inv, mem_wind, neg_le, and_comm]

lemma wind_set_comm (r : ℝ) (X : Set F.Time) : wind r * X = X * wind r := by
  apply Set.Subset.antisymm
  · rintro _ ⟨u,hu,y,hy,rfl⟩
    exact ⟨y,hy,u,hu,(wind_comm hu _).symm⟩
  · rintro _ ⟨y,hy,u,hu,rfl⟩
    exact ⟨u,hu,y,hy,wind_comm hu _⟩

def tube (r : ℝ) (X : Set F.Time) : Set F.Time := wind r * X

lemma tube_zero (X : Set F.Time) : tube 0 X = X := by rw [tube, wind_zero, one_mul]

lemma tube_mono (hrs : r ≤ s) (h : X ⊆ Y) : tube r X ⊆ tube s Y :=
  Set.mul_subset_mul (wind_mono hrs) h

lemma tube_self (hr : 0 ≤ r) (X : Set F.Time) : X ⊆ tube r X := by
  simpa only [tube_zero] using tube_mono hr (Set.Subset.refl X)

lemma tube_compact (h : IsCompact X) : IsCompact (tube r X) :=
  wind_compact.mul h

lemma tube_tube : tube r (tube s X) ⊆ tube (r+s) X := by
  rintro _ ⟨x,hx,_,⟨y,hy,z,hz,rfl⟩,rfl⟩
  exact ⟨x*y,wind_mul hx hy,z,hz,mul_assoc ..⟩

lemma tube_mul (r : ℝ) (X Y : Set F.Time) : tube r X * Y = tube r (X*Y) := mul_assoc ..

lemma mul_tube (X : Set F.Time) (s : ℝ) (Y : Set F.Time) : X * tube s Y = tube s (X*Y) := by
  rw [tube, ← mul_assoc, ← wind_set_comm, mul_assoc, tube]

lemma tube_inv (r : ℝ) (X : Set F.Time) : (tube r X)⁻¹ = tube r X⁻¹ := by
  rw [tube, mul_inv_rev, inv_wind, ← wind_set_comm, tube]

lemma tube_one (r : ℝ) : tube r (1 : Set F.Time) = wind r := mul_one _

lemma wind_nhds (hr : 0 < r) : wind r ∈ 𝓝 (1 : F.Time) := by
  change TimeType.t ⁻¹' Set.Icc (-r) r ∩ TimeType.g ⁻¹' ({1} : Set F.G) ∈ 𝓝 (1 : F.Time)
  exact inter_mem (TimeType.continuous_t.continuousAt.preimage_mem_nhds
    (Icc_mem_nhds (neg_lt_zero.mpr hr) hr))
    (TimeType.continuous_g.continuousAt.preimage_mem_nhds
      (isOpen_discrete ({1} : Set F.G) |>.mem_nhds rfl))

lemma tube_interior (hr : 0 < r) (X : Set F.Time) : X ⊆ interior (tube r X) := by
  refine Set.Subset.trans ?_ ((isOpen_interior.mul_right).subset_interior_iff.mpr
    (Set.mul_subset_mul interior_subset (Set.Subset.refl X)))
  exact fun x hx => ⟨1,mem_interior_iff_mem_nhds.mpr (wind_nhds hr),x,hx,one_mul x⟩

lemma exists_tube (h : IsCompact X) (o : IsOpen Y) (hx : X ⊆ Y) :
    ∃ r > 0, tube r X ⊆ Y := by
  obtain ⟨u,v,hu,_,h1,hv,hp⟩ := generalized_tube_lemma
    (isCompact_singleton (X := F.Time) (x := 1)) h (o.preimage continuous_mul) (by
      rintro ⟨x,y⟩ ⟨rfl : x = 1, hy⟩
      simpa using hx hy)
  have c : Continuous fun t => (⟨t,1⟩ : F.Time) := by fun_prop
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((c.continuousAt (x := 0)).preimage_mem_nhds (hu.mem_nhds (h1 rfl)))
  rw [closedBall_eq_Icc, zero_sub, zero_add, ← Set.image_subset_iff, ← wind_image] at hs
  exact ⟨r, hr, Set.mul_subset_iff.mpr fun x hx y hy =>
    hp (show (x,y) ∈ _ from ⟨hs hx,hv hy⟩)⟩

lemma eventually_pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r :=
  self_mem_nhdsWithin

lemma small : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

lemma mul_small {k : ℝ} (hk : 0 < k) : Tendsto (fun r : ℝ => k*r) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using small.const_mul k, eventually_pos.mono fun _ hr => mul_pos hk hr⟩

namespace Good

lemma meas (h : Good J) : MeasurableSet J := h.1.measurableSet
lemma finite (h : Good J) : gammaTotal F J ≠ ⊤ := (gammaTotal_lt_top F h.1 h.2).ne

lemma inv (h : Good J) : Good J⁻¹ := ⟨h.1.inv, by simpa using h.2⟩

lemma tube_eventually (h : Good J) : ∀ᶠ d in 𝓝[>] 0, Good (tube d J) := by
  obtain ⟨r,hr,hx⟩ := exists_tube h.1 (isOpen_compl_singleton (x := 1))
    (fun y hy he => h.2 ((show y = 1 from he) ▸ hy))
  filter_upwards [small.eventually (ge_mem_nhds hr)] with d hd
  exact ⟨tube_compact h.1,fun h => hx (tube_mono hd .rfl h) rfl⟩

end Good

/-- A regular profile with a bound on its height. -/
structure Cap (F : Level) (p : Profile) (h : ℝ) : Prop where
  reg : p.Regular F
  bound (x : F.Time) : p.down F x ≤ h

def On (p : Profile) (X : Set F.Time) : Prop :=
  ∀ ⦃x⦄, p.down F x ≠ 0 → x ∈ X

def Floor (p : Profile) (X : Set F.Time) (h : ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ X → h ≤ p.down F x

variable {p q : Profile}

lemma Cap.down_nn (hp : Cap F p h) (x : F.Time) : 0 ≤ p.down F x :=
  hp.reg.nonneg _

lemma Cap.nn (hp : Cap F p h) : 0 ≤ h := (hp.down_nn 1).trans (hp.bound _)

lemma Cap.bound' (hp : Cap F p h) (x) : p x ≤ h :=
  (hp.reg.atLevel.down_resTime x).symm.le.trans (hp.bound _)

lemma Cap.raise (hp : Cap F p h) (le : F ≤ E) : Cap E p h :=
  ⟨hp.reg.mono le, fun _ => hp.bound' _⟩

lemma Cap.smul (hp : Cap F p h) (hr : 0 ≤ r) : Cap F (r • p) (r*h) :=
  ⟨hp.reg.smul hr, fun _ => mul_le_mul_of_nonneg_left (hp.bound _) hr⟩

lemma On.mono (hp : On p X) (h : X ⊆ Y) : On p Y := fun _ hx => h (hp hx)

lemma On.smul (hp : On p X) (r : ℝ) : On (r • p) X :=
  fun _ hx => hp (right_ne_zero_of_mul hx)

lemma Floor.mono (hp : Floor p X h) (hY : Y ⊆ X) (le : k ≤ h) :
    Floor p Y k := fun _ hx => le.trans (hp (hY hx))

lemma Floor.smul (hp : Floor p X h) (hr : 0 ≤ r) :
    Floor (r • p) X (r*h) := fun _ hx => mul_le_mul_of_nonneg_left (hp hx) hr

lemma Floor.thicken (hf : Floor p X h) (hp : p.Regular F)
    (hX : IsCompact X) (lt : k < h) :
    ∀ᶠ d in 𝓝[>] 0, Floor p (tube d X) k := by
  have c : LowerSemicontinuous (p.down F) := hp.lsc.lsc.comp F.continuous_liftTime
  obtain ⟨r,hr,h⟩ := exists_tube hX (c.isOpen_preimage k)
    (fun _ hx => lt.trans_le (hf hx))
  filter_upwards [small.eventually (ge_mem_nhds hr)] with d hd y hy
  exact le_of_lt (h (tube_mono hd .rfl hy))

lemma plateau_cont (hX : IsCompact X) (hr : 0 < r) (hh : 0 ≤ h) :
    ∃ p, Cap F p h ∧ On p (tube r X) ∧ Floor p X h ∧
      Continuous (p.down F) := by
  obtain ⟨p,hn,hs,hc,ha,hu,hf,hb⟩ := Profile.exists_bump_level F
    (hX.image F.continuous_liftTime)
    ((isOpen_interior (s := tube r X)).preimage F.continuous_resTime)
    (by rintro _ ⟨x,hx,rfl⟩; simpa using tube_interior hr X hx)
    (fun _ hx _ e => by simpa only [Set.mem_preimage, ← e] using hx)
  refine ⟨h • p, ⟨Profile.Regular.smul
    ⟨⟨⟨hn,hc⟩,hs.continuous.lowerSemicontinuous⟩,hs.bv,ha⟩ hh,
    fun _ => mul_le_of_le_one_right hh (hb _)⟩, On.smul ?_ _, ?_, ?_⟩
  · intro x hx
    have : F.resTime (F.liftTime x) ∈ tube r X :=
      interior_subset (hu (subset_closure hx))
    simpa using this
  · intro x hx
    change h ≤ h * p _
    rw [hf _ ⟨x,hx,rfl⟩, mul_one]
  · exact continuous_const.mul (hs.continuous.comp F.continuous_liftTime)

lemma plateau (hX : IsCompact X) (hr : 0 < r) (hh : 0 ≤ h) :
    ∃ p, Cap F p h ∧ On p (tube r X) ∧ Floor p X h :=
  let ⟨p,pc,on',fl,_⟩ := plateau_cont hX hr hh; ⟨p,pc,on',fl⟩

/-- The hypotheses for comparison apart from admissibility. -/
def Into (F : Level) (p q u v : Profile) : Prop :=
  ∃ g : Profile, g.Regular F ∧ g.TestPair p u ∧
    ∀ x y : TimeAxis, 0 < q x → 0 < g (y*x⁻¹) →
      x.R * q x + y.R * g (y*x⁻¹) ≤ y.R * v y

/-- Rectangle ratio bound. -/
lemma ratio (x y : TimeAxis) {d c c' : ℝ} (hd : x.t - y.t ≤ d) (hc : 0 ≤ c)
    (h : c' ≤ c) : x.R * c' ≤ y.R * (c * exp d) := by
  calc
    _ ≤ x.R * c := mul_le_mul_of_nonneg_left h x.R_pos.le
    _ = y.R * (c * exp (x.t - y.t)) := by
      rw [exp_sub]
      unfold TimeType.R
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hd) hc) y.R_pos.le

variable {u v : Profile} {a b c : ℝ}

variable {d : ℝ}

/-- Elementary single-color box. -/
def puff (g : F.G) (a b h : ℝ) : Profile :=
  if lt : a < b then h • (TimeCell.mk F g a b lt).openProfile else 0

open scoped Classical in
lemma puff_down (g : F.G) (lt : a < b) (x : F.Time) :
    (puff g a b h).down F x =
      if x.t ∈ Set.Ioo a b ∧ x.g = g then h else 0 := by
  have g_eq : F.res (F.liftTime x).g = x.g := congrArg TimeType.g (F.resTime_liftTime x)
  rw [puff, _root_.dite_eq_left lt, Profile.down, Profile.smul_apply, TimeCell.openProfile_apply,
    TimeCell.interior_set]
  simp [Set.indicator,TimeCell.band,g_eq]

lemma puff_cap (g : F.G) (lt : a < b) (hh : 0 ≤ h) :
    Cap F (puff g a b h) h := by
  refine ⟨?_, fun x => by rw [puff_down g lt]; split <;> [exact le_rfl; exact hh]⟩
  rw [puff, _root_.dite_eq_left lt]
  let c := TimeCell.mk F g a b lt
  exact Profile.Regular.smul
    ⟨⟨⟨c.openProfile_nonneg,c.compact_openProfile⟩,c.lowerSemicontinuous_openProfile⟩,
      c.bv_openProfile,c.atLevel_openProfile⟩ hh

lemma puff_on (g : F.G) (lt : a < b) : On (puff g a b h)
    {x : F.Time | x.t ∈ Set.Icc a b ∧ x.g = g} := by
  intro x hx
  rw [puff_down g lt] at hx
  split at hx
  next h => exact ⟨⟨h.1.1.le, h.1.2.le⟩, h.2⟩
  exact (hx rfl).elim

lemma puff_mu (g : F.G) (lt : a < b) :
    (puff g a b h).mu = h * ((b-a) / F.degree) := by
  rw [puff, _root_.dite_eq_left lt, Profile.mu_smul, TimeCell.mu_openProfile]
  rfl

/-- First increment in a pulse. -/
def pip (F : Level) (d : ℝ) : Profile := puff (1 : F.G) 0 d d

def bud (d : ℝ) : Set F.Time := {x | x.t ∈ Set.Icc 0 d ∧ x.g = 1}

lemma bud_compact (hd : 0 < d) : IsCompact (bud d : Set F.Time) :=
  (Strip.mk 0 d (1 : F.G) hd.le).compact

lemma bud_low (x : F.Time) (hx : x ∈ bud d) : 0 ≤ x.t := hx.1.1
lemma bud_high (x : F.Time) (hx : x ∈ bud d) : x.t ≤ d := hx.1.2
lemma bud_wind : bud d ⊆ (wind d : Set F.Time) := by
  intro x hx
  have lo := bud_low x hx
  have hi := bud_high x hx
  exact ⟨⟨by linarith,hi⟩, hx.2⟩

lemma pip_cap (hd : 0 < d) : Cap F (pip F d) d := puff_cap _ hd hd.le
lemma pip_on (hd : 0 < d) : On (pip F d) (bud d : Set F.Time) := puff_on _ hd

lemma pip_mu (hd : 0 < d) : (pip F d).mu = d * (d/F.degree) := by
  rw [pip, puff_mu _ hd, sub_zero]

lemma pip_pos (hd : 0 < d) : 0 < (pip F d).mu := by
  rw [pip_mu hd]
  exact mul_pos hd (div_pos hd (by exact_mod_cast F.degree_pos))

/-- If the `v`-floor covers both costs on every transported displacement with a
slight enlargement, one plateau handles both margins of the comparison. -/
lemma into_of_enlargement
    (hp : Cap F p a) (hq : q.Regular F) (cx : IsCompact X)
    (hx : On p X) (hr : ∀ x ∈ X, x.t ≤ r)
    (hu : Cap F u c) (hv : v.Regular F) (cy : IsCompact Y)
    (hy : On u Y) (hs : ∀ y ∈ Y, s ≤ y.t)
    (hd : 0 < d) (floor : ∀ x ∈ X, ∀ y ∈ Y, ∀ z, 0 < q.down F z → ∀ w ∈ wind d,
      c + (a+q.down F z) * exp (r-s+d) ≤ v.down F (w * (y * (x⁻¹ * z)))) :
    Into F p q u v := by
  obtain ⟨g,hg,on_g,val_g⟩ := plateau (cy.mul cx.inv) hd
    (add_nonneg hu.nn (mul_nonneg hp.nn (exp_pos (r-s+d)).le))
  refine ⟨g,hg.reg,?_,?_⟩
  · intro x y xp yp
    have h1 := hx ((hp.reg.atLevel.down_resTime x).trans_ne xp.ne')
    have h2 := hy ((hu.reg.atLevel.down_resTime y).trans_ne yp.ne')
    refine (add_le_add (ratio x y ((sub_le_sub (hr _ h1) (hs _ h2)).trans
      (le_add_of_nonneg_right hd.le)) hp.nn (hp.bound' x))
      (mul_le_mul_of_nonneg_left (hu.bound' y) y.R_pos.le)).trans ?_
    rw [add_comm, ← mul_add, ← hg.reg.atLevel.down_resTime, map_mul, map_inv]
    exact mul_le_mul_of_nonneg_left
      (val_g (Set.mul_mem_mul h2 (Set.inv_mem_inv.mpr h1))) y.R_pos.le
  · intro z t zp tp
    obtain ⟨w,hw,_,⟨y,hy,e,he,rfl⟩,eq⟩ := on_g
      ((hg.reg.atLevel.down_resTime _).trans_ne tp.ne')
    have h : z.t - t.t ≤ r-s+d := by
      have ht : w.t + (y.t + e.t) = t.t + -z.t := congrArg TimeType.t eq
      have low : -e.t ≤ r := hr e⁻¹ he
      linarith [hs y hy, hw.1.1]
    refine (add_le_add (ratio z t h zp.le le_rfl)
      (mul_le_mul_of_nonneg_left (hg.bound' _) t.R_pos.le)).trans ?_
    rw [add_comm, ← mul_add, add_assoc, ← add_mul, ← hv.atLevel.down_resTime,
      ← hq.atLevel.down_resTime]
    have f := floor e⁻¹ he y hy (F.resTime z) (by rwa [hq.atLevel.down_resTime]) w hw
    dsimp only at eq
    rw [inv_inv, ← mul_assoc y, ← mul_assoc, eq, ← map_mul, inv_mul_cancel_right] at f
    exact mul_le_mul_of_nonneg_left f t.R_pos.le

/-- Small at x: height, time radius small, all at the color of x. -/
structure Thin (p : Profile) (x : F.Time) (d : ℝ) : Prop where
  cap : Cap F p d
  region : On p (tube d {x})

lemma pip_thin (hd : 0 < d) : Thin (pip F d) (1 : F.Time) d := by
  constructor
  · exact pip_cap hd
  · rw [show ({1} : Set F.Time) = 1 from rfl, tube_one]
    exact (pip_on hd).mono bud_wind

lemma tube_mem_nhds (hd : 0 < d) (x : F.Time) : tube d {x} ∈ 𝓝 x :=
  mem_interior_iff_mem_nhds.mp (tube_interior hd _ (Set.mem_singleton x))

lemma tube_le_nhds {U : Set F.Time} (h : U ∈ 𝓝 x) :
    ∀ᶠ d in 𝓝[>] 0, tube d {x} ⊆ U := by
  obtain ⟨r,hr,hs⟩ := exists_tube isCompact_singleton isOpen_interior
    (Set.singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr h))
  filter_upwards [small.eventually (ge_mem_nhds hr)] with d hd
  exact ((tube_mono hd .rfl).trans hs).trans interior_subset

lemma tube_of_inv_mul (h : x⁻¹*y ∈ wind d) : y ∈ tube d {x} :=
  ⟨_,h,x,rfl,(wind_comm h x).trans (mul_inv_cancel_left ..)⟩

lemma inv_mul_of_tube (h : y ∈ tube d {x}) : x⁻¹*y ∈ wind d := by
  obtain ⟨z,hz,_,rfl' : _ = x,rfl⟩ := h
  dsimp only
  rwa [rfl', wind_comm hz, inv_mul_cancel_left]

lemma wind_inv (h : x ∈ wind d) : x⁻¹ ∈ wind d :=
  Set.mem_inv.mp (by rwa [inv_wind])

lemma tube_swap (h : y ∈ tube d {x}) : x ∈ tube d {y} := by
  apply tube_of_inv_mul
  simpa using wind_inv (inv_mul_of_tube h)

lemma tube_iff_mem (x y : F.Time) (d : ℝ) :
    y ∈ tube d {x} ↔ |y.t - x.t| ≤ d ∧ y.g = x.g := by
  rw [show y ∈ tube d {x} ↔ x⁻¹*y ∈ wind d from ⟨inv_mul_of_tube,tube_of_inv_mul⟩]
  simp [mem_wind, abs_le, sub_eq_neg_add, eq_comm, inv_mul_eq_one]

lemma pip_le (h : F ≤ E) (hd : 0 < d) :
    pip E d ≤ pip F d := by
  rw [((pip_cap hd).reg.atLevel.le_iff_down ((pip_cap hd).reg.atLevel.mono h))]
  intro x
  rw [← (pip_cap hd).reg.atLevel.down_restrTime h, pip, puff_down _ hd, pip, puff_down _ hd]
  split
  next hx =>
    rw [_root_.ite_eq_left ⟨hx.1,by simp [hx.2]⟩]
  · split
    · exact hd.le
    · exact le_rfl

/-- Margin over a target charge `H`, including a neighborhood.
This simple strict inequality will arrange all comparisons from above. -/
def Over (v : Profile) (H : F.Time → ℝ) : Prop :=
  ∃ δ > 0, ∀ x, 0 < H x → ∀ w ∈ wind δ, δ + (δ + H x)*exp δ ≤ v.down F (w*x)

variable {H H' : F.Time → ℝ}

lemma Over.mono (h : Over v H) (he : H' ≤ H) : Over v H' := by
  obtain ⟨δ,pos,g⟩ := h
  refine ⟨δ,pos,fun x hx w hw => le_trans ?_ (g x (hx.trans_le (he x)) w hw)⟩
  gcongr
  exact he x

lemma Over.le (h : Over v H) (hv : v.Regular F) : H ≤ v.down F := by
  obtain ⟨δ,pos,g⟩ := h
  intro x
  rcases le_or_gt (H x) 0 with hx|hx
  · exact hx.trans (hv.nonneg _)
  specialize g x hx 1 (wind_one pos.le)
  rw [one_mul] at g
  rw [← add_zero (H x), add_comm, ← mul_one (H x)]
  refine le_trans ?_ g
  gcongr
  · exact le_add_of_nonneg_left pos.le
  · exact one_le_exp pos.le

lemma Over.into
    (ov : Over v H) (hv : v.Regular F)
    (hp : Cap F p a) (hq : q.Regular F) (cx : IsCompact X)
    (hx : On p X) (hr : ∀ x ∈ X, x.t ≤ r)
    (fee : ∀ x ∈ X, ∀ z, 0 < q.down F z → (a+q.down F z) * exp r ≤ H (x⁻¹*z)) :
    ∀ᶠ d in 𝓝[>] 0, Into F p q (pip F d) v := by
  obtain ⟨δ,hδ,h⟩ := ov
  filter_upwards [eventually_pos, small.eventually (ge_mem_nhds (half_pos hδ))] with d hd hd'
  have le : d ≤ δ := hd'.trans (half_le_self hδ.le)
  apply into_of_enlargement hp hq cx hx hr (pip_cap hd) hv (bud_compact hd)
    (pip_on hd) bud_low hd
  intro x hx y hy z hz w hw
  rw [sub_zero, exp_add, ← mul_assoc, ← mul_assoc w]
  have fee := fee x hx z hz
  have hp := (mul_pos (add_pos_of_nonneg_of_pos hp.nn hz) (exp_pos r)).trans_le fee
  refine le_trans ?_ (h _ hp _ (wind_mono (by linarith) (wind_mul hw (bud_wind hy))))
  exact add_le_add le (mul_le_mul (fee.trans (le_add_of_nonneg_left hδ.le))
    (exp_le_exp.mpr le) (exp_pos _).le (add_nonneg hδ.le hp.le))

/-- Test for modification centered at x. -/
def view (q : Profile) (x y : F.Time) := q.down F (x*y) * x.R

@[simp] lemma view_one (q : Profile) : view q (1 : F.Time) = q.down F := by
  ext; simp [view]

lemma Over.thin
    (ov : Over v (view q x)) (hv : v.Regular F) (hq : q.Regular F) :
    ∀ᶠ d in 𝓝[>] 0, ∀ p, Thin p x d → ∀ᶠ e in 𝓝[>] 0, Into F p q (pip F e) v := by
  obtain ⟨δ,hδ,h⟩ := ov
  filter_upwards [eventually_pos, small.eventually (ge_mem_nhds (div_pos hδ
    (by norm_num : (0:ℝ) < 3))), ((small.mul_const x.R).eventually
      (ge_mem_nhds (by simpa using hδ)))] with d hd le size p th
  filter_upwards [eventually_pos, small.eventually (ge_mem_nhds hd)] with e he ed
  refine into_of_enlargement th.cap hq (tube_compact isCompact_singleton) th.region
    (r := x.t+d) (fun j hj => ?_) (pip_cap he) hv (bud_compact he) (pip_on he) bud_low hd ?_
  · linarith [(abs_le.mp ((tube_iff_mem _ _ _).mp hj).1).2]
  intro j hj y hy z hz w hw
  have mem := wind_mul (wind_mul hw (bud_wind hy)) (inv_mul_of_tube (tube_swap hj))
  have pay := h (x⁻¹*z) (by simpa [view] using mul_pos hz x.R_pos)
    _ (wind_mono (by linarith) mem)
  simp only [view, mul_assoc, mul_inv_cancel_left] at pay
  rw [sub_zero, add_assoc, exp_add, ← mul_assoc]
  refine le_trans ?_ pay
  gcongr
  · linarith
  · exact add_nonneg hδ.le (mul_nonneg hz.le x.R_pos.le)
  · rw [add_mul]
    exact add_le_add size le_rfl
  · linarith

/-- To compare from below: if `q` covers `X * J` high enough, compare against a
test on a slight thickening of `J` and the pip. -/
lemma from_floor
    (hp : Cap F p a) (hq : q.Regular F) (cx : IsCompact X)
    (hx : On p X) (hr : ∀ x ∈ X, r ≤ x.t)
    (hJ : Good J) (fl : Floor q (X*J) b)
    (hk : k < (b-a)*exp r) :
    ∀ᶠ d in 𝓝[>] 0, ∀ v : Profile, Cap F v k → On v (tube d J) →
      ∀ᶠ e in 𝓝[>] 0, Into F (pip F e) v p q := by
  have h : a + k * exp (-r) < b := by
    rwa [add_comm, ← lt_sub_iff_add_lt, exp_neg, ← div_eq_mul_inv,
      div_lt_iff₀ (exp_pos _)]
  obtain ⟨m,hm,lt⟩ := exists_between h
  have tend : Tendsto (fun d => a + (d+k)*exp (d-r+d)) (𝓝[>] 0) (𝓝 (a + k * exp (-r))) := by
    simpa using ((small.add_const k).mul ((small.sub_const r).add small).rexp).const_add a
  filter_upwards [eventually_pos, (mul_small (by norm_num : (0:ℝ)<3)).eventually
    (fl.thicken hq (cx.mul hJ.1) lt)] with d hd fl v hv onv
  filter_upwards [eventually_pos, small.eventually (ge_mem_nhds hd),
    tend.eventually (ge_mem_nhds hm)] with e he ed cost
  refine into_of_enlargement (pip_cap he) hv.reg (bud_compact he) (pip_on he) bud_high
    hp hq cx hx hr he ?_
  intro y hy x hx z hz w hw
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (hv.bound z)) (exp_pos _).le)) (cost.trans (fl ?_))
  obtain ⟨t,ht,j,hj,rfl⟩ := onv hz.ne'
  refine ⟨w * (y⁻¹ * t), wind_mono (by linarith) (wind_mul hw
    (wind_mul (wind_inv (bud_wind hy)) ht)), x*j, Set.mul_mem_mul hx hj, ?_⟩
  dsimp only
  rw [mul_assoc, ← mul_assoc _ x j, wind_comm (wind_mul (wind_inv (bud_wind hy)) ht) x,
    mul_assoc, mul_assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild
