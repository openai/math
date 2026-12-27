module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync.Match
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync.Invoice
public import OAI.NumberTheory.BirchSwinnertonDyer.InfinityAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Region
import OAI.NumberTheory.BirchSwinnertonDyer.Cross

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Grade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Places
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Carry


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.H.Sync


open H2 Approx Row CAT
open _root_.Filter Filter Topology CategoryTheory MonoidalCategory
open BSD.P2.Count (Scale)
open scoped NumberField
set_option maxHeartbeats 40000

variable {F : Type} [Field F] [NumberField F] [BSD.Places F]

namespace Stock

open Raw

variable (D : Stock F) {A B C : G F}

abbrev sky := D.soup.infinity

/-- `x` given by a trail. -/
def Flies (x : D.sky.pt A) (w : D.Path A) :=
  ∀ t : ℝ, 0 ≤ t → Has (ev t x) (D.stop w t)

variable {D} {x x' : D.sky.pt A} {w : D.Path A} {p q : ℝ}
  {y : D.sky.pt B} {z : D.Path B}

lemma Stem.flies (h : D.Stem w) : ∃ x, D.Flies x w := by
  obtain ⟨x,e⟩ := realizes (h.ray D.broth) (h.zero _) (h.near _ zero_le_one)
  exact ⟨x,fun _ ht => by rw [e _ ht]; exact h.has _ ht⟩

lemma flies_zero : D.Flies (0 : D.sky.pt A) (fun _ _ _ => 0) := by
  intro t _
  rw [ev_zero]
  exact has_zero

namespace Flies
variable (h : D.Flies x w)
include h

lemma unique (k : D.Flies x' w) : x = x' :=
  ev_ext fun _ ht => (h _ ht).unique (k _ ht)

lemma shift (c) : D.Flies (shift c x) (fun v e t => shift (t*c) (w v e t)) := by
  intro t ht
  rw [ev_shift ht]
  exact (h _ ht).shift _

lemma act (e : A ≅ B) : D.Flies (e ◃ x) (Trail.sym w e) := by
  intro t ht
  rw [ev_act]
  exact (h _ ht).act _

lemma ten (k : D.Flies y z) : D.Flies (x ⊗ₛ y) (Trail.tensor w z) := by
  intro t ht
  rw [ev_ten]
  exact (h _ ht).ten (k _ ht)

lemma blk (k : D.Flies y z) (s : SumFrame A B C) :
    D.Flies s⟬x,y⟭ (fun v e t => s⟬w v e t, z v e t⟭) := by
  intro t ht
  rw [ev_blk]
  exact (h _ ht).blk (k _ ht) s

lemma scale {c} (hc : 0 ≤ c) : D.Flies (scale c x) (Trail.dil w c) := by
  intro t ht
  rw [ev_scale ht]
  exact h _ (mul_nonneg hc ht)

lemma dir (hw : D.Stem w) : hw.dir D.broth = skyRay x := by
  refine Direction.ext _ _ 0 fun t ht => ?_
  rw [hw.dir_flow _ ht]
  exact (hw.has _ ht).unique (h _ ht)

end Flies

lemma flies_test (D : Stock F) (m : Test A) :
    ∃ w, D.Flies (m.eval D.sky) w ∧ Tester w := by
  induction m with
  | zero _ => exact ⟨_,flies_zero,.zero⟩
  | act e _ ih =>
    obtain ⟨_,h,k⟩ := ih
    exact ⟨_,h.act e,k.sym _⟩
  | shift c _ ih =>
    obtain ⟨_,h,k⟩ := ih
    exact ⟨_,h.shift c,k.shift _⟩
  | ten _ _ i j =>
    obtain ⟨_,h,k⟩ := i
    obtain ⟨_,g,r⟩ := j
    exact ⟨_,h.ten g,k.tensor r⟩
  | blk s _ _ i j =>
    obtain ⟨_,h,k⟩ := i
    obtain ⟨_,g,r⟩ := j
    exact ⟨_,h.blk g s,k.blk r s⟩

/-- Price certificate. -/
def Fare (x : D.sky.pt A) (p : ℝ) := ∃ w, D.Flies x w ∧ Gen w p

lemma fare_test (D : Stock F) (m : Test A) : Fare (m.eval D.sky) 0 :=
  (D.flies_test m).imp fun _ ⟨h,k⟩ => ⟨h,.tester k⟩

lemma fare_zero : Fare (0 : D.sky.pt A) 0 :=
  D.fare_test (.zero A)

lemma Fare.ten (h : Fare x p) (k : Fare y q) : Fare (x ⊗ₛ y) (p+q) := by
  obtain ⟨_,h,j⟩ := h
  obtain ⟨_,k,l⟩ := k
  exact ⟨_,h.ten k,j.tensor l⟩

lemma Fare.scale (h : Fare x p) {c} (hc : 0 ≤ c) : Fare (scale c x) (c*p) := by
  rcases hc.eq_or_lt with rfl | hc'
  · rw [zero_mul,scale_zero]; exact fare_zero
  obtain ⟨_,h,j⟩ := h
  exact ⟨_,h.scale hc,j.dil hc'⟩

/-- Shading the cone. -/
abbrev project (D : Stock F) (s : D.Color) := s.project.infinity

lemma project_test (D : Stock F) (s : D.Color) (m : Test A) :
    (D.project s).map (m.eval _) = m.eval _ := by
  induction m <;> simp [*]

lemma Flies.dir_project (h : D.Flies x w) (hw : D.Stem w) (s : D.Color) :
    hw.dir s.ink = skyRay ((D.project s).map x) := by
  refine Direction.ext _ _ 0 fun t ht => ?_
  rw [hw.dir_flow _ ht, ← ev, project, FilterMap.ev_infinity]
  exact (hw.has _ ht).unique ((h _ ht).color s)

lemma Fare.agrees (h : Fare x p) (s : D.Color) : Match (D.project s) x := by
  intro m
  obtain ⟨_,h,j⟩ := h
  obtain ⟨_,k,l⟩ := D.flies_test m
  have e := (of_gen j).sync (of_gen (.tester l)) j l s
  rw [k.dir_project, h.dir_project, pair_skyRay, project_test, k.dir, h.dir,
    pair_skyRay] at e
  rw [pair_comm, e, pair_comm]

variable (D)

lemma strong : Strong D.project := by
  intro A x hx hs
  have ce : Centered (ev 1 x) := by
    refine Bowl.centered (by simp [hx]) (fun s => ?_) (near_ev 1 x)
    rw [← FilterMap.ev_infinity, vol_ev zero_le_one, hs, mul_zero]
  rw [Centered, cross, ten_zero_zero, ← ev_ten] at ce
  rw [Centered, cross, ten_zero_zero]
  simpa only [norm_ev zero_le_one, one_mul] using ce

lemma star : Star D.project (fun _ => {x | ∃ p, Fare x p}) where
  test m := ⟨_,D.fare_test m⟩
  ten := by rintro _ _ _ _ ⟨_,h⟩ ⟨_,k⟩; exact ⟨_,h.ten k⟩
  scale := by
    rintro _ _ ⟨_,h⟩ t
    rw [← scale_max]
    exact ⟨_,h.scale (le_max_right ..)⟩
  flashed := by rintro _ _ ⟨_,h⟩; exact h.agrees

def pool := D.star.expand.choose

lemma full : Full D.project D.pool := D.star.expand.choose_spec.2

def zone : D.sky.Region where
  set := D.pool
  zero_mem := D.full.zero
  sup_mem h k := (D.full.lattice D.strong h k).1
  inf_mem h k := (D.full.lattice D.strong h k).2
  shift_mem _ _ h := D.full.shifts h _
  act_mem e _ h := D.full.act h e
  ten_mem := D.full.ten
  blk_mem e := D.full.blk D.strong e
  proj_mem e := D.full.project e
  restr_mem e := D.full.restrict e

abbrev norms := D.zone.raw

lemma Fare.mem {D : Stock F} {x : D.sky.pt A} (h : Fare x p) : x ∈ D.zone.set A :=
  D.star.expand.choose_spec.1 A ⟨_,h⟩

instance : D.norms.Geo := geo_of_allTight _ fun A => (D.full.closed A).completeSpace_coe

instance : D.norms.Conical :=
  D.zone.conical (fun t _ h => D.full.scale h t)

instance : D.norms.Factor :=
  factor_of_center (fun a ha =>
    show Centered a.1 from
      D.strong a.1 ha (fun s => ((D.full.flashed a.2 s).volume).trans ha))

lemma obeys {L : Law}
    (h : ∀ v : D.Spot, ∀ z : Site v.val, (stage D.σ z).geo.Obeys L) :
    D.norms.Obeys L :=
  D.zone.emb.obeys (obeys_infinity (Bowl.obeys _ _ (fun _ _ => h _ _)))

lemma val_test (m : Test A) : (m.eval D.norms).1 = m.eval D.sky := by
  induction m <;> simp [*]

lemma paid_test (m : Test A) : Fare (m.eval D.norms).1 0 :=
  D.val_test m ▸ D.fare_test m

/-- Each local specialization is one of these. -/
structure Port where
  loc : Raw (G F)
  [geo : loc.Geo]
  R {A : G F} : D.norms.pt A → loc.pt A
  dist_R {A : G F} (x y : D.norms.pt A) : dist (R x) (R y) ≤ dist x y
  norm_R {A : G F} (x : D.norms.pt A) : dist 0 (R x) = dist 0 x
  R_shift {A : G F} (t) (x : D.norms.pt A) : R (shift t x) = shift t (R x)
  R_act {A B : G F} (e : A ≅ B) (x : _) : R (e ◃ x) = e ◃ R x
  R_ten {A B : G F} (x : D.norms.pt A) (y : D.norms.pt B) :
    R (x ⊗ₛ y) = R x ⊗ₛ R y
  R_blk {A B C : G F} (s : SumFrame A B C) (x : _) (y : _) :
    R s⟬x, y⟭ = s⟬R x, R y⟭

attribute [instance] Port.geo

/-- Specialization into a shaded mixture. -/
abbrev dock (s : D.Color) : D.Port where
  loc := D.pot.mixSpace s.ink
  R a := ev 1 ((D.project s).map a.1)
  dist_R a b := by
    apply (dist_ev zero_le_one ..).trans
    rw [one_mul,D.full.isometry_on D.strong _ a.2 b.2]
    exact le_rfl
  norm_R a := by
    rw [norm_ev zero_le_one, one_mul, ← (D.project s).map_zero,
      D.full.isometry_on D.strong _ (D.zone.zero_mem _) a.2]
    rfl
  R_shift _ _ := by simp
  R_act _ _ := by simp
  R_ten _ _ := by simp
  R_blk _ _ _ := by simp

lemma dock_scale (s : D.Color) (t) (a : D.norms.pt A) :
    (D.dock s).R (scale t a) = ev t ((D.project s).map a.1) := by
  change ev 1 _ = _
  simp

lemma dock_has {a : D.norms.pt A} (s : D.Color) (h : D.Flies a.1 w) {t} (ht : 0 ≤ t) :
    Has ((D.dock s).R (scale t a)) (D.stop w t) := by
  rw [dock_scale,project,FilterMap.ev_infinity]
  exact (h _ ht).color _

/-- Dummy local. -/
abbrev home : D.Port where
  loc := D.norms
  R := id
  dist_R _ _ := le_rfl
  norm_R _ := rfl
  R_shift _ _ := rfl
  R_act _ _ := rfl
  R_ten _ _ := rfl
  R_blk _ _ _ := rfl

abbrev arrival (v : D.Spot) := D.dock (D.spot v)

open Classical in
def port (v : FPlace F) : D.Port :=
  if h : v ∈ D.s then D.arrival ⟨v,h⟩ else D.home

lemma port_spot (v : D.Spot) : D.port v.val = D.arrival v :=
  _root_.dite_eq_left v.property

lemma port_out {v} (hv : v ∉ D.s) : D.port v = D.home :=
  _root_.dite_eq_right hv

/-! ## Local seats

Relate points on an active local space with their representatives
on the individual sites supporting the measure.
-/

variable {D}

def fitPort {l k : D.Port} (h : l = k) : l.loc.Embedding k.loc (𝟭 _) 1 :=
  h ▸ Embedding.refl _

lemma fit_R {l k : D.Port} (h : l = k) (x : D.norms.pt A) :
    (fitPort h).map (l.R x) = k.R x := by subst k; rfl

variable (D)

abbrev here (v : D.Spot) := fitPort (D.port_spot v).symm

abbrev Bar (v : D.Spot) (A : G F) := ∀ z : Site v.val, (stage D.σ z).geo.pt A

def Heard (v : D.Spot) (a : (D.port v.val).loc.pt A) (u : D.Bar v A) :=
  ∃ b : (D.arrival v).loc.pt A, (D.here v).map b = a ∧ ∃ r, Has b r ∧ r v = u

lemma heard_zero (v : D.Spot) : D.Heard v (0 : (D.port v.val).loc.pt A) (fun _ => 0) :=
  ⟨0,(D.here v).map_zero A,_,has_zero,rfl⟩

lemma heard_flies (v : D.Spot) {a : D.norms.pt A} (h : D.Flies a.1 w)
    {t} (ht : 0 ≤ t) :
    D.Heard v ((D.port v.val).R (scale t a)) (D.stop w t v) :=
  ⟨_,fit_R _ _,_,D.dock_has (D.spot v) h ht,rfl⟩

lemma exists_heard (v : D.Spot) (u : D.Bar v A) {c : ℝ}
    (h : ∀ᶠ n in D.σ.f, ∀ r, dist 0 (u ⟨n,r⟩) ^ 2 ≤ c) :
    ∃ a, D.Heard v a u := by
  classical
  let r : D.Note A := Function.update (β := (D.Bar · A)) (fun _ _ => 0) v u
  have e : r v = u := Function.update_self ..
  refine ⟨_, D.cook (D.drop v) r,rfl,r,?_,e⟩
  apply Bowl.sung_of_bound (c := c)
  filter_upwards [D.fst_lim.eventually h] with i hi
  simpa [spot,drop,Ash.map_apply,Function.comp_def,tune,e] using (i.2 v).le hi

namespace Heard
variable {D} {v : D.Spot} {a a' : (D.port v.val).loc.pt A} {b : (D.port v.val).loc.pt B}
  {u u' : D.Bar v A} {j : D.Bar v B} (h : D.Heard v a u)
include h

lemma eq (k : D.Heard v a' u')
    (e : ∀ᶠ n in D.σ.f, ∀ r, u ⟨n,r⟩ = u' ⟨n,r⟩) : a = a' := by
  obtain ⟨_,rfl,_,h,rfl⟩ := h
  obtain ⟨_,rfl,_,k,rfl⟩ := k
  refine congrArg _ (h.sung.eq_of_ae k.sung ?_)
  filter_upwards [D.fst_lim.eventually e] with i hi w hw
  obtain ⟨_,rfl⟩ := D.drop_support hw
  exact hi _

lemma dist_sq (k : D.Heard v a' u')
    {r : ℝ} {f : ℕ → ℝ} (hf : Tendsto f D.σ.f (𝓝 r))
    (e : ∀ᶠ n in D.σ.f, ∀ s, dist (u ⟨n,s⟩) (u' ⟨n,s⟩)^2 = f n) :
    dist a a' ^ 2 = r := by
  obtain ⟨_,rfl,_,h,rfl⟩ := h
  obtain ⟨_,rfl,_,k,rfl⟩ := k
  erw [(D.here v).dist_map,one_mul]
  refine tendsto_nhds_unique_of_eventuallyEq (h.sung.dist_lim k.sung) (hf.comp D.fst_lim) ?_
  filter_upwards [D.fst_lim.eventually e] with i hi
  simp [spot,drop,Ash.map_apply,Function.comp_def,tune,show ∀ s, _ from fun s => hi s]

lemma centered
    (e : ∀ᶠ n in D.σ.f, ∀ s, vol (u ⟨n,s⟩) = 0) : Centered a := by
  obtain ⟨_,rfl,_,h,rfl⟩ := h
  refine ((D.here v).centered_map _).mpr ?_
  refine tendsto_nhds_unique_of_eventuallyEq (h.sung.cross_lim h.sung) tendsto_const_nhds ?_
  filter_upwards [D.fst_lim.eventually e] with i hi
  simp [spot,drop,Ash.map_apply,Function.comp_def,tune,show ∀ s, _ from fun s => hi s]

lemma shift (t) : D.Heard v (shift t a) (fun z => shift t (u z)) := by
  obtain ⟨w,rfl,_,h,rfl⟩ := h
  exact ⟨_,by have e := (D.here v).map_shift t w; rw [one_mul] at e; exact e,_,h.shift _,rfl⟩

lemma act (e : A ≅ B) : D.Heard v (e ◃ a) (fun z => e ◃ u z) := by
  obtain ⟨_,rfl,_,h,rfl⟩ := h
  exact ⟨_,(D.here v).map_act e _,_,h.act _,rfl⟩

lemma blk (k : D.Heard v b j) (s : SumFrame A B C) :
    D.Heard v s⟬a,b⟭ (fun z => s⟬u z, j z⟭) := by
  obtain ⟨_,rfl,_,h,rfl⟩ := h
  obtain ⟨_,rfl,_,k,rfl⟩ := k
  exact ⟨_,(D.here v).map_blk s _ _,_,h.blk k _,rfl⟩

lemma ten (k : D.Heard v b j) :
    D.Heard v (a ⊗ₛ b) (fun z => u z ⊗ₛ j z) := by
  obtain ⟨_,rfl,_,h,rfl⟩ := h
  obtain ⟨_,rfl,_,k,rfl⟩ := k
  exact ⟨_, ((D.here v).map_ten _ _).trans (Device.act_refl ..), _, h.ten k, rfl⟩

end Heard

end Stock

end BSD.H.Sync

/-!
# Generic height

The fee comparisons imply admissibility in the constructed system.
We can pin down specialization rays on the generators by their
trail representatives.
-/

namespace BSD.H.Sync


open H2 Approx Row CAT
open _root_.Filter Filter Topology CategoryTheory MonoidalCategory
open BSD.P2.Count (Scale)
open scoped NumberField
set_option maxHeartbeats 40000

variable {F : Type} [Field F] [NumberField F] [BSD.Places F]

namespace Stock

open Raw

variable (D : Stock F) {A B C : G F}

/-- The system. -/
abbrev system : System (places F) (G F) where
  gen := D.norms
  loc v := (D.port v).loc
  R v := (D.port v).R
  dist_R v := (D.port v).dist_R
  norm_R v := (D.port v).norm_R
  R_shift v := (D.port v).R_shift
  R_act v := (D.port v).R_act
  R_ten v := (D.port v).R_ten
  R_blk v := (D.port v).R_blk

variable {D}

abbrev Port.sun (P : D.Port) (A) : Solar (D.norms.pt A) (P.loc.pt A) where
  toFun := P.R
  monotone' := monotone_of_blk _ P.R_act P.R_blk _
  shift' := P.R_shift
  norm' := P.norm_R
  dist_le' := P.dist_R

lemma home_sun : D.home.sun A = Solar.id (D.norms.pt A) := rfl

variable {x y : D.norms.pt A} {w z : D.Path A} {p : ℝ}

lemma defect_out (v : FPlace F) (hv : v ∉ D.s) :
    (D.system.solar A v).defect x y = 0 := by
  change ((D.port v).sun A).defect x y = _
  rw [D.port_out hv, home_sun,Solar.defect]
  simp

lemma dock_dir (s : D.Color) (x : D.norms.pt A) :
    ((D.dock s).sun A).dir x = skyRay ((D.project s).map x.1) :=
  Direction.ext _ _ 0 fun t _ => by rw [Solar.dir_flow]; exact D.dock_scale s t x

lemma defect_spot (v : D.Spot)
    (h : D.Flies x.1 w) (k : D.Flies y.1 z)
    (hw : D.Stem w) (hz : D.Stem z) :
    (D.system.solar A v.val).defect x y =
      D.invoice (D.drop v) w z 1 - pair x y := by
  change ((D.port v.val).sun A).defect x y = _
  rw [D.port_spot, arrival, Solar.defect, Solar.J_def, dock_dir, ← h.dir_project hw]
  have e : ((D.dock (D.spot v)).sun A) y = D.route (D.spot v).ink z 1 := by
    rw [← hz.dir_flow _ zero_le_one,k.dir_project]
    rfl
  rw [e]
  rw [show D.drop v = (D.spot v).ink by rfl, hw.invoice_dir]

lemma Q_le (T : Finset (places F)) : D.system.Q T x y ≤ D.system.Q D.s x y := by
  classical
  apply (D.system.Q_mono (Finset.subset_union_left (s₂ := D.s)) x y).trans
  refine ge_of_eq (Finset.sum_subset Finset.subset_union_right (fun v _ hv => ?_))
  rw [defect_out _ hv, mul_zero]

lemma Q_eq
    (h : D.Flies x.1 w) (k : D.Flies y.1 z)
    (hw : D.Stem w) (hz : D.Stem z) :
    D.system.Q D.s x y = D.water * D.invoice D.broth w z 1 - D.water * pair x y := by
  rw [System.Q, ← Finset.sum_attach, ← hw.invoice_sum hz zero_le_one,
    ← D.sum_wf, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [defect_spot v h k hw hz,mul_sub]

lemma Q_bound (T : Finset (places F)) (h : D.Flies x.1 w) (k : D.Flies y.1 z)
    (hw : Gen w p) (hz : Tester z) :
    D.system.Q T x y ≤ p := by
  have hw' := of_gen hw
  have hz' := of_gen (.tester hz)
  apply (Q_le T).trans
  rw [Q_eq h k hw' hz', sub_le_comm]
  have e := hw'.budget hz' D.broth (hw.follows (small _) hz)
  rw [h.dir,k.dir,pair_skyRay,pair_comm] at e
  exact e

variable (D)

lemma admissible : D.system.Admissible (fun x => Fare x.1) where
  test := D.paid_test
  ten h k := h.ten k
  bound := by
    rintro A x p ⟨w,h,hw⟩ T m
    obtain ⟨z,k,hz⟩ := D.flies_test m
    rw [← D.val_test] at k
    exact Q_bound _ h k hw hz

/-- With maximal height. -/
abbrev hall : HSystem (places F) (G F) where
  toSystem := D.system
  h := D.admissible.extend.h
  maximal := D.admissible.extend.maximal

/-! ## Seat calculus

`Flies` in the full cone; `Hovers` for generic points of the system.
-/

variable {D}

namespace Flies

variable {a a' : D.sky.pt A} {b : D.sky.pt B} {u : D.Path B} (h : D.Flies a w)
include h

lemma eq (k : D.Flies a' z)
    (e : ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in D.σ.f, ∀ v s, w v ⟨n,s⟩ t = z v ⟨n,s⟩ t) : a = a' :=
  ev_ext fun t ht => (h _ ht).eq_of_ae (k _ ht) (e t ht)

lemma carry (k : D.Flies b u) {f : A ⟶ B}
    (e : ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in D.σ.f, ∀ v s,
      Carry (w v ⟨n,s⟩ t) f (u v ⟨n,s⟩ t)) :
    Carry a f b :=
  fun _ r => ((h.blk k r).act _).eq (h.blk k r) fun t ht =>
    (e t ht).mono fun _ g v s => g v s r

lemma le (k : D.Flies a' z)
    (e : ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in D.σ.f, ∀ v s, w v ⟨n,s⟩ t ≤ z v ⟨n,s⟩ t) :
    a ≤ a' :=
  carry_id.mp (h.carry k fun t ht => (e t ht).mono fun _ g v s => Carry.of_le (g v s))

lemma dist (k : D.Flies a' z) {r : ℝ}
    (e : ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in D.σ.f, ∀ v s,
      dist (w v ⟨n,s⟩ t) (z v ⟨n,s⟩ t) = t*r) :
    dist a a' = r := by
  refine tendsto_nhds_unique_of_eventuallyEq (limit_dist_ev ..) tendsto_const_nhds ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [(h _ ht.le).dist_eq (k _ ht.le) (e _ ht.le), mul_div_cancel_left₀ _ ht.ne']

lemma volume {r : ℝ} (e : ∀ᶠ n in D.σ.f, ∀ v s, vol (w v ⟨n,s⟩ 1) = r) :
    vol a = r := by
  simpa using (h _ zero_le_one).vol_eq e

end Flies

/-- Representative trail at each site for a generic point of the system. -/
def Hovers (D : Stock F) (x : D.hall.gen.pt A) (w : D.Path A) :=
  D.Flies x.1 w

lemma hovers_zero : D.Hovers (0 : D.hall.gen.pt A) (fun _ _ _ => 0) := flies_zero

lemma hovers_gen (D : Stock F) {w : D.Path A} (h : Gen w p) :
    ∃ x, D.Hovers x w := by
  obtain ⟨x,hx⟩ := (of_gen h).flies
  exact ⟨⟨x,Fare.mem (p := p) ⟨_,hx,h⟩⟩,hx⟩

namespace Hovers

variable {x y : D.hall.gen.pt A} {b : D.hall.gen.pt B} {u : D.Path B}
  (h : D.Hovers x w)
include h

lemma flies : D.Flies x.1 w := h

lemma unique (k : D.Hovers y w) : x = y :=
  Subtype.ext (h.flies.unique k.flies)

lemma eq (k : D.Hovers y z)
    (e : ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in D.σ.f, ∀ v s, w v ⟨n,s⟩ t = z v ⟨n,s⟩ t) :
    x = y := Subtype.ext (h.flies.eq k.flies e)

lemma carry (k : D.Hovers b u) {f : A ⟶ B}
    (e : ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in D.σ.f, ∀ v s,
      Carry (w v ⟨n,s⟩ t) f (u v ⟨n,s⟩ t)) :
    Carry x f b :=
  fun _ r => Subtype.ext (h.flies.carry k.flies e r)

lemma act (e : A ≅ B) : D.Hovers (e ◃ x) (Trail.sym w e) := h.flies.act e

lemma ten (k : D.Hovers b u) : D.Hovers (x ⊗ₛ b) (Trail.tensor w u) :=
  h.flies.ten k.flies

lemma scale {t} (ht : 0 ≤ t) : D.Hovers (scale t x) (Trail.dil w t) := by
  rw [Hovers,Region.val_scale]
  exact h.flies.scale ht

lemma price (k : Gen w p) : D.hall.h x ≤ ↑p :=
  D.admissible.extend_le ⟨_,h,k⟩

lemma hears_scale (v : D.Spot) {t} (ht : 0 ≤ t) :
    D.Heard v (D.hall.R v.val (CAT.scale t x)) (D.stop w t v) :=
  D.heard_flies v h ht

lemma hears (v : D.Spot) :
    D.Heard v (D.hall.R v.val x) (D.stop w 1 v) := by
  simpa only [scale_one] using h.hears_scale v zero_le_one

lemma centered (k : ∀ᶠ n in D.σ.f, ∀ v s, vol (w v ⟨n,s⟩ 1) = 0) :
    Centered x :=
  (D.hall.centered_R _ _).mp ((h.hears (Classical.arbitrary _)).centered
    (k.mono fun _ h => h _))

lemma norm_sq {r : ℝ} {f : ℕ → ℝ} (hf : Tendsto f D.σ.f (𝓝 r))
    (e : ∀ᶠ n in D.σ.f, ∀ v s, dist 0 (w v ⟨n,s⟩ 1)^2 = f n) :
    dist 0 x ^ 2 = r := by
  rw [← D.hall.norm_R (Classical.arbitrary D.Spot).val x]
  exact (D.heard_zero _).dist_sq (h.hears _) hf (e.mono fun _ h => h _)

end Hovers

end Stock

end BSD.H.Sync

end OAI.NumberTheory.BirchSwinnertonDyer
