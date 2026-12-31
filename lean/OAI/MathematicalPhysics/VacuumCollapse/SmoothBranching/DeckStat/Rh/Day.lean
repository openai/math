module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Color
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Geometry of a welded pair

Fix a day: offset, setup on the given cylinder, disk plates; scene,
desks etc. Work completely deterministically. This is the link
between the analytic constraint correction and the geometric
conclusions needed for compiling and evolving each deck.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open scoped _root_.Matrix ComplexConjugate Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix
open Ultra Micro Stat _root_.Filter Constraint Stat.Rf CEFE Plane
open Constraint.Change (Jet)
open CEFE.Wave (Pol)
open Bichar (Met)
open PDE (reduce)
open _root_.Set
local notation "G4" => Mat 4 4

local notation "N" => Freq.N
local infixr:25 " ⟶ᵣ " => Line
local notation "M" => Mat 3 3

attribute [local irreducible] GBound
attribute [local instance 1002] Pi.addCommGroup Pi.addCommMonoid Pi.module

open scoped QuickFinite

open Side

structure Photo where
  g : V 3 → G4
  dt : V 3 → G4
  stress : V 3 → G4

def Desk.photo (d : Desk) : Photo := ⟨d.g, d.dt, d.stress⟩

/-- Reader for a density-valued stress from the disk. -/
def readout (g s : G4) := send (sliceCoframe g) (Ri.lower g s)

namespace Photo

variable (p : Photo)

def row (x : V 3) : Frm G4 :=
  Fin.cons (p.dt x) (parts3 p.g x)

def forms (x : V 3) : Stack :=
  (sliceMetric (p.g x), kData (p.g x) (p.row x))

def coded : Pair := encode p.forms

def charge (x : V 3) : V 4 := readout (p.g x) (p.stress x)

structure Accurate (P : Plan) (ℓ : ℝ) (i : Side) (g s : Met) : Prop where
  sliced (x) : Sliced (p.g x)
  symm (x) : (p.dt x).IsSymm
  per : TPer p.g
  per_stress : TPer p.stress
  metric (x) : Ri.region P x → P.cutMetric ℓ i g (tx 0 x) = p.g x
  dt (x) : Ri.region P x → pd 0 (P.cutMetric ℓ i g) (tx 0 x) = p.dt x
  current (x) : Ri.region P x → P.cutMetric ℓ i s (tx 0 x) = Ri.lower (p.g x) (p.stress x)

namespace Accurate

variable {p} {P : Plan} {ℓ : ℝ} {i : Side} {g s : Met}
  (ha : p.Accurate P ℓ i g s) {x : V 3}
include ha

lemma row_symm (x) (a) : (p.row x a).IsSymm := by
  rw [row]
  cases a using Fin.cases with
  | zero => rw [Fin.cons_zero]; exact ha.symm x
  | succ _ =>
    rw [Fin.cons_succ]
    exact pd_symm (.of_forall fun y => (ha.sliced y).isSymm) _

lemma valid : Constraint.Valid p.forms := by
  apply valid_iff.mpr
  intro x
  refine ⟨(ha.sliced x).sliceMetric_posDef, ?_⟩
  ext j k
  change -(2:ℝ)⁻¹ * ∑ l, _ * (_ + _ - p.row x l k.succ j.succ)
       = -(2:ℝ)⁻¹ * ∑ l, _ * (_ + _ - p.row x l j.succ k.succ)
  congr 1
  exact Finset.sum_congr rfl fun l _ => by rw [add_comm, (ha.row_symm x l).apply]

lemma valid_coded : Constraint.Valid p.coded :=
  Change.encode_valid ha.valid

lemma per_charge : TPer p.charge := by
  intro y k; rw [charge, charge, ha.per, ha.per_stress]

lemma charge_eq (hx : Ri.region P x) :
    p.charge x = P.cutCharge ℓ i g s x := by
  rw [Plan.cutCharge, ha.metric x hx, ha.current x hx]
  rfl

lemma forms_eq [Plane.API] {n} (hn : 1 ≤ n) (hg : P.Clean n ℓ g)
    (hx : P.ρ x < 4*P.D) :
    p.forms x = P.cutData ℓ i g x := by
  have he : (fun y => P.cutMetric ℓ i g (tx 0 y)) =ᶠ[𝓝 x] p.g :=
    (P.continuous_ρ.continuousAt.eventually (gt_mem_nhds hx)).mono fun y hy =>
      ha.metric y (le_of_lt hy)
  have hd := (hg.metric i x).contDiffAt.differentiableAt (by exact_mod_cast (show n ≠ 0 by omega))
  have hp : parts (P.cutMetric ℓ i g) (tx 0 x) = p.row x := by
    funext j
    cases j using Fin.cases with
    | zero => rw [row, Fin.cons_zero]; exact ha.dt x hx.le
    | succ j =>
      rw [parts, ← pd_tx_right hd, row, Fin.cons_succ, parts3, pd, he.fderiv_eq]
      rfl
  rw [Plan.cutData, Plane.API.sliceData_eq _ _ _ (hg.sliced_cut i x),
      ha.metric x hx.le, hp]
  rfl

end Accurate
end Photo

structure Day extends Slate where
  ℓ : ℝ
  δ : ℝ
  zone : Set (V 4)
  g : Met
  b : Glow

namespace Day

variable (d : Day)

/-- The photos are actual full fields; we encode them and subtract
encoded background fields. Then add encoded setup base. -/
def takes (p : Side → Photo) : Takes :=
  fun i => d.a i + ((p i).coded - (d.desk i).photo.coded)

structure Fit : Prop where
  setup : d.toSetup.Good 6 d.P d.ℓ d.δ d.zone d.g d.b
  base (i) : (d.desk i).photo.Accurate d.P d.ℓ i d.g (cylDefect d.g d.b)

structure Live (p : Side → Photo) (u : Met) : Prop extends Fit d where
  clean : d.P.Clean 3 d.ℓ u
  vac {z} : z ≠ 0 → z ∈ d.zone → Coord.einstein u z = 0
  actual (i) : (p i).Accurate d.P d.ℓ i u (Coord.einstein u)

namespace Fit

variable {d} (hf : d.Fit) (i : Side) {x : V 3}
include hf

lemma sound : d.Sound := Scene.sound hf.setup le_rfl
lemma room : Room d.P := hf.sound.room

lemma forms [Plane.API] (hx : d.P.ρ x < 4*d.P.D) :
    (d.desk i).photo.forms x = d.base i x :=
  ((hf.base i).forms_eq (by decide) hf.setup.clean hx).trans
    ((hf.setup.base i).chamber hx.le).1.symm

lemma charge (hx : Ri.region d.P x) :
    (d.desk i).photo.charge x = (d.slab i).baseMom x :=
  ((hf.base i).charge_eq hx).trans ((hf.setup.base i).chamber hx).2.2.symm

lemma slice [Plane.API] (hx : X d.P x ≠ 0) :
    (d.desk i).h x = d.H i x := by
  have h := hf.room.X_on hx
  have ha : (d.desk i).h (reduce x) = (d.desk i).h x :=
    congrArg sliceMetric (per_rep (hf.base i).per x)
  rw [← ha, ← per_rep (hf.sound.per_H i)]
  exact congrArg Prod.fst (hf.forms i (show reach d.P x < 4*d.P.D by rarith [h, hf.room.D]))

lemma bright (hx : Ri.region d.P x) (η) :
    Ri.onDisk d.P d.ℓ d.g d.b i (x, η) = d.B i x η :=
  congrFun ((hf.setup.base i).chamber hx).2.1.symm η

end Fit

namespace Live

variable {d} {p : Side → Photo} {u : Met} (hl : d.Live p u) (i : Side) {x : V 3}
include hl

lemma symm [SecondAPI] :
    Constraint.IsSymm (d.takes p i) :=
  (Change.encode_valid (hl.sound.valid i)).1.add
    ((hl.actual i).valid_coded.1.sub (hl.base i).valid_coded.1)

lemma zone (hx : d.P.ρ x ∈ Icc d.P.D (4*d.P.D)) :
    d.P.cut d.ℓ i (tx 0 x) ∈ d.zone :=
  interior_subset ((hl.setup.base i).outer hx)

lemma zero (hx : d.P.ρ x ∈ Icc d.P.D (4*d.P.D)) :
    d.P.cutCharge d.ℓ i u (Coord.einstein u) x = 0 :=
  d.P.cutCharge_zero u (hl.vac (hl.clean.ne i x) (hl.zone i hx))

lemma take_cut [Plane.API] (hx : d.P.ρ x < 4*d.P.D) :
    d.takes p i x = encode (d.P.cutData d.ℓ i u) x := by
  change enc (d.base i x) + (enc ((p i).forms x) - enc ((d.desk i).photo.forms x)) = _
  rw [hl.forms i hx, (hl.actual i).forms_eq (by decide) hl.clean hx, add_sub_cancel]; rfl

lemma valid_cut [SecondAPI] : Constraint.Valid (d.P.cutData d.ℓ i u) :=
  valid_iff.mpr (hl.clean.valid (by decide) i)

lemma cd_cut [SecondAPI] :
    ContDiff ℝ 2 (d.P.cutData d.ℓ i u) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  simpa only [Nat.cast_ofNat, Function.comp_def] using
    (hl.clean.cdData (k := 2) (by decide) i x).comp x (contDiffAt_const.prodMk contDiffAt_id)

end Live
end Day

section
variable [Change.API]

lemma demand_vac {d : Data} (hv : Constraint.Valid d)
    (hc : ContDiff ℝ 2 d) (x) :
    Cof.mill.demand (encode d) x = 0 ↔ d.VacAt x := by
  rw [Cof.demand_encode hv hc.contDiffAt, Constraint.res_zero _ hv, mul_zero]
  exact ⟨fun h => ⟨valid_iff.mp hv x, h.1, h.2⟩, fun h => ⟨h.ham, h.mom⟩⟩

namespace Mix

variable {s : Scene} {y : Takes} {w : Weld} {n} (hm : Mix s y w n)
  (hr : Room s.P) (i : Side) {x : V 3}
include hm

lemma read (x) : dec (encode (w.d i) x) = w.d i x :=
  congrFun (Change.decode_encode (hm.valid i)) x

lemma off (hx : x ∉ yard s.P) : encode (w.d i) x =
    s.a i x + X s.P x • (y i x - s.a i x) := by
  obtain ⟨z, hz, h⟩ := hm.together
  rw [h]
  change _ + orient i (z x) = _
  rw [show z x = 0 from not_ne_iff.mp fun hn => hx (hz hn), (orient_linear i).map_zero, add_zero]
  rfl

include hr

lemma inside (hx : reach s.P x ≤ 2*s.P.D) :
    encode (w.d i) =ᶠ[𝓝 x] y i := by
  have hx' : reach s.P x < 5*s.P.D/2 := by rarith [hx, hr.D]
  filter_upwards [(closed_yard _).isOpen_compl.eventually_mem (hr.yard_near hx),
    (ct_reach _).continuousAt.eventually (gt_mem_nhds hx')] with t ht h
  rw [hm.off i ht, hr.X_low (le_of_lt h), one_smul, add_sub_cancel]

omit hr in
lemma far [SecondAPI] (hs : s.Sound) (hx : s.P.R/3 ≤ reach s.P x) :
    w.d i x = s.base i x ∧ w.L i x = 1 := by
  have hr := hs.room
  refine ⟨?_, hm.out i x (hr.turn_high (by rarith [hr.R, hx]))⟩
  rw [← hm.read, hm.off i (hr.yard_far hx), hr.X_high (by rarith [hx, hr.gap, hr.D]),
      zero_smul, add_zero]
  exact congrFun (Change.decode_encode (hs.valid i)) x

end Mix

namespace Day.Live

variable {d : Day} {p : Side → Photo} {u : Met} {w : Weld} {n}
  (hl : d.Live p u) (hm : Mix d.toScene (d.takes p) w n) (i : Side) {x : V 3}
variable [Plane.API] [SecondAPI]
include hl hm

lemma seam (hx : d.P.ρ x ≤ 2*d.P.D) :
    w.d i =ᶠ[𝓝 x] d.P.cutData d.ℓ i u := by
  have hr := hl.room
  have he := hm.inside hr i (x := x) (by rw [hr.reach_eq (x := x) (by rarith [hx, hr.gap, hr.D])]; exact hx)
  have hx' : d.P.ρ x < 4*d.P.D := by rarith [hx, hr.D]
  filter_upwards [he, d.P.continuous_ρ.continuousAt.eventually (gt_mem_nhds hx')] with t he ht
  rw [← hm.read, he, hl.take_cut i ht]
  exact congrFun (Change.decode_encode (hl.valid_cut i)) t

lemma common (hx : d.P.ρ x ∈ Icc d.P.D d.P.R) :
    w.d future x = (w.d past).flipK x := by
  have hr := hl.room
  have ha : d.a future x = orient future (d.a past x) :=
    (congrArg enc (hl.setup.common hx).1).trans (enc_swap _)
  have hd (hX : X d.P x ≠ 0) : d.takes p future x = orient future (d.takes p past x) := by
    have ht := hr.X_on hX
    rw [hr.reach_eq hx.2] at ht
    have hx' : d.P.ρ x < 4*d.P.D := by rarith [ht, hr.D]
    have hmrg : 2*d.P.B < d.P.ρ x :=
      lt_of_lt_of_le (by rw [Plan.D]; rarith [hl.clean.large]) hx.1
    rw [hl.take_cut future hx', hl.take_cut past hx']
    exact (congrArg enc (hl.clean.cutData_merge (by decide) hmrg)).trans (enc_swap _)
  have hxw : encode (w.d future) x = orient future (encode (w.d past) x) := by
    obtain ⟨z, -, hz⟩ := hm.together
    rw [hz, hz]
    simp only [Scene.merge, splice, Pi.add_apply, Pi.smul_apply', Pi.sub_apply,
      Function.comp_apply, (orient_linear future).map_add,
      (orient_linear future).map_smul, (orient_linear future).map_sub, ha]
    by_cases hX : X d.P x = 0
    · rw [hX, zero_smul, zero_smul]; rfl
    rw [hd hX]; rfl
  change _ = swap (w.d past x)
  rw [← hm.read future, hxw, ← hm.read past]
  exact dec_swap _

variable [InitialAPI] [CurvatureAPI]

omit hm in
lemma target (hx : d.P.ρ x ∈ Icc d.P.D d.P.R) :
    Cof.mill.target (X d.P) (Z d.P) (d.a i) (d.takes p i) x = 0 := by
  have hr := hl.room
  have he := hr.reach_eq hx.2
  change X d.P x • Cof.mill.demand (d.takes p i) x +
    Z d.P x • Cof.mill.demand (d.a i) x = _
  rw [← add_zero (0:Bill)]
  congr 1
  · by_cases hX : X d.P x = 0
    · rw [hX, zero_smul]
    have ht := hr.X_on hX
    rw [he] at ht
    have hx' : d.P.ρ x < 4*d.P.D := by rarith [ht, hr.D]
    have hm : d.takes p i =ᶠ[𝓝 x] encode (d.P.cutData d.ℓ i u) :=
      (d.P.continuous_ρ.continuousAt.eventually (gt_mem_nhds hx')).mono fun _ h => hl.take_cut i h
    have e : Cof.mill.demand (d.takes p i) x =
        Cof.mill.demand (encode (d.P.cutData d.ℓ i u)) x := by
      simp only [Mill.demand, Pi.add_apply, Mill.lower, Function.comp_apply, L_congr hm, jet_congr hm]
    have hv : (d.P.cutData d.ℓ i u).VacAt x := by
      apply (charge_zero_iff_vac (valid_iff.mp (hl.valid_cut i) x)).mp
      rw [← hl.clean.cutCharge_einstein (by decide)]
      exact hl.zero i ⟨hx.1, hx'.le⟩
    rw [e, (demand_vac (hl.valid_cut i) (hl.cd_cut i) x).mpr hv, smul_zero]
  · by_cases hz : Z d.P x = 0
    · rw [hz, zero_smul]
    have ht := hr.Z_on hz
    rw [he] at ht
    have hv := hl.setup.vac (by decide) i ⟨ht.le, hx.2⟩
    rw [Scene.a, (demand_vac (hl.sound.valid i) (hl.sound.cd_base i) x).mpr hv, smul_zero]

lemma vacuum (hn : 2 ≤ n) (hx : d.P.ρ x ∈ Ioo d.P.D d.P.R) :
    (w.d i).VacAt x := by
  have hv : (w.d past).VacAt x := by
    apply (demand_vac (hm.valid past) ((hm.data past).of_le (by exact_mod_cast hn)) x).mp
    rw [hm.demand]
    exact hl.target past (Ioo_subset_Icc_self hx)
  cases i
  · exact hv
  · exact hv.flipK.congr (((isOpen_Ioo.preimage d.P.continuous_ρ).eventually_mem hx).mono
      fun _ h => hl.common hm (Ioo_subset_Icc_self h))

theorem good (hn : 2 ≤ n) : w.Good n d.P d.ℓ d.toSetup d.zone u := by
  have hr := hl.room
  have sub : Ico (2*d.P.D) (d.P.R/2) ⊆ Ioo d.P.D d.P.R :=
    fun _ hy => ⟨by rarith [hr.D, hy.1], by rarith [hr.R, hy.2]⟩
  exact {
    clean := hl.clean
    vacuum := hl.vac
    regular := fun i x _ => ⟨(hm.data i).contDiffAt, valid_iff.mp (hm.valid i) x,
      (hm.cd i).contDiffAt, hm.boost i x⟩
    seam := fun i => hl.seam hm i
    vac := fun i _ hx => hl.vacuum hm i hn (sub hx)
    common := fun hx => hl.common hm (Ioo_subset_Icc_self (sub hx))
    outer := fun i x hx => hm.far i hl.sound (by
      rw [hr.reach_eq (x := x) (by rarith [hr.R, hx.2])]
      exact hx.1.le)
  }

end Day.Live
end

/-! ## Reading the compiled fields

On the torus, the difference in split spatial fields from background
is entirely a difference in legs and spins, computed by the boost
formulas (regular functions of data, rotation and selected derivatives).
And the difference in temporal current is entirely given by reading
the current in our chamber photos and rotating it.
-/

def legField (d : Data) (l : V 3 → G4) (x : V 3) :=
  boostLeg (d.h x) (l x)

def spinField (d : Data) (l : V 3 → G4) (x : V 3) :=
  boostGamma (d.h x) (l x) (d.k x) (parts3 d.h x) (parts3 l x)

private lemma gather_leg (a : RawSp) (e e' : Sp3 (V 4)) (s s' : Sp3 LorAlg) (m : V 4) :
    F.gather (insertLegGamma a e s - insertLegGamma a e' s') 0 m =
      (legLo (e-e'), spinHi (s-s') + momHi m) := by
  refine Prod.ext ?_ ?_
  · exact Prod.ext (sub_self a.I) (Prod.ext
      (funext fun i => Prod.ext (sub_self (a.A i).lam) (Prod.ext rfl
        (sub_self ((a.A i).p, (a.A i).γ)))) rfl)
  · exact Prod.ext ((sub_self a.r).trans (add_zero _).symm)
      (Prod.ext ((funext fun i => sub_sub_sub_cancel_right (s i) (s' i) (a.A i).γ).trans
        (add_zero _).symm) (zero_add m).symm)

lemma gather_insert (a : RawSp) (d d' : Data) (l l' : V 3 → G4)
    (x : V 3) (m : V 4) :
    F.gather (insertBoost a d l x - insertBoost a d' l' x) 0 m =
      (legLo (legField d l x - legField d' l' x),
        spinHi (spinField d l x - spinField d' l' x) + momHi m) := by
  exact gather_leg a (legField d l x) (legField d' l' x)
    (spinField d l x) (spinField d' l' x) m

lemma per_parts {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 3 → E} (hf : TPer f) : TPer (parts3 f) :=
  fun x k => funext fun i => per_pd hf i x k

lemma insert_rep (a : RawSp) {d : Data} {l : V 3 → G4}
    (hd : TPer d) (hl : TPer l) (x) :
    insertBoost a d l (reduce x) = insertBoost a d l x := by
  have hh : TPer d.h := fun y k => congrArg Prod.fst (hd y k)
  have hk : TPer d.k := fun y k => congrArg Prod.snd (hd y k)
  simp only [insertBoost, per_rep hh, per_rep hk, per_rep hl,
    per_rep (per_parts hh), per_rep (per_parts hl)]

section
variable [Plane.API] [SecondAPI] [Change.API]

namespace Day.Fit

variable {d : Day} {y : Takes} {w : Weld} {n}
  (hf : d.Fit) (hm : Mix d.toScene y w n)
include hf hm

lemma sp (i) (x) :
    (w.compile d.P d.toSetup i).sp x - ((d.slab i).old x).toSplit =
      insertBoost ((d.slab i).old x) (w.d i) (w.L i) x -
      insertBoost ((d.slab i).old x) (d.base i) 1 x := by
  have ho := (hf.setup.slabs i).perOld.reduce x
  simp only [Weld.compile, ho]
  split
  · rename_i hx
    rw [insert_rep _ (hm.per_data i) (hm.per i)]
    refine congrArg (insertBoost ((d.slab i).old x) (w.d i) (w.L i) x - ·) ?_
    have ho' : (d.slab i).old x = adm 0 (d.base i) (reduce x) :=
      ho.symm.trans ((hf.setup.base i).canonical (by linarith only [hx, hf.room.R]))
    rw [← insert_rep _ (hf.sound.per_base i) (show TPer (1 : V 3 → G4) from fun _ _ => rfl),
        ho']
    exact (insertBoost_one _ _).symm
  · rename_i hx
    have hr : d.P.R / 3 < reach d.P x := by
      unfold reach; linarith only [hx, hf.room.R]
    have h := ((ct_reach d.P).continuousAt.eventually (lt_mem_nhds hr)).mono
      fun _ hx => hm.far i hf.sound (le_of_lt hx)
    exact (sub_self _).trans (sub_eq_zero.mpr
      (insertBoost_congr rfl (h.mono fun _ h => h.1) (h.mono fun _ h => h.2))).symm

end Day.Fit
end

def Day.meter (d : Day) (p : Side → Photo) (w : Weld) (i : Side) (x : V 3) :=
  X d.P x • (w.L i x *ᵥ (p i).charge x - (d.desk i).photo.charge x)

namespace Day.Live

variable [Plane.API] [Change.API] [InitialAPI] [SecondAPI] [CurvatureAPI]
  {d : Day} {p : Side → Photo} {u : Met} {w : Weld} {n}
  (hl : d.Live p u) (hm : Mix d.toScene (d.takes p) w n)
  (hn : 2 ≤ n)
include hl hm hn

lemma mom_cube (i) (x) (hx : reduce x = x) :
    (w.compile d.P d.toSetup i).mom x - (d.slab i).baseMom x =
      d.meter p w i x := by
  have hw := hl.good hm hn
  have hr := hl.room
  have he : reach d.P x = d.P.ρ x := congrArg _ hx
  rw [Day.meter]
  rcases le_total (d.P.ρ x) (2*d.P.D) with h | h
  · have hx' : d.P.ρ x ≤ 4*d.P.D := by rarith [h, hr.D]
    rw [Compile.seam hl.setup hw i h, hr.X_low (x := x) (by rw [he]; rarith [h, hr.D]),
        one_smul, (hl.actual i).charge_eq hx', hl.charge i hx']
  rcases le_total (d.P.ρ x) d.P.R with h' | h'
  · have gap : d.P.ρ x ∈ Icc d.P.D d.P.R := ⟨by rarith [h, hr.D], h'⟩
    rw [Compile.clear hl.setup hw i gap, hl.setup.baseMom_gap i gap, sub_zero]
    by_cases hX : X d.P x = 0
    · rw [hX, zero_smul]
    have he' := hr.X_on hX
    rw [he] at he'
    have hx' : d.P.ρ x ≤ 4*d.P.D := by rarith [he', hr.D]
    rw [(hl.actual i).charge_eq hx', hl.charge i hx', hl.setup.baseMom_gap i gap,
        hl.zero i ⟨gap.1, hx'⟩, Matrix.mulVec_zero, sub_zero, smul_zero]
  · have hx' : ‖x‖ < 0.9 := by
      rw [← hx]; exact (PDE.norm_reduce_le x).trans_lt (by norm_num)
    have hx'' : d.P.R/3 < d.P.ρ x := by rarith [h', hr.R]
    rw [(Compile.outside hl.setup hw i hx'' hx').2, sub_self,
        hr.X_high (x := x) (by rw [he]; rarith [h', hr.gap, hr.D]), zero_smul]

lemma mom (i) (x) :
    (w.compile d.P d.toSetup i).mom x - (d.slab i).baseMom x =
      d.meter p w i x := by
  rw [← Compile.perMom.reduce x, ← (hl.setup.slabs i).perBaseMom.reduce x,
      hl.mom_cube hm hn i _ (per_rep per_reduce x)]
  rw [Day.meter, Day.meter, per_rep (per_X d.P), per_rep (hm.per i),
      per_rep (hl.actual i).per_charge, per_rep (hl.base i).per_charge]

end Day.Live

namespace Day

variable (d : Day) (p : Side → Photo) (w : Weld) (i : Side)

def delta (x : V 3) : F.State :=
  (legLo (legField (w.d i) (w.L i) x - legField (d.base i) 1 x),
    spinHi (spinField (w.d i) (w.L i) x - spinField (d.base i) 1 x) + momHi (d.meter p w i x))

lemma Live.shot [Plane.API] [Change.API] [InitialAPI] [SecondAPI] [CurvatureAPI]
    {d : Day} {p w} {u : Met} {n} (hl : d.Live p u) (hm : Mix d.toScene (d.takes p) w n)
    (hn : 2 ≤ n) (i : Side) :
    F.shot (d.slab i) (w.compile d.P d.toSetup i) = F.pack (d.delta p w i) := by
  unfold F.shot F.load
  refine congrArg F.pack (funext fun x => ?_)
  change F.gather ((w.compile d.P d.toSetup i).sp x - ((d.slab i).old x).toSplit)
    0 ((w.compile d.P d.toSetup i).mom x - (d.slab i).baseMom x) = _
  rw [hl.sp hm, hl.mom hm hn, gather_insert]
  rfl

end Day

/-! ## Signal through the machine

We transfer Stave information:

1. From photos with the specified disk profiles to the coded
   inputs to the machine (`takes`).
2. From the output (`Light`), and photos again, to the final
   state profile.

This second step is where the rotation realizes precisely the
desired connection representation. The temporal current difference,
also part of the state increment, has zero profile.
-/

lemma long_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : V 3) (r : ℝ) (v : E) : long3 η (r • v) = r • long3 η v :=
  funext fun _ => smul_comm ..

namespace Slate.Coherent

variable [Plane.API] {s : Slate} (h : s.Coherent) (i : Side)
    {p : Spot Color} (he : p.η ≠ 0)
include h he

lemma slice_metric :
    sliceMetric (s.metric i p) = (s.diskForms i p).1 :=
  congrArg (black p • ·)
    ((s.note i p).metric_forms (h.sliced i _) he)

lemma row_dt :
    kData ((s.desk i).g p.x) (Fin.cons (s.dt i p) (long3 p.η (s.metric i p))) =
      (s.diskForms i p).2 := by
  have cons (a : G4) (b : Sp3 G4) (r : ℝ) :
      (Fin.cons (r • a) (r • b) : Frm G4) = r • (Fin.cons a b : Frm G4) := by
    funext j
    cases j using Fin.cases with
    | zero => rw [Fin.cons_zero, Pi.smul_apply, Fin.cons_zero]
    | succ _ => rw [Fin.cons_succ, Pi.smul_apply, Pi.smul_apply, Fin.cons_succ]
  rw [dt, metric, long_smul, cons, map_smul, Note.dt_forms _ (h.sliced i _) he]
  rfl

lemma leg :
    fderiv ℝ (fun z => boostLeg z.1 z.2) (s.H i p.x, 1)
      ((s.forms i p).1, (s.twist i p).mat) =
        s.leg i p := by
  rw [forms, Prod.smul_fst, twist, LorAlg.mat_smul, ← Prod.smul_mk, map_smul]
  exact congrArg (s.strength p • ·) ((s.note i p).leg_response (h.sound.sliced i _) he)

lemma spin [InitialAPI] :
    boostGamma (s.H i p.x) 1 (s.forms i p).2 (long3 p.η (s.forms i p).1)
      (long3 p.η (s.twist i p).mat) =
        s.spin i p := by
  rw [forms, Prod.smul_fst, Prod.smul_snd, twist, LorAlg.mat_smul, long_smul, long_smul]
  let hn := s.note i p
  refine ((linear_boostGamma (s.H i p.x) 1).map_smul (s.strength p)
    ((hn.forms (s.H i p.x) p.η).2, long3 p.η (hn.forms (s.H i p.x) p.η).1,
      long3 p.η (hn.turn (s.H i p.x) p.η).mat)).trans ?_
  exact congrArg (s.strength p • ·) (hn.spin_response (h.sound.sliced i _) he)

end Slate.Coherent

lemma read_linear (g : G4) : IsLinearMap ℝ (readout g) := by
  refine ⟨?_, ?_⟩
  · intro x y
    simp only [readout, Ri.lower, mul_add, add_mul, smul_add, map_add]
  · intro r x
    rw [readout, readout, Ri.lower, Ri.lower, Matrix.mul_smul, Matrix.smul_mul,
        smul_comm _ r, map_smul]

lemma read_cd {g : G4} (hg : Sliced g) (s : G4) :
    ContDiffAt ℝ ∞ (fun g => readout g s) g := by
  have hz : 0 < |g.det| := abs_pos.mpr hg.det_ne
  have ha : ContDiffAt ℝ ∞ (fun z : G4 => |z.det|) g :=
    contDiffAt_id.matrix_det.norm ℝ hg.det_ne
  have hb : ContDiffAt ℝ ∞ (fun z => Ri.lower z s) g :=
    ((ha.sqrt hz.ne').inv (Real.sqrt_pos.mpr hz).ne').smul
      ((contDiffAt_id.matrix_mul contDiffAt_const).matrix_mul contDiffAt_id)
  exact contDiffAt_pi.mp (cd_current hg.contDiffAt_sliceCoframe hg.det_sliceCoframe_pos.ne' hb) 0

variable [Freq] {S : Session} {c : Codec S} {I : Type} [Fintype I]

/-- Input photo profiles. The photo includes the entire stress,
not just the remainder. -/
structure Focus (d : Hy Day) (F : Film c I Color)
    (p : Toss → Hy (Side → Photo)) (i : Side) : Prop where
  g : F.Low (fun t => (p t i).g) (d.desk i).g (d.metric i)
  dt : F.High (fun t => (p t i).dt) (d.desk i).dt (d.dt i)
  stress : F.High (fun t => (p t i).stress) (d.desk i).stress 0
  halo (x : Hy (V 3)) : Halo 2 {g | Sliced g} ((d.desk i).g x)

variable [Later] [TorBoxAPI] [Harmony]
section
variable {d : Hy Day} {F : Film c I Color} {p : Toss → Hy (Side → Photo)} {i : Side}

lemma Film.Low.parts {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {y : Shot E} {a : Stage E} {A : Amp Color E} (h : F.Low y a A) :
    F.High (fun t => parts3 (y t)) (parts3 a)
      (fun z => long3 z.η (A z)) :=
  Film.High.pi fun j => h.pd j

namespace Focus
variable (h : Focus d F p i)
include h

lemma row :
    F.High (fun t => (p t i).row) (d.desk i).photo.row
      (fun z => Fin.cons (d.dt i z) (long3 z.η (d.metric i z))) := by
  refine Film.High.pi ?_
  intro j
  cases j using Fin.cases with
  | zero =>
    simp only [Photo.row, Fin.cons_zero]
    exact h.dt
  | succ j =>
    simp only [Photo.row, Fin.cons_succ]
    exact h.g.parts.proj j

lemma charge :
    F.High (fun t => (p t i).charge) (d.desk i).photo.charge 0 :=
  (h.g.acts readout h.stress h.halo read_linear (fun _ hz => read_cd hz)).change_amp
    (.of_forall fun _ _ => (read_linear _).map_zero)

lemma sliced :
    ∀ᶠ t in S.hp, Ev (∀ x, ((p t i).g x).IsSymm → Sliced ((p t i).g x)) :=
  (h.g.halo h.halo).mono fun _ ha => ev_forall.mpr fun x =>
    (ha x).ev (fun _ hz => Sliced.eventually_symm hz)

variable [Plane.API] (hs : Ev d.Coherent)
include hs

lemma forms :
    F.Stave (fun t => (p t i).forms) (d.desk i).photo.forms (d.diskForms i) where
  low := by
    let L : G4 ⟶ᵣ M := Rf.F.Lin.cl (f := sliceMetric)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    exact (h.g.map L).change_amp ((hs.and F.far).mono fun h z hz =>
      h.1.slice_metric i (h.2 z hz).1)
  high :=
    (h.g.acts (fun g => kData g) h.row h.halo (fun _ => (kData _).isLinear)
      (fun _ hg _ => (cd_kData hg).clm_apply contDiffAt_const)).change_amp
      ((hs.and F.far).mono fun h z hz => h.1.row_dt i (h.2 z hz).1)

lemma coded [Change.API] :
    F.Stave (fun t => (p t i).coded) (d.desk i).photo.coded (d.disk i) := by
  have he : Space (d.desk i).h :=
    fun x => (h.halo x).map (f := sliceMetric)
      (fun _ _ => (contDiffAt_id (n := 0)).sliceMetric.continuousAt)
      (fun _ hg => Sliced.sliceMetric_posDef hg)
  exact ((h.forms hs).keyed he).change_amp (.of_forall fun z _ => d.disk_encode i z)

lemma takes [Change.API] (ha : Macro (d.base i) 1) (hh : Space (d.H i)) :
    F.Stave (fun t => d.takes (p t) i) (d.a i) (d.disk i) :=
  let hm := ((Film.Stave.fixed (F := F) ha).keyed hh).bulk
  ((Film.Stave.fixed hm).add (h.coded hs).fluct).congr (always fun _ _ => rfl)
    (.of_forall (add_zero _)) (.of_forall fun _ _ => zero_add _)

end Focus

/-! ### Compiled fields -/

namespace Light

variable {w : Toss → Hy Weld} (h : Light d.toSlate F w i)
include h

lemma rotate_charge (hp : Focus d F p i) :
    F.High (fun t => fun x => (w t).L i x *ᵥ (p t i).charge x)
      (d.desk i).photo.charge 0 := by
  exact (h.low.acts Matrix.mulVec hp.charge (s := {1}) (fun _ => .const rfl)
    (fun _ => ⟨Matrix.mulVec_add _, fun _ _ => Matrix.mulVec_smul ..⟩)
    (fun _ _ _ => contDiffAt_id.matrix_mulVec contDiffAt_const)).congr
      (always fun _ _ => rfl) (.of_forall (funext fun _ => Matrix.one_mulVec _))
      (.of_forall fun _ _ => Matrix.mulVec_zero _)

lemma meter (hp : Focus d F p i) (hx : Macro (X d.P) 1) :
    F.High (fun t => d.meter (p t) (w t) i) 0 0 :=
  ((h.rotate_charge hp).fluct.smul hx).congr (always fun _ _ => rfl)
    (.of_forall (funext fun _ => smul_zero _)) (.of_forall fun _ _ => smul_zero _)

variable [Plane.API] [InitialAPI] (hs : Ev d.Coherent) (hh : Space (d.H i))
include hs hh

lemma leg :
    F.Low (fun t => legField ((w t).d i) ((w t).L i))
      (legField (d.base i) 1) (d.leg i) :=
  ((h.stave.low.prod h.low).chart (φ := fun z => boostLeg z.1 z.2)
    (s := {z : M | z.PosDef} ×ˢ {1})
    (fun _ hz => cd_boostLeg hz.1 _)
    (fun x => (hh x).prod (.const rfl))).change_amp
    ((hs.and F.far).mono fun h z hz => h.1.leg i (h.2 z hz).1)

lemma spin :
    F.High (fun t => spinField ((w t).d i) ((w t).L i))
      (spinField (d.base i) 1) (d.spin i) := by
  refine ((h.stave.low.prod h.low).acts
    (s := {z : M | z.PosDef} ×ˢ {1})
    (fun z (v : M × Sp3 M × Sp3 G4) => boostGamma z.1 z.2 v.1 v.2.1 v.2.2)
    (h.stave.high.prod (h.stave.low.parts.prod h.low.parts))
    (fun x => (hh x).prod (.const rfl)) (fun z => linear_boostGamma z.1 z.2) ?_).change_amp
    ((hs.and F.far).mono fun h z hz => h.1.spin i (h.2 z hz).1)
  rintro ⟨g, q⟩ ⟨hg, hq⟩ v
  change q = 1 at hq
  subst q
  exact (cd_boostGamma hg (Q := 1) (by simp) v.1 v.2.1 v.2.2).comp (g, 1)
    (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))

theorem delta_low :
    F.Low (fun t => fun x => (d.delta (p t) (w t) i x).1) 0
      (fun z => legLo (d.leg i z)) :=
  ((h.leg hs hh).fluct.map legLo).change_base (.of_forall (funext fun _ => map_zero legLo))

theorem delta_high (hp : Focus d F p i) (hx : Macro (X d.P) 1) :
    F.High (fun t => fun x => (d.delta (p t) (w t) i x).2) 0
      (fun z => spinHi (d.spin i z)) :=
  (((h.spin hs hh).fluct.map spinHi).add ((h.meter hp hx).map momHi)).congr
    (always fun _ _ => rfl)
    (.of_forall (funext fun _ => show spinHi 0 + momHi 0 = 0 by rw [map_zero, map_zero, add_zero]))
    (.of_forall fun _ _ => show _ + momHi 0 = _ by rw [map_zero, add_zero]; rfl)

end Light
end

/-! ## Weighing the state

The film calculus uses `brk` throughout. The packed state
uses `ell`; the discrepancy is easily paid.
-/

namespace Weighing

section
omit [Freq] [Later] [TorBoxAPI] [Harmony]
open Stat.Rf.F

def port (i : F.I) : F.LoSp ⟶ᵣ ℝ :=
  ((ContinuousLinearMap.proj i).comp F.coords.toContinuousLinearMap).comp
    (ContinuousLinearMap.inl ℝ LoSp HiSp)

def reel (l : V 3 → LoSp) (u : V 3 → HiSp) :=
  vhat (fun x => (heavier l x, u x))

lemma diff (l : V 3 → LoSp) (u : V 3 → HiSp)
    (h : ∀ p, rayAnalyze p (heavier l) = drift 1 (rayAnalyze p l))
    (k : Λ 3) (i : F.I) :
    (F.pack (fun x => (l x, u x)) - reel l u) (k, i) =
      ((ell (freq k) - brk (freq k) : ℝ) : ℂ) * rayAnalyze (port i) l k := by
  rw [Pi.sub_apply, pack_eq, reel]
  have e (ξ : FSeq 3 F.I) : weigh ξ (k, i) = ap (weightFn (ell (freq k))) ξ (k, i) := by
    have : vecAt k (weigh ξ) = vecAt k (ap (weightFn (ell (freq k))) ξ) := by
      rw [weigh, ap, vecAt_mmulOp, vecAt_mmulOp]
      rfl
    exact congrFun this _
  rw [e]
  rw [ap_vhat (lin_weightFn _), ← Pi.sub_apply, ← map_sub]
  have e : (fun x => weightFn (ell (freq k)) (l x, u x)) - (fun x => (heavier l x, u x)) =
      fun x => ((ell (freq k) • l - heavier l) x, 0) :=
    funext fun x => Prod.ext rfl (sub_self _)
  rw [e, vhat_eq]
  change rayAnalyze (port i) (ell (freq k) • l - heavier l) k = _
  rw [map_sub, map_smul, h, Pi.sub_apply, Pi.smul_apply, drift_apply, sob_one,
    Complex.ofReal_sub, sub_mul]
  rfl

lemma fee (ξ : V 3) :
    brk ξ * |ell ξ - brk ξ| ≤ 1 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (ell_le_brk ξ)), neg_sub]
  have h : eucl ξ ^ 2 ≤ brk ξ * ell ξ := by
    rw [sq]
    exact mul_le_mul ((eucl_le_ell ξ).trans (ell_le_brk ξ)) (eucl_le_ell ξ)
      (eucl_nonneg _) (brk_pos _).le
  linarith only [h, brk_sq_eucl ξ]

lemma fee_sob (s : ℝ) (k : Λ 3) :
    sob s k * |ell (freq k) - brk (freq k)| ≤ sob (s-1) k := by
  conv_lhs => rw [← sub_add_cancel s 1, sob_add, Wt.mul_apply, sob_one, mul_assoc]
  exact mul_le_of_le_one_right (Wt.pos _ _).le (fee _)

end

omit [Freq] [Later] in
lemma discrepancy {b : Budget} {c : Hy ℝ} (s : ℝ) {l : Stage F.LoSp} (u : Stage F.HiSp)
    (hs : Smooth l) (hp : Sob b.Bound (s-1) l c) :
    OBall b (vsob s) (F.pack (fun x => (l x, u x)) - reel l u) c := by
  apply pay_prs
  intro i
  apply GBound.map (hp.map (port i)).stripe
  filter_upwards [hs.channel_heavier] with _ he r hr
  refine Ball.dom hr fun k => ?_
  change _ * ‖(F.pack _ - reel l u) (k, i)‖ ≤ _
  rw [diff _ _ he, norm_mul, ← mul_assoc, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (fee_sob s k) (norm_nonneg _)

omit [Later] in
lemma active {l : Stage F.LoSp} {u : Stage F.HiSp}
    (hl : Active l 1) (hh : Active (heavier l) 1) (hu : Active u 1) :
    Rf.Active (F.pack (fun x => (l x, u x))) := by
  intro k
  have hr : OBall subpow (vsob k) (reel l u) (N^k * 1) := by
    simp only [reel, F.vhat_eq]
    exact (((hh.prod hu).map F.coords.toContinuousLinearMap) k).reel
  have hd := discrepancy k u hl.smooth ((hl k).lower (sub_le_self _ one_pos.le))
  simpa only [sub_add_cancel, mul_one] using hd.add hr

end Weighing

omit [Later] [TorBoxAPI] [Harmony] in
lemma Ready.transfer {ξ ζ : Toss → Hy (FSeq 3 I)} {q r : Spect I}
    (h : Ready S q ξ) (he : Ev (q = r))
    (hp : ∀ᶠ t in S.hp, OBall sharp (vsob S.s) (ζ t - ξ t) N⁻¹) :
    Ready S r ζ := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, ?_⟩
  filter_upwards [hb, hp] with t ht hp
  obtain ⟨f, hf, hc⟩ := ht
  refine ⟨f, {hf with match_ := ⟨?_, ?_⟩}, (hp.add hc).congr (.of_forall (sub_add_sub_cancel ..))⟩
  · exact PairBd.congr hf.match_.close (he.mono fun H => congrArg (fun z => cov N (f .a) - target N z) H)
  · exact Rf.PairBall.congr hf.match_.cost (he.mono fun H => congrArg (fun z => cov N (f .a) - target N z) H)

omit [Freq] [Fintype I] [Later] [TorBoxAPI] [Harmony] in
lemma fan_congr {J : Type} [Fintype J] (w : Spot J → ℝ) {u v : Spot J → I → ℂ}
    (x η : V 3) (h : ∀ z, w z ≠ 0 → u z = v z) : fan w u x η = fan w v x η := by
  ext : 2
  simp only [fan, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hw : w ⟨x, η, j⟩ = 0
  · rw [hw, Complex.ofReal_zero, zero_mul, zero_mul]
  rw [h _ hw]

def Slate.q (s : Slate) (i : Side) (n : ℝ) :=
  F.qInit n (fun x => (s.slab i).u (tx 0 x)) (s.desk i).long (s.inkMix i)

theorem Light.ready {d : Hy Day} {U : Film c I Color} {p : Toss → Hy (Side → Photo)}
    {w : Toss → Hy Weld} {i : Side} [Plane.API] [InitialAPI]
    (h : Light d.toSlate U w i) (hs : Ev d.Coherent)
    (hh : Space (d.H i)) (hp : Focus d U p i) (hx : Macro (X d.P) 1)
    (hw : Ev (U.w = d.w i)) :
    (∀ᶠ t in S.hp, Rf.Active (F.pack (d.delta (p t) (w t) i))) ∧
    Ready S (d.q i N) (fun t => F.pack (d.delta (p t) (w t) i)) := by
  have hl := h.delta_low (p := p) hs hh
  have hu := h.delta_high hs hh hp hx
  constructor
  · filter_upwards [hl.wide, hl.center.wide, hu.center.wide] with t hl hh hu
      using Weighing.active hl.active hh.active hu.active
  obtain ⟨q, hq, hf⟩ := ((hl.center.prod hu.center).map F.coords.toContinuousLinearMap).ready
  refine hq.transfer ?_ ?_
  · filter_upwards [hf, hs, hw, U.far, Freq.huge.pos] with _ E hs hw far hn
    funext z
    rcases z with ⟨x, ξ⟩
    rw [← smul_inv_smul₀ hn.ne' ξ, E, Slate.q, hs.render_fan i x _ hn.ne', ← hw]
    apply fan_congr
    intro z hz
    rw [hs.lifted_plane i (far z hz).1,
      show rad z.η = eucl z.η by simp only [rad, dotProduct, eucl, sq], ← F.enc_smul,
      Prod.smul_mk, smul_zero]
    rfl
  filter_upwards [hl.smooth, hl.mist.thin] with t h1 h2
  simp only [sub_zero] at h2
  have := Weighing.discrepancy S.s (fun x => (d.delta (p t) (w t) i x).2) h1 h2.bill
  simp only [Weighing.reel, F.vhat_eq] at this
  exact this

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh
