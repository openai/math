module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Product
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Snow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Block
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Drama.Manual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Capacity


@[expose] public noncomputable section

/-! ## Canonical smoothings -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Timepiece.Escapement.Atom

open _root_.CategoryTheory CategoryTheory Limits Filter Cyc

variable {p : Nat.Primes} (b : Atom p)

def drift := spin b.A b.σ b.a

lemma drift_tight : Tight b.drift b.mass := spin_tight ..

lemma melting_drift : b.Melting b.drift := by
  intro O ho h
  filter_upwards [spin_shape b.A b.σ b.a ho h] with n hn
  obtain ⟨U,sub,cl,ne,I,stable,e⟩ := hn
  refine ⟨U, sub, cl, ne, fun g hg w => iff_of_eq (stable g hg w), fun w => ?_⟩
  by_cases hw : w ∈ inert p
  · rw [outProf_of_mem _ hw]
    exact e ⟨w,hw⟩
  · rw [outProf_of_notMem _ hw, Set.indicator_of_notMem (show w ∉ U from fun h => hw (I h))]

end BSD.P3.Timepiece.Escapement.Atom

/-! ## The cyclotomic example -/

namespace BSD.P3.Timepiece.Escapement.Note

open Cyc WeilGroup Common.Hodge Filter

variable {p : Nat.Primes} {n : ℕ} (a : UnitsN p n)
local notation "N" => n+1

def punctum : inert p := ⟨pickUnit a, deg_pickUnit a⟩

def flakeAtom : Atom p := ⟨⊥, punctum a, -(N : ℕ)⟩

lemma flute_punctum : flute p (N) (punctum a) = a :=
  Eq.trans (b:=χn (N) (pickUnit a))
    (Units.ext (Common.cyc_toZModPow (inert.gal (punctum a)) p (N)).symm) (χn_pickUnit a)

lemma atom_mass : (flakeAtom a).mass = (phiP p (N))⁻¹ := by
  rw [Atom.mass, flakeAtom, phiP_succ]
  have hp := zero_lt_one.trans (p_gt p)
  simp only [Chart.bot_wt, depth, zpow_neg, zpow_natCast, pow_succ]
  field_simp

lemma y_add : (flakeAtom a).y + 1 = root (N : ℕ) (epsilon p) := by
  rw [Atom.y, flakeAtom]
  change root _ (⊥ : Chart p).t + _ = _
  rw [Chart.bot_t, param, map_sub, map_one, sub_add_cancel]

lemma x_add : (flakeAtom a).x + 1 = root (N : ℕ) (epsilon p) ^ a.val.val := by
  change gal (pickUnit a) • (flakeAtom a).y + 1 = _
  rw [← (pickUnit a).hatTilt_inertia (deg_pickUnit a),
    ← map_one ((pickUnit a).hatTilt), ← map_add,
    y_add, hat_root]
  rw [← map_pow]
  congr 1
  -- As in `Cyc.factors_eval`, use `epsilon p = 1 + param p` to compute the inertia action.
  have e : epsilon p = 1 + param p := by simp [param]
  rw [e,map_add,map_one,hatTilt_inertia _ (deg_pickUnit a),param_smul,χ_pickUnit,
    epsPow_natCast, ← e]
  simp

open scoped Classical

variable (p n)
private def collar : Prof p :=
  (1 : Prof p).indicator ⟨(mute p (N)).isClosed, (mute p (N)).isOpen⟩

private lemma wrap : Wrap (BSpot (⊥ : Chart p) (-(N : ℕ))) (N) (collar p n) where
  off _ hx := LocallyConstant.indicator_of_notMem _ _ hx
  at_mul j g hg := by
    rw [collar, LocallyConstant.indicator_of_mem _ _ (onK_mul j hg), BSpot_apply, ite_eq_left]
    · have eq := atom_mass (1 : UnitsN p n)
      rw [Atom.mass,flakeAtom,Chart.bot_wt] at eq
      rw [eq, mul_inv_cancel₀ (phiP_pos ..).ne']
      rfl
    · exact j.2

variable {p n}

lemma avg_furl (x : inert p) (F : Prof p) (r : ℝ) :
    avg r (furl x F) = furl x (avg r F) := by
  ext y
  rw [avg_apply]
  change (∫ g : inert.upper p r, F (x⁻¹ * (y * g.val)) ∂P2.TimeType.haarProb _) =
    avg r F (x⁻¹ * y)
  simp_rw [avg_apply, mul_assoc]

private lemma average :
    ∀ᶠ k in atTop, ∀ x : inert p, avg (N : ℕ) ((flakeAtom a).drift k) x =
      if flute p (N) x = a then 1 else 0 := by
  filter_upwards [snow_spec (BSpot (⊥ : Chart p) (-(N : ℕ))), eventually_ge_atTop (N)] with k hk ge x
  rw [flakeAtom,Atom.drift,spin,avg_furl,(wrap ..).coherent ge hk]
  have e : (punctum a)⁻¹ * x ∈ mute p (N) ↔ flute p (N) x = a := by
    change flute p (N) _ = 1 ↔ _
    rw [map_mul,map_inv,flute_punctum,inv_mul_eq_one,eq_comm]
  change collar p n ((punctum a)⁻¹ * x) = _
  simp only [← e, collar, LocallyConstant.indicator_apply, Set.indicator]
  rfl

variable (p n)
def notes := (Finset.univ : Finset (UnitsN p n)).toList
def melody (k : ℕ) := ((notes p n).map fun a => (flakeAtom a).drift k).sum

lemma melody_spec :
    ∀ᶠ k in atTop, 0 ≤ melody p n k ∧ avg (N : ℕ) (melody p n k) = 1 := by
  filter_upwards [eventually_all.mpr fun a : UnitsN p n =>
    (average a).and (flakeAtom a).melting_drift.eventually_nonneg] with k hk
  rw [melody,notes,Finset.sum_map_toList,map_sum]
  refine ⟨Finset.sum_nonneg (fun a _ => (hk a).2), ?_⟩
  ext x
  let ev : Prof p →+ ℝ := { toFun := fun f => f x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  rw [show ∀ f : Prof p, f x = ev f from fun _ => rfl, map_sum]
  change ∑ a : UnitsN p n, (avg _ _ x) = 1
  simp_rw [(hk _).1]
  simp

end BSD.P3.Timepiece.Escapement.Note

namespace BSD.P3.Refinement

open Timepiece.Escapement _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Common.Hodge Filter
open Cyc Note

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
variable (M : Refinement R z p p)
  {I : Type} [Fintype I] [LinearOrder I] (B : Block z I)
  {i j : I} (r q : WeilGroup p) (n : ℕ)

local notation "X" => Fob.mk 0 r
local notation "Y" => Fob.mk 0 q
local notation "N" => n+1
local notation "ζ" => Cyc.root (N : ℕ) (epsilon p)

section
variable {s : State p I} (hx : s.Live i) (hy : s.Live j)

def cyclotomicNote (a : UnitsN p n) :=
  M.ψ B q hy ζ - M.ψ B r hx (ζ ^ a.val.val)

lemma cyclotomicNote_eq (a : UnitsN p n) :
    M.cyclotomicNote B r q n hx hy a = M.flake B r q hx hy (flakeAtom a) := by
  rw [cyclotomicNote, ← x_add a, ← y_add a, map_add, map_add, map_one, map_one, add_sub_add_right_eq_sub, flake]

end

theorem cyclotomic_distance {s : Ramp.Quad → State p I}
    (hs : Board s i j (Fob.rate X) (Fob.rate Y)) (hl : ∀ Q, (s Q).AllLive)
    (Q : Ramp.Quad) :
    dist (imageSubobject ((notes p n).map (M.cyclotomicNote B r q n (hl Q i) (hl Q j))).prod)
      ((M.drama 1).sync B i j X Y 1 (s Q)) ≤
      hs.factor R p 1 * (2 * Q.x.w ^ 2 / ((N : ℕ) + 1 : ℝ)) := by
  rw [funext (M.cyclotomicNote_eq B r q n (hl Q i) (hl Q j))]
  refine le_of_tendsto ((M.atom_product B r q hs.ne (notes p n) flakeAtom
      (fun a => (flakeAtom a).drift)
      (fun a _ => (flakeAtom a).melting_drift) (hl Q)).dist tendsto_const_nhds) ?_
  have un : 0 ≤ (1 : Prof p) := fun _ => zero_le_one
  have e : avg (N : ℕ) (1 : Prof p) = 1 := avg_eq_self _ _ (fun _ _ _ => rfl)
  filter_upwards [melody_spec p n] with k hk
  have h := ((M.drama 1).sync_license B X Y hs hl).capacity (Nat.cast_nonneg (N)) hk.1 un Q
  rw [map_sub,hk.2,e,sub_self,abs_zero,map_zero,mul_zero,zero_add] at h
  exact h

end BSD.P3.Refinement

/-! ## Exact identification with ice -/

namespace BSD.P3.Refinement

open Timepiece.Escapement _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Common.Hodge Filter
open Cyc MeasureTheory

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
variable (M : Refinement R z p p)
  {I : Type} [Fintype I] [LinearOrder I] (B : Block z I)

variable {s : State p I} {i j : I} (ne : i ≠ j)
section
variable (r q : WeilGroup p) (C : Chart p) (σ : inert p) (a : ℤ) (hl : s.AllLive)
include ne

lemma ice_product {ι : Type*} (l : List ι) (b : ι → Atom p) :
    (M.drama 1).ice B i j ⟨0,r⟩ ⟨0,q⟩ (fun n => (l.map fun t => (b t).drift n).sum) s =
      imageSubobject (l.map fun t => M.flake B r q (hl i) (hl j) (b t)).prod :=
  (M.atom_product B r q ne l b _ (fun _ _ => Atom.melting_drift _) hl).limUnder_eq

theorem ice_atom :
    (M.drama 1).ice B i j ⟨0,r⟩ ⟨0,q⟩ (spin C σ a) s =
      imageSubobject (M.flake B r q (hl i) (hl j) ⟨C,σ,a⟩) := by
  simpa using! M.ice_product B ne r q hl [()] (fun _ => ⟨C,σ,a⟩)

theorem layer_le_ice {u : TiltInt p} (hu : u ∈ layer C.S) :
    imageSubobject (M.ψ B q (hl j) ((TiltInt.phi ^ a) u) -
        M.ψ B r (hl i) (WeilGroup.gal σ.val • ((TiltInt.phi ^ a) u)) : End _) ≤
      (M.drama 1).ice B i j ⟨0,r⟩ ⟨0,q⟩ (spin C σ a) s := by
  obtain ⟨d,e⟩ := M.flake_dvd B ne r q ⟨C,σ,a⟩ (hl i) (hl j) hu
  rw [ice_atom _ _ ne _ _ _ _ _ hl,e]
  exact imageSubobject_comp_le ..

end

/-! ## Preservation in all Witt lengths -/

variable (n : ℕ) {k : I} (a : SimpleFunc (Phase p) (WInt p n))

lemma ψSimple_sync (h : s.Live k) (i j : I) (X Y : Fob p) (f : Prof p) :
    ((M.drama n).sync B i j X Y f s).push (M.ψSimple n B h a) ≤
      (M.drama n).sync B i j X Y f s := by
  rw [Subobject.push_le_iff_le_pull]
  refine (M.drama n).sync_le B fun q => ?_
  rw [← Subobject.push_le_iff_le_pull, ← Subobject.image_comp,
    ← M.ψSimple_naturality n B _ ((q.live_src ..).mpr h)]
  exact (imageSubobject_comp_le ..).trans ((M.drama n).step_le_sync ..)

include ne

theorem ψSimple_ice (h : s.AllLive) (X Y : Fob p) {x y : ℝ}
    (dx : (s.rim i).depth = x • X.rate) (dy : (s.rim j).depth = y • Y.rate)
    {m : ℕ → Prof p} {w : ℝ} (hm : Tight m w) :
    ((M.drama n).ice B i j X Y m s).push (M.ψSimple n B (h k) a) ≤
      (M.drama n).ice B i j X Y m s := by
  have t := (M.drama n).tendsto_ice B X Y ne h dx dy hm
  exact le_of_tendsto_of_tendsto' (((continuous_push _).tendsto _).comp t) t
    (fun _ => M.ψSimple_sync ..)

end BSD.P3.Refinement

end OAI.NumberTheory.BirchSwinnertonDyer
