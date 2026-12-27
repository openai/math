module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Rational
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.SpotChart
import Mathlib.Analysis.Complex.Cardinality

/-!
# Subfields in the probe
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Common

lemma modest_complex : Modest ℂ := Cardinal.mk_complex.le

variable (q : Nat.Primes)

lemma modest_cp : Modest (Cp q) :=
  modest_complex.of_surjective (atPlace q).surjective

lemma modest_kq : Modest (kq q) := (modest_cp q).res

lemma modest_disk : Modest (Disk q) :=
  (modest_cp q).arrow.of_injective (f := fun x i => Disk.coeff i x) fun _ _ e =>
    Disk.ext fun i => congrFun e i

lemma modest_df : Modest (DiskFrac q) :=
  ((modest_disk q).prod (modest_disk q)).of_surjective
    (f := fun x => algebraMap _ _ x.1 / algebraMap _ _ x.2) fun y =>
      let ⟨x,z,_,e⟩ := IsFractionRing.div_surjective (Disk q) y
      ⟨(x,z),e⟩

namespace ProbeField

abbrev Move := ProbeField q ≃+* ProbeField q

instance : Ambient (ProbeField q) := ⟨big q⟩
instance : Ambient (Res (ProbeField q)) := ⟨residue_big q⟩

/-- The rational subfield. -/
def F : Subfield (ProbeField q) := line ℂ (z q)

/-- The vertical base field. -/
def G : Subfield (ProbeField q) := (F q).topologicalClosure

/-- The disk subfield (boundary inclusion). -/
def E : Subfield (ProbeField q) := boundary.toRingHom.fieldRange

/-- The branch base field. -/
def B : Subfield (ProbeField q) := (E q).topologicalClosure

lemma zF : z q ∈ F q := line.self _ _

lemma archF (a : ℂ) : algebraMap _ _ a ∈ F q := line.const _ _

variable {q}

lemma cpF (a : Cp q) : algebraMap _ _ a ∈ F q :=
  to_arch q (ProbeField q) a ▸ archF q _

lemma memE (x : DiskFrac q) : boundary x ∈ E q := ⟨x,rfl⟩

lemma FE : F q ≤ E q :=
  line.le (fun a => ⟨_,(boundary.restrictScalars ℂ).commutes a⟩) (memE _)

lemma EB : E q ≤ B q := (E q).le_topologicalClosure

lemma FG : F q ≤ G q := (F q).le_topologicalClosure

lemma FB : F q ≤ B q := FE.trans EB

lemma GB : G q ≤ B q :=
  closure_mono (show (F q : Set (ProbeField q)) ⊆ E q from FE)

variable (q)

lemma modestF : Modest (F q) :=
  RF.modest (fresh_z q).trans_complex modest_complex

lemma modestE : Modest (E q) :=
  (modest_df q).range boundary

lemma ntF : ∃ x ∈ F q, 1 < ‖x‖ :=
  let ⟨x,hx⟩ := NormedField.exists_one_lt_norm (Cp q)
  ⟨_,cpF x,by rwa [norm_algebraMap']⟩

lemma rigidG : Rigid (G q) := Rigid.of_closure (modestF q) (ntF q)

lemma rigidB : Rigid (B q) :=
  Rigid.of_closure (modestE q) ((ntF q).imp fun _ => And.imp_left (fun hx => FE hx))

instance : CompleteSpace (G q) := (rigidG q).cpl

instance : NontriviallyNormedField (G q) := (rigidG q).nt

variable {q}

lemma levelB {x : ProbeField q} (hx : x ∈ B q) : ∃ a : Cp q, ‖a‖ = ‖x‖ := by
  by_cases h : x = 0
  · exact ⟨0,by simp [h]⟩
  obtain ⟨_,⟨y,rfl⟩,e⟩ := closure_approx (E q) hx (norm_pos_iff.mpr h)
  obtain ⟨a,ha⟩ := y.level
  exact ⟨a, ha.trans ((norm_boundary _).symm.trans
    (NA.eq ((norm_sub_rev _ _).trans_lt e)))⟩

lemma redG {x : ProbeField q} (hx : x ∈ G q) :
    red x ∈ line (kq q) (red (z q)) :=
  (fresh_z q).red_closure (by rw [← line_place q]; exact hx)

/-! ### Bridge between boundary and interior -/

variable (q)

lemma bridge_exists : ∃ h : Move q, ∀ x, h (boundary x) = interior x :=
  Ambient.move (modest_df q) boundary.toRingHom interior.toRingHom

/-- Left to right: boundary → interior. -/
def bridge := (bridge_exists q).choose

lemma bridge_boundary (x) : bridge q (boundary x) = interior x :=
  (bridge_exists q).choose_spec x

variable {q}

lemma bridge_cp (x : Cp q) : bridge q (algebraMap _ _ x) = algebraMap _ _ x := by
  rw [← boundary.commutes,bridge_boundary,interior.commutes,boundary.commutes]

lemma bridge_arch (q : Nat.Primes) (x : ℂ) :
    bridge q (algebraMap _ _ x) = algebraMap _ _ x := by
  rw [← from_arch q (ProbeField q),bridge_cp]

/-- Boundary analogue of ProbeCore. -/
def Runs (σ : Gq q) (h : Move q) : Prop :=
  ∀ x, h (boundary x) = boundary (σ • x)

namespace Runs
variable {σ τ : Gq q} {h g : Move q}

lemma mul (hh : Runs σ h) (hg : Runs τ g) : Runs (σ*τ) (h*g) := by
  intro x
  change h (g _) = _
  rw [hg _,hh _,mul_smul]

lemma symm (hh : Runs σ h) : Runs σ⁻¹ h.symm := by
  intro x
  rw [h.symm_apply_eq,hh _,smul_inv_smul]

lemma inv (hh : Runs σ h) : Runs σ⁻¹ h⁻¹ := hh.symm

lemma cp (hh : Runs σ h) (x : Cp q) :
    h (algebraMap _ _ x) = algebraMap _ _ (σ • x) := by
  rw [← boundary.commutes,hh _, DiskFrac.gq_algebraMap,boundary.commutes]

lemma above (hh : Runs σ h) : Above σ h :=
  (over_atGal_iff q h σ).mpr hh.cp

lemma one_iff : Runs 1 h ↔ Fixes (E q) h := by
  simp only [Runs,one_smul]
  exact ⟨fun e => by rintro _ ⟨x,rfl⟩; exact e x,fun e x => e _ (memE _)⟩

lemma maps (hh : Runs σ h) : Set.MapsTo h (E q : Set (ProbeField q)) (E q) := by
  rintro _ ⟨x,rfl⟩
  exact ⟨_,(hh x).symm⟩

lemma firmE (hh : Runs σ h) : Firm (E q) h := by
  refine ⟨?_,fun {x} => ⟨fun hx => h.symm_apply_apply x ▸ hh.symm.maps hx,fun hx => hh.maps hx⟩⟩
  rintro _ ⟨x,rfl⟩
  change ‖h (boundary x)‖ = ‖boundary x‖
  rw [hh _,norm_boundary,norm_boundary,DiskFrac.norm_gq]

lemma slot (hh : Runs σ h) : h (z q) = z q := by
  rw [z,hh _,DiskFrac.gq_slot]

lemma mapsF (hh : Runs σ h) : Set.MapsTo h (F q : Set (ProbeField q)) (F q) :=
  line.maps h.toRingHom (fun a => (hh.above a).symm ▸ archF q _)
    (hh.slot.symm ▸ zF q)

lemma firmF (hh : Runs σ h) : Firm (F q) h :=
  ⟨hh.firmE.steady.mono FE,
    fun {x} => ⟨fun hx => h.symm_apply_apply x ▸ hh.symm.mapsF hx,fun hx => hh.mapsF hx⟩⟩

lemma toInterior (hh : Runs σ h) :
    ProbeCore σ (bridge q * h * (bridge q)⁻¹) := by
  intro x
  change bridge q (h ((bridge q).symm _)) = _
  rw [← bridge_boundary,(bridge q).symm_apply_apply,hh _,bridge_boundary]

lemma ofInterior (hg : ProbeCore σ g) :
    Runs σ ((bridge q)⁻¹ * g * bridge q) := by
  intro x
  change (bridge q).symm (g (bridge q _)) = _
  rw [RingEquiv.symm_apply_eq,bridge_boundary,bridge_boundary,hg _]

end Runs

/-- Compatible isometric action through branch base. -/
structure Sweeps (σ : Gq q) (h : Move q) : Prop where
  runs : Runs σ h
  steady : Steady (B q) h

lemma sweeps_exists (σ : Gq q) : ∃ h, Sweeps σ h :=
  let ⟨h,hs,he⟩ := (rigidB q).move boundary.toRingHom
      (boundary.toRingHom.comp (MulSemiringAction.toRingHom _ _ σ))
      (fun x => (norm_boundary _).trans ((DiskFrac.norm_gq σ x).trans (norm_boundary x).symm)) rfl
  ⟨h,he,hs⟩

lemma core_exists (σ : Gq q) : ∃ h, ProbeCore σ h :=
  let ⟨_,hh⟩ := sweeps_exists σ; ⟨_,hh.runs.toInterior⟩

namespace Sweeps

variable {σ τ : Gq q} {h g : Move q}

lemma firm (hh : Sweeps σ h) : Firm (B q) h :=
  hh.steady.closure_firm hh.runs.firmE

lemma firmG (hh : Sweeps σ h) : Firm (G q) h :=
  (hh.steady.mono GB).closure_firm hh.runs.firmF

lemma mul (hh : Sweeps σ h) (hg : Sweeps τ g) : Sweeps (σ*τ) (h*g) :=
  ⟨hh.runs.mul hg.runs,(hh.firm.mul hg.firm).steady⟩

lemma symm (hh : Sweeps σ h) : Sweeps σ⁻¹ h.symm :=
  ⟨hh.runs.symm,hh.firm.symm.steady⟩

lemma inv (hh : Sweeps σ h) : Sweeps σ⁻¹ h⁻¹ := hh.symm

lemma one_iff : Sweeps 1 h ↔ Fixes (B q) h :=
  ⟨fun hh => hh.steady.closure_unique Fixes.one.steady (Runs.one_iff.mp hh.runs),
   fun hh => ⟨Runs.one_iff.mpr (hh.mono EB),hh.steady⟩⟩

end Sweeps
end ProbeField

open ProbeField

namespace Spot

variable {q} (i : Spot q)

/-- Target for the global coordinate, at this boundary spot. -/
def edgeBase : ProbeField q := i.global (z q)

lemma fresh : Fresh q i.edgeBase := i.fresh_global (fresh_z q)

lemma edge_disk : boundary i.disk = i.edgeBase := i.map_global boundary _

lemma bridge_edge : bridge q i.edgeBase = i.seed := by
  rw [← i.edge_disk,bridge_boundary,i.seed_disk]

lemma runs_edge {σ : Gq q} {h : Move q} (hh : Runs σ h) :
    h i.edgeBase = (i.turn σ).edgeBase := by
  rw [← i.edge_disk,hh _,i.disk_gq,edge_disk]

def origin (q : Nat.Primes) : Spot q := some 0

lemma origin_base (q : Nat.Primes) : (origin q).edgeBase = z q := by
  simp [origin,edgeBase]

lemma edge_mem : i.edgeBase ∈ F q := by
  cases i
  · exact inv_mem (zF q)
  · exact add_mem (cpF _) (zF q)

lemma edge_line : line ℂ i.edgeBase = F q := by
  refine le_antisymm (line.mono i.edge_mem) (line.mono ?_)
  suffices i.coord i.edgeBase ∈ line ℂ i.edgeBase by
    simpa [edgeBase] using this
  cases i with
  | none => exact inv_mem (line.self _ _)
  | some r =>
    rw [coord_some,← to_arch q (ProbeField q)]
    exact sub_mem (line.self _ _) (line.const _ _)

def rational : RatFunc ℂ →ₐ[ℂ] ProbeField q :=
  RF.eval i.fresh.trans_complex

lemma rational_X : i.rational RatFunc.X = i.edgeBase := RF.X _

lemma rational_range : Set.range i.rational = (F q : Set (ProbeField q)) := by
  rw [rational,RF.range,edge_line]

lemma rational_F (r) : i.rational r ∈ F q :=
  i.edge_line ▸ RF.mem _ _

lemma of_F {x : ProbeField q} (hx : x ∈ F q) : ∃ r, i.rational r = x :=
  show x ∈ Set.range i.rational from i.rational_range.symm ▸ hx


lemma shift_exists :
    ∃ g, Steady (G q) g ∧ ∀ r, g ((origin q).rational r) = i.rational r :=
  (rigidG q).move (origin q).rational.toRingHom i.rational.toRingHom
    ((origin q).fresh.norm_eval i.fresh)
    (congrArg closure ((origin q).rational_range))

/-- Ambient automorphism, isometric on the vertical base, taking us from
the origin spot to this one. -/
def shift : Move q := i.shift_exists.choose

lemma shift_rat : ∀ r, i.shift ((origin q).rational r) = i.rational r :=
  i.shift_exists.choose_spec.2

lemma shift_origin : i.shift (origin q).edgeBase = i.edgeBase := by
  rw [← rational_X,shift_rat,rational_X]

lemma shift_z : i.shift (z q) = i.edgeBase :=
  origin_base q ▸ i.shift_origin

lemma shift_arch (a : ℂ) : i.shift (algebraMap _ _ a) = algebraMap _ _ a := by
  simpa only [AlgHom.commutes] using i.shift_rat (algebraMap _ _ a)

lemma shift_cp (a : Cp q) : i.shift (algebraMap _ _ a) = algebraMap _ _ a := by
  rw [← to_arch q (ProbeField q),i.shift_arch]

lemma shift_steady : Steady (G q) i.shift := i.shift_exists.choose_spec.1

lemma shiftF : Firm (F q) i.shift := by
  refine ⟨i.shift_steady.mono FG,?_⟩
  intro x
  constructor
  · intro h
    obtain ⟨r,e⟩ := i.of_F h
    rw [← i.shift_rat] at e
    exact i.shift.injective e ▸ rational_F _ _
  · intro h
    obtain ⟨r,rfl⟩ := (origin q).of_F h
    rw [i.shift_rat]
    exact i.rational_F r

lemma shiftG : Firm (G q) i.shift := i.shift_steady.closure_firm i.shiftF

end Spot
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
