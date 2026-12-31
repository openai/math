module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.Helpers
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Calculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Symmetry of scores: proof

Provides `Rotate.Theory`, the symmetry theorem on a pair of invocations
of the formal WKB solvers.

* Compute the change of frame for densitized Einstein curvature, in
  tensor algebra over a ring. Use only **orthogonal** transformations;
  this suffices even in this Lorentzian application. No symmetry of
  the jets required.
* Extend over series and allow permutation of tags and conjugation.
* From whole series at a point, get the local statement through a range
  of degrees on metrics, their inverses, and their Einstein density
  (`InSync.transform`).
* For the vacuum solver, compare Picard iterates and pass to limits.
  The raw update formula suffices; we don't need to understand the
  triangularity or even how the convergence is proven.
* The result for scores now follows using also `OpticsTheory` (symmetry
  of the optical solver).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate

set_option autoImplicit false

@[expose] public section

noncomputable section

section
namespace Tensor
open scoped TensorRing.Gen

/-! ## Orthogonal equivariance of curvature -/

open scoped Matrix

variable {ι R : Type} [CommRing R] [Fintype ι]

def rot (m g : Matrix ι ι R) : Matrix ι ι R := m * g * mᵀ

def rot3 (m : Matrix ι ι R) (dg : ι → Matrix ι ι R) : ι → Matrix ι ι R :=
  fun i => ∑ a, m i a • rot m (dg a)

def rot4 (m : Matrix ι ι R) (ddg : ι → ι → Matrix ι ι R) : ι → ι → Matrix ι ι R :=
  fun i j => ∑ a, m i a • rot3 m (ddg a) j

variable (m g u : Matrix ι ι R)

theorem rot_add : rot m (g + u) = rot m g + rot m u := by simp only [rot, add_mul, mul_add]

theorem rot_smul (c : R) : rot m (c • g) = c • rot m g := by
  rw [rot, rot, Matrix.mul_smul, Matrix.smul_mul]

variable [DecidableEq ι] {m} (hm : mᵀ * m = 1)
include hm

theorem rot_one : rot m 1 = 1 := by
  rw [rot, mul_one]
  exact mul_eq_one_comm.mp hm

theorem rot_mul : rot m (g * u) = rot m g * rot m u := by
  simp only [rot, mul_assoc]
  rw [← mul_assoc mᵀ, hm, one_mul]

theorem det_rot : (rot m g).det = g.det := by
  rw [rot, Matrix.det_mul, Matrix.det_mul, mul_comm _ g.det, mul_assoc, mul_comm m.det,
    ← Matrix.det_mul, hm, Matrix.det_one, mul_one]

private theorem orth (i j) : ∑ k, m k i * m k j = if i = j then 1 else 0 := by
  change (mᵀ * m) i j = _
  rw [hm, Matrix.one_apply]

variable [Algebra ℚ R]

theorem pair_rot : EE.pair (rot m g) (rot m u) = EE.pair g u := by
  simp only [EE.pair, rot, Matrix.mul_apply, Matrix.transpose_apply]
  tensor_ring over ℚ [orth hm]

variable (dg : ι → Matrix ι ι R) (ddg : ι → ι → Matrix ι ι R)

private theorem christ_rot (i j k) :
    EE.christ (rot m u) (rot3 m dg) i j k =
    rot3 m (fun a => Matrix.of (EE.christ u dg a)) i j k := by
  simp only [EE.christ, rot3, Matrix.sum_apply, Matrix.smul_apply, rot,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  tensor_ring over ℚ [orth hm]

private theorem dChrist_rot (i j k l) :
    EE.dChrist (rot m u) (rot3 m dg) (rot4 m ddg) i j k l =
    rot4 m (fun a b => Matrix.of (EE.dChrist u dg ddg a b)) i j k l := by
  simp only [EE.dChrist, EE.linChrist, Pi.add_apply, EE.christ, EE.linInv, EE.raise,
    Matrix.neg_apply, rot4, rot3, Matrix.sum_apply, Matrix.smul_apply, rot,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  tensor_ring over ℚ [orth hm]

private theorem riemannUp_rot (i j k l) :
    EE.riemannUp (rot m u) (rot3 m dg) (rot4 m ddg) i j k l =
    rot4 m (fun a b => Matrix.of (EE.riemannUp u dg ddg a b)) i j k l := by
  simp only [EE.riemannUp, EE.curl, EE.wedge, Pi.add_apply,
    christ_rot u hm, dChrist_rot u hm]
  simp only [rot4, rot3, Matrix.sum_apply, Matrix.smul_apply, rot, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply, Pi.add_apply, EE.curl, EE.wedge]
  tensor_ring over ℚ [orth hm]

private theorem ricci_rot :
    EE.ricci (rot m u) (rot3 m dg) (rot4 m ddg) = rot m (EE.ricci u dg ddg) := by
  apply Matrix.ext
  intro i j
  simp only [EE.ricci, EE.contract, Matrix.of_apply, riemannUp_rot u hm]
  simp only [rot4, rot3, Matrix.sum_apply, Matrix.smul_apply, rot, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply]
  tensor_ring over ℚ [orth hm]

theorem density_rot (Λ μ : R) :
    EE.density Λ μ (rot m g) (rot m u) (rot3 m dg) (rot4 m ddg) =
    rot m (EE.density Λ μ g u dg ddg) := by
  unfold EE.density EE.raise EE.einstein EE.scalar
  rw [ricci_rot u hm, pair_rot _ _ hm]
  simp only [rot_add, rot_mul _ _ hm, rot_smul]

end Tensor
end

section

open ZoomCalc Logic

open scoped Matrix

variable [Zoom] {σ : Type} [Finite σ]

namespace Formal

/-- Permutation plus scalar transformation. -/
@[no_expose]
def hom (φ : Map) (π : Equiv.Perm σ) : Series σ KC →+* Series σ KC where
  toFun f := ⟨fun n => φ.scalar (f (perm π.symm n))⟩
  map_zero' := Series.ext fun _ => map_zero _
  map_add' := fun _ _ => Series.ext fun _ => map_add _ _ _
  map_one' := by
    classical
    apply Series.ext
    intro n
    change φ.scalar ((1 : Series σ KC) (perm π.symm n)) = _
    rw [Series.one_apply, Series.one_apply, perm_eq_zero]
    split
    · exact map_one _
    · exact map_zero _
  map_mul' := by
    intro f g
    apply Series.ext
    intro n
    change φ.scalar ((f * g) (perm π.symm n)) = _
    rw [Series.mul_apply, split_perm, Series.mul_apply, map_sum]
    exact Finset.sum_congr rfl fun _ _ => map_mul _ _ _

variable (φ : Map) (π : Equiv.Perm σ)

theorem hom_coeff (f : Series σ KC) (n) :
    hom φ π f n = φ.scalar (f (perm π.symm n)) := by rfl

theorem hom_coeff_perm (f : Series σ KC) (n) :
    hom φ π f (perm π n) = φ.scalar (f n) := by rw [hom_coeff, perm_symm_perm]

theorem hom_C (c : KC) : hom φ π (Series.C c) = Series.C (φ.scalar c) := by
  classical
  apply Series.ext; intro n
  rw [hom_coeff, Series.C_apply, Series.C_apply, perm_eq_zero]
  split
  · rfl
  · exact map_zero _

abbrev Mat (σ : Type) := Matrix (Fin 4) (Fin 4) (Series σ KC)

def coeff (g : Mat σ) (n : MI σ) : KM := Matrix.of fun i j => g i j n

/-- The orthogonal matrix acting over series. -/
def axes (σ : Type) [Finite σ] (φ : Map) : Mat σ :=
  φ.iso.mc.map Series.C

theorem orth : (axes σ φ)ᵀ * axes σ φ = 1 := by
  change Series.C.mapMatrix φ.iso.mcᵀ * Series.C.mapMatrix φ.iso.mc = _
  rw [← map_mul, φ.iso.orth_mc, map_one]

/-- Transformation of a matrix. -/
def act (g : Mat σ) : Mat σ :=
  Tensor.rot (axes σ φ) ((hom φ π).mapMatrix g)

def act3 (dg : Fin 4 → Mat σ) : Fin 4 → Mat σ :=
  Tensor.rot3 (axes σ φ) (fun i => (hom φ π).mapMatrix (dg i))

def act4 (ddg : Fin 4 → Fin 4 → Mat σ) : Fin 4 → Fin 4 → Mat σ :=
  Tensor.rot4 (axes σ φ) (fun i j => (hom φ π).mapMatrix (ddg i j))

theorem coeff_act (g : Mat σ) (n) :
    coeff (act φ π g) (perm π n) = φ.mat (coeff g n) := by
  rw [Map.mat_apply]
  apply Matrix.ext
  intro i j
  simp only [coeff, act, axes, Tensor.rot, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.map_apply, Matrix.of_apply, Iso.mat, Series.sum_apply, Series.mul_C_apply,
    Series.C_mul_apply, RingHom.mapMatrix_apply, hom_coeff_perm]

/-- Read coefficients of a linear combination over the axes. -/
private theorem coeff_sum_smul (g : Fin 4 → Mat σ) (n) (i) :
    coeff (∑ k, axes σ φ i k • g k) n = ∑ k, φ.iso.mc i k • coeff (g k) n := by
  apply Matrix.ext
  intro j l
  simp only [coeff, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, axes, Matrix.map_apply,
    smul_eq_mul, Series.sum_apply, Series.C_mul_apply]

theorem coeff_act3 (dg : Fin 4 → Mat σ) (n) (i) :
    coeff (act3 φ π dg i) (perm π n) =
      ∑ k, φ.iso.mc i k • φ.mat (coeff (dg k) n) := by
  rw [act3, Tensor.rot3]
  simp only [coeff_sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  apply congrArg (φ.iso.mc i k • ·)
  exact coeff_act φ π (dg k) n

theorem coeff_act4 (ddg : Fin 4 → Fin 4 → Mat σ) (n) (i j) :
    coeff (act4 φ π ddg i j) (perm π n) =
      ∑ k, φ.iso.mc i k • ∑ l, φ.iso.mc j l • φ.mat (coeff (ddg k l) n) := by
  rw [act4, Tensor.rot4]
  simp only [coeff_sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  apply congrArg (φ.iso.mc i k • ·)
  exact coeff_act3 φ π (ddg k) n j

theorem act_one : act φ π 1 = 1 := by
  rw [act, map_one, Tensor.rot_one (m := axes σ φ) (orth φ)]

theorem act_mul (g u : Mat σ) : act φ π (g * u) = act φ π g * act φ π u := by
  rw [act, act, act, map_mul, Tensor.rot_mul (m := axes σ φ) _ _ (orth φ)]

theorem det_act (g : Mat σ) : (act φ π g).det = hom φ π g.det := by
  rw [act, Tensor.det_rot (m := axes σ φ) _ (orth φ), RingHom.map_det]

/-- Equivariance of Einstein density on series-valued jets. -/
theorem act_density (Λ μ) (g u : Mat σ) dg ddg :
    act φ π (EE.density Λ μ g u dg ddg) =
      EE.density (hom φ π Λ) (hom φ π μ) (act φ π g) (act φ π u)
        (act3 φ π dg) (act4 φ π ddg) := by
  simp only [act, act3, act4, RingHom.mapMatrix_apply, EE.map_density,
    Tensor.density_rot (m := axes σ φ) _ _ (orth φ)]

/-! ## The packed series -/

variable {φ π} {α : Type} {ι : α → Type} {g g' : Meter σ ι}
  {z z' : Clocks ι × K4}

omit [Finite σ] in
theorem coeff_pack (g : Meter σ ι) (z n) : coeff (pack g z) n = g n z := rfl

omit [Finite σ] in
theorem coeff_ext (π : Equiv.Perm σ) {f f' : Mat σ}
    (h : ∀ n, coeff f (perm π n) = coeff f' (perm π n)) : f = f' := by
  apply Matrix.ext
  intro i j
  apply Series.ext
  intro n
  specialize h (perm π.symm n)
  rw [perm_perm_symm] at h
  exact congrArg (fun b : KM => b i j) h

theorem pack_match :
    pack g' z' = act φ π (pack g z) ↔
    ∀ n, g' (perm π n) z' = φ.mat (g n z) := by
  constructor
  · intro h n
    rw [← coeff_pack, h, coeff_act, coeff_pack]
  · intro h
    exact coeff_ext π (by simpa only [coeff_pack, coeff_act])

private theorem ne_zero {b : KC} (h : b.re < 0) : b ≠ 0 :=
  fun e => (by rw [e, KC.zero_re] at h; exact lt_irrefl _ h)

private theorem pos (h : (g 0 z).det.re < 0) : 0 < (point (volume g) z 0).re := by
  rw [point_apply, volume_zero (ne_zero h)]
  exact KC.sqrt_re_pos (by rw [KC.neg_re]; exact neg_pos.mpr h)

variable (hd : (g 0 z).det.re < 0) (hd' : (g' 0 z').det.re < 0)
  (hg : pack g' z' = act φ π (pack g z))
include hd hd' hg

theorem pack_upper_match :
    pack (upper g') z' = act φ π (pack (upper g) z) := by
  apply left_inv_eq_right_inv (upper_mul (ne_zero hd'))
  rw [hg, ← act_mul, mul_upper (ne_zero hd), act_one]

private theorem volume_match :
    point (volume g') z' = hom φ π (point (volume g) z) := by
  apply Series.ext; intro n
  refine Series.Agree.of_square (MI.down_le n) ?_ ?_ (le_refl n)
  · rw [volume_sq hd', hg, det_act, ← map_mul, volume_sq hd, map_neg]
    exact .refl _
  · have hu : ∀ a : KC, 0 < a.re → IsUnit a := by
      intro a ha
      exact isUnit_iff_ne_zero.mpr fun e => by rw [e, KC.zero_re] at ha; exact lt_irrefl _ ha
    apply hu
    have hs (b : KC) : (φ.scalar b).re = b.re := by
      rw [Map.scalar_apply]; cases φ.star <;> simp
    rw [KC.add_re, hom_coeff, perm_zero, hs]
    exact add_pos (pos hd') (pos hd)

/-- If whole formal jets match, so does the whole density. -/
theorem pack_dens_match {Λ Λ' : KC} (hc : Λ' = φ.scalar Λ)
    (hdg : (fun i => pack (dxMeter i g') z') =
      act3 φ π (fun i => pack (dxMeter i g) z))
    (hddg : (fun i j => pack (dxMeter i (dxMeter j g')) z') =
      act4 φ π (fun i j => pack (dxMeter i (dxMeter j g)) z)) :
    pack (dens Λ' g') z' = act φ π (pack (dens Λ g) z) := by
  rw [pack_dens, pack_dens, act_density, hom_C, hc, volume_match hd hd' hg, hg,
    pack_upper_match hd hd' hg, hdg, hddg]

end Formal

end

section

open Logic ZoomCalc Filter Formal

variable [Zoom] {σ α : Type} {ι : α → Type} {φ : Map} {π : Equiv.Perm σ}
  {D : Set (MI σ)} {U : Set K4}

/-! ## Equivariance on regular metrics -/

section

variable [ArcTheory] {g g' : Meter σ ι} {n : MI σ} {θ θ' : Clocks ι}

private theorem dx (hol : ∀ y, HolAt (freeze (g n) θ) y) (i x) :
    dxMeter i g n (θ, x) =
      difZ (freeze (g n) θ) x (Pi.single i 1) := by
  exact Matrix.ext fun j k => (hol x).difZ_linear (Matrix.entryLinearMap K KC j k) _

private theorem dx2 (hol : ∀ y, HolAt (freeze (g n) θ) y) (i j x) :
    dxMeter i (dxMeter j g) n (θ, x) =
      difZ (fun y => difZ (freeze (g n) θ) y (Pi.single j 1)) x (Pi.single i 1) := by
  have e : freeze (dxMeter j g n) θ = _ := funext (dx hol j)
  rw [dx, e]
  rw [e]
  exact fun y => (hol y).holAt_difZ_const _

omit [ArcTheory] in
private theorem mc_smul (i : Iso) (j k) (b : KM) : i.mc j k • b = i.m j k • b :=
  algebraMap_smul KC _ _

variable [Finite σ] {Λ Λ' : KC}

/-- First match all coefficients. -/
private theorem transform_all {x} (hx : NearZ x U) (hc : Λ' = φ.scalar Λ)
    (hd : (g 0 (θ, x)).det.re < 0) (hd' : (g' 0 (θ', φ.iso.pos x)).det.re < 0)
    (hol : ∀ n y, HolAt (freeze (g n) θ) y)
    (hol' : ∀ n y, HolAt (freeze (g' n) θ') y)
    (h : ∀ n, FieldMatch φ U (freeze (g n) θ) (freeze (g' (perm π n)) θ')) (n) :
    upper g' (perm π n) (θ', φ.iso.pos x) = φ.mat (upper g n (θ, x)) ∧
    dens Λ' g' (perm π n) (θ', φ.iso.pos x) = φ.mat (dens Λ g n (θ, x)) := by
  have hg : pack g' (θ', φ.iso.pos x) = act φ π (pack g (θ, x)) :=
    pack_match.mpr (fun m => h m hx.mem)
  refine ⟨pack_match.mp (pack_upper_match hd hd' hg) n, ?_⟩
  have ev (m) : ∀ᶠ y in nhdsZ x,
      freeze (g' (perm π m)) θ' (φ.iso.pos y) =
      (1 : K) • φ.mat.toLinearMap (freeze (g m) θ y) :=
    mem_of_superset (show U ∈ nhdsZ x from hx) fun y hy => (h m hy).trans (one_smul K _).symm
  refine pack_match.mp (pack_dens_match hd hd' hg hc ?_ ?_) n
  · funext i
    apply coeff_ext π
    intro m
    simp only [coeff_act3, coeff_pack, mc_smul, dx (hol' _), dx (hol _)]
    simpa only [mul_one, one_smul, AlgHom.toLinearMap_apply] using
      φ.iso.pos_frame.dif _ (hol m x) (ev m) i
  · funext i j
    apply coeff_ext π
    intro m
    simp only [coeff_act4, coeff_pack, mc_smul, dx2 (hol' _), dx2 (hol _)]
    simpa only [mul_one, one_smul, AlgHom.toLinearMap_apply] using
      φ.iso.pos_frame.dif2 _ (hol m x) (ev m) i j

end

/-- Regularity through a set of degrees. -/
structure Regular (S : Set (MI σ)) (g : Meter σ ι) : Prop where
  negative (z) : (g 0 z).det.re < 0
  hol {m} : m ∈ S → ∀ θ y, HolAt (freeze (g m) θ) y

section
open scoped Classical
variable {g g' : Meter σ ι} {n : MI σ} {S S' : Set (MI σ)}

private def cut (n : MI σ) (g : Meter σ ι) : Meter σ ι :=
  ⟨fun m => if m ≤ n then g m else 0⟩

private theorem cut_eq (g : Meter σ ι) (m) (hm : m ≤ n) : cut n g m = g m := ite_eq_left hm

private theorem Regular.cut_neg (hg : Regular S g) (n z) :
    (cut n g 0 z).det.re < 0 := by
  rw [cut_eq g 0 (fun _ => Nat.zero_le _)]
  exact hg.negative z

private theorem Regular.cut_hol (hg : Regular S g) (hn : ∀ m ≤ n, m ∈ S) (θ m y) :
    HolAt (freeze (cut n g m) θ) y := by
  by_cases hm : m ≤ n
  · rw [cut_eq _ _ hm]
    exact hg.hol (hn m hm) _ _
  · rw [show cut n g m = 0 from ite_eq_right hm]
    exact HolAt.const _

variable [Finite σ] {Λ Λ' : KC}

private theorem cut_upper (g : Meter σ ι) (n z) :
    upper (cut n g) n z = upper g n z :=
  upper_local fun m hm => by rw [cut_eq _ _ hm]

private theorem cut_dens (Λ : KC) (g : Meter σ ι) (n) :
    dens Λ (cut n g) n = dens Λ g n :=
  dens_causal Λ (cut_eq g)

/-- Matching metrics give matching inverse and Einstein density. -/
theorem InSync.transform [ArcTheory] {r}
    (h : InSync π D (ProfileMatch φ U r) g g')
    (cv : Coverage π D S S') (hu : ∀ ⦃x⦄, x ∈ U → NearZ x U)
    (hc : Λ' = φ.scalar Λ)
    (hg : Regular S g) (hg' : Regular S' g') :
    InSync π D (ProfileMatch φ U r) (upper g) (upper g') ∧
    InSync π D (ProfileMatch φ U r) (dens Λ g) (dens Λ' g') := by
  have both {n θ θ' x} (hn : n ∈ D) (ht : r θ θ') (hx : x ∈ U) :
      upper g' (perm π n) (θ', φ.iso.pos x) = φ.mat (upper g n (θ, x)) ∧
      dens Λ' g' (perm π n) (θ', φ.iso.pos x) = φ.mat (dens Λ g n (θ, x)) := by
    have l : ∀ m ≤ n, m ∈ S := fun m hm => cv.sub (cv.down.mem hn hm)
    have r' : ∀ m ≤ perm π n, m ∈ S' := by
      intro m
      obtain ⟨k, rfl⟩ := (permEquiv π).surjective m
      exact fun hm => cv.mapsTo (cv.down.mem hn ((perm_le π).mp hm))
    rw [← cut_upper, ← cut_dens, ← cut_upper g, ← cut_dens Λ g]
    refine transform_all (hu hx) hc (hg.cut_neg ..) (hg'.cut_neg ..)
      (hg.cut_hol l θ) (hg'.cut_hol r' θ') ?_ n
    intro m
    apply ProfileMatch.freeze _ ht
    simp only [cut, perm_le]
    split
    · exact h (cv.down.mem hn ‹_›)
    · exact AdditiveMatch.zero
  exact ⟨fun _ hn _ _ ht _ hx => (both hn ht hx).1, fun _ hn _ _ ht _ hx => (both hn ht hx).2⟩

end

/-! ## Averaging the clocks -/

variable [Finite α] [∀ a, Finite (ι a)] [LinearOrder α] {flip : α → Bool}

namespace ProfileMatch

open Clocks

variable [IntegrationTheory] [RawTheory]
  {f f' : GM ι} {w : ℝ} (h : ProfileMatch φ U (Mirrors flip) f f')
  (hf : UniformZ w f)
include h hf

theorem mean_axis (a) :
    ProfileMatch φ U (Mirrors flip) (Clocks.mean a f) (Clocks.mean a f') := by
  intro θ θ' ht
  exact (h.focus ht a).mean fun x _ =>
    (LiftsOn.id.pair (.const x)).post (hf.focus a θ).lifts

theorem before (s) :
    ProfileMatch φ U (Mirrors flip) (before s f) (before s f') := by
  induction s using setInduction with
  | empty => rwa [before_empty, before_empty]
  | insertMax a s hs ih =>
    rw [before_insert _ hs, before_insert _ hs]
    exact ih.mean_axis (hf.before _) a

theorem proj (a) :
    ProfileMatch φ U (Mirrors flip) (proj a f) (proj a f') := by
  rw [proj_eq, proj_eq]
  exact AdditiveMatch.sub (h.before hf _) (h.before hf _)

end ProfileMatch

/-! ## Comparing two solver calls -/

variable {β β' : Type}
  {F : Frame σ β ι} {L : β → Loom ι} {g : β → Meter σ ι} {p : β → Threads σ ι} {b : β}
  {F' : Frame σ β' ι} {L' : β' → Loom ι} {g' : β' → Meter σ ι} {p' : β' → Threads σ ι} {b' : β'}
  {y : β → Threads σ ι} {y' : β' → Threads σ ι}

/-- Hypotheses for the comparison. -/
structure Tied (φ : Map) (U : Set K4) (flip : α → Bool)
    (π : Equiv.Perm σ) (D : Set (MI σ))
    (F : Frame σ β ι) (L : β → Loom ι) (g : β → Meter σ ι) (p : β → Threads σ ι) (b : β)
    (F' : Frame σ β' ι) (L' : β' → Loom ι) (g' : β' → Meter σ ι)
    (p' : β' → Threads σ ι) (b' : β') : Prop where
  coverage : Coverage π D F.D F'.D
  near ⦃x⦄ : x ∈ U → NearZ x U
  left : Ready F L g p
  right : Ready F' L' g' p'
  ops (a) : OpsMatch φ U (Mirrors flip) (F.zone b a) (F'.zone b' a)
    ((L b).ops a) ((L' b').ops a)
  lambda : (L' b').Λ = φ.scalar (L b).Λ
  bed : InSync π D (ProfileMatch φ U (Mirrors flip)) (g b) (g' b')
  seed (a) : InSync π D (ProfileMatch φ U (Mirrors flip)) (p b a) (p' b' a)

private theorem regular [RawTheory] (h : Ready F L g p) (b) : Regular F.D (g b) where
  negative z := (h.ground.star b z).negative
  hol hn θ x := ⟨_, ((h.ground.uniform h.works hn b).freeze θ).hol x⟩

private theorem regular_stitch [RawTheory] (h : Ready F L g p) (hy : ThreadOK F y) (b) :
    Regular F.D (stitch (g b) (y b)) where
  negative z := by rw [hy.stitch_zero]; exact (h.ground.star b z).negative
  hol hn θ x := ⟨_, ((h.works.uniform_stitch h.ground hy hn b).freeze θ).hol x⟩

private theorem ok [Finite σ] (h : Ready F L g p) (hy : ThreadOK F y) {n} (hn : n ∈ F.D) :
    OK F.G n (fun b => dens (L b).Λ (stitch (g b) (y b)) n) :=
  h.works.master.ok_dens _ h.works.lambda (h.works.fits_stitch h.ground hy) hn

namespace Tied

variable (h : Tied φ U flip π D F L g p b F' L' g' p' b')
include h

local notation "Sync" => InSync π D (ProfileMatch φ U (Mirrors flip))

private theorem matched_stitch {v v' : Threads σ ι} (hv : ∀ a, Sync (v a) (v' a)) :
    Sync (stitch (g b) v) (stitch (g' b') v') := by
  intro n hn
  let := Fintype.ofFinite α
  rw [stitch_apply, stitch_apply]
  exact AdditiveMatch.add (h.bed hn) (AdditiveMatch.sum fun a _ => hv a hn)

variable [Finite σ] [ArcTheory] [IntegrationTheory] [RawTheory] [Logic.Theory]

private theorem turn (hy : ThreadOK F y) (hy' : ThreadOK F' y')
    (m : ∀ a, Sync (y b a) (y' b' a)) (a) :
    Sync ((L b).turn (g b) (p b) (y b) a) ((L' b').turn (g' b') (p' b') (y' b') a) := by
  have d := ((h.matched_stitch m).transform h.coverage h.near h.lambda
    (regular_stitch h.left hy b) (regular_stitch h.right hy' b')).2
  intro n hn
  have l := h.coverage.sub hn
  have r := h.coverage.mapsTo hn
  rw [h.left.correct.turn_eq hy l, h.right.correct.turn_eq hy' r,
    Loom.rawTurn_apply, Loom.rawTurn_apply]
  refine AdditiveMatch.sub (AdditiveMatch.add (h.seed a hn) ?_) ?_
  · exact (h.ops a).C ((hy.yok l a).sane b) ((hy'.yok r a).sane b') (m a hn)
  · have hl := ok h.left hy l
    exact (h.ops a).T
      (h.left.works.sane_proj l hl b a) (h.right.works.sane_proj r (ok h.right hy' r) b' a)
      ((d hn).proj (h.left.works.master.ok_uniform l hl b) a)

private theorem trial (k) : ∀ a,
    Sync ((L b).trial (g b) (p b) k a) ((L' b').trial (g' b') (p' b') k a) := by
  induction k with
  | zero =>
    intro a
    rw [Loom.trial_zero, Loom.trial_zero]
    exact AdditiveMatch.zero
  | succ k ih =>
    intro a
    rw [Loom.trial_succ, Loom.trial_succ]
    exact h.turn (h.left.correct.trial_ok k) (h.right.correct.trial_ok k) ih a

theorem solve (a) :
    Sync ((L b).solve (g b) (p b) a) ((L' b').solve (g' b') (p' b') a) := by
  intro n hn θ θ' ht x hx
  have l := h.left.correct.limit (h.coverage.sub hn) a
  have r := h.right.correct.limit (h.coverage.mapsTo hn) a
  refine φ.mat_convs ?_ ?_ (fun k => h.trial k a hn ht hx)
  · exact fun t => (l t).mono fun _ e => e b (θ, x)
  · exact fun t => (r t).mono fun _ e => e b' (θ', φ.iso.pos x)

theorem fabric : Sync ((L b).fabric (g b) (p b)) ((L' b').fabric (g' b') (p' b')) :=
  h.matched_stitch h.solve

theorem upper_dens :
    Sync (upper ((L b).fabric (g b) (p b))) (upper ((L' b').fabric (g' b') (p' b'))) ∧
    Sync (dens (L b).Λ ((L b).fabric (g b) (p b)))
      (dens (L' b').Λ ((L' b').fabric (g' b') (p' b'))) :=
  h.fabric.transform h.coverage h.near h.lambda
    (regular_stitch h.left h.left.correct.solve_ok b)
    (regular_stitch h.right h.right.correct.solve_ok b')

theorem corr : Sync ((L b).corr (g b) (p b)) ((L' b').corr (g' b') (p' b')) := by
  have d := (h.bed.transform h.coverage h.near h.lambda
    (regular h.left b) (regular h.right b')).2
  intro n hn
  have l := h.coverage.sub hn
  have r := h.coverage.mapsTo hn
  have e := (h.upper_dens.2 hn).before (h.left.dens_uniform l b) Set.univ
  rw [h.left.correct.effective l, h.right.correct.effective r] at e
  simpa only [add_sub_cancel_left] using AdditiveMatch.sub e (d hn)

end Tied

end

section

/-! ## Score -/

open Score ZoomCalc
open scoped Matrix

section

variable [Zoom]

private theorem form_dot (m : KM) (p : K4) :
    form m p = (fun i => (p i : KC)) ⬝ᵥ (m *ᵥ (fun i => p i)) := by
  simp only [form, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [← mul_assoc, mul_comm (m _ _)]

theorem form_rotate (φ : Map) (m : KM) (p : K4) (c : K) :
    form (φ.mat m) (c • (φ.iso.m *ᵥ p)) = c ^ 2 • φ.scalar (form m p) := by
  have e : (fun i => ((c • (φ.iso.m *ᵥ p)) i : KC)) = c • φ.vec (fun i => p i) := by
    rw [φ.vec_ofK]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
    exact map_mul (algebraMap K KC) _ _
  rw [form_dot, e, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    ← φ.vec_mulVec, φ.vec_dot, ← form_dot, sq, mul_smul]

theorem InSync.principal {t : Tune} {σ : Type} [Finite σ] {g g' : Logic.Meter σ t.key}
    {φ : Map} {U : Set K4} {Y : Avg.Port} {π D r}
    (h : InSync π D (ProfileMatch φ U r) (Logic.upper g) (Logic.upper g'))
    (hy : Set.MapsTo Prod.fst Y U) (c : K) :
    InSync π D (WaveMatch φ Y c r 2) (principal g) (principal g') := by
  intro n hn θ θ' ht z hz
  change form (Logic.upper g' (perm π n) (θ', φ.iso.pos z.1)) _ = _
  rw [h hn ht (hy hz)]
  exact form_rotate ..

end

theorem provider [ArcTheory] [IntegrationTheory] [RawTheory]
    [Logic.Theory] [Score.Theory] [OpticsTheory] : Theory where
  sync := by
    intro z t σ β ρ β' ρ' i j j' φ U Y c flip π D
      H L G k b H' L' G' k' b' h hl hr
    have l := hl.correct
    have r := hr.correct
    have tie : Tied φ U flip π D
        (H.vac L (G ∅)) (H.looms L) k.meter k.seed b
        (H'.vac L' (G' ∅)) (H'.looms L') k'.meter k'.seed b' :=
      { coverage := h.coverage
        near := h.domains.near
        left := l.ready
        right := r.ready
        ops := fun a => OpsMatch.act fun _ _ ht => (h.pilot a ht).ops
        lambda := h.lambda
        bed := fun _ hn => (h.bed hn).inert
        seed := h.seed }
    have both := tie.upper_dens
    exact
      { lambda := h.lambda
        bed := h.bed
        seed := h.seed
        wave := tie.solve
        fabric := tie.fabric
        corr := tie.corr
        dens := both.2
        h := fun u _ hn =>
          (tie.fabric hn).before (tie.left.fabric_uniform (tie.coverage.sub hn) b) u
        e := fun u _ hn =>
          (both.2 hn).before (tie.left.dens_uniform (tie.coverage.sub hn) b) u
        optics := OpticsTheory.sync l.armed l.start b r.armed r.start b'
          h.coverage h.domains.phase
          (fun a _ _ ht => (h.pilot a ht).device)
          (both.1.principal h.domains.proj c)
        shape := fun a _ _ ht => ⟨(h.pilot a ht).device.χ, (h.pilot a ht).device.M⟩ }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Rotate.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate
