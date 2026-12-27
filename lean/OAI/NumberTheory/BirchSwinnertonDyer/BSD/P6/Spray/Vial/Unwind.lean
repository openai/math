module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Vial.Angle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Formal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Eval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PadicLog

/-!
# One normalized path
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace BSD.P6.Spray.Vial

open Common Hodge

variable {p : Nat.Primes} (E : EC ℚ)

open _root_.CategoryTheory CategoryTheory
open scoped Analytic

section

variable (p)
variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {G : GS K}
variable {H : GS R} [H.IsSmooth]
variable {A B : Type} [CommRing A] [CommRing B] [FormalBase p A] [FormalBase p B]

def path (z : H.Lie) (i : R →+* A) (t : A) : H.pt i :=
  (H.bc i).formalExp p le_rfl (t • H.lieBaseChange i z)

lemma map_path (z : H.Lie) {i : R →+* A} {j} (f : A →+* B)
    (h : f.comp i = j) (t) :
    H.map f h (path p z i t) = path p z j (f t) := by
  subst j
  refine ((H.bc i).map_formalExp p le_rfl f _).trans ?_
  change (H.bc _).formalExp p le_rfl (H.lieMap f rfl (_ • _)) = _
  rw [LinearMap.map_smulₛₗ, GS.lieMap_lieBaseChange]
  rfl

lemma path_id [FormalBase p R] (z : H.Lie) (t : R) :
    path p z (.id R) t = H.formalExp p le_rfl (t • z) := by
  have e := H.map_formalExp p le_rfl (.id R) (t • z)
  erw [H.map_id (H.formalExp p le_rfl (t • z)), LinearMap.map_smulₛₗ] at e
  exact e.symm

lemma path_eval (z : H.Lie) (i : R →+* A) (e : DualNumber A →ₐ[A] A)
    (j : DualNumber R →+* A) (h : j.comp (algebraMap R _) = i)
    (h' : e.toRingHom.comp (DualNum.map i) = j) :
    path p z i (e DualNumber.eps) = p.val ^ 2 • H.map j h z.val := by
  rw [path, GS.formalExp_tangent]
  have k : e.toRingHom.comp ((algebraMap _ _).comp i) = i :=
    RingHom.ext fun a => e.commutes (i a)
  exact congrArg ((p.val ^ 2 : ℕ) • ·)
    (H.map_map_eq (hi := DualNum.map_comp_algebraMap i) (hj := k) (hij := h) h' z.val)

lemma path_tangent [FormalBase p (DualNumber R)] (z : H.Lie) :
    path p z (algebraMap R _) DualNumber.eps = p.val ^ 2 • z.val := by
  let e : DualNumber (DualNumber R) →ₐ[DualNumber R] DualNumber R :=
    DualNumber.lift ⟨(Algebra.ofId _ _, DualNumber.eps), by simp, fun _ => Commute.all ..⟩
  have em : e DualNumber.eps = DualNumber.eps := by simp [e]
  rw [← em, path_eval p z (algebraMap _ _) e (.id _) rfl, H.map_id]
  apply RingHom.ext
  rintro ⟨x, y⟩
  simp [e, DualNum.map]
  change algebraMap R (DualNumber R) x + algebraMap R _ y * DualNumber.eps = _
  ext <;> simp

variable (M : GroupModel R G) [M.scheme.IsSmooth]
variable (z : M.scheme.Lie)
variable {U W : Type} [CommRing U] [CommRing W]

def thread (i : R →+* A) (j : K →+* U) (r : A →+* U)
    (h : r.comp i = j.comp (algebraMap R K)) (t : A) : G.pt j :=
  M.generic.app j (M.scheme.map r h (path p z i t))

lemma map_thread {i : R →+* A} {i'} {j : K →+* U} {j'} {r : A →+* U} {r' h h'}
    (f : A →+* B) (e : U →+* W)
    (cf : f.comp i = i') (ce : e.comp j = j')
    (hr : e.comp r = r'.comp f) (t u) (ht : f t = u) :
    G.map e ce (thread p M z i j r h t) = thread p M z i' j' r' h' u := by
  rw [thread, thread, ← M.generic.naturality, ← ht, ← map_path p z f cf]
  have ec : e.comp (j.comp (algebraMap R K)) = j'.comp (algebraMap R K) := by
    rw [← RingHom.comp_assoc, ce]
  apply congrArg
  exact (M.scheme.map_map_eq (hi := h) (hj := ec) hr _).trans
    (M.scheme.map_map f cf r' h' _).symm

lemma thread_tangent [FormalBase p (DualNumber R)] :
    thread p M z (algebraMap R _) (algebraMap K _) (DualNum.map (algebraMap R K))
      (DualNum.map_comp_algebraMap _) DualNumber.eps =
        (p.val ^ 2 • M.lie z).val := by
  rw [thread, path_tangent, map_nsmul, map_nsmul]
  exact (map_nsmul (GS.Lie.valHom G) _ (M.lie z)).symm

lemma thread_point [FormalBase p R] (t : R) :
    thread p M z (.id R) (.id K) (algebraMap R K) rfl t =
        M.points (M.scheme.formalExp p le_rfl (t • z)) := by
  rw [thread, path_id]
  rfl

end

variable {R : Type} [CommRing R]

-- As in P4 on [formal characters](../../../Common/GS/Char.lean).
private lemma smod_map {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M →ₗ[R] N) {I : Ideal R} {x y : M}
    (h : x ≡ y [SMOD I • (⊤ : Submodule R M)]) :
    f x ≡ f y [SMOD I • (⊤ : Submodule R N)] :=
  (h.map f).mono (by rw [Submodule.map_smul'']; exact Submodule.smul_mono le_rfl le_top)

private lemma complete_prod (I : Ideal R) [IsAdicComplete I R] :
    IsAdicComplete I (R × R) where
  haus' x h := Prod.ext
    (IsHausdorff.haus (I := I) inferInstance _ (fun n => smod_map (LinearMap.fst R R R) (h n)))
    (IsHausdorff.haus (I := I) inferInstance _ (fun n => smod_map (LinearMap.snd R R R) (h n)))
  prec' f hf := by
    obtain ⟨a, ha⟩ := IsPrecomplete.prec' (I := I) (fun n => (f n).1)
      (fun h => smod_map (LinearMap.fst R R R) (hf h))
    obtain ⟨b, hb⟩ := IsPrecomplete.prec' (I := I) (fun n => (f n).2)
      (fun h => smod_map (LinearMap.snd R R R) (hf h))
    refine ⟨(a, b), fun n => ?_⟩
    simpa using (smod_map (LinearMap.inl R R R) (ha n)).add
      (smod_map (LinearMap.inr R R R) (hb n))

lemma dual_base (p : Nat.Primes) [FormalBase p R] : FormalBase p (DualNumber R) where
  isLocal := by
    have := FormalBase.isLocal (p := p) (R := R)
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self (fun x => ?_)
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.isUnit_iff_isUnit_fst]
    exact IsLocalRing.isUnit_or_isUnit_one_sub_self x.fst
  complete := by
    have := FormalBase.complete (p := p) (R := R)
    rw [← map_natCast (algebraMap R (DualNumber R)), ← Set.image_singleton,
      ← Ideal.map_span, IsAdicComplete.map_algebraMap_iff]
    change IsAdicComplete _ (R × R)
    exact complete_prod _
  regular := by
    rw [← map_natCast (algebraMap R (DualNumber R))]
    suffices h : IsLeftRegular (algebraMap R (DualNumber R) p) from
      ⟨h, fun x y e => h ((mul_comm _ _).trans (e.trans (mul_comm _ _)))⟩
    intro x y e
    have h := (FormalBase.regular (p := p) (R := R)).left
    ext
    · exact h (congrArg Prod.fst e)
    · apply h
      simpa using congrArg TrivSqZeroExt.snd e

abbrev Q (p : Nat.Primes) := E.toGS.bc (algebraMap ℚ ℚ_[p])
abbrev O (p : Nat.Primes) := LocalInt ℚ_[p]

structure Bur (p : Nat.Primes) where
  model : GroupModel (O p) (Q E p)
  smooth : model.scheme.IsSmooth
  sep : model.scheme.Separated
  z : model.scheme.Lie
  nz : model.lie z ≠ 0

attribute [instance] Bur.smooth Bur.sep

lemma exists_bur (p : Nat.Primes) : Nonempty (Bur E p) := by
  let M := (Q E p).neron (O p)
  have h := M.isBaseChange_lie
  suffices s : ∃ z, M.lie z ≠ 0 by
    obtain ⟨z, hz⟩ := s
    exact ⟨⟨M, inferInstance, inferInstance, z, hz⟩⟩
  by_contra! hc

  let b := E.lieBasisOver ℚ_[p] E.readingBasis
  exact b.ne_zero 0 (h.inductionOn (b 0) (motive := (· = 0)) hc (by simp) (by simp))

variable {E}
namespace Bur
variable (w : Bur E p)

def dir := p.val ^ 2 • w.model.lie w.z

def size := E.readingOver ℚ_[p] w.dir

lemma size_ne : w.size ≠ 0 := by
  rw [size, ne_eq, E.readingOver_zero_iff, dir,
    ← Nat.cast_smul_eq_nsmul ℚ_[p], smul_eq_zero]
  simp [w.nz, p.prop.ne_zero]

lemma fires (t : O p) :
    ∃ x : E.boundedOver ℚ_[p],
      x.val = thread p w.model w.z (.id _) (.id _) (algebraMap (O p) ℚ_[p]) rfl t ∧
      E.readingOver ℚ_[p] (E.padicLogOver ℚ_[p] x) = t.val * w.size := by
  obtain ⟨h, e⟩ := (Q E p).isPadicLog w.model w.smooth w.sep p Padic.norm_p_lt_one
    2 le_rfl _ (GS.reducePow_formalExp _ _ le_rfl (t • w.z)) _
    (GS.isFormalLog_formalExp _ _ le_rfl _)
  refine ⟨⟨_, h⟩, (thread_point p w.model w.z t).symm, ?_⟩
  rw [map_smul w.model.lie, smul_comm] at e
  change _ = t • w.dir at e
  change E.readingOver ℚ_[p] ((Q E p).padicLog _) = _
  rw [e, LinearMap.map_smul_of_tower]
  rfl

end Bur
end BSD.P6.Spray.Vial
end

/-!
# Mapping the path
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace BSD.P6.Spray.Vial

open Common Hodge

variable {p : Nat.Primes} (E : EC ℚ)

open _root_.CategoryTheory CategoryTheory
open scoped Analytic
open Modular.Geo

open Filter Topology

abbrev blade (p : Nat.Primes) := algebraMap (DiskPos p) (Disk p)
abbrev root (p : Nat.Primes) :=
  (algebraMap (Cp p) (Disk p)).comp (algebraMap ℚ_[p] (Cp p))

private lemma mod_disk (x y : DiskPos p) (n : ℕ) :
    x ≡ y [SMOD (Ideal.span {(p : DiskPos p)})^n •
      (⊤ : Submodule (DiskPos p) (DiskPos p))] ↔
      dist (blade p x) (blade p y) ≤ ‖(p : Cp p)‖^n := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton,
    ← map_natCast (algebraMap (ballCp p) (DiskPos p)), ← map_pow, DiskPos.scale_dvd,
    map_sub, dist_eq_norm, norm_pow]
  rfl

private lemma complete_disk :
    IsAdicComplete (Ideal.span {(p : DiskPos p)}) (DiskPos p) := by
  have hp : ‖(p : Cp p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']
    exact Padic.norm_p_lt_one
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    apply DiskPos.injective
    rw [← dist_le_zero]
    exact ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp)
      (fun n => (mod_disk ..).mp (hx n))
  · intro f hf

    have c : CauchySeq (fun n => blade p (f n)) :=
      cauchySeq_of_le_geometric _ 1 hp (fun n => by
        rw [one_mul]; exact (mod_disk ..).mp (hf n.le_succ))
    obtain ⟨x, h⟩ := cauchySeq_tendsto_of_complete c
    obtain ⟨y, rfl⟩ := DiskPos.range.mpr (le_of_tendsto' h.norm
      (fun _ => DiskPos.norm_le_one _))
    refine ⟨y, fun n => (mod_disk ..).mpr ?_⟩
    refine le_of_tendsto (tendsto_const_nhds.dist h) ?_
    filter_upwards [eventually_ge_atTop n] with m hm using (mod_disk ..).mp (hf hm)

local instance : FormalBase p (DiskPos p) :=
  ⟨inferInstance, complete_disk, isRegular_iff_ne_zero.mpr (by
    intro hz
    have h := congrArg (blade p) hz
    rw [map_natCast, map_zero] at h
    exact NeZero.ne _ h)⟩

def grit (p : Nat.Primes) : O p →+* ballCp p :=
  ((algebraMap ℚ_[p] (Cp p)).comp (algebraMap (O p) ℚ_[p])).codRestrict _ (fun x => by
    change ‖algebraMap _ (Cp p) x.val‖ ≤ 1
    rw [norm_algebraMap']
    exact x.prop)

def gritD (p : Nat.Primes) : O p →+* DiskPos p :=
  (algebraMap _ _).comp (grit p)

lemma gritD_base :
    (blade p).comp (gritD p) = (root p).comp (algebraMap (O p) ℚ_[p]) :=
  RingHom.ext fun x => DiskPos.toDisk_algebraMap (grit p x)

variable {E}
namespace Bur
variable (w : Bur E p)

def spiral : (Q E p).pt (root p) :=
  thread p w.model w.z (gritD p) _ (blade p) gritD_base DiskPos.X

abbrev swirl (g : Gp p) := MulSemiringAction.toRingHom (Gp p) (Disk p) g

lemma swirl_root (g : Gp p) : (swirl g).comp (root p) = root p := by
  ext t : 1
  change g • algebraMap (Cp p) (Disk p) (algebraMap ℚ_[p] _ t) = _
  rw [Disk.gq_algebraMap, Algebra.algebraMap_eq_smul_one t, smul_comm, smul_one,
    ← Algebra.algebraMap_eq_smul_one]
  rfl

lemma swirl_spiral (g : Gp p) :
    (Q E p).map (swirl g) (swirl_root g) w.spiral = w.spiral := by
  let f := MulSemiringAction.toRingHom (Gp p) (DiskPos p) g
  refine map_thread p _ _ f _ ?_ (swirl_root g)
    (RingHom.ext (fun x => (DiskPos.toDisk_gq g x).symm)) _ _ (DiskPos.gq_X g)
  refine RingHom.ext fun x => DiskPos.injective ?_
  change blade p (g • gritD p x) = _
  rw [blade, DiskPos.toDisk_gq]
  rw [show algebraMap _ _ (gritD p x) = _ from DFunLike.congr_fun gritD_base x]
  exact DFunLike.congr_fun (swirl_root g) _

lemma eval_root {t : Cp p} (h : ‖t‖ < 1) :
    (Disk.eval t h).toRingHom.comp (root p) = algebraMap ℚ_[p] (Cp p) :=
  RingHom.ext fun _ => (Disk.eval t h).commutes _

lemma eval_spiral {t : Cp p} (h : ‖t‖ < 1)
    {s : O p} (e : algebraMap ℚ_[p] _ s.val = t) :
    (Q E p).map (Disk.eval t h).toRingHom
        (eval_root h) w.spiral =
      (Q E p).extend ℚ_[p] (Cp p)
        (thread p w.model w.z (.id _) (.id _) (algebraMap _ _) rfl s) := by
  let b := thread p w.model w.z (grit p) (algebraMap ℚ_[p] _) (algebraMap _ (Cp p)) rfl
    (grit p s)
  refine Eq.trans (b := b) ?_ ?_
  · refine map_thread p _ _ (DiskPos.eval (smallArg t h)).toRingHom _
      ?_ (eval_root h) ?_ _ _ ?_
    · exact RingHom.ext fun _ => (DiskPos.eval _).commutes _
    · exact RingHom.ext fun _ => Disk.eval_pos ..
    · exact (DiskPos.eval_X _).trans (Subtype.ext e.symm)
  · symm
    exact map_thread p _ _ (grit p) (algebraMap ℚ_[p] (Cp p)) rfl rfl rfl s _ rfl

lemma eval_zero_spiral (h : ‖(0 : Cp p)‖ < 1) :
    (Q E p).map (Disk.eval _ h).toRingHom (eval_root h) w.spiral = 0 := by
  rw [w.eval_spiral h (s := 0) (map_zero _), thread_point,
    zero_smul, map_zero, map_zero, map_zero]

variable (J : Disk p →+* DualNumber (Cp p))
  (hj : ∀ f, J f = ⟨f.coeff 0, f.coeff 1⟩)
local notation "c" => algebraMap ℚ_[p] (Cp p)
local notation "m" => algebraMap (Cp p) (DualNumber (Cp p))

include hj

lemma jet_root : J.comp (root p) = (m).comp c := by
  refine RingHom.ext fun x => ?_
  rw [root, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
    hj, Disk.coeff_algebraMap, Disk.coeff_algebraMap,
    _root_.ite_eq_left rfl, _root_.ite_eq_right (by decide)]
  rfl

local notation "I" => DualNum.map (algebraMap (ballCp p) (Cp p))

lemma jet_disk_pos :
    ∃ f : DiskPos p →+* DualNumber (ballCp p),
      f.comp (gritD p) = (algebraMap _ _).comp (grit p) ∧
      J.comp (blade p) = (I).comp f ∧
      f DiskPos.X = DualNumber.eps := by
  let f (x : DiskPos p) : DualNumber (ballCp p) := ⟨x.coeff 0, x.coeff 1⟩
  have h (x) : J (blade p x) = I (f x) := by
    rw [hj, blade, DiskPos.coeff_toDisk, DiskPos.coeff_toDisk]
    rfl
  have hi : Function.Injective I := by
    intro x y e
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))
  let F : DiskPos p →+* DualNumber (ballCp p) :=
    { toFun := f
      map_zero' := hi (by rw [← h, map_zero, map_zero, map_zero])
      map_one' := hi (by rw [← h, map_one, map_one, map_one])
      map_mul' := fun _ _ => hi (by rw [map_mul, ← h, ← h, ← h, map_mul, map_mul])
      map_add' := fun _ _ => hi (by rw [map_add, ← h, ← h, ← h, map_add, map_add]) }
  refine ⟨F, RingHom.ext fun x => ?_, RingHom.ext h, ?_⟩
  · change f (algebraMap _ _ (grit p x)) = _
    unfold f
    rw [DiskPos.coeff_algebraMap, DiskPos.coeff_algebraMap, _root_.ite_eq_left rfl,
      _root_.ite_eq_right (by decide)]
    rfl
  · change f _ = _
    unfold f
    rw [DiskPos.coeff_X, DiskPos.coeff_X, _root_.ite_eq_right (by decide), _root_.ite_eq_left rfl]
    rfl

lemma jet_spiral :
    (Q E p).map J (jet_root J hj) w.spiral =
      ((Q E p).lieBaseChange c w.dir).val := by
  let f := (algebraMap _ (DualNumber (ballCp p))).comp (grit p)
  let g := (m).comp c
  have sq : (I).comp f = g.comp (algebraMap (O p) ℚ_[p]) := by
    unfold f
    rw [← RingHom.comp_assoc, DualNum.map_comp_algebraMap]
    rfl
  have := dual_base (R := O p) p
  have := dual_base (R := ballCp p) p
  refine Eq.trans (b := thread p w.model w.z f g I sq DualNumber.eps) ?_ ?_
  · obtain ⟨a, ha, h, t⟩ := jet_disk_pos J hj
    exact map_thread p _ _ a J ha (jet_root J hj) h _ _ t
  · change _ = (Q E p).map (DualNum.map c) (DualNum.map_comp_algebraMap c)
      w.dir.val
    rw [dir, ← thread_tangent]
    symm
    refine map_thread p _ _ (DualNum.map (grit p)) _ (DualNum.map_comp_algebraMap _)
      (DualNum.map_comp_algebraMap _) ?_ _ _ ?_
    · rw [← DualNum.map_comp, ← DualNum.map_comp]; rfl
    · exact Prod.ext (map_zero (grit p)) (map_one (grit p))
end Bur
end BSD.P6.Spray.Vial

end
end OAI.NumberTheory.BirchSwinnertonDyer
