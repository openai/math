module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.IntArc.KummerPeriod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Chart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SelmerKummer

/-!
# Shift on the model

Passage through the generic fiber on points over Cp and on Tate modules.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory
open scoped TensorProduct
section

variable {R K A B A' B' : Type} [CommRing R] [Field K] [CommRing A] [CommRing B]
    [CommRing A'] [CommRing B']

namespace GroupModel

variable [Algebra R K] {Y : GS K} (M : GroupModel R Y)
  [Algebra R A] [Algebra K B]
  (i : A →+* B)
  (hi : i.comp (algebraMap R _) = (algebraMap K B).comp (algebraMap R K))

/-- Passage to points over coefficient rings. -/
@[expose] def through : M.scheme.pts A →+ Y.pts B :=
  (M.generic.onPts B).comp (M.scheme.map i hi)

private lemma triangle {S T U V : Type} [CommRing S] [CommRing T] [CommRing U] [CommRing V]
    {f : S →+* T} {g : T →+* U} {g' : T →+* V} {b : U →+* V}
    (h : b.comp g = g') : b.comp (g.comp f) = g'.comp f := by rw [← RingHom.comp_assoc,h]

lemma through_map [Algebra R A'] [Algebra K B']
    (i' : A' →+* B')
    (hi' : i'.comp (algebraMap R _) = (algebraMap K B').comp (algebraMap R K))
    (a : A →ₐ[R] A') (b : B →ₐ[K] B')
    (e : b.toRingHom.comp i = i'.comp a.toRingHom)
    (x : M.scheme.pts A) :
    Y.mapPts b (M.through i hi x) = M.through i' hi' (M.scheme.mapPts a x) := by
  let z : (M.scheme.bc (algebraMap R K)).pts B := M.scheme.map i hi x
  have hz : M.scheme.map i' hi' (M.scheme.mapPts a x) =
      (M.scheme.bc (algebraMap R K)).map b.toRingHom b.comp_algebraMap z :=
    (M.scheme.map_map _ a.comp_algebraMap _ hi' x).trans
      (M.scheme.map_map_eq (hi := hi) (hj := triangle b.comp_algebraMap) e x).symm
  exact (M.generic.onPts_mapPts b z).symm.trans (congrArg (M.generic.onPts B') hz.symm)

lemma through_extend (x : M.scheme.pts R) :
    M.through i hi (M.scheme.extend R A x) =
      Y.extend K B (M.points x) := by
  let z : (M.scheme.bc (algebraMap R K)).pts K := M.scheme.extend R K x
  have hz : M.scheme.map i hi (M.scheme.extend R A x) =
      (M.scheme.bc (algebraMap R K)).extend K B z :=
    (M.scheme.map_map_eq (hi := rfl) (hj := hi) hi x).trans
      (M.scheme.map_map (algebraMap R K) rfl (algebraMap K B) rfl x).symm
  exact (congrArg (M.generic.onPts B) hz).trans (M.generic.onPts_mapPts _ z)
end GroupModel
end

open Hodge
open scoped BSD.LocalIntAlgebra

variable {p : Nat.Primes}
namespace GroupModel

variable {K : Base p} {Y : GS K} (M : GroupModel (LocalInt K) Y)

local notation "O" => CpInt p

@[expose] def onCp : M.scheme.pts O →+ Y.pts (Cp p) :=
  M.through (algebraMap _ _) rfl

lemma galois_cp (g : GalAbs K) (x) :
    M.onCp (M.scheme.mapPts (K.actCpInt g) x) =
      Y.mapPts (K.actCp g) (M.onCp x) := by
  symm
  refine M.through_map _ _ _ _ _ _ ?_ x
  rfl

variable [Y.IsSemiAV]

def onTp : M.scheme.intTate K →ₗ[ℤ_[p]] Y.Tp p :=
  (Y.tpCp K).symm.toLinearMap.comp (Tate.map M.onCp)

lemma tpCp_onTp (t) : Y.tpCp K (M.onTp t) = Tate.map M.onCp t :=
  (Y.tpCp K).apply_symm_apply _

@[expose] def includeTate :
    M.scheme.intTate K →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] Y.VpRep p where
  toFun t := (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] M.onTp t
  map_add' t u := by rw [map_add, TensorProduct.tmul_add]
  map_smul' c t := by rw [map_smul,TensorProduct.tmul_smul,algebraMap_smul]

lemma includeTate_galois (g : GalAbs K) (t) :
    M.includeTate (M.scheme.intTateAction K g t) =
      (Y.VpRep p).ρ g (M.includeTate t) := by
  have hh : M.onTp (M.scheme.intTateAction K g t) =
      (Y.TpRep p).ρ g (M.onTp t) := by
    apply (Y.tpCp K).injective
    refine Tate.ext (fun n => ?_)
    rw [tpCp_onTp,Y.tpCp_galois,tpCp_onTp]
    exact M.galois_cp g _
  exact congrArg (fun t => (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] t) hh

variable [M.scheme.IsSmooth] [M.scheme.Separated] [M.scheme.FiniteType]
open GS

variable (e : M.scheme.CharPairing K)

@[expose] def pole (a : M.scheme.IntArc K) : Periods p (Y.VpRep p) :=
  a.period e (Y.VpRep p) M.includeTate

lemma pole_be (a) : M.pole e a ∈ Periods.be p (Y.VpRep p) :=
  a.period_fixed e (Y.VpRep p) M.includeTate

lemma pole_shift {a : M.scheme.IntArc K} {g t} (ht : a.Shift g t) :
    Periods.gal K (Y.VpRep p) g (M.pole e a) - M.pole e a =
      Periods.pure p _ (M.includeTate t) :=
  a.period_shift e (Y.VpRep p) M.includeTate ht (M.includeTate_galois g)

-- Adapted from Hike.cpTower
private lemma cpTower (Y : GS K) [Y.IsSemiAV] {y : Y.pts K} {m : ℕ → Y.pts (Cp p)}
    (hm : m 0 = Y.extend K _ y) (hs : ∀ n, p.val • m (n+1) = m n)
    (c : GalAbs K → Y.Tp p)
    (hc : ∀ g n, Y.tpCp K (c g) n = Y.mapPts (K.actCp g) (m n) - m n) :
    Y.IsKummer p y c := by
  obtain ⟨_, t, ht, hs', -⟩ := Y.exists_isKummer p y
  let d : Tate p (Y.pts (Cp p)) := {
    seq := fun n => Y.mapPts K.closCp (t n) - m n
    zero' := by rw [ht, hm, GS.mapPts_extend, sub_self]
    step' := fun n => by rw [smul_sub, hs, ← map_nsmul, hs'] }
  obtain ⟨u, hu⟩ := (Y.tpCp K).surjective d
  have h n : Y.mapPts K.closCp (t n - u n) = m n := by
    rw [map_sub, ← Y.tpCp_apply, hu]
    exact sub_sub_cancel _ _
  refine ⟨fun n => t n - u n, by simp [ht], fun n => ?_, fun g n => ?_⟩
  · rw [smul_sub, hs']
    exact congrArg _ (u.step' n)
  · apply Y.mapPts_injective K.closCp
    rw [map_sub, h, ← Y.tpCp_apply, hc, ← h]
    congr 1
    change _ = Y.mapPts _ (Y.mapPts g.toAlgHom _)
    rw [GS.mapPts_mapPts, GS.mapPts_mapPts]
    exact (Y.map_congr (RingHom.ext (K.closCp_galois g)) _).symm

lemma pole_kummer {x} {a : M.scheme.IntArc K}
    (hx : a.x = M.scheme.lieExtend O x) :
    ∃ c, Y.IsKummer p (M.points (M.scheme.formalExp p le_rfl x)) c ∧
      Primitive .cris K (Y.VpRep p)
        (fun g => (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] c g) (M.pole e a) ∧
      Periods.phi p (Y.VpRep p) (M.pole e a) = M.pole e a := by
  obtain ⟨hb,hf⟩ := (Periods.mem_be K _ _).mp (M.pole_be e a)
  have ha : a.m 0 =
      M.scheme.extend (LocalInt K) O (M.scheme.formalExp p le_rfl x) := by
    rw [a.start,hx]
    exact (M.scheme.map_formalExp p le_rfl (algebraMap _ O) x).symm
  choose t ht using fun g => a.exists_shift g (by rw [ha,mapPts_extend])
  refine ⟨fun g => M.onTp (t g), ?_, ⟨hb,fun g => M.pole_shift e (ht g)⟩,hf⟩
  refine cpTower Y (m := fun n => M.onCp (a.m n)) (by rw [ha,onCp,through_extend])
    (fun n => by rw [← map_nsmul,a.step]) _ (fun g n => ?_)
  rw [tpCp_onTp, ← galois_cp, ht g,map_add,add_sub_cancel_left]
  rfl

end GroupModel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
