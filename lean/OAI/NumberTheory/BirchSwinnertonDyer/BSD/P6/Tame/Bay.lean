module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalExtension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Talk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Ratio

/-!
# Local fields in one closure

Common stages for specializing symbols and comparing invariants.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Common Topology
open scoped LocalNorm

abbrev Ω (q : Nat.Primes) := AlgebraicClosure ℚ_[q]

abbrev Bay (q : Nat.Primes) := IntermediateField ℚ_[q] (Ω q)

variable {q : Nat.Primes}

namespace Bay

variable (L : Bay q)

/-- For class inference matching a normed field against known field on a Bay. -/
@[reducible] scoped instance fld : Field L := (inferInstance : NontriviallyNormedField L).toField

abbrev Small := FiniteDimensional ℚ_[q] L

private def alt (F E : Type) [Field F] [Field E] [Algebra F E] [IsAlgClosure F E] :
    AlgebraicClosure F ≃ₐ[F] E :=
  IsAlgClosure.equiv F _ _

def prolong : AlgebraicClosure L ≃ₐ[L] Ω q :=
  have : IsAlgClosure L (Ω q) := ⟨inferInstance, inferInstance⟩
  alt L _

def enter : Ω q →ₐ[ℚ_[q]] AlgebraicClosure L :=
  L.prolong.symm.toAlgHom.restrictScalars ℚ_[q]

lemma enter_val (x : L) : L.enter x = algebraMap L _ x := L.prolong.symm.commutes x

lemma prolong_enter (x : Ω q) : L.prolong (L.enter x) = x :=
  L.prolong.apply_symm_apply _

lemma enter_prolong (x) : L.enter (L.prolong x) = x :=
  L.prolong.symm_apply_apply _

def act : GalAbs L →ₜ* GalAbs ℚ_[q] := GalAbs.restrict L.enter

lemma enter_act (g : GalAbs L) (x) : L.enter (L.act g x) = g (L.enter x) :=
  GalAbs.restrict_apply ..

lemma act_inj : Function.Injective L.act := GalAbs.restrict_injective _

lemma mem_range_act (g) : g ∈ L.act.range ↔ ∀ x ∈ L, g x = x := by
  unfold act
  rw [GalAbs.mem_range_restrict]
  have h (x : L) : GalAbs.embedding L.enter x = x :=
    L.enter.injective ((GalAbs.embedding_commutes L.enter x).trans (L.enter_val x).symm)
  simp only [h, Subtype.forall]

lemma act_fix (g : GalAbs L) {x} (hx : x ∈ L) : L.act g x = x :=
  (L.mem_range_act _).mp ⟨g,rfl⟩ _ hx

lemma mem_iff (x) : x ∈ L ↔ ∀ g, L.act g x = x := by
  refine ⟨fun hx g => L.act_fix g hx,fun h => ?_⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
  intro g hg
  obtain ⟨σ,rfl⟩ := (L.mem_range_act g).mpr
    ((IntermediateField.mem_fixingSubgroup_iff ..).mp hg)
  exact h σ

open Classical in
def back (g : GalAbs ℚ_[q]) : GalAbs L :=
  if h : g ∈ Set.range L.act then h.choose else 1

lemma act_back (g) (h : ∀ x ∈ L, g x = x) : L.act (L.back g) = g := by
  have hm : g ∈ Set.range L.act := (L.mem_range_act _).mpr h
  rw [back, _root_.dite_eq_left hm]
  exact hm.choose_spec

lemma continuous_back [L.Small] : Continuous L.back := by
  classical
  have he : IsClosedEmbedding L.act := GalAbs.restrict_isClosedEmbedding _
  have hc : IsClopen (Set.range L.act) := ⟨he.isClosed_range,GalAbs.isOpen_range_restrict L.enter⟩
  rw [he.isEmbedding.continuous_iff]
  refine (continuous_id.piecewise (s := Set.range L.act) (by simp [hc.frontier_eq])
    (continuous_const (y := 1))).congr ?_
  intro g
  rw [Function.comp_apply, back]
  split
  · rename_i h
    rw [Set.piecewise_eq_of_mem _ _ _ h, h.choose_spec]; rfl
  · rename_i h
    rw [Set.piecewise_eq_of_notMem _ _ _ h, map_one]

@[expose] def emb : AlgebraicClosure ℚ →+* AlgebraicClosure L :=
  L.enter.toRingHom.comp (ratPlace q).prolong.toRingHom

@[expose] def res : GalAbs L →ₜ* GalAbs ℚ := (ratPlace q).loc.comp L.act

lemma emb_res (g) (x) : L.emb (L.res g x) = g (L.emb x) :=
  (congrArg L.enter (GalAbs.restrict_apply (ratPlace q).prolong (L.act g) x)).trans (L.enter_act ..)

end Bay

@[expose] def zeta (q : Nat.Primes) (N : ℕ) : Ω q :=
  (ratPlace q).prolong (bettiRoot N)

lemma zeta_primitive (q : Nat.Primes) (N : ℕ) [NeZero N] :
    IsPrimitiveRoot (zeta q N) N :=
  (bettiRoot_primitive (NeZero.ne N)).map_of_injective
    (f := (ratPlace q).prolong) (ratPlace q).prolong.injective

namespace Bay

variable {N : ℕ} {L : Bay q}

@[expose] def μ (L : Bay q) (N : ℕ) := zeta q N ∈ L

lemma μ.mono (h : L.μ N) {M : Bay q} (e : L ≤ M) : M.μ N := e h

lemma enter_zeta (L : Bay q) (N : ℕ) :
    L.enter (zeta q N) = L.emb (bettiRoot N) := rfl

variable [NeZero N]

lemma μ.trivial (h : L.μ N) (g : GalAbs L) (x : ZMod N) :
    (muRep L N).ρ g (muRep.orient L.emb N x) = muRep.orient L.emb N x := by
  apply muRep.ext
  rw [muRep.val_ρ, muRep.val_orient, map_pow, ← enter_zeta, ← enter_act,
    act_fix _ _ h]

lemma μ.cyc (h : L.μ N) (g : GalAbs L) : (cycMod L N g).val = 1 := by
  apply (muRep.orient L.emb N).injective
  simpa only [muRep.ρ_orient, mul_one] using h.trivial g 1

/-! Naturality of through-root calculations. -/

end Bay

namespace Naut

variable {N : ℕ} [NeZero N] {L : Type} [NontriviallyNormedField L]
    (i : AlgebraicClosure ℚ →+* AlgebraicClosure L)
variable (hz : ∀ g x, (muRep L N).ρ g (muRep.orient i N x) = muRep.orient i N x)
    (z : GalAbs L → GalAbs L → ZMod N)
    (lc : IsLocallyConstant (Function.uncurry z))
    (coc : ∀ g h k, z h k - z (g * h) k + z g (h * k) - z g h = 0)
include lc

private def co : (muRep L N).Cochain 2 :=
  ⟨fun g => muRep.orient i N (z (g 0) (g 1)),
    (lc.comp (muRep.orient i N)).continuous.comp
      ((show Continuous (fun g : Fin 2 → GalAbs L => g 0) from continuous_apply 0).prodMk
        (show Continuous (fun g : Fin 2 → GalAbs L => g 1) from continuous_apply 1))⟩

include hz coc

private lemma closed_co : (muRep L N).cochains.d 2 3 (co i z lc) = 0 := by
  refine (CRep.cycle2_iff _).mpr fun g h k => ?_
  rw [show CRep.ev2 (M := muRep L N) (co i z lc) h k = muRep.orient i N (z h k) from rfl,
    hz]
  simpa only [map_sub,map_add,map_zero] using! congrArg (muRep.orient i N) (coc g h k)

private lemma talk_eq :
    Br.talk i N z =
      muInv L N ((muRep L N).cochains.cls 2 (co i z lc) (closed_co i hz z lc coc)) := by
  rw [Br.talk_apply]
  exact Br.pulse_mu (co i z lc) _

lemma talk_zero [LocalFld L] (e : Br.talk i N z = 0) :
    ∃ c : GalAbs L → ZMod N, IsLocallyConstant c ∧ ∀ g h, z g h = c h - c (g * h) + c g := by
  rw [talk_eq i hz z lc coc, ← map_zero (muInv L N), (muInv_injective L N).eq_iff,
    CochainComplex.cls_eq_zero_iff' _ 2 1 rfl] at e
  obtain ⟨b,hb⟩ := e
  let o := muRep.orient i N
  refine ⟨fun g => o.symm (CRep.ev1 b g), ?_, fun g h => o.injective ?_⟩
  · have cont : Continuous (CRep.ev1 b) :=
      b.continuous.comp (continuous_pi fun _ => continuous_id)
    exact ((IsLocallyConstant.iff_continuous _).mpr cont).comp o.symm
  · have t : (muRep L N).ρ g (CRep.ev1 b h) = CRep.ev1 b h := by
      simpa only [o, AddEquiv.apply_symm_apply] using hz g (o.symm (CRep.ev1 b h))
    rw [map_add, map_sub, o.apply_symm_apply, o.apply_symm_apply, o.apply_symm_apply,
      ← t, ← CRep.ev2_d, hb]
    rfl

lemma talk_res {M : Type} [NontriviallyNormedField M] [LocalFld M] [LocalFld L]
    [NormedAlgebra L M]
    (j : AlgebraicClosure ℚ →+* AlgebraicClosure M)
    (k : AlgebraicClosure L →ₐ[L] AlgebraicClosure M)
    (hk : ∀ x, k (i x) = j x) :
    Br.talk j N (fun g h => z (GalAbs.restrict k g) (GalAbs.restrict k h)) =
      Module.finrank L M • Br.talk i N z := by
  let := LocalFld.finiteDimensional L M
  rw [talk_eq i hz z lc coc, ← muInv_res₂ L N k, muRep.res₂_apply, CRep.restH, CRep.Hom.H,
    CochainComplex.homologyMap_cls, CochainComplex.homologyMap_cls, Br.talk_apply,
    ← Br.pulse_mu]
  refine congrArg _ (funext fun g => funext fun h => ?_)
  let x := z (GalAbs.restrict k g) (GalAbs.restrict k h)
  have e : (muRep.along N k).hom (muRep.orient i N x) = muRep.orient j N x := by
    apply muRep.ext
    rw [muRep.val_along, muRep.val_orient, muRep.val_orient, map_pow, hk]
  exact congrArg (muRep.toUnits M N) e.symm

end Naut

namespace Bay

variable {N : ℕ} [NeZero N]

lemma norm_enter (L : Bay q) [L.Small] (x) : ‖L.enter x‖ = ‖x‖ :=
  norm_prolong ..

variable {L M : Bay q}

lemma talk_zero [L.Small] (hz : L.μ N)
    (z : GalAbs L → GalAbs L → ZMod N)
    (lc : IsLocallyConstant (Function.uncurry z))
    (coc : ∀ g h k, z h k - z (g * h) k + z g (h * k) - z g h = 0)
    (e : Br.talk L.emb N z = 0) :
    ∃ c : GalAbs L → ZMod N, IsLocallyConstant c ∧ ∀ g h, z g h = c h - c (g * h) + c g :=
  Naut.talk_zero _ hz.trivial z lc coc e

@[instance_reducible] private def alg (h : L ≤ M) : NormedAlgebra L M where
  toAlgebra := (IntermediateField.inclusion h).toRingHom.toAlgebra
  norm_smul_le x y := le_of_eq (norm_mul ((x : Ω q)) (y : Ω q))

def deg (h : L ≤ M) : ℕ :=
  letI := alg h
  Module.finrank L M

lemma mul_deg (h : L ≤ M) :
    Module.finrank ℚ_[q] L * deg h = Module.finrank ℚ_[q] M := by
  let := alg h
  let : IsScalarTower ℚ_[q] L M :=
    IsScalarTower.of_algebraMap_eq fun x => rfl
  exact Module.finrank_mul_finrank ..

lemma deg_pos (h : L ≤ M) [M.Small] : 0 < deg h :=
  Nat.pos_of_ne_zero fun t => by
    have := mul_deg h
    rw [t,mul_zero] at this
    exact Module.finrank_pos.ne this

lemma act_back_of_le (h : L ≤ M) (g) :
    L.act (L.back (M.act g)) = M.act g :=
  L.act_back _ fun _ hx => M.act_fix _ (h hx)

private lemma tower {F K : Type} [Field F] [Field K] [Algebra F K] (x : F) :
    algebraMap K (AlgebraicClosure K) (algebraMap F K x) = algebraMap F _ x :=
  (IsScalarTower.algebraMap_apply ..).symm

lemma talk_res (h : L ≤ M) [L.Small] [M.Small] (hz : L.μ N)
    (z : GalAbs L → GalAbs L → ZMod N)
    (lc : IsLocallyConstant (Function.uncurry z))
    (coc : ∀ g h k, z h k - z (g * h) k + z g (h * k) - z g h = 0) :
    Br.talk M.emb N (fun g k => z (L.back (M.act g)) (L.back (M.act k))) =
      deg h • Br.talk L.emb N z := by
  let := alg h
  let k : AlgebraicClosure L →ₐ[L] AlgebraicClosure M :=
    { M.enter.toRingHom.comp L.prolong.toAlgHom.toRingHom with
      commutes' := fun x => (congrArg M.enter (L.prolong.commutes x)).trans
        ((M.enter_val (algebraMap L M x)).trans
          (tower x)) }
  have he (x) : k (L.enter x) = M.enter x :=
    congrArg M.enter (L.prolong_enter x)
  have r (g) : GalAbs.restrict k g = L.back (M.act g) := by
    apply L.act_inj
    rw [act_back_of_le h]
    ext x
    have : M.enter (L.act (GalAbs.restrict k g) x) = M.enter (M.act g x) := by
      rw [← he, enter_act, GalAbs.restrict_apply, he, enter_act]
    exact M.enter.injective this
  simpa only [r] using! Naut.talk_res L.emb hz.trivial z lc coc M.emb k (fun _ => he _)

end Bay
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame
