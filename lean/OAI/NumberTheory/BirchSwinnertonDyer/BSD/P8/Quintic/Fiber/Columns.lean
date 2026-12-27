module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Setup.Exhaustion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-!
# Columns over H

Cocycles for the columns (restriction and projection), and how
conjugation acts on them.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber

open Common CRep
def j : Ω ℚ →ₐ[ℚ] Ω H := GalAbs.lift ℚ H

def Aligned (c : Chart (Ω ℚ)) : Prop :=
  ∀ x, j (c.emb x) = algebraMap _ _ x

lemma exists_aligned : ∃ c, Aligned c := by
  let e := GalAbs.liftEquiv (L := H) j
  let w := IsScalarTower.toAlgHom ℚ H (Ω H)
  obtain ⟨c⟩ := (inferInstance : Nonempty (Chart (Ω ℚ)))
  exact ⟨{c with emb := e.symm.toAlgHom.comp w}, fun x => e.apply_symm_apply (w x)⟩

namespace Setup
variable {F : EC ℚ} (d : Setup F)

def colZ : Code →+ (FH F).galPts.Z1 :=
  ((FH F).resEval ℚ).onGalPts.Z1.toAddMonoidHom.comp
    ((mapZ1 _ ((X F).galPtsRes (GalAbs.lift ℚ H))).toAddMonoidHom.comp
      ((inc F).Z1.toAddMonoidHom.comp d.z))

lemma column_val [NumberField H] [Places H] [Places ℚ] (b) :
    (d.column b).val = H1.mk (d.colZ b) := by
  refine (GS.resSha_apply ..).trans ?_
  change (Hom.H1 _) ((X F).galResH1 _ ((inc F).H1 (H1.mk (d.z b)))) = _
  rw [Hom.H1_mk,GS.galResH1_mk,Hom.H1_mk]
  rfl

def colVal (b : Code) (g : GalAbs H) : F.pts (Ω H) :=
  d.colZ b g

variable (a : Aligned d.c)
include a

lemma colVal_apply (g : GalAbs H) (g' : GalAbs ℚ)
    (h : ∀ x, g (j x) = j (g' x)) (b) :
    d.colVal b g = F.mapPts j (d.layout (d.z b g') 0) := by
  have e : GalAbs.restrict j g = g' := AlgEquiv.ext fun x =>
    j.injective ((GalAbs.restrict_apply j g x).trans (h x))
  subst g'
  let t := algebraMap H (Ω H)
  have square : j.toRingHom.comp (emb d.c.emb 0).toRingHom = t := by
    ext x
    change j (d.c.emb (rot 0 x)) = _
    rw [rot_zero]
    exact a x
  have m := F.map_resBCoord (j := t) (g := t.comp _) j.toRingHom j.comp_algebraMap
    (h := (pushout d.c.emb).pi_comm 0) (h' := rfl) square
    (inc F (d.z b (GalAbs.restrict j g)))
  rw [GS.resBCoord_eq] at m
  exact m.symm

open scoped Classical

omit a in
abbrev here := d.c.map j

lemma col_formula (b) (g : GalAbs H) :
    d.colVal b g = if g d.here.u = d.here.u then 0 else ∑ k, b.2 k • d.s.R d.here k := by
  have h := GalAbs.restrict_apply j g
  rw [d.colVal_apply a _ _ (fun x => (h x).symm),layout_z]
  have k := congrFun (write_restrict d.c d.p d.s b j _ g h) 0
  rw [Chart.act_apply,d.c.idx_map,sub_zero] at k
  rw [k,write_apply,quintic_apply]
  have : d.here.idx d.here (onQ g) = 0 := by
    refine d.here.idx_eq _ _ fun x => ?_
    rw [rot_zero]
    change j (d.c.emb x) = g (j (d.c.emb x))
    rw [a x,g.commutes]
  simp [here] at this ⊢
  simp [this]

lemma conjugate (r : Five) (σ : Gal(Ω H/ℚ))
    (lift : ∀ x, σ (algebraMap _ _ x) = algebraMap _ _ (rot r x))
    (g g' : GalAbs H) (h : ∀ x, σ (g x) = g' (σ x)) (b : Code) :
    F.mapPts σ.toAlgHom (d.colVal b g) =
      let y := d.colVal (b.1,Binary.shift r b.2) g'
      if σ d.here.u = d.here.u then y else -y := by
  have e : d.here.idx d.here σ.toAlgHom = r := by
    refine d.here.idx_eq _ _ fun x => ?_
    change j (d.c.emb (rot r x)) = σ (j (d.c.emb x))
    rw [a _,a _,lift]
  have ht : g d.here.u = d.here.u ↔ g' d.here.u = d.here.u := by
    rw [←σ.injective.eq_iff,h]
    rcases show σ d.here.u = _ ∨ σ d.here.u = _ from d.here.sign d.here σ.toAlgHom with hu | hu
    · rw [hu]
    · rw [hu,map_neg,neg_inj]
  rw [d.col_formula a,d.col_formula a]
  by_cases hx : g' d.here.u = d.here.u
  · rw [_root_.ite_eq_left (ht.mpr hx),_root_.ite_eq_left hx,map_zero]
    simp
  rw [_root_.ite_eq_right (mt ht.mp hx),_root_.ite_eq_right hx]
  dsimp only
  rw [map_sum,← Equiv.sum_comp (Equiv.subRight r)]
  simp only [map_zsmul,Equiv.subRight_apply]
  have hr (k) : F.mapPts σ.toAlgHom (d.s.R d.here (k-r)) =
      (if σ d.here.u = d.here.u then d.s.R d.here else -(d.s.R d.here)) k := by
    have t := congrFun (d.s.act_R d.here d.here σ.toAlgHom) k
    rw [Chart.act_apply,e] at t
    exact t
  simp_rw [hr]
  split <;> simp [Binary.shift]

end Setup
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
