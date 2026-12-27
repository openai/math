module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Big
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale.Ray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Specialization
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Res
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.FiniteResult
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal

/-!
# Hinge of the inertia argument
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale

open Common BSDSpec BSDSpec.Abelian BSDSpec.Conductor
open _root_.CategoryTheory CategoryTheory Filter _root_.Function Function Set

open Law Module

variable (J : AV ℚ) (v : FPlace ℚ) (p : Nat.Primes)

@[expose] def hinge : Submodule (ZMod p.val) (Space J p) where
  carrier := {x | ∀ σ ∈ v.inertia, J.ρₙ p.val σ x = x}
  add_mem' hx hy σ h := by rw [map_add,hx σ h,hy σ h]
  zero_mem' σ _ := map_zero _
  smul_mem' c _ hx σ h := by rw [map_smul,hx σ h]

private lemma hinge_card :
    Nat.card (hinge J v p) = Nat.card (ntors (J.locAV v).inertiaPts p.val) := by
  let A := J.locAV v
  let E := J.resCtors p.val v.prolong
  let f : Space J p ≃ A.Short p.val :=
    ⟨E.hom,E.inv,
      fun x => by change (E.hom ≫ E.inv) x = _; rw [E.hom_inv_id]; rfl,
      fun x => by change (E.inv ≫ E.hom) x = _; rw [E.inv_hom_id]; rfl⟩
  have commute (x) (σ) : (f (J.ρₙ p.val (v.loc σ) x)).val = σ • (f x).val :=
    congrArg Subtype.val (E.hom.comm σ x)
  have mem (x) : x ∈ hinge J v p ↔ (f x).val ∈ A.inertiaPts := by
    constructor
    · intro h σ hσ
      rw [← commute,h (v.loc σ) ⟨_,hσ,rfl⟩]
    · rintro h _ ⟨σ,hσ,rfl⟩
      exact f.injective (Subtype.ext ((commute _ _).trans (h σ hσ)))
  let S := {y : A.Short p.val // y.val ∈ A.inertiaPts}
  have e : S ≃ (ntors A.inertiaPts p.val) :=
    { toFun y := ⟨⟨_,y.prop⟩,ntors.mem_iff.mpr (Subtype.ext (ntors.smul_val y.val))⟩
      invFun x := ⟨⟨x.val.val,ntors.mem_iff.mpr (congrArg Subtype.val (ntors.smul_val x))⟩,x.val.prop⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact Nat.card_congr ((f.subtypeEquiv mem).trans e)

private lemma nd (ne : p ≠ v.p) : ¬ v.p.val ∣ p.val := fun d =>
  ne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq v.p.prop p.prop).mp d).symm)

/-- Dimension independent of residual characteristic of the torsion
(away from residue characteristic of the place). -/
lemma hinge_common (conn : (J.locAV v).special.GeomConnected) :
    ∃ d, ∀ r : Nat.Primes, r ≠ v.p → finrank (ZMod r.val) (hinge J v r) = d := by
  let G := (J.locAV v).special
  obtain ⟨P,d,h,-⟩ := G.exists_finiteFactor
  refine ⟨P.natDegree,fun r ne => ?_⟩
  have : NeZero (r.val : LocalRes v.Completion) :=
    ⟨(v.charP_localRes.cast_eq_zero_iff _).not.mpr (nd v r ne)⟩
  have t := Tate.card_ntors (G.surjective_nsmul_ac r) 1
  simp only [pow_one] at t
  have eq := (hinge_card J v r).trans (Nat.card_congr (Equiv.ofBijective _
    ((J.locAV v).bijective_ntors_specialize r.val (NeZero.ne _))))
  rw [natCard_eq_pow_finrank (K := ZMod r.val), Nat.card_eq_fintype_card,ZMod.card] at eq
  rw [← h.finrank r, G.finrank_Vp_eq]
  exact (pow_right_strictMono₀ r.prop.one_lt).injective (eq.trans t)

private lemma hinge_ray (ne : p ≠ v.p)
    (hd : finrank (ZMod p.val) (hinge J v p) + 1 = finrank (ZMod p.val) (Space J p)) :
    ∃ w, w ≠ 0 ∧ Ray (splitImage J p) w := by
  let W := hinge J v p
  obtain ⟨x,n⟩ := W.exists_of_finrank_lt (Nat.lt_of_succ_le hd.le)
  have nx : x ∉ W := by simpa using n 1 one_ne_zero
  let U := W ⊔ Submodule.span (ZMod p.val) {x}
  have ux : x ∈ U := Submodule.mem_sup_right (Submodule.subset_span rfl)
  have lt := Submodule.finrank_lt_finrank_of_lt
    (show W < U from lt_of_le_not_ge le_sup_left fun h => nx (h ux))
  have top : U = ⊤ := Submodule.eq_top_of_finrank_eq
    (le_antisymm U.finrank_le (hd.ge.trans (Nat.succ_le_of_lt lt)))
  change ¬ ∀ σ ∈ v.inertia, J.ρₙ p.val σ x = x at nx
  push Not at nx
  obtain ⟨σ,hσ,m⟩ := nx
  refine ⟨_,sub_ne_zero.mpr m,Or.inr ⟨_,⟨σ,cycMod_inertia v (nd v p ne) hσ,rfl⟩,?_,fun y => ?_⟩⟩
  · intro e
    exact m (DFunLike.congr_fun e x)
  obtain ⟨z,hz,u,hu,rfl⟩ := Submodule.mem_sup.mp (top.ge (show y ∈ _ from trivial))
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hu
  exact ⟨c,by rw [map_add,hz _ hσ,map_smul,smul_sub]; abel⟩

lemma hinge_often (conn : (J.locAV v).special.GeomConnected) (ne : p ≠ v.p)
    (hd : finrank (ZMod p.val) (hinge J v p) + 1 = 2 * J.dim) :
    ∀ᶠ r in cofinite, ∃ w, w ≠ 0 ∧ Ray (splitImage J r) w := by
  obtain ⟨d,h⟩ := hinge_common J v conn
  filter_upwards [eventually_cofinite_ne v.p] with r hr
  apply hinge_ray J v r hr
  rw [h _ hr, ← h _ ne, hd]
  exact (J.finrank_short _).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale
