module

import OAI.NumberTheory.Langlands.PT.TensorBasic
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Actual.Seed
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Coordinates

/-!
## Independence of the exponential columns

If there are no Frobenius-fixed crystalline periods, vanishing
of the class on an input forces the corresponding period vector
to be scalar-coefficient. The target would then be zero in the
de Rham quotient; inspection on positive-weight rows gives zero input.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

open scoped Matrix
open Module

namespace Actual

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

lemma mv {R S : Type*} [CommRing R] [CommRing S] {α β : Type*} [Fintype β]
    (f : R →+* S) (A : Matrix α β R) (x) :
    f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) :=
  funext (f.map_mulVec _ _)

variable [PeriodRings]
variable {X : FRep ℚ_[p] (Gp p)} {b : Basis ι ℚ_[p] X}

lemma zero_be (hn : X.DCrisFixed (.id _)=⊥)
    (z) (h : ∀ g, X.diag (Be.rep (.id _)) g z = z) : z = 0 := by
  let j : Be p →ₗ[ℚ_[p]] BCris p := beC.toLinearMap
  let F := PT.map (LinearMap.id : X →ₗ[ℚ_[p]] X) j
  suffices hm : F z ∈ X.DCrisFixed (.id _) by
    apply PT.map_injective (f := LinearMap.id) (fun _ _ h => h) (show Function.Injective j from Subtype.val_injective)
    rw [map_zero]
    rwa [hn, Submodule.mem_bot] at hm
  refine (X.mem_DCrisFixed _).mpr ⟨(X.mem_periods _).mpr (fun g => ?_), ?_⟩
  · calc
      _ = F (X.diag (Be.rep (.id _)) g z) := by
        change PT.map (X.ρ g) (BCris.rep (.id (Gp p)) g) (PT.map _ _ z) =
          PT.map LinearMap.id j (PT.map (X.ρ g) (Be.rep (.id (Gp p)) g) z)
        rw [PT.map_map, PT.map_map, LinearMap.id_comp, LinearMap.comp_id]
        rfl
      _ = F z := by rw [h]
  · have he : (BCris.phi p).toLinearMap.comp j = j := LinearMap.ext Be.phi_val
    rw [PT.crisPhi, show F z = PT.map _ _ _ from rfl, PT.map_map, he, LinearMap.id_comp]

lemma be_boundary (hn : X.DCrisFixed (.id _)=⊥)
    (a : X.Z1) (z) (h : ∀ g,
      PT.tmul ℚ_[p] ℚ_[p] (a g) 1 = z - X.diag (Be.rep (.id _)) g z)
    (ha : X.mkH1 a = 0) : ∃ x : X, z = PT.tmul ℚ_[p] ℚ_[p] x 1 := by
  obtain ⟨x, hx⟩ := (FRep.mkH1_eq_zero _).mp ha
  have hz : z + PT.tmul ℚ_[p] ℚ_[p] x 1 = 0 := by
    refine zero_be hn _ (fun g => ?_)
    have e := h g
    rw [hx, map_sub, LinearMap.sub_apply] at e
    have t : (Be.rep (.id (Gp p)) g) 1 = 1 := smul_one g
    rw [map_add, X.diag_tmul, t]
    rw [add_comm, sub_eq_sub_iff_add_eq_add.mp e]
  exact ⟨-x, by rw [map_neg, LinearMap.neg_apply, eq_neg_iff_add_eq_zero]; exact hz⟩

variable [PeriodRingFacts]
variable [FF.Theory] [FF.Theta] [PeriodRealization] [FF.WittData] [FF.Divisors]
variable {V : Packet (shape p) ι}
namespace Seed

variable (s : Seed V) (hs : s.Integral) (hb : Realizes V.ρ X b)

def off (g) := ( (hs g).choose ).map (algebraMap ℤ_[p] ℚ_[p])

lemma off_map (g) : (s.off hs g).map (algebraMap ℚ_[p] (Be p)) = s.diff g :=
  (hs g).choose_spec

lemma off_mul (g g') :
    s.off hs (g * g')= (V.ρ g).map (algebraMap ℤ_[p] ℚ_[p]) * s.off hs g' + s.off hs g := by
  have off_eq (g) : s.off hs g = ((s.extension hs).cocycle g).map (algebraMap ℤ_[p] ℚ_[p]) := rfl
  rw [off_eq, (s.extension hs).cocycle_mul, mmap_add, Matrix.map_mul, off_eq, off_eq]

def co (t : V.Pos → ℚ_[p]) : X.Z1 :=
  FRep.Z1.mk (fun g => b.equivFun.symm (s.off hs g *ᵥ t))
    (fun g h => b.equivFun.injective (by
      rw [map_add, hb.act, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, off_mul, Matrix.add_mulVec, Matrix.mulVec_mulVec, add_comm]))
    (fun f => (f.comp b.equivFun.symm.toLinearMap).continuous_of_finiteDimensional.comp
      ((s.continuous_rat _ (s.off_map hs)).matrix_mulVec continuous_const))

lemma co_basis (t g) : b.equivFun (s.co hs hb t g) = s.off hs g *ᵥ t :=
  b.equivFun.apply_symm_apply _

def classes (s : Seed V) (hs : s.Integral) (hb : Realizes V.ρ X b) :
    (V.Pos → ℚ_[p]) →ₗ[ℚ_[p]] X.Z1 where
  toFun := s.co hs hb
  map_add' x y := by
    ext g
    apply b.equivFun.injective
    rw [FRep.Z1.add_apply, map_add, co_basis, co_basis, co_basis, Matrix.mulVec_add]
  map_smul' a x := by
    ext g
    apply b.equivFun.injective
    rw [RingHom.id_apply, FRep.Z1.smul_apply, map_smul, co_basis, co_basis, Matrix.mulVec_smul]

def be (b : Basis ι ℚ_[p] X) (t) :=
  (coord b).symm (s.c *ᵥ (algebraMap ℚ_[p] (Be p) ∘ t))

lemma bound (t g) :
    PT.tmul ℚ_[p] ℚ_[p] (s.co hs hb t g) 1 = s.be b t - X.diag (Be.rep (.id _)) g (s.be b t) := by
  apply (coord b).injective
  rw [co_tmul', one_smul, s.co_basis, mv, off_map, map_sub, hb.diag, be,
    LinearEquiv.apply_symm_apply]
  let q := algebraMap ℚ_[p] (Be p)
  change _ = _ - (V.ρ g).map (scal _) *ᵥ (gg _ g ∘ (s.c *ᵥ (q ∘ t)))
  have h : gg _ g ∘ (q ∘ t) = q ∘ t := funext fun _ => gg_base _ g _
  rw [mv, h, Matrix.mulVec_mulVec, diff, Matrix.sub_mulVec]

lemma selmer (t) :
    X.mkH1 (s.co hs hb t) ∈ X.pCondition (.id _) .e :=
  (X.mkH1_mem_pCondition_e _ _).mpr
    ⟨-(s.be b t), fun g => by rw [map_neg, bound];abel⟩

lemma pi_nonunit (p : ℕ) [Fact p.Prime] : ¬IsUnit ((shape p).uniform) := by
  intro h
  change IsUnit (toO p (point p (xi p 0))) at h
  have hu : IsUnit (point p (xi p 0)) := by simpa using h.map (toO p).symm
  have hu' : IsUnit (BdRPlus.t p) := (assoc_xi p).isUnit_iff.mp hu
  simpa using hu'.map (BdRPlus.theta p)

lemma obstr (x : ι → (shape p).O) (t : V.Pos → ℚ_[p]) (h :
    V.N *ᵥ ((shape p).embed ∘ x) = V.tag s.lev *ᵥ ((shape p).qpF ∘ t)) :
    t = 0 := by
  rw [V.split, ← Matrix.mulVec_mulVec, ← mv] at h
  have hm : (shape p).qpF ∘ (V.tag s.lev *ᵥ t) = V.tag s.lev *ᵥ ((shape p).qpF ∘ t) := by
    rw [mv, Packet.tag_map]
  rw [← hm] at h
  funext i
  change t i = 0
  let u := V.tag s.lev *ᵥ t
  have ui : u i.val = (p:ℚ_[p]) ^ s.lev * t i := by
    unfold u
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
    · simp [Packet.tag]
    · intro j _ ne
      simp [Packet.tag, Ne.symm (Subtype.val_injective.ne ne)]
    · simp
  by_contra nz
  have nu : u i.val ≠ 0 := by
    rw [ui]
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) nz
  have e := congrFun h i.val
  rw [Matrix.mulVec_diagonal, Function.comp_apply, Function.comp_apply] at e
  have ei : (shape p).uniform ^ (V.wt i.val).toNat * (V.U *ᵥ x) i.val =
      (shape p).qp (u i.val) := by
    apply (shape p).embed_inj
    rw [map_mul, map_pow, ← zpow_natCast, Int.toNat_of_nonneg i.property.le]
    exact e
  refine pi_nonunit p (isUnit_of_dvd_unit ?_ ((isUnit_iff_ne_zero.mpr nu).map (shape p).qp))
  rw [← ei]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ (by have := i.property;omega)) _

lemma inj (hn : X.DCrisFixed (.id _)=⊥) :
    Function.Injective (X.mkH1.comp (s.classes hs hb)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro t ht
  obtain ⟨x, hx⟩ := be_boundary hn _ _ (s.bound hs hb t) ht
  let q := algebraMap ℚ_[p] (BdR p)
  have hc : s.c.map beF.toRingHom *ᵥ (q ∘ t) = q ∘ b.equivFun x := by
    have e := congrArg (coord b) hx
    rw [be, LinearEquiv.apply_symm_apply, co_tmul', one_smul] at e
    have eq {κ : Type} (t : κ → ℚ_[p]) :
        q ∘ t = beF.toRingHom ∘ (algebraMap ℚ_[p] (Be p) ∘ t) :=
      funext fun _ => (beF.commutes _).symm
    rw [eq, ← mv, e, ← eq]
  let k : ℚ_[p] →+* O p := (shape p).qp
  apply s.obstr ((k ∘ b.equivFun x) + s.d *ᵥ (k ∘ t)) t
  rw [qpF_eq]
  change matN V *ᵥ (subo p ∘ _) = V.tag s.lev *ᵥ (q ∘ t)
  have e {κ : Type} (t : κ → ℚ_[p]) : subo p ∘ (k ∘ t) = q ∘ t :=
    funext fun _ => DFunLike.congr_fun (qpF_eq p) _
  rw [show subo p ∘ (_ + _) = (subo p ∘ _) + (subo p ∘ _) from funext fun _ => map_add (subo p) _ _,
    mv, e, e, ← hc, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, s.aim]

lemma relevant (hn : X.DCrisFixed (.id _)=⊥) (hb : Realizes V.ρ X b) :
    ∃ e : (V.Pos → ℚ_[p]) →ₗ[ℚ_[p]] X.Z1,
      (∀ t g, b.equivFun (e t g) =
        ((s.extension hs).cocycle g).map (algebraMap ℤ_[p] ℚ_[p]) *ᵥ t) ∧
      (∀ t, X.mkH1 (e t) ∈ X.pCondition (.id _) .e) ∧
      Function.Injective (X.mkH1.comp e) :=
  ⟨s.classes hs hb, s.co_basis hs hb, s.selmer hs hb, s.inj hs hb hn⟩

end Seed
end Actual
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
