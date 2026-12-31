module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.Hasse.HProject

/-! # Hasse: multiplicity kills obstruction -/

@[expose] public section
noncomputable section
open Function
namespace OAI.NumberTheory.Langlands.BlochKato.Poly

namespace Hasse

open Langlands

open Langlands.CFT Module

variable {K L : Type} [Field K] [Field L] {f : K →+* L}

lemma power {V : Type} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (z : Z2 (unitAct f)) (t : ∀ a : f.Gal, V →ₛₗ[a.toRingHom] V)
    (comp : ∀ a b x, t a (t b x) = (z.val a b : L) • t (a*b) x)
    (one : ∀ x, t 1 x = x) :
    H2.mk _ z ^ finrank L V = 1 := by
  let n := finrank L V
  let c := finBasis L V
  let A (a) : Matrix (Fin n) (Fin n) L := .of fun i j => c.repr (t a (c j)) i
  have mul (a b : f.Gal) :
      A a * a.toRingHom.mapMatrix (A b) = (z.val a b : L) • A (a*b) := by
    ext i j
    have h := congrArg (t a) (c.sum_repr (t b (c j)))
    simp only [map_sum,map_smulₛₗ,comp] at h
    have e := congrArg (c.coord i) h
    rw [map_sum,map_smul] at e
    rw [Matrix.mul_apply]
    refine Eq.trans (Finset.sum_congr rfl (fun l _ => ?_)) e
    rw [map_smul,mul_comm]; rfl
  have e (a b : f.Gal) :
      (A a).det * a (A b).det = (z.val a b : L)^n * (A (a*b)).det := by
    have h := congrArg Matrix.det (mul a b)
    rw [Matrix.det_mul, Matrix.det_smul,Fintype.card_fin,← RingHom.map_det] at h
    exact h
  have ne (a) : (A a).det ≠ 0 := by
    have : A 1 = 1 := by ext; simp [A,one,Finsupp.single_apply,Matrix.one_apply,eq_comm]
    have h := e a a⁻¹
    rw [mul_inv_cancel,this,Matrix.det_one,mul_one] at h
    intro hz
    rw [hz,zero_mul] at h
    exact pow_ne_zero _ (Units.ne_zero _) h.symm
  rw [← map_pow,H2.mk_eq_one]
  refine ⟨fun a => .mk0 _ (ne a), Subtype.ext (funext fun a => funext fun b => ?_)⟩
  rw [delta_apply]
  change _ = (z.val a b)^n
  exact div_eq_iff_eq_mul.mpr (Units.ext (by rw [Units.val_mul,Units.val_mul,Units.val_pow_eq_pow_val]; exact e a b))

variable {G : Type} [Group G] {X : FRep L G}

def Action (f : K →+* L) (Y : Model L G) : Prop :=
  ∃ t : ∀ a : f.Gal, Y →ₛₗ[a.toRingHom] Y,
    (∀ a g x, t a (Y.ρ g x) = Y.ρ g (t a x)) ∧
    (∀ a b x, t a (t b x) = t (a*b) x) ∧ ∀ x, t 1 x = x

lemma action {E : Type} [Field E] (f : K →+* L) (i : E →+* K) (Z : Model E G) :
    Action f (Z.map (f.comp i)) := by
  let j := f.comp i
  let := j.toAlgebra
  let Y := Z.map j
  let d : Z →ₛₗ[j] Y := extendSL E L Z
  have hd : IsBC d := isBC_extendSL E L Z
  have comm (g x) : Y.ρ g (d x) = d (Z.ρ g x) := rfl
  have e (a : f.Gal) : ∃ t : Y →ₛₗ[a.toRingHom] Y, ∀ x, t (d x) = d x := by
    have : RingHomCompTriple j a.toRingHom j := ⟨RingHom.ext fun x => a.fix (i x)⟩
    exact hd.exists_liftₛₗ a.toRingHom d
  choose t ht using e
  change Action f Y
  refine ⟨t, fun a g y => ?_, fun a b y => ?_, fun y => ?_⟩
  · induction y using hd.inductionOn with
    | mem => rw [ht,comm,ht]
    | add _ _ hx hy => simp [hx,hy]
    | smul _ _ hx => simp [hx]
  · induction y using hd.inductionOn with
    | mem => simp [ht]
    | add _ _ hx hy => simp [hx,hy]
    | smul _ _ hx => simp [hx]
  · induction y using hd.inductionOn with
    | mem => simp [ht]
    | add _ _ hx hy => simp [hx,hy]
    | smul _ _ hx => simp [hx]

lemma hom_one (p : Project f X) {Y : Model L G}
    (a : f.Gal) (s : Y →ₛₗ[a.toRingHom] Y)
    (comm : ∀ g x, s (Y.ρ g x) = Y.ρ g (s x)) :
    ∃ t : (X.ρ.IntertwiningMap Y.ρ) →ₛₗ[a.toRingHom] (X.ρ.IntertwiningMap Y.ρ),
      ∀ u x, t u (p.t a x) = s (u x) := by
  let r := Function.invFun (p.t a)
  have sub (u : X.ρ.IntertwiningMap Y.ρ) :
      ∃ v : X.ρ.IntertwiningMap Y.ρ, ∀ x, v (p.t a x) = s (u x) := by
    let v (x) := s (u (r x))
    have eq (x) : v (p.t a x) = s (u x) := by
      simp [v,r,leftInverse_invFun (p.bij a).1 x]
    let l : X →ₗ[L] Y :=
      { toFun := v
        map_add' := by
          intro x y
          obtain ⟨x,rfl⟩ := (p.bij a).2 x
          obtain ⟨y,rfl⟩ := (p.bij a).2 y
          rw [← map_add,eq,eq,eq,map_add,map_add]
        map_smul' := by
          intro c x
          obtain ⟨x,rfl⟩ := (p.bij a).2 x
          obtain ⟨c,rfl⟩ : ∃ b, a.toRingHom b = c := ⟨a⁻¹ c,a.apply_inv_apply _⟩
          rw [← map_smulₛₗ,eq,eq,map_smul,map_smulₛₗ]; rfl }
    refine ⟨⟨l,fun g => LinearMap.ext fun x => ?_⟩,eq⟩
    change v (X.ρ g x) = Y.ρ g (v x)
    obtain ⟨x,rfl⟩ := (p.bij a).2 x
    rw [← p.comm,eq,eq,u.isIntertwining,comm]
  choose t ht using sub
  refine ⟨{ toFun := t, map_add' := ?_, map_smul' := ?_ },ht⟩
  · intro u v
    refine DFunLike.ext _ _ fun x => ?_
    obtain ⟨x,rfl⟩ := (p.bij a).2 x
    simp [ht]
  · intro c u
    refine DFunLike.ext _ _ fun x => ?_
    obtain ⟨x,rfl⟩ := (p.bij a).2 x
    simp [ht]

lemma Project.power (p : Project f X) {Y : Model L G}
    (h : Action f Y) (fin : FinHom Y X) :
    p.ob ^ Y.mult X = 1 := by
  unfold FinHom at fin
  obtain ⟨s,comm,comp,one⟩ := h
  choose t ht using fun a => hom_one p a (s a) (comm a)
  rw [← inv_eq_one, ← inv_pow, ob,← map_inv]
  refine Hasse.power _ t (fun a b u => DFunLike.ext _ _ fun x => ?_)
    (fun u => DFunLike.ext _ _ fun x => ?_)
  · obtain ⟨y,rfl⟩ := (p.bij a).2 x
    obtain ⟨x,rfl⟩ := (p.bij b).2 y
    rw [ht,ht,comp,p.comp]
    change _ = ((p.z.val a b)⁻¹ : Lˣ).val • t (a*b) u _
    rw [Units.val_inv_eq_inv_val,map_smul,ht,inv_smul_smul₀ (Units.ne_zero _)]
  · rw [← p.one x, ht, one, p.one]

end Hasse
end OAI.NumberTheory.Langlands.BlochKato.Poly
