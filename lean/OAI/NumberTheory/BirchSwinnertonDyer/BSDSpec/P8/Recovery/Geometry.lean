module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Modules
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.HomFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ElementaryTorsion

/-! # Recovery for isomorphisms by correcting the descent -/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery
open BSD BSD.Common Abelian CategoryTheory
namespace Descent

variable (ℓ : Nat.Primes)

lemma separated {V : Type*} [AddCommGroup V] [Module.Free ℤ V] (x : V)
    (h : ∀ n : ℕ, ∃ y, ℓ.val ^ n • y = x) : x = 0 := by
  let b := Module.Free.chooseBasis ℤ V
  refine b.ext_elem fun i => ?_
  let f := b.coord i
  change f x = f 0
  rw [map_zero]
  by_contra ne
  let n := (f x).natAbs
  obtain ⟨y, hy⟩ := h n
  have hd : (↑(ℓ.val ^ n) : ℤ) ∣ f x := ⟨f y, by rw [← hy, map_nsmul, nsmul_eq_mul]⟩
  have ha := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast] at ha
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr ne) ha).not_gt (Nat.lt_pow_self ℓ.prop.one_lt)

/-- A geometric realization of a Tate module. -/
structure Chart (K : Base) (W : Type) [AddCommGroup W] where
  obj : AV K
  e : W ≃+ Tate ℓ (obj.pts Ω)

variable {ℓ} {K : Base}
  {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]

namespace Chart

variable (R : Chart ℓ K U) (S : Chart ℓ K V)

abbrev Hom := R.obj.toGS.HomOver S.obj.toGS Ω

lemma faithful {u v : R.Hom S}
    (h : ∀ x n, u.onBase (R.e x n) = v.onBase (R.e x n)) : u = v := by
  refine sub_eq_zero.mp (separated ℓ (u - v) fun n =>
    (GS.exists_divisor_ac ?_ _ (.id Ω)).mpr ?_)
  · exact Nat.cast_ne_zero.mpr (pow_ne_zero n ℓ.prop.ne_zero)
  · intro x hx
    obtain ⟨y, hy⟩ := Tate.proj_surjective
      (R.obj.surjective_nsmul (algebraMap K Ω) ℓ.val) n ⟨x, hx⟩
    obtain ⟨z, rfl⟩ := R.e.surjective y
    rw [← show R.e z n = x from congrArg Subtype.val hy]
    exact sub_eq_zero.mpr (h z n)

def Lift (f : U →+ V) : Prop :=
  ∃ u : R.Hom S, ∀ x n, u.onBase (R.e x n) = S.e (f x) n

lemma lift_one : R.Lift R (1 : AddMonoid.End U) := ⟨𝟙 _, fun _ _ => rfl⟩

variable {R S}

lemma Lift.sub {f g : U →+ V} (hf : R.Lift S f) (hg : R.Lift S g) : R.Lift S (f - g) := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hg
  refine ⟨u - v, fun x n => ?_⟩
  rw [AddMonoidHom.sub_apply, map_sub]
  exact congrArg₂ (· - ·) (hu x n) (hv x n)

lemma Lift.comp {T : Chart ℓ K W} {f : U →+ V} {g : V →+ W}
    (hg : S.Lift T g) (hf : R.Lift S f) : R.Lift T (g.comp f) := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hg
  exact ⟨u ≫ v, fun x n => (congrArg v.onBase (hu x n)).trans (hv _ _)⟩

variable (R S)

lemma faithful_smul (g : Ω ≃ₐ[K] Ω) {u v : R.Hom S}
    (h : ∀ x n, u.onBase (g • R.e x n) = v.onBase (g • R.e x n)) : u = v := by
  refine R.faithful S fun x n => ?_
  obtain ⟨y, hy⟩ := R.e.surjective
    (Tate.map (DistribSMul.toAddMonoidHom (R.obj.pts Ω) g⁻¹) (R.e x))

  have eq : R.e y n = g⁻¹ • R.e x n := by rw [hy]; rfl
  simpa only [eq, smul_inv_smul] using h y n

lemma onBase {T : Chart ℓ K W} (u : R.Hom S) (v : S.Hom T) (x) :
    (u ≫ v).onBase x = v.onBase (u.onBase x) := rfl

end Chart

local notation "H" => K.fixingSubgroup
local notation "σ" => K.fixingSubgroupEquiv

/-- A descent datum specified via Tate. -/
structure Datum (R : Chart ℓ K U) where
  act : H →* AddMonoid.End U
  c : H → R.Hom R
  eqn (g x n) : (c g).onBase (σ g • R.e x n) = R.e (act g x) n

variable {R : Chart ℓ K U} {S : Chart ℓ K V}

namespace Datum

variable (D : Datum R) (E : Datum S)

lemma one : D.c 1 = 𝟙 _ := by
  refine R.faithful R fun x n => ?_
  simpa only [map_one, one_smul] using! D.eqn 1 x n

lemma cocycle (g h) : D.c (g * h) = (D.c h).gal (σ g) ≫ D.c g := by
  refine R.faithful_smul R (σ (g * h)) fun x n => ?_
  rw [eqn, Chart.onBase, map_mul, map_mul, mul_smul,
    GS.NatHom.gal_naturality, eqn, eqn]
  rfl

def Mor (f : U →+ V) : Prop :=
  ∃ u : R.Hom S, (∀ x n, u.onBase (R.e x n) = S.e (f x) n) ∧
    ∀ g, D.c g ≫ u = u.gal (σ g) ≫ E.c g

lemma mor {f : U →+ V} (hf : R.Lift S f)
    (he : ∀ g x, f (D.act g x) = E.act g (f x)) : D.Mor E f := by
  obtain ⟨u, hu⟩ := hf
  refine ⟨u, hu, fun g => R.faithful_smul S (σ g) (fun x n => ?_)⟩
  rw [Chart.onBase, Chart.onBase, eqn, hu,
    GS.NatHom.gal_naturality, hu, eqn, he]

variable {D E}

lemma Mor.comp {T : Chart ℓ K W} {F : Datum T}
    {f : U →+ V} {g : V →+ W}
    (hg : E.Mor F g) (hf : D.Mor E f) : D.Mor F (g.comp f) := by
  obtain ⟨u, hu, h⟩ := hf
  obtain ⟨v, hv, h'⟩ := hg
  refine ⟨u ≫ v, (fun x n => (congrArg v.onBase (hu x n)).trans (hv _ _)), ?_⟩
  intro d
  rw [GS.NatHom.comp_gal, Category.assoc, ← h', ← Category.assoc, h, Category.assoc]

end Datum

variable (ℓ)

@[instance_reducible] def input (A : AV K) : Chart ℓ K (A.Tp ℓ) where
  obj := A
  e :=
    { (Tate.map (Coord.e A).symm.toAddMonoidHom).toAddMonoidHom with
      invFun := Tate.map (Coord.e A).toAddMonoidHom
      left_inv := fun _ => Tate.ext fun _ => (Coord.e A).apply_symm_apply _
      right_inv := fun _ => Tate.ext fun _ => (Coord.e A).symm_apply_apply _ }

@[instance_reducible] def plain (A : AV K) : Datum (input ℓ A) where
  act := ((Stage.integral ℓ).act A).comp (galAxis K).toMonoidHom
  c _ := 𝟙 _
  eqn g x n := by
    change σ g • (Coord.e A).symm (x n) =
      (Coord.e A).symm (A.spec.act (galAxis K g) (x n))
    apply (Coord.e A).injective
    rw [Coord.e_action, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

variable {A B : AV K}

lemma input_natural (u : A.Hom B) (x) (n) :
    (u.baseChange Ω).onBase ((input ℓ A).e x n) = (input ℓ B).e (u.onTp ℓ x) n := by
  apply (Coord.e B).injective
  change Coord.e B _ = Coord.e B ((Coord.e B).symm _)
  rw [AddEquiv.apply_symm_apply]
  exact (u.naturality _ (axis K).toAlgHom.comp_algebraMap _).symm.trans
    (congrArg _ ((Coord.e A).apply_symm_apply _))

lemma faithful_in {u v : A.Hom B} (h : ∀ x, u.onTp ℓ x = v.onTp ℓ x) : u = v :=
  GS.baseChange_injective (L := Ω)
    ((input ℓ A).faithful (input ℓ B) fun x n => by
      erw [input_natural, input_natural, h])

variable {ℓ}

lemma Datum.Mor.descend {f : A.Tp ℓ →+ B.Tp ℓ}
    (hf : (plain ℓ A).Mor (plain ℓ B) f) :
    ∃ u : A.Hom B, ∀ x, u.onTp ℓ x = f x := by
  obtain ⟨v, hv, hm⟩ := hf
  have inv (g) : v.gal g = v := by
    obtain ⟨g, rfl⟩ := (σ).surjective g
    have h : 𝟙 _ ≫ v = v.gal (σ g) ≫ 𝟙 _ := hm g
    simpa using h.symm
  obtain ⟨u, rfl⟩ := GS.hom_descent v inv
  exact ⟨u, fun x => (input ℓ B).e.injective (Tate.ext fun n =>
    (input_natural ℓ u x n).symm.trans (hv x n))⟩

lemma Datum.Mor.iso {e : A.Tp ℓ ≃+ B.Tp ℓ}
    (h : (plain ℓ A).Mor (plain ℓ B) e)
    (h' : (plain ℓ B).Mor (plain ℓ A) e.symm) : Isomorphic A.spec B.spec := by
  obtain ⟨u, hu⟩ := h.descend
  obtain ⟨v, hv⟩ := h'.descend
  refine ⟨GS.specIso ⟨u, v, faithful_in ℓ ?_, faithful_in ℓ ?_⟩⟩ <;> intro x <;> simp [hu, hv]

variable (ℓ K)

@[instance_reducible] def target (X : AV ℚ) : Chart ℓ K (X.Tp ℓ) where
  obj := X.bc (algebraMap ℚ K)
  e := AddEquiv.refl _

lemma faithful_out {X Y : AV ℚ} {u v : X.Hom Y}
    (h : ∀ x, u.onTp ℓ x = v.onTp ℓ x) : u = v :=
  GS.baseChange_injective (L := Ω) ((target ℓ ⊥ X).faithful (target ℓ ⊥ Y)
    (fun x n => congr($(h x) n)))

variable (X : AV ℚ)

local notation "ρ" => Stage.act (Stage.integral ℓ) X
local notation "T" => target ℓ K X

def Lifts (a : G) : Prop := (T).Lift T (ρ a)

def geometric : Subgroup G where
  carrier := {a | Lifts ℓ K X a ∧ Lifts ℓ K X a⁻¹}
  one_mem' := by
    have h : Lifts ℓ K X 1 := by rw [Lifts, map_one]; exact (T).lift_one
    exact ⟨h, inv_one (G := G) ▸ h⟩
  mul_mem' := by
    have mul a b (ha : Lifts ℓ K X a) (hb : Lifts ℓ K X b) : Lifts ℓ K X (a*b) := by
      rw [Lifts, map_mul]
      exact Chart.Lift.comp ha hb
    rintro a b ⟨p, q⟩ ⟨r, s⟩
    exact ⟨mul _ _ p r, by rw [mul_inv_rev]; exact mul _ _ s q⟩
  inv_mem' := by
    rintro a ⟨p, q⟩
    exact ⟨q, by rw [inv_inv]; exact p⟩

lemma conj (a : G) (ha : Lifts ℓ K X a) (g) : Lifts ℓ K X (g * a * g⁻¹) := by
  obtain ⟨u, hu⟩ := ha
  let v : X.toGS.HomOver X.toGS Ω := u
  refine ⟨v.gal g, fun x n => ?_⟩
  change (v.gal g).onBase (x n) = Tate.seq (ρ (g*a*g⁻¹) x : X.Tp ℓ) n
  rw [GS.NatHom.gal_onBase, map_mul, map_mul]
  exact congrArg (fun y : X.pts Ω => g • y) (hu (ρ g⁻¹ x) n)

instance : (geometric ℓ K X).Normal where
  conj_mem a ha g :=
    ⟨conj _ _ _ _ ha.1 g, by simpa [mul_assoc] using conj _ _ _ _ ha.2 g⟩

end Descent

open Descent

variable {m : Mark} {ℓ : Nat.Primes}
variable {K : Base} [NumberField K] {M : Type} [Field M] [NumberField M] [Algebra K M]
  {j : M →ₐ[K] Ω} {A : AV K} (h : Triple m j A.spec) (k : Variant)

local notation "T" => Stage.frame (Stage.integral ℓ) M A k
local notation "X" => Out M A k
local notation "R" => input ℓ A
local notation "S" => target ℓ K X

namespace Geometry

lemma proj (i) : (S).Lift R ((T).proj i) :=
  ⟨Coord.pr A k i, fun _ _ => ((Coord.e A).symm_apply_apply _).symm⟩

lemma anti (i j) : (R).Lift S ((T).anti i j) :=
  ⟨Coord.anti A k i j, fun _ _ => rfl⟩

variable {k}
variable (t : ((Stage.integral ℓ).frame M A k).Marked m)
include t

lemma geo : m.J ≤ geometric ℓ K X := by
  classical
  apply Subgroup.normalClosure_le_normal
  intro τ hτ
  change m.I τ at hτ
  change (S).Lift S ((T).act τ) ∧ (S).Lift S ((T).act τ⁻¹)
  rcases t.edge_or_zero hτ with ⟨⟨e⟩⟩ | hz
  · have hinv : (T).act τ⁻¹ = (T).act τ := t.act_eq (a := e.t⁻¹) (b := e.t)
      ((m.root K).inv_mem (m.iRoot e.inertia))
      (m.iRoot e.inertia) (by
        rw [map_inv, e.t_swap, Equiv.swap_inv])
    rw [hinv, and_self]
    have hd : (T).delta τ = ((T).anti e.a e.b).comp ((T).proj e.a - (T).proj e.b) :=
      AddMonoidHom.ext (t.delta_eq e)
    rw [show (T).act τ = 1 - (T).delta τ from (sub_sub_cancel _ _).symm, hd]
    exact (S).lift_one.sub ((anti k _ _).comp ((proj k _).sub (proj k _)))
  · have h₁ : (T).act τ = 1 := (sub_eq_zero.mp hz).symm
    have hh := (T).act.map_mul τ τ⁻¹
    rw [mul_inv_cancel, map_one, h₁, one_mul] at hh
    rw [h₁, ← hh, and_self]
    exact (S).lift_one

lemma n (g) : (S).Lift S (t.n g) := by
  obtain ⟨a, ha, h⟩ := t.sym.generate (play K M g)
  rw [t.n_eq g ha h]
  exact (geo t (m.rootJ ha)).1

def twisted : Datum S where
  act := t.corrected
  c g := (n t g⁻¹).choose
  eqn g x p := (n t g⁻¹).choose_spec ((T).act g x) p

lemma sec {i j} (ne : i ≠ j) :
    (plain ℓ A).Mor (twisted t) ((T).anti i j) :=
  Datum.mor _ _ (anti k _ _) (t.corrected_anti ne)

lemma pr (i) : (twisted t).Mor (plain ℓ A) ((T).proj i) :=
  Datum.mor _ _ (proj k i) (t.corrected_proj i)

end Geometry

section

variable {M' : Type} [Field M'] [NumberField M'] [Algebra K M']
  {B : AV K} {k} {k' : Variant}

local notation "Y" => Out M' B k'
local notation "T'" => Stage.frame (Stage.integral ℓ) M' B k'

lemma lift (p : (T).Pair m T') (u : (X).Hom Y) :
    (plain ℓ A).Mor (plain ℓ B) (p.restrict (u.onTp ℓ).toAddMonoidHom) := by
  have hu : (Geometry.twisted p.left).Mor (Geometry.twisted p.right)
      (u.onTp ℓ).toAddMonoidHom :=
    Datum.mor _ _ ⟨u.baseChange Ω, fun _ _ => rfl⟩
      (p.corrected fun g x => GS.onTp_intertwines ℓ u g x)
  exact (Geometry.pr p.right _).comp (hu.comp (Geometry.sec p.left p.e.ne))

lemma iso (p : (T).Pair m T') (e : (X).toGS ≅ (Y).toGS) :
    Isomorphic A.spec B.spec := by
  let f := (GS.isoTp ℓ e).toLinearEquiv.toAddEquiv
  have hf : (T).Inter T' f := fun σ x => GS.onTp_intertwines ℓ e.hom σ x
  exact Datum.Mor.iso (e := p.equiv hf) (lift p e.hom) (lift p.symm e.inv)

end

variable {K' : Base} [NumberField K'] {M' : Type} [Field M'] [NumberField M'] [Algebra K' M']
  {j' : M' →ₐ[K'] Ω} {B : AV K'} (h' : Triple m j' B.spec) (k' : Variant)
local notation "Y" => AV.toGS (Out M' B k')

include h h' in
lemma recover_iso (hxy : Isomorphic (X).spec (Y).spec) : Answer j j' A.spec B.spec Isomorphic := by
  obtain ⟨ℓ, hℓ⟩ := exists_ne m.p
  let P := tateProbe ℓ hℓ
  let e : (X).toGS ≅ Y := GS.specIso.symm hxy.some
  let f := (GS.isoTp ℓ e).toLinearEquiv.toAddEquiv
  have hf : (P.frame M A k).Inter (P.frame M' B k') f :=
    fun σ x => GS.onTp_intertwines ℓ e.hom σ x
  have t := P.triangle h k
  have t' := P.triangle h' k'
  have hk := hf.base_eq t t'
  subst K'
  exact ⟨hf.image_eq t t', rfl, iso (hf.pair t t').some e⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery
