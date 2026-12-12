module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Vectors
public import OAI.AlgebraicGeometry.ZilberPink.Pink.PureAtoms
import OAI.NumberTheory.Transcendence.MixedTate.Jets.DatumSymplectic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Seed for GSp

A symplectic space and a polarized weight -1 Hodge structure, in coordinates.
First analysis of its group; based on OAI.NumberTheory.Transcendence.MixedTate.Jets.Datum, especially
Symplectic (using its general `Sim`).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary
open OAI.NumberTheory.Transcendence Groups
open Pink Matrix
open scoped ComplexOrder

/-- Seed. -/
structure Seed (n : Type) [Fintype n] [DecidableEq n] where
  nonempty : Nonempty n
  E : LinearMap.BilinForm ℂ (n → ℂ)
  skew (v w) : E v w = - E w v
  rat (σ : GalC) (v w) : E (twist σ v) (twist σ w) = σ (E v w)
  h : Hodge (QGrp.gl n)
  real : h.Real
  types (v) : ∃ x y, v = x + y ∧
    (∀ s, run (h.rep s) x = (s.1 : ℂ) • x) ∧
    (∀ s, run (h.rep s) y = (s.2 : ℂ) • y)
  sim (s v w) : E (run (h.rep s) v) (run (h.rep s) w) = (s.1 : ℂ) * s.2 * E v w
  pol (v) : v ≠ 0 → E (twist cc v) (run (h.rep iDel) v) < 0

namespace Seed

variable {n : Type} [Fintype n] [DecidableEq n]
variable (S : Seed n)

lemma alt (v) : S.E v v = 0 := by linear_combination S.skew v v / 2

lemma nondeg {v} (hv : v ≠ 0) : ∃ w, S.E v w ≠ 0 := by
  obtain ⟨v, rfl⟩ := (run_bij (S.h.rep iDel)).2 v
  have h : v ≠ 0 := fun e => hv (by rw [e, map_zero])
  exact ⟨twist cc v, by rw [S.skew, neg_ne_zero]; exact (S.pol v h).ne⟩

lemma pair : ∃ v w, S.E v w = 1 := by
  have := S.nonempty
  obtain ⟨v,hv⟩ := exists_ne (0 : n → ℂ)
  obtain ⟨w,hw⟩ := S.nondeg hv
  exact ⟨v,(S.E v w)⁻¹ • w, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]⟩

/-- Matrix of the form. -/
def ψ : Matrix n n ℂ :=
  Matrix.toBilin'.symm S.E

lemma bil_ψ : Matrix.toBilin' S.ψ = S.E := Matrix.toBilin'.apply_symm_apply _

lemma E_eq (v w) : S.E v w = v ⬝ᵥ S.ψ *ᵥ w := by
  rw [← S.bil_ψ, Matrix.toBilin'_apply']

lemma E_regular {X : Type} [Preaffine X] {v w : X → n → ℂ} (hv : Regular v) (hw : Regular w) :
    Regular (fun x => S.E (v x) (w x)) := by
  simp_rw [S.E_eq]
  exact hv.dotProduct (regular_const.matrix_mulVec hw)

/-- Similitude of given multiplier. -/
def Sim (g : GL n ℂ) (c : ℂˣ) : Prop :=
  ∀ v w, S.E (run g v) (run g w) = (c : ℂ) * S.E v w

lemma sim_matr {g c} :
    S.Sim g c ↔ g.valᵀ * S.ψ * g.val = (c : ℂ) • S.ψ := by
  rw [← Matrix.toBilin'.injective.eq_iff, ← Matrix.toBilin'_comp, map_smul, S.bil_ψ]
  symm
  exact DFunLike.ext_iff.trans (forall_congr' fun _ => DFunLike.ext_iff)

lemma sim_one : S.Sim 1 1 :=
  S.sim_matr.mpr (OAI.NumberTheory.Transcendence.MixedTate.Jets.Sim.one _)

namespace Sim
variable {S} {g g' : GL n ℂ} {c c' : ℂˣ}

lemma mul (h : S.Sim g c) (h' : S.Sim g' c') : S.Sim (g * g') (c * c') :=
  S.sim_matr.mpr <| OAI.NumberTheory.Transcendence.MixedTate.Jets.Sim.mul (S.sim_matr.mp h) (S.sim_matr.mp h')

lemma inv (h : S.Sim g c) : S.Sim g⁻¹ c⁻¹ :=
  S.sim_matr.mpr <| OAI.NumberTheory.Transcendence.MixedTate.Jets.Sim.inv (S.sim_matr.mp h)
lemma unique (h : S.Sim g c) (h' : S.Sim g c') : c = c' := by
  obtain ⟨v,w,hvw⟩ := S.pair
  exact Units.ext (by simpa [hvw] using (h v w).symm.trans (h' v w))

lemma gal (h : S.Sim g c) (σ : GalC) : S.Sim (twist σ g) (twist σ c) := by
  intro v w
  rw [← twist_twist_symm σ v, ← twist_twist_symm σ w,
    ← twist_run, ← twist_run, S.rat, S.rat, h, map_mul]
  rfl

end Sim

/-- Symplectic similitude group. -/
@[instance_reducible] def G : QGrp where
  n := n
  sub := {
    carrier := {g | ∃ c, S.Sim g c}
    one_mem' := ⟨1,S.sim_one⟩
    mul_mem' := by rintro _ _ ⟨_,h⟩ ⟨_,h'⟩; exact ⟨_,h.mul h'⟩
    inv_mem' := by rintro _ ⟨_,h⟩; exact ⟨_,h.inv⟩ }
  closed := by
    -- Closedness as in OAI.NumberTheory.Transcendence.MixedTate.Jets.closed_gsp.
    have hm {g c} : S.Sim g c ↔ OAI.NumberTheory.Transcendence.MixedTate.Jets.Sim S.ψ g c := S.sim_matr
    change ZClosed {g | ∃ c, S.Sim g c}
    simp_rw [hm, OAI.NumberTheory.Transcendence.MixedTate.Jets.Sim.span]
    exact (vRegular_matrix.mpr
      ((regular_units_val.matrix_transpose.matrix_mul regular_const).matrix_mul
        regular_units_val)).zClosed_mem _
  rational := by
    rintro σ _ _ ⟨_,h⟩
    exact ⟨_,h.gal σ⟩

lemma mem_G {g} : g ∈ S.G.sub ↔ ∃ c, S.Sim g c := Iff.rfl

lemma has (g : S.G) : ∃ c, S.Sim g.val c := g.property

/-- Multiplier. -/
def m : S.G →* ℂˣ where
  toFun g := (S.has g).choose
  map_one' := (S.has 1).choose_spec.unique S.sim_one
  map_mul' g h := (S.has _).choose_spec.unique ((S.has g).choose_spec.mul (S.has h).choose_spec)

lemma sim_m (g : S.G) : S.Sim g.val (S.m g) :=
  (S.has g).choose_spec

lemma sim_m_iff {g : S.G} {c} : S.Sim g.val c ↔ S.m g = c :=
  ⟨(S.sim_m g).unique, (· ▸ S.sim_m g)⟩

lemma m_regular : Regular S.m := by
  obtain ⟨v,w,h⟩ := S.pair
  refine (regular_units_hom_iff _).mpr ?_
  refine (S.E_regular (run_regular regular_subtype_val (regular_const (y := v)))
    (run_regular regular_subtype_val (regular_const (y := w)))).congr fun g => ?_
  rw [S.sim_m g, h, mul_one]

lemma m_gal (σ g) : S.m (S.G.gal σ g) = twist σ (S.m g) :=
  S.sim_m_iff.mp ((S.sim_m g).gal σ)

/-- Seed element with restricted codomain. -/
def hG : Hodge S.G where
  hom := S.h.rep.codRestrict _ (fun s => ⟨s.1 * s.2, S.sim s⟩)
  regular := S.h.regular.subtype_val.subtype_mk _

lemma hG_val (s) : (S.hG s).val = S.h.rep s := rfl

lemma hG_real : S.hG.Real :=
  fun s => Subtype.ext (congrArg (fun g : QGrp.gl n => g.val) (S.real s))

lemma m_hG (s) : S.m (S.hG s) = s.1 * s.2 :=
  S.sim_m_iff.mp (S.sim s)

/-- Scalar torus. -/
def scal : ℂˣ →* S.G :=
  S.hG.hom.comp (MonoidHom.id _ |>.prod (MonoidHom.id _))

lemma run_scal (t v) : run (S.scal t).val v = (t : ℂ) • v := by
  obtain ⟨x,y,rfl,hx,hy⟩ := S.types v
  change run (S.h.rep (t,t)) _ = _
  rw [map_add, hx, hy, smul_add]

lemma scal_val (t) : (S.scal t).val = GeneralLinearGroup.scalar n t :=
  run_ext fun v => (S.run_scal _ v).trans (run_scalar _ _).symm

lemma m_scal (t) : S.m (S.scal t) = t ^ 2 := by
  rw [sq]
  exact S.m_hG _

lemma commute_scal (t) (g : S.G) : Commute (S.scal t) g := by
  refine Subtype.ext ?_
  rw [Subgroup.coe_mul, Subgroup.coe_mul, S.scal_val]
  exact GeneralLinearGroup.scalar_commute ..

lemma scal_regular : Regular S.scal :=
  S.hG.regular.comp (regular_id.prodMk regular_id)

lemma scal_gal (σ t) : S.scal (twist σ t) = S.G.gal σ (S.scal t) := by
  refine run_ext_sub fun v => ?_
  change _ = run (twist σ (S.scal t).val) _
  rw [← twist_twist_symm σ v, ← twist_run, S.run_scal, S.run_scal]
  exact funext fun _ => (map_mul σ _ _).symm

lemma scal_inj : Function.Injective S.scal := by
  intro t u h
  have := S.nonempty
  obtain ⟨v,hv⟩ := exists_ne (0 : n → ℂ)
  apply Units.ext
  exact smul_left_injective ℂ hv (by dsimp only; rw [← S.run_scal, ← S.run_scal, h])

/-- Symplectic group. -/
@[instance_reducible] def D : QGrp where
  n := n
  sub := {
    carrier := {g | S.Sim g 1}
    one_mem' := S.sim_one
    mul_mem' := fun h h' => by simpa only [Set.mem_ofPred_eq, one_mul] using Sim.mul h h'
    inv_mem' := fun h => by simpa only [Set.mem_ofPred_eq, inv_one] using Sim.inv h }
  closed := by
    change ZClosed {g | S.Sim g 1}
    simp_rw [S.sim_matr]
    exact ((regular_units_val.matrix_transpose.matrix_mul regular_const).matrix_mul
      regular_units_val).zClosed_eq regular_const
  rational := by
    intro σ _ g hg
    change S.Sim _ _
    simpa only [twist_one] using Sim.gal hg σ

lemma mem_D {g} : g ∈ S.D.sub ↔ S.Sim g 1 := Iff.rfl

lemma D_le : S.D.sub ≤ S.G.sub := fun _ h => ⟨_,h⟩

def incl : S.D.Hom S.G where
  hom := Subgroup.inclusion S.D_le
  regular := regular_subtype_val.subtype_mk _
  gal _ _ := rfl

lemma incl_val (d) : (S.incl d).val = d.val := rfl

lemma incl_inj : Function.Injective S.incl :=
  Subgroup.inclusion_injective S.D_le

lemma range_incl (g) : g ∈ Set.range S.incl ↔ S.m g = 1 := by
  rw [← S.sim_m_iff]
  exact ⟨by rintro ⟨d,rfl⟩; exact d.property, fun h => ⟨⟨_,h⟩,rfl⟩⟩

lemma split (g : S.G) : ∃ t d, g = S.scal t * S.incl d := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (S.m g : ℂ) (by decide : 0 < 2)
  have h : z ≠ 0 := fun e => (S.m g).ne_zero (by simp [← hz, e])
  let t := Units.mk0 z h
  have e : t ^ 2 = S.m g := Units.ext hz
  have : S.m ((S.scal t)⁻¹ * g) = 1 := by rw [map_mul, map_inv, S.m_scal, e, inv_mul_cancel]
  obtain ⟨d,hd⟩ := (S.range_incl _).mpr this
  exact ⟨t,d,by rw [hd, mul_inv_cancel_left]⟩

end Seed
end OAI.AlgebraicGeometry.ZilberPink.Boundary
