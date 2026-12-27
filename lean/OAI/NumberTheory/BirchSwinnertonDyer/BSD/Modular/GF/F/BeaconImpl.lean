module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.CycloField
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Marks
import Mathlib.Topology.Baire.LocallyCompactRegular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Scaling

/-! Full torsion over the cyclotomic modular field.

Normalize short coefficients and markings using a weight-one form.
To see the group law in the field, specialize at a generic point.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.F
open UpperHalfPlane Ell Auto WeierstrassCurve

private lemma algebraic {f : F} (h : f ∈ cyclo) : IsAlgebraic (RatFunc ℚ) f := by
  obtain ⟨n,_,k⟩ := h
  refine algebraic_of_finite ((Set.finite_range fun a ↦ gal (Function.invFun (cyc n) a) f).subset ?_)
  rintro _ ⟨σ,rfl⟩
  exact ⟨cyc n σ,k.same (Function.invFun_eq ⟨_,rfl⟩)⟩


local instance {K : Type} [Field K] [Countable K] : Countable (Polynomial K) :=
  (AddMonoidAlgebra.coeff_injective.comp Polynomial.toFinsupp_injective).countable

private lemma countable : Countable cyclo := by
  let i := algebraMap (Polynomial ℚ) (RatFunc ℚ)
  have : Countable (RatFunc ℚ) := Function.Surjective.countable
    (f := fun p : Polynomial ℚ × Polynomial ℚ ↦ i p.1 / i p.2)
    (fun x ↦ ⟨(_, _),x.num_div_denom⟩)
  change (cyclo : Set F).Countable
  refine (Set.countable_iUnion (fun p : Polynomial (RatFunc ℚ) ↦
    (p.rootSet_finite F).countable)).mono (fun f h ↦ ?_)
  obtain ⟨p,n,e⟩ := algebraic h
  exact Set.mem_iUnion.mpr ⟨p,(Polynomial.mem_rootSet_of_ne n).mpr e⟩

private lemma generic :
    ∃ (τ : ℍ) (f : cyclo →+* ℂ), ∀ x, f x = mer x τ := by
  have := countable
  obtain ⟨τ,h⟩ := (dense_iInter_of_isOpen
    (f := fun x : cyclo ↦ {τ | (mer x).Reg τ})
    (fun _ ↦ (isOpen_analyticAt ℂ _).preimage continuous_coe)
    (fun _ τ ↦ mem_closure_of_tendsto (Mer.around τ) ((mer _).nearby τ))).nonempty
  let g := (mer.toRingHom.comp cyclo.subtype).codRestrict (Mer.regRing τ)
    (Set.mem_iInter.mp h)
  exact ⟨τ,(Mer.evalReg τ).toRingHom.comp g, fun _ ↦ rfl⟩


private lemma preimage (τ : ℍ) (f : cyclo →+* ℂ) (e : ∀ x, f x = mer x τ)
    {N : ℕ} [NeZero N] {u} (w : Weight N 0 u) :
    ∃ x, f x = u 1 τ :=
  ⟨⟨_,(w.fixed_toF 1).cyclo⟩,(e _).trans (by simp)⟩

private def unit (g : GL2 (ZMod 4)) := gauge ((unitRow 4 0).act g)
private lemma nz (τ) : unit 1 τ ≠ 0 := gauge_nz (by rw [order_act,order_unitRow]) _

private lemma normalized (τ : ℍ) (f : cyclo →+* ℂ) (e : ∀ x, f x = mer x τ)
    {N : ℕ} [NeZero N] (k : ℕ) {u}
    (w : Weight N k u) (r : (u 1).Reg τ) :
    ∃ x, u 1 τ = unit 1 τ ^ k * f x := by
  have g : Weight 4 1 unit := wt_gauge _
  have gk : Weight 4 k (fun a ↦ unit a ^ k) := by simpa using g.pow k
  have packet := (w.lift (dvd_mul_left N 4)).div (gk.lift (dvd_mul_right 4 N))
  rw [sub_self] at packet
  obtain ⟨x,h⟩ := preimage τ f e packet
  have ne := pow_ne_zero k (nz τ)
  rw [map_one,map_one,(r.spec.div ((Mer.Reg.of_ne (nz τ)).spec.pow k) ne).eq] at h
  exact ⟨x,by rw [h,mul_div_cancel₀ _ ne]⟩


private lemma lift_points (W : WeierstrassCurve cyclo) [W.IsShortNF] [W.IsElliptic]
    [DecidableEq cyclo] (τ : ℍ) (f : cyclo →+* ℂ) (e : ∀ x, f x = mer x τ)
    (h : Scaling W (short τ) f (unit 1 τ))
    (n : ℕ) (hn : 0 < n) :
    ∃ p : Mark n →+ W.toAffine.Point, Function.Injective p := by
  have : NeZero n := ⟨hn.ne'⟩
  have lift (t : Mark n) : ∃ P, h.hom P = mark τ n t := by
    rcases eq_or_ne t 0 with rfl|nt
    · exact ⟨0, by rw [map_zero,map_zero]⟩
    obtain ⟨x,hx⟩ := normalized τ f e 2 (wt_X t) (hol_X _ _)
    obtain ⟨y,hy⟩ := normalized τ f e 3 (wt_Y t) (hol_Y _ _)
    rw [Mark.act_one] at hx hy
    have ns := (h.nonsing x y).mp (by rw [← hx,← hy]; exact nonsingular_mark nt _)
    exact ⟨.some x y ns, by rw [h.some,mark_eq nt τ,Affine.Point.some.injEq]; exact ⟨hx.symm,hy.symm⟩⟩
  choose p hp using lift
  refine ⟨{ toFun := p
            map_zero' := h.injective (by rw [hp,map_zero,map_zero])
            map_add' := fun _ _ ↦ h.injective (by rw [hp,map_add,map_add,hp,hp]) },?_⟩
  exact fun _ _ k ↦ mark_injective τ n (by rw [← hp,← hp]; exact congrArg h.hom k)


public theorem full_torsion_impl [DecidableEq cyclo] :
    ∃ (W : WeierstrassCurve cyclo) (_ : W.IsShortNF) (_ : W.IsElliptic),
      W.j.val = j ∧
      ∀ n : ℕ, 0 < n → ∃ e : Mark n →+ W.toAffine.Point, Function.Injective e := by
  obtain ⟨τ,f,e⟩ := generic
  obtain ⟨a,ha⟩ := normalized τ f e 4 wt_A (hol_A τ)
  obtain ⟨b,hb⟩ := normalized τ f e 6 wt_B (hol_B τ)
  let W : WeierstrassCurve cyclo := ⟨0,0,0,a,b⟩
  have : W.IsShortNF := ⟨rfl,rfl,rfl⟩
  have h : Scaling W (short τ) f (unit 1 τ) := ⟨nz τ,ha,hb⟩
  have := h.elliptic.mpr inferInstance
  refine ⟨W, inferInstance, this, ?_, lift_points W τ f e h⟩
  have k : W.j = ⟨j,j_cyclo⟩ := f.injective <| by rw [← h.j_eq,j_eq,e]
  exact congrArg Subtype.val k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.F
