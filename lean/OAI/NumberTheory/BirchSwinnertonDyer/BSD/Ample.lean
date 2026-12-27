module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Descent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.BundleScale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Positive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Fiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Image
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadSmooth

/-! # Projectivization: ample twist and a local retraction criterion -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory AlgebraicGeometry Filter Topology
namespace BSD.P6.PathMark.VB

variable {X Y : QP ℚ} {E : VB X}

/-! ### Representing a line by a scale -/

namespace Coordinates

variable (e : ∀ x, E.fiber x ≃ₗ[ℂ] ℂ)

def field (f : X.space.All → ℂ) : E.Raw := fun x => (e x).symm (f x)

theorem exists_frame (x) :
    ∃ b : (X.space.All → ℂ)ˣ, E.Valid (field e b.val) x ∧
      ∀ v : E.Raw, E.Valid v x →
        AlgAt ((b⁻¹).val * fun y => e y (v y)) x := by
  classical
  obtain ⟨I,_,s,k⟩ := E.ribbon x
  have hcard : Fintype.card I = 1 := by
    rw [← Module.finrank_eq_card_basis k.self_of_nhds.basis]
    exact (e x).finrank_eq.trans (Module.finrank_self _)
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hcard
  have nz y (h : E.fabric.RibbonAt s y) : e y (s default y) ≠ 0 := by
    rw [map_ne_zero_iff _ (e y).injective, ← h.basis_apply]
    exact h.basis.ne_zero _
  let f y := if E.fabric.RibbonAt s y then e y (s default y) else 1
  have nf y : f y ≠ 0 := by unfold f; split; exact nz _ ‹_›; exact one_ne_zero
  let b : (X.space.All → ℂ)ˣ := ⟨f, f⁻¹,
    funext fun y => mul_inv_cancel₀ (nf y), funext fun y => inv_mul_cancel₀ (nf y)⟩
  refine ⟨b, E.fabric.cong (k.self_of_nhds.valid default)
    (k.mono fun y h => show _ = (e y).symm (f y) from by simp [f,h]), ?_⟩
  intro v hv
  obtain ⟨a,ha,g⟩ := k.self_of_nhds.spans hv
  refine (ha default).congr ?_
  filter_upwards [k,g] with y h gy
  change (f y)⁻¹ * e y (v y) = _
  rw [← gy,Fintype.sum_unique,map_smul,smul_eq_mul,mul_left_comm,
    show e y (s default y) = f y by simp [f,h],inv_mul_cancel₀ (nf y),mul_one]

theorem exists_scale : ∃ s : Scale X, ∀ (v : E.Raw) x, E.Valid v x →
    s.Reg (fun y => e y (v y)) x := by
  choose b hb k using exists_frame e
  have t : b ∈ scaleGroup X := by
    intro x
    filter_upwards [E.fabric.event (hb x)] with y hy
    simpa only [field, LinearEquiv.apply_symm_apply,Units.val_mul] using k y _ hy
  exact ⟨⟨b,t⟩, fun v x hv => k x v hv⟩
end Coordinates

/-- A finite family of scaled sections covering by affine basic opens. -/
theorem exists_ample (X : QP ℚ) :
    ∃ (I : Type) (_ : Finite I) (s : Scale X)
      (r : I → X.space.All → ℂ) (c : I → X.space.AffChart),
      (∀ i x, s.Reg (r i) x) ∧ (∀ i x, r i x ≠ 0 ↔ x ∈ (c i).region) ∧
      ∀ x, ∃ i, r i x ≠ 0 := by
  obtain ⟨L,hL⟩ := X.qp.positive
  obtain ⟨I,_,t,g,h⟩ := hL.finite
  let e (x) : (line L).fiber x ≃ₗ[ℂ] ℂ :=
    (Classical.choice (inferInstance : Nonempty (L.fiber x.pt).Frame)).coord
  obtain ⟨s,k⟩ := Coordinates.exists_scale e
  choose c hc using fun i => Sch.exists_affChart_opens (X := X.space) _ (h i)
  refine ⟨I,inferInstance,s,fun i x => e x ((lineSect (t i)).value x),c,
    fun i x => k _ x ((lineSect (t i)).valid_value x),?_,?_⟩
  · intro i x
    rw [map_ne_zero_iff _ (e x).injective,lineSect_value,
      AffChart.mem_region', hc]
    exact ((t i).mem_basicOpen_field x.pt).symm.trans
      ((t i).basicOpen.contains_local x.pt)
  · intro x
    simpa only [map_ne_zero_iff _ (e x).injective,lineSect_value] using g.field x.pt

theorem chart_generates (E : VB X) (c : X.space.AffChart) :
    ∃ (n : ℕ) (s : Fin n → E.Raw),
      (∀ i x, x ∈ c.region → E.Valid (s i) x) ∧
      ∀ x, x ∈ c.region → ∀ M : Submodule ℂ (E.fiber x),
        (∀ i, s i x ∈ M) → M = ⊤ := by
  have := E.ribbon.pack.co.finite c
  obtain ⟨n,s,hs⟩ := Module.Finite.exists_fin (R := c.S) (M := E.fabric.Sect c)
  refine ⟨n,fun i => (s i).val,fun i _ h => (s i).valid h,
    fun x hx M k => E.ribbon.sect_span hx M fun t => ?_⟩
  apply Submodule.span_induction (p := fun u _ => u.val x ∈ M)
    _ _ _ _ (hs.ge (show t ∈ (⊤ : Submodule c.S _) from trivial))
  · rintro _ ⟨i,rfl⟩
    exact k i
  · exact M.zero_mem
  · exact fun _ _ _ _ => M.add_mem
  · exact fun a _ _ => M.smul_mem (c.value a x)

/-- Twist to get a surjection from a trivial bundle. -/
theorem twist_generated (E : VB X) :
    ∃ (I : Type) (_ : Finite I) (d : Scale X)
      (p : free X I ⟶ E.twist d), Surj p := by
  obtain ⟨I,_,s,r,c,h,a,b⟩ := exists_ample X
  choose k v hv span using fun i => E.chart_generates (c i)
  have good : ∀ᶠ n : ℕ in atTop, ∀ i j x,
      (E.twist (s^n)).Valid ((r i ^ n) • v i j) x := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [E.ribbon.pack.co.extend_twist isOpen_univ
      (fun x _ => h i x) (fun x _ hx => hv i j x ((a i x).mp hx))] with n hn
    exact fun _ => hn trivial
  obtain ⟨n,hn⟩ := good.exists
  let w (t : Σ i, Fin (k i)) : (E.twist (s^n)).Sect := sectionOf _ (hn t.1 t.2)
  refine ⟨_,inferInstance,_,write w,fun x => LinearMap.range_eq_top.mp ?_⟩
  obtain ⟨i,hi⟩ := b x
  refine span i x ((a i x).mp hi) _ fun j => ?_
  apply (Submodule.smul_mem_iff _ (pow_ne_zero n hi)).mp
  refine ⟨(gen X (Sigma.mk i j)).value x,?_⟩
  rw [← comp_value,gen_write]
  exact value_sectionOf ..

/-! ### Transport projectivization -/

/-- Untwist a quotient. -/
def untwist {s : Scale X} {H : VB X} (p : E.twist s ⟶ H) : E ⟶ H.twist s⁻¹ where
  atPt := p.atPt
  valid' h := (p.twist s⁻¹).valid' ((E.fabric.valid_untwist s _ _).mpr h)

theorem move_twist (E : VB X) (s : Scale X)
    {u v : Y ⟶ X} (e : u = v) (y) :
    ((E.twist s).move e).atPt y = (E.move e).atPt y := by
  cases e; rfl

theorem Classifies.untwist {s : Scale X} {π : Y ⟶ X} {H : VB Y}
    {p : (E.twist s).pull π ⟶ H} (P : Classifies (E.twist s) π p) :
    Classifies E π (untwist (s := s.pull π) p) where
  line := P.line
  surj := P.surj
  lift u q l h := by
    obtain ⟨v,rfl,k⟩ := P.lift u (q.twist (s.pull u)) l h
    exact ⟨v,rfl,carries_test h (P.surj.pull v) (k.test)⟩
  ext {T v w} e h := by
    refine P.ext e (carries_test (P.surj.pull _) ((VB.surj _).comp (P.surj.pull _)) ?_)
    intro x t
    rw [comp_atPt,move_twist]
    exact h.test x t

theorem reduce_generated (E : VB X)
    (h : ∀ {F : VB X} {I : Type} [Finite I] {p : free X I ⟶ F},
      Surj p → Nonempty (Proj F)) :
    Nonempty (Proj E) := by
  obtain ⟨I,_,s,p,k⟩ := twist_generated E
  obtain ⟨P⟩ := h k
  exact ⟨_,_,_,_,P.universal.untwist⟩


/-! ### Local retractions -/
end BSD.P6.PathMark.VB

namespace BSD.Plate.QP
open scoped BSD.P6.PathMark.VB

/-- Smooth if every local point factors through something smooth. -/
theorem smooth_of_local (Y : Sch ℚ) [LocallyOfFiniteType Y.scheme.hom]
    (k : ∀ {B : Type} [CommRing B] [IsLocalRing B] {a : ℚ →+* B} (y : Y.pt a),
      ∃ (W : QP ℚ) (r : W.space ⟶ Y), y ∈ Set.range (r.app a)) :
    Smooth Y.scheme.hom := by
  have : LocallyOfFinitePresentation Y.scheme.hom :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  apply (LiftTest.infinitesimal_smooth _).mp
  intro A B _ _ _ _ g hg x s sq
  obtain ⟨a,y,rfl⟩ := exists_probe x
  obtain ⟨W,r,w,rfl⟩ := k y
  rw [probe_app] at sq
  have sq' : CommSq (W.space.probe w) (spMap g) W.space.scheme.hom s :=
    ⟨by rw [← sq.w,Category.assoc,Over.w]⟩
  obtain ⟨z,h,l⟩ := ((LiftTest.infinitesimal_smooth _).mpr inferInstance
    _ _ g hg sq').exists_lift
  exact ⟨⟨⟨z ≫ r.scheme.left,by rw [← Category.assoc,h,probe_app],
    by rw [Category.assoc,Over.w,l]⟩⟩⟩

variable {X : QP ℚ} {Y : Sch ℚ}

theorem support_imm (i : Y ⟶ X.space) [IsImmersion i.scheme.left]
    (p : Y.scheme.left) : ∃ y : Y.All, y.support = p := by
  obtain ⟨x,hx⟩ := All.surjective_support (i.scheme.left p)
  obtain ⟨y,rfl⟩ : x ∈ Set.range i.allApp := by
    rw [i.range_allApp]
    exact ⟨_,hx.symm⟩
  exact ⟨y, i.scheme.left.isEmbedding.injective
    ((i.support_allApp y).symm.trans hx)⟩

-- Like PointTests.ext_test with reduced source.
theorem reduced_ext (i r : Y ⟶ X.space) [IsImmersion i.scheme.left]
    [AlgebraicGeometry.IsReduced Y.scheme.left]
    (h : ∀ y, r.allApp y = i.allApp y) : r = i := by
  have := X.space.diagonal_isImmersion
  obtain ⟨w,hw⟩ := lift_immersion X.space.diagonal (Sch.prodLift r i) (by
    rintro _ ⟨p,rfl⟩
    obtain ⟨⟨a,y⟩,rfl⟩ := support_imm i p
    refine ⟨X.space.support (r.app a y), ?_⟩
    refine (support_app ..).symm.trans ((congrArg _ ?_).trans
      (support_app (Sch.prodLift r i) y))
    exact Prod.ext rfl (eq_of_heq (All.mk.inj (h ⟨a,y⟩)).2))
  have l : w = r := congrArg (· ≫ Sch.prodFst _ _) hw
  exact l.symm.trans (congrArg (· ≫ Sch.prodSnd _ _) hw)

/-- Locally retract onto z: through each of its points an open patch,
and a map there with image in z fixing the points of z. -/
def Retracts (z : Set X.space.All) : Prop :=
  ∀ x ∈ z, ∃ (W : QP ℚ) (u r : W ⟶ X),
    IsOpenImmersion u.hom.scheme.left ∧
    x ∈ Set.range u.hom.allApp ∧ (∀ w, r.hom.allApp w ∈ z) ∧
    (∀ w, u.hom.allApp w ∈ z → r.hom.allApp w = u.hom.allApp w)

theorem smooth_retracts (i : Y ⟶ X.space) [IsImmersion i.scheme.left]
    [AlgebraicGeometry.IsReduced Y.scheme.left] (h : Retracts (Set.range i.allApp)) :
    Smooth Y.scheme.hom := by
  have : LocallyOfFiniteType Y.scheme.hom := by rw [← Over.w i.scheme]; infer_instance
  refine smooth_of_local Y fun {B} _ _ {a} y => ?_
  obtain ⟨x,hx⟩ := support_imm i (Y.support y)
  obtain ⟨W,u,r,o,m,p,f⟩ := h _ ⟨x,rfl⟩
  rw [u.hom.range_allApp, Set.mem_preimage, i.support_allApp,hx] at m
  obtain ⟨g,hg⟩ := Sch.lift_test i r.hom
    (fun b w => (i.mem_range_allApp _).mp (p ⟨b,w⟩))
  let U := OpenSub.ofOpens (X := Y)
    (i.scheme.left ⁻¹ᵁ u.hom.scheme.left.opensRange)
  have := isReduced_of_isOpenImmersion U.ι.scheme.left
  obtain ⟨s,hs⟩ := lift_immersion u.hom (U.ι ≫ i) (by
    rw [scheme_comp, Over.comp_left]
    rintro _ ⟨t,rfl⟩
    have k := Set.mem_range_self (f := U.ι.scheme.left) t
    rw [U.range_ι,OpenSub.opens_ofOpens] at k
    exact k)
  have sq : s ≫ g = U.ι := by
    have := (mono_scheme_iff i).mp inferInstance
    have : IsImmersion (U.ι ≫ i).scheme.left := by
      rw [scheme_comp,Over.comp_left]; infer_instance
    rw [← cancel_mono i, Category.assoc,hg]
    refine reduced_ext _ _ fun t => ?_
    have k : u.hom.allApp (s.allApp t) = i.allApp (U.ι.allApp t) :=
      congrArg (fun a => a.allApp t) hs
    exact (f _ ⟨_,k.symm⟩).trans k
  have hy : U.contains y := by rw [U.contains_local, OpenSub.opens_ofOpens]; exact m
  exact ⟨W,g,s.app a ⟨y,hy⟩,congrArg (fun b => b.app a ⟨y,hy⟩) sq⟩

/-- Realize a closed locus as smooth if it admits local retractions. -/
theorem realize_retracts {z : Set X.space.All} (hz : IsClosed z) (h : Retracts z) :
    ∃ (T : QP ℚ) (j : T ⟶ X), IsClosedImmersion j.hom.scheme.left ∧
      Mono j ∧ Set.range j.hom.allApp = z := by
  obtain ⟨Z,hZ,rfl⟩ := All.inducing_support.isClosed_iff.mp hz
  obtain ⟨Y,i,_,_,rfl⟩ := exists_reduced_closed Z hZ
  let T : QP ℚ := ⟨Y, smooth_retracts i (i.range_allApp.symm ▸ h),
    by rw [← Over.w i.scheme]; infer_instance, X.qp.of_immersion i⟩
  refine ⟨T,⟨i⟩,show IsClosedImmersion i.scheme.left from inferInstance,⟨?_⟩,i.range_allApp⟩
  have := (mono_scheme_iff i).mp inferInstance
  exact fun _ _ _ w => QP.hom_ext ((cancel_mono i).mp (congrArg Hom.hom w))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP
