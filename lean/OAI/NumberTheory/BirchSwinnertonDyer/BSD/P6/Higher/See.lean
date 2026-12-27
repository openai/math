module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.PoGeoResult

/-!
# Period germs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Plate Plate.ExtQ Plate.Rzn TensorProduct Filter Module
open scoped Topology


variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {W : Type} [AddCommGroup W] [Module ℚ W]

/-- A period with its orbit germ. -/
def See (z : ℂ) (f : GalAbs ℚ → ℂ) : Prop :=
  ∃ (A : Rzn.Obj) (e : A.V →ₗ[ℚ] ℚ), ∃ v ∈ A.X.D,
    A.X.Eligible ∧ BC.row e v = z ∧
    (fun g => BC.row e (A.X.rhoC g v)) =ᶠ[𝓝 1] f

variable {X : Rzn V} {Y : Rzn W}

theorem see (hx : X.Eligible) (e : V →ₗ[ℚ] ℚ) {v} (hv : v ∈ X.D) :
    See (BC.row e v) (fun g => BC.row e (X.rhoC g v)) :=
  ⟨X.pack,e,v,hv,hx,rfl,EventuallyEq.rfl⟩

variable {z w : ℂ} {f f' : GalAbs ℚ → ℂ}

theorem See.congr (h : See z f) (e : f =ᶠ[𝓝 1] f') : See z f' := by
  obtain ⟨_,_,_,hv,hx,hz,hf⟩ := h
  exact ⟨_,_,_,hv,hx,hz,hf.trans e⟩

theorem See.at_one (h : See z f) : f 1 = z := by
  obtain ⟨_,_,_,_,_,rfl,hf⟩ := h
  simpa using hf.self_of_nhds.symm

/-- Complex version of the orbit rule. -/
theorem orbitC (hx : X.Eligible) (e : V →ₗ[ℚ] ℚ) :
    ∃ K : Submodule ℚ V,
      (∀ x : ℂ ⊗[ℚ] V,
        x ∈ K.baseChange ℂ ↔ ∀ᶠ g in 𝓝 1, BC.row e (X.rhoC g x) = 0) ∧
      (∀ v ∈ X.D, BC.row e v = 0 → v ∈ K.baseChange ℂ) := by
  obtain ⟨K,hk,hk'⟩ := (PoGeo.periodOrbit X hx).1 e
  refine ⟨K,?_,hk'⟩
  intro x
  constructor
  · intro hx
    induction hx using BC.bc_induction with
    | tmul a v hv =>
      filter_upwards [(hk _).mp ((emb_mem _).mpr hv)] with _ h
      rw [tmul_eq_smul_emb, map_smul,map_smul,←changeV_emb dy,
        rhoC_changeV,row_changeV,h,map_zero,smul_zero]
    | add _ _ _ _ hx hy =>
      filter_upwards [hx,hy] with _ h k; simp [h,k]
  · intro hx
    obtain ⟨s,hs,h⟩ := eventually_iff_exists_mem.mp hx
    let P := ⨅ g : s, (e.ker.baseChange ℚ_[2]).comap (X.ρ g)
    have le : P ≤ K.baseChange ℚ_[2] := by
      intro y hy
      rw [hk]
      filter_upwards [hs] with g hg
      rw [BC.row_eq_zero]
      exact (Submodule.mem_iInf ..).mp hy ⟨g,hg⟩
    replace le := (changeS_le_changeS dy _ _).mpr le
    rw [changeS_baseChange] at le
    apply le
    rw [show P = _ from rfl,changeS_iInf,Submodule.mem_iInf]
    intro g
    rw [changeS_comap,changeS_baseChange,Submodule.mem_comap,←BC.row_eq_zero]
    exact h _ g.2

theorem See.zero_germ (h : See 0 f) : f =ᶠ[𝓝 1] 0 := by
  obtain ⟨_,e,v,hv,hx,hz,hf⟩ := h
  obtain ⟨K,hk,hk'⟩ := orbitC hx e
  exact hf.symm.trans ((hk v).mp (hk' v hv hz))

/-- A bilinear evaluation on periods. -/
def bil (e : V →ₗ[ℚ] W →ₗ[ℚ] ℚ) (x : ℂ ⊗[ℚ] V) (y : ℂ ⊗[ℚ] W) : ℂ :=
  BC.row (lift e) (pair ℂ x y)

theorem bil_eq (e : V →ₗ[ℚ] W →ₗ[ℚ] ℚ) (x y) :
    bil e x y = aug ℂ (ext₂ ℂ e x y) := by
  rw [←lift_pair]; rfl

theorem rhoC_pair (X : Rzn V) (Y : Rzn W) (g x y) :
    (X.tensor Y).rhoC g (pair ℂ x y) = pair ℂ (X.rhoC g x) (Y.rhoC g y) := by
  induction x using induction_changeV dy <;> simp [*]
  induction y using induction_changeV dy <;> simp [*,←changeV_pair,tensor_ρ]

theorem see_bil (hx : X.Eligible) (hy : Y.Eligible)
    (e : V →ₗ[ℚ] W →ₗ[ℚ] ℚ) {v w} (hv : v ∈ X.D) (hw : w ∈ Y.D) :
    See (bil e v w) (fun g => bil e (X.rhoC g v) (Y.rhoC g w)) := by
  unfold bil
  simpa only [rhoC_pair] using see (hx.tensor hy) (lift e) (X.tensor_D_mem Y hv hw)

theorem bil_mul (a : V →ₗ[ℚ] ℚ) (b : W →ₗ[ℚ] ℚ) (x y) :
    bil ((LinearMap.lsmul ℚ ℚ).compl₁₂ a b) x y = BC.row a x * BC.row b y := by
  rw [bil_eq]
  induction x using induction_emb <;> simp [*,add_mul,mul_assoc]
  induction y using induction_emb <;> simp [*,mul_add,mul_left_comm]

theorem See.mul (h : See z f) (h' : See w f') :
    See (z * w) (fun g => f g * f' g) := by
  obtain ⟨_,a,v,hv,hx,rfl,hf⟩ := h
  obtain ⟨_,b,v',hv',hx',rfl,hf'⟩ := h'
  have s := see_bil hx hx' ((LinearMap.lsmul ℚ ℚ).compl₁₂ a b) hv hv'
  simp only [bil_mul] at s
  exact s.congr (hf.mul hf')

private theorem row_add (a b : V →ₗ[ℚ] ℚ) (x : ℂ ⊗[ℚ] V) :
    BC.row (a+b) x = BC.row a x + BC.row b x := by simp [BC.row]

theorem See.add (h : See z f) (h' : See w f') :
    See (z+w) (fun g => f g + f' g) := by
  obtain ⟨A,a,v,hv,hx,rfl,hf⟩ := h
  obtain ⟨B,b,w,hw,hy,rfl,hf'⟩ := h'
  obtain ⟨u,hu⟩ := (prodRight ℚ ℂ ℂ A.V B.V).surjective (v,w)
  have h₁ := congrArg Prod.fst hu
  have h₂ := congrArg Prod.snd hu
  simp only [BC.fst_prodRight,BC.snd_prodRight] at h₁ h₂
  subst v w
  refine ⟨(A.X.prod B.X).pack,
    a ∘ₗ LinearMap.fst .. + b ∘ₗ LinearMap.snd .., u,
    (prod_D ..).mpr ⟨hv,hw⟩,hx.prod hy,?_,?_⟩
  · rw [row_add,BC.row_comp,BC.row_comp]
  · filter_upwards [(A.X.hom_fst B.X).galC,(A.X.hom_snd B.X).galC,hf,hf']
      with g h₁ h₂ h₃ h₄
    rw [row_add,BC.row_comp,BC.row_comp,h₁,h₂,h₃,h₄]

/-- Cyclotomic character in the fixed complex embedding. -/
def cycC : GalAbs ℚ →* ℂ := dy.toMonoidHom.comp cycl₂

theorem cycC_apply (g) : cycC g = dy (cycl₂ g) := rfl

theorem cycC_ne_zero (g) : cycC g ≠ 0 := (Group.isUnit g).map cycC |>.ne_zero

theorem rhoC_twist (X : Rzn V) (m : ℤ) (g) :
    (X.twist m).rhoC g = (cycC g)^m • X.rhoC g := by
  simp [rhoC,twist_ρ,cycC_apply]

theorem rhoC_tate (m : ℤ) (g) :
    (tate m).rhoC g = (cycC g)^m • (1 : End _ _) := by
  rw [tate,rhoC_twist]
  simp [rhoC]

private theorem row_id (x : ℂ ⊗[ℚ] ℚ) :
    BC.row LinearMap.id x = aug ℂ x := by simp [BC.row]

theorem see_tate (m : ℤ) {z} (h : tpi^m * z ∈ alg) :
    See z (fun g => (cycC g)^m * z) := by
  obtain ⟨v,rfl⟩ := (aug ℂ).surjective z
  simpa [row_id,rhoC_tate] using
    see (tate_eligible m) LinearMap.id ((tate_D m).mpr h)

theorem see_tpi (m : ℤ) :
    See (tpi ^ m) (fun g => (cycC g)^(-m) * tpi^m) := by
  apply see_tate
  rw [← zpow_add₀ tpi_ne_zero]
  simp

theorem see_alg (h : z ∈ alg) : See z (fun _ => z) := by
  simpa using see_tate (z := z) 0 (by simpa)

namespace See

theorem zero : See 0 (fun _ => 0) := see_alg alg.zero_mem

theorem one : See 1 (fun _ => 1) := see_alg alg.one_mem

theorem neg (h : See z f) : See (-z) (fun g => -f g) := by
  simpa using (see_alg (alg.neg_mem alg.one_mem)).mul h

theorem sub (h : See z f) (h' : See w f') :
    See (z-w) (fun g => f g - f' g) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem pow (h : See z f) (n : ℕ) : See (z^n) (fun g => (f g)^n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa only [pow_succ] using ih.mul h

/-- Preservation of period relations: germs agree. -/
theorem unique (h : See z f) (h' : See z f') : f =ᶠ[𝓝 1] f' := by
  have hs := h.sub h'
  rw [sub_self] at hs
  filter_upwards [hs.zero_germ] with _ e
  exact sub_eq_zero.mp e

end See

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
