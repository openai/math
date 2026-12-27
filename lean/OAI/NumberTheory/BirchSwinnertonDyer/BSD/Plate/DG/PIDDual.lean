module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.PID
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Dual

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG

/-!
## Duality

* Dual preserves homotopy equivalence; for free ℤ complexes preserves QI.
* Evaluation `evalH` on cohomology. Surjective if boundaries projective;
  bijective if also cohomology projective (e.g. field).
* Dual of a Cone is a Fiber.
* Acyclicity detector.
-/

section

variable {A B : DG}
variable (R : Type) {K : Type} (M : Type) [CommRing R] [CommRing K] [AddCommGroup M]
variable [Module K A] [Module K B] [A.Linear K] [B.Linear K] [Module K M]
variable [Module R M] [SMulCommClass K R M]

namespace Hom

theorem Homotopic.dualMapOver {f g : A.Hom B} (h : Homotopic K f g)
    (hf : f.Linear K) (hg : g.Linear K) :
    Homotopic R (f.dualMapOver M hf) (g.dualMapOver M hg) := by
  obtain ⟨s,ds,e⟩ := h
  let t := dualOver.pre M s ds
  refine ⟨{ t with map_smul' := fun _ _ => rfl }, dualOver.pre_ofDeg s ds,
    fun φ => dualOver.ext fun x => ?_⟩
  change φ (s (A.d x)) + φ (B.d (s x)) = φ (f x) - φ (g x)
  rw [add_comm, ← map_add, e, map_sub]

theorem HE.dualMapOver {f : A.Hom B} (h : HE K f) :
    HE R (f.dualMapOver M h.linear) := by
  obtain ⟨hf,g,hg,l,r⟩ := h
  exact ⟨dualMapOver_linear _ _, g.dualMapOver M hg, dualMapOver_linear _ _,
    r.dualMapOver R M (hf.comp hg) (id_linear _ _),
    l.dualMapOver R M (hg.comp hf) (id_linear _ _)⟩

theorem Homotopic.dualMap {f g : A.Hom B} (h : Homotopic ℤ f g) :
    Homotopic R (f.dualMap M) (g.dualMap M) :=
  h.dualMapOver R M f.linear_int g.linear_int

theorem HE.dualMap {f : A.Hom B} (h : HE ℤ f) : HE R (f.dualMap M) :=
  h.dualMapOver R M

theorem QI.dualMap [Module.Free ℤ A] [Module.Free ℤ B]
    {f : A.Hom B} (h : f.QI) : (f.dualMap M).QI :=
  ((h.he ℤ f.linear_int).dualMap ℤ M).qi

variable {M}

theorem dual_exists_desc {i} (f : A.Hom B i) (hf : f.Linear K)
    (surj : Function.Surjective f) (φ : A.dualOver K M)
    (h : ∀ x, f x = 0 → φ x = 0) :
    ∃ ψ : B.dualOver K M, ∀ x, ψ (f x) = φ x := by
  have e x y (e : f x = f y) : φ x = φ y := by
    rw [← sub_eq_zero, ← map_sub]
    exact h _ (by simp [e])
  choose s hs using surj
  let l : B →ₗ[K] M := {
    toFun := φ ∘ s
    map_add' := fun x y => by simp [← map_add]; apply e; simp [hs]
    map_smul' := fun x y => by simp [← map_smul]; apply e; simp [hf.map_smul,hs]
  }
  have t x : l (f x) = φ x := e _ _ (hs _)
  refine ⟨dualOver.mk l ?_, t⟩
  obtain ⟨u,hu⟩ := dualOver.degFinite φ
  refine ⟨u.image (·+i), fun j hj y hy => ?_⟩
  obtain ⟨x,hx,rfl⟩ := f.lift_deg hy ⟨s y,hs y⟩
  rw [t]
  exact hu _ (fun hj' => hj (Finset.mem_image.mpr ⟨_,hj',sub_add_cancel ..⟩)) _ hx

variable (M)

theorem dual_injective {i} (f : A.Hom B i) (hf : f.Linear K)
    (surj : Function.Surjective f) : Function.Injective (f.dualMapOver M hf) :=
  fun _ _ h => dualOver.ext fun y => by
    obtain ⟨x,rfl⟩ := surj y
    exact DFunLike.congr_fun h x

end Hom

variable (A K)

theorem exists_evalH :
    ∃ f : (A.dualOver K M).H.Hom (A.H.dualOver K M),
      ∀ φ hφ x hx, f ((A.dualOver K M).cl φ hφ) (A.cl x hx) = φ x := by
  let a := A.cycles.ι.dualMapOver M (A.cycles.ι_linear K)
  let b := A.classMap.dualMapOver M (A.classMap_linear K)
  have bi : Function.Injective b := A.classMap.dual_injective M _ A.surjective_classMap
  let c := a.comp (A.dualOver K M).cycles.ι
  have l φ : ∃ ψ, b ψ = c φ := by
    obtain ⟨ψ,e⟩ := A.classMap.dual_exists_desc (A.classMap_linear K)
      A.surjective_classMap (c φ) (fun x hx => by
        obtain ⟨y,ey⟩ := (classMap_eq_zero _).mp hx
        change φ.val x = _
        rw [← ey]
        exact (cycle_coe φ).dual_d y)
    exact ⟨ψ,dualOver.ext e⟩
  refine ⟨Hom.desc _ (b.lift c bi l) (surjective_classMap _) ?_, ?_⟩
  · intro φ hφ
    obtain ⟨ψ,e⟩ := (classMap_eq_zero _).mp hφ
    apply bi
    rw [Hom.apply_lift, map_zero]
    ext x
    change φ.val x = 0
    rw [← e, dualOver.d_apply, (cycle_coe x).eq, map_zero]
  · intro φ hφ x hx
    rw [cl, Hom.desc_apply]
    exact DFunLike.congr_fun (b.apply_lift c bi l ⟨φ,hφ⟩) ⟨x,hx⟩

/-- Canonical evaluation on cohomology. -/
def evalH : (A.dualOver K M).H.Hom (A.H.dualOver K M) :=
  (A.exists_evalH K M).choose

variable {A K M}

@[simp] theorem evalH_cl (φ hφ x hx) :
    A.evalH K M ((A.dualOver K M).cl φ hφ) (A.cl x hx) = φ x :=
  (A.exists_evalH K M).choose_spec ..

theorem Hom.evalH_dualMapOver {i} (f : A.Hom B i) (hf : f.Linear K) (φ x) :
    A.evalH K M ((f.dualMapOver M hf).H φ) x = B.evalH K M φ (f.H x) := by
  obtain ⟨_,_,rfl⟩ := A.exists_cl x
  obtain ⟨_,_,rfl⟩ := (B.dualOver K M).exists_cl φ
  simp

theorem evalH_dualCoeffOver {N : Type} [AddCommGroup N] [Module K N]
    (g : M →ₗ[K] N) (φ x) :
    A.evalH K N ((A.dualCoeffOver g).H φ) x = g (A.evalH K M φ x) := by
  obtain ⟨_,_,rfl⟩ := A.exists_cl x
  obtain ⟨_,_,rfl⟩ := (A.dualOver K M).exists_cl φ
  simp

variable (A K M)

theorem evalH_linear : (A.evalH K M).Linear R := by
  intro r φ
  ext x
  obtain ⟨_,_,rfl⟩ := A.exists_cl x
  obtain ⟨φ,hφ,rfl⟩ := (A.dualOver K M).exists_cl φ
  rw [← cl_smul]
  simp

variable [Module.Projective K A.boundaries.dg]

theorem surjective_evalH : Function.Surjective (A.evalH K M) := by
  obtain ⟨f,hf,_,e⟩ := A.exists_formality K
  intro φ
  have hφ : (A.H.dualOver K M).Cycle φ := by simp [dualOver.cycle_iff]
  refine ⟨(A.dualOver K M).cl _ ((f.dualMapOver M hf).cycle hφ), ?_⟩
  ext x
  obtain ⟨_,hx,rfl⟩ := A.exists_cl x
  rw [evalH_cl, Hom.dualMapOver_apply, e _ hx]

variable [Module.Projective K A.H]

theorem exists_boundary_retraction :
    ∃ t : A →ₗ[K] A.boundaries.dg, A.Graded A.boundaries.dg t ∧
      ∀ x : A.boundaries.dg, t x = x := by
  obtain ⟨s,ds,es⟩ := A.exists_cycle_retraction K
  obtain ⟨p,dp,ep⟩ := A.classMap.linear_section (A.classMap_linear K) A.surjective_classMap
  let g := s - p.comp ((A.classMap_linear K).map.comp s)
  let t := (A.cycles.ι_linear K).map.comp g
  have bd x : A.Boundary (t x) := (classMap_eq_zero (g x)).mp (by simp [g,ep])
  refine ⟨t.codRestrict (A.boundaries.toSubmodule K) bd, ?_, ?_⟩
  · intro i x hx
    exact Subtype.ext (A.cycles.ι.graded ((ds hx).sub
      (ofDeg_zero.mp dp (A.classMap.graded (ds hx))))).eq
  · intro x
    let y : A.cycles.dg := ⟨x, boundaries_le_cycles x.prop⟩
    have : A.classMap y = 0 := (classMap_eq_zero y).mpr x.prop
    apply Subtype.ext
    change t y = y
    simp [t,g,es,this]

theorem bijective_evalH : Function.Bijective (A.evalH K M) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr (fun φ hφ => ?_), A.surjective_evalH K M⟩
  obtain ⟨φ,h,rfl⟩ := (A.dualOver K M).exists_cl φ
  obtain ⟨ψ,e⟩ := A.toBd.dual_exists_desc (A.toBd_linear K)
    A.surjective_toBd φ fun x hx => by
      rw [← evalH_cl φ h x (congrArg Subtype.val hx), hφ]
      rfl
  obtain ⟨t,dt,et⟩ := A.exists_boundary_retraction K
  rw [cl_eq_zero]
  refine ⟨dualOver.pre M t (ofDeg_zero.mpr dt) ψ, dualOver.ext fun x => ?_⟩
  change ψ (t (A.toBd x)) = _
  rw [et,e]

end

namespace Hom

variable {A B : DG} {K : Type} [CommRing K]
variable (f : A.Hom B) (M : Type) [AddCommGroup M]
variable [Module K A] [Module K B] [A.Linear K] [B.Linear K] [Module K M]

section
variable [f.Cone.Linear K] (hf : f.Linear K)

def toDualConeOver :
    (f.dualMapOver M hf).Fiber.Hom (f.Cone.dualOver K M) := by
  let a := f.coneFst.dualMapOver M (f.coneFst_linear K)
  let s : f.Cone →ₗ[K] B := LinearMap.snd K A B
  have sd : f.Cone.Graded B s := fun _ _ h => ((Cone.deg_iff f).mp h).2
  let b := dualOver.pre M s (ofDeg_zero.mpr sd)
  exact Hom.mkZero {
    toFun := fun φ => a φ.2 + b φ.1
    map_zero' := by simp
    map_add' := by intros; simp; rw [add_add_add_comm]
  } (Graded.of_part fun i φ => dualOver.ext fun x => by
    change φ.2 ((f.Cone.part _ x).1) + φ.1 ((f.Cone.part _ x).2) =
      φ.2 (A.part (-(i-1)) x.1) + φ.1 (B.part _ x.2)
    simp [show -(i-1) = -i+1 by omega]) (fun φ => dualOver.ext fun x => by
      change φ.2 ((f.Cone.d x).1) + φ.1 ((f.Cone.d x).2) =
        φ.1 (f x.1) - φ.2 (A.d x.1) + φ.1 (B.d x.2)
      simp
      abel)

@[simp] theorem toDualConeOver_apply (φ x) :
    f.toDualConeOver M hf φ x = φ.2 x.1 + φ.1 x.2 := rfl

theorem toDualConeOver_linear (R : Type) [CommRing R] [Module R M] [SMulCommClass K R M] :
    (f.toDualConeOver M hf).Linear R := by
  intro r φ
  ext x
  simp [smul_add]

theorem toDualConeOver_bijective : Function.Bijective (f.toDualConeOver M hf) := by
  constructor
  · intro φ ψ h
    have e (a b) : φ.2 a + φ.1 b = ψ.2 a + ψ.1 b := DFunLike.congr_fun h (a,b)
    ext x
    · simpa using e 0 x
    · simpa using e x 0
  · intro φ
    let s : A →ₗ[K] f.Cone := LinearMap.inl K A B
    have ds : A.OfDeg f.Cone (-1) s := fun _ _ hx => (Cone.deg_iff f).mpr
      ⟨hx.cast (by omega), deg_zero ..⟩
    refine ⟨(f.coneIn.dualMapOver M (f.coneIn_linear K) φ, dualOver.pre M s ds φ),
      dualOver.ext fun x => ?_⟩
    change φ (x.1,0) + φ (0,x.2) = _
    rw [← map_add]
    exact congrArg φ (by ext <;> simp)
end

def toDualCone : (f.dualMap M).Fiber.Hom (f.Cone.dual M) :=
  f.toDualConeOver M f.linear_int

@[simp] theorem toDualCone_apply (φ x) :
    f.toDualCone M φ x = φ.2 x.1 + φ.1 x.2 := rfl

theorem toDualCone_bijective : Function.Bijective (f.toDualCone M) :=
  f.toDualConeOver_bijective M _

theorem toDualCone_linear (R : Type) [CommRing R] [Module R M] :
    (f.toDualCone M).Linear R :=
  f.toDualConeOver_linear M _ R

end Hom

/-- Graded duals jointly detect acyclicity. -/
theorem acyclic_of_dualOver (A : DG) (K : Type) [CommRing K] [Module K A] [A.Linear K]
    (h : ∀ (M : Type) [AddCommGroup M] [Module K M], (A.dualOver K M).Acyclic) :
    A.Acyclic := by
  let p := A.boundaries.mkQ
  have dp (x) : p (A.d x) = 0 := by simp [p]
  suffices ∀ x, A.Cycle x → p x = 0 by simpa [Acyclic, p]
  intro x hx
  refine part_ext (fun i => ?_)
  let φ := dualOver.cut (-i) (A.boundaries.mkQ_linear K).map
  have cyc : (A.dualOver K _).Cycle φ := (dualOver.cycle_iff φ).mpr fun y =>
    show p (A.part _ (A.d y)) = 0 by rw [part_d, dp]
  obtain ⟨ψ,e⟩ := h _ cyc
  have : φ x = 0 := by rw [← e, dualOver.d_apply, hx.eq, map_zero]
  simpa [φ,p] using this

theorem acyclic_of_dual (A : DG)
    (h : ∀ (M : Type) [AddCommGroup M], (A.dual M).Acyclic) : A.Acyclic := by
  refine acyclic_of_dualOver A ℤ fun M _ m => ?_
  rw [Subsingleton.elim m (AddCommGroup.toIntModule M)]
  exact h M

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG
