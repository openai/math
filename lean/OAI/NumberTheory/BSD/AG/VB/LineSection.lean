module
public import OAI.NumberTheory.BSD.AG.VB.Line

/-!
# Line sections API

`L.eval p`, `L.Γpull f` semilinear maps over global functions.
`L.Γmul M B` bilinear multiplication. Elementary iso API.
`L.SectionOn U s` for a set of points means regularity of the raw section
near each point.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG
open Filter Topology

variable {X Y Z : Space}

/-- Evaluation as ring hom on global functions. -/
@[implicit_reducible] def Point.eval (p : Point X) : O X →+* p.R :=
  (Val.eval p.x).comp O.toVal

theorem Point.eval_apply (p : Point X) (s : O X) : p.eval s = s.val p.x := rfl

namespace Line
variable {L M N : Line X} {p : Point X} {s t : Val X}
variable {A : Type} [CommRing A]

/-! ## Evaluations and pullback -/

def eval (L : Line X) (p : Point X) : L.Γ →ₛₗ[p.eval] p.R where
  toFun s := s.val p.x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem eval_apply (s : L.Γ) : L.eval p s = s.val p.x := rfl

theorem Γ_ext {s t : L.Γ} (h : ∀ p, L.eval p s = L.eval p t) : s = t :=
  Subtype.ext (Val.ext _ _ fun x => h ⟨_, x⟩)

def Γpull (L : Line X) (f : Hom Y X) : L.Γ →ₛₗ[f.reg] (L.pull f).Γ where
  toFun s := ⟨f.val s.val, s.isSection.pull f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem Γpull_val (f : Hom Y X) (s : L.Γ) :
    (L.Γpull f s).val = f.val s.val := rfl

@[simp] theorem eval_Γpull (f : Hom Y X) (s : L.Γ) (q : Point Y) :
    (L.pull f).eval q (L.Γpull f s) = L.eval (f.point q) s := rfl

theorem Γpull_comp (f : Hom Y X) (g : Hom Z Y) (s : L.Γ) :
    L.Γpull (f.comp g) s = (L.pull f).Γpull g (L.Γpull f s) := rfl

def ΓpullOver (L : Line X) [Over A X] [Over A Y] {f : Hom Y X} (hf : f.IsOver A) :
    L.Γ →ₗ[A] (L.pull f).Γ where
  toFun := L.Γpull f
  map_add' _ _ := rfl
  map_smul' a s := by
    simpa only [hf a] using! (L.Γpull f).map_smulₛₗ (algebraMap A (O X) a) s

@[simp] theorem ΓpullOver_apply [Over A X] [Over A Y] {f : Hom Y X} (hf : f.IsOver A)
    (s : L.Γ) : L.ΓpullOver hf s = L.Γpull f s := rfl

/-! ## Zero line -/

def zeroΓ (X : Space) : (0 : Line X).Γ ≃ₗ[O X] O X where
  toFun s := ⟨s.val, zero_section_iff.mp s.isSection⟩
  invFun t := ⟨t.val, zero_section_iff.mpr t.reg⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem zeroΓ_val (s : (0 : Line X).Γ) : (zeroΓ X s).val = s.val := rfl
@[simp] theorem zeroΓ_symm_val (t : O X) : ((zeroΓ X).symm t).val = t.val := rfl

/-! ## Multiplication -/

section
variable (B : Type*) [CommRing B] [Algebra B (O X)] [Algebra B (Val X)]
    [IsScalarTower B (O X) (Val X)]

/-- Multiplication of sections, over `O X` or any `Over` base. -/
def ΓmulEq (h : L + M = N) : L.Γ →ₗ[B] M.Γ →ₗ[B] N.Γ :=
  LinearMap.mk₂ B (fun s t => ⟨s.val * t.val, show N.Section _ from h ▸ s.isSection.mul t.isSection⟩)
    (fun _ _ _ => Subtype.ext (add_mul ..))
    (fun a s t => Subtype.ext (smul_mul_assoc a s.val t.val))
    (fun _ _ _ => Subtype.ext (mul_add ..))
    (fun a s t => Subtype.ext (mul_smul_comm a s.val t.val))

@[simp] theorem ΓmulEq_val (h : L + M = N) (s : L.Γ) (t : M.Γ) :
    (ΓmulEq B h s t).val = s.val * t.val := rfl

variable (L M)

def Γmul : L.Γ →ₗ[B] M.Γ →ₗ[B] (L + M).Γ := ΓmulEq B rfl

@[simp] theorem Γmul_val (s : L.Γ) (t : M.Γ) :
    (L.Γmul M B s t).val = s.val * t.val := rfl

@[simp] theorem eval_Γmul (s : L.Γ) (t : M.Γ) :
    (L + M).eval p (L.Γmul M B s t) = L.eval p s * M.eval p t := rfl
end

/-! ## Isomorphisms -/

namespace Iso
variable {L' M' : Line X}

/-- Same regular sections with no multiplier. -/
def ofOne (h : (M - L).Section 1) : L.Iso M := ⟨1, h⟩

def ofEq (h : L = M) : L.Iso M := ofOne (by rw [h, sub_self]; exact Section.one)

@[simp] theorem ofEq_val (h : L = M) : (ofEq h).val = 1 := rfl

/-- Adjust source and target without changing multiplier. -/
def copy (e : L.Iso M) (h : M - L = M' - L') : L'.Iso M' :=
  ⟨e.unit, by rw [← h]; exact e.isSection'⟩

@[simp] theorem copy_val (e : L.Iso M) (h : M - L = M' - L') : (e.copy h).val = e.val := rfl

def add (e : L.Iso M) (d : L'.Iso M') : (L + L').Iso (M + M') :=
  ⟨e.unit * d.unit, by
    rw [add_sub_add_comm]; exact e.isSection'.mul d.isSection'⟩

@[simp] theorem add_val (e : L.Iso M) (d : L'.Iso M') :
    (e.add d).val = e.val * d.val := rfl

def neg (e : L.Iso M) : (-L).Iso (-M) :=
  e.symm.copy (by rw [neg_sub_neg])

theorem neg_val (e : L.Iso M) : e.neg.val = e.symm.val := rfl

def sub (e : L.Iso M) (d : L'.Iso M') : (L - L').Iso (M - M') :=
  e.add d.neg

theorem sub_val (e : L.Iso M) (d : L'.Iso M') :
    (e.sub d).val = e.val * d.symm.val := rfl

def nsmul (e : L.Iso M) (n : ℕ) : (n • L).Iso (n • M) :=
  ⟨e.unit ^ n, by
    rw [← smul_sub, Units.val_pow_eq_pow_val]
    exact e.isSection'.pow n⟩

@[simp] theorem nsmul_val (e : L.Iso M) (n : ℕ) :
    (e.nsmul n).val = e.val ^ n := Units.val_pow_eq_pow_val ..

def zsmul (e : L.Iso M) (n : ℤ) : (n • L).Iso (n • M) :=
  ⟨e.unit ^ n, by
    rw [← smul_sub]
    cases n with
    | ofNat n =>
      simpa only [Int.ofNat_eq_natCast, natCast_zsmul, zpow_natCast, Units.val_pow_eq_pow_val]
        using e.isSection'.pow n
    | negSucc n =>
      rw [negSucc_zsmul, zpow_negSucc]
      exact Section.inv_unit (by rw [Units.val_pow_eq_pow_val]; exact e.isSection'.pow _)⟩

theorem regAt (e : L.Iso M) (h : L.RegAt p s) : M.RegAt p (e.val * s) := by
  simpa only [sub_add_cancel] using (e.isSection p).mul h

@[simp] theorem regAt_iff (e : L.Iso M) : M.RegAt p (e.val * s) ↔ L.RegAt p s :=
  ⟨fun h => by simpa [← mul_assoc] using e.symm.regAt h, e.regAt⟩

@[simp] theorem section_iff (e : L.Iso M) : M.Section (e.val * s) ↔ L.Section s :=
  forall_congr' fun _ => e.regAt_iff

/-- Transport of global sections. -/
def Γ (e : L.Iso M) : L.Γ ≃ₗ[O X] M.Γ where
  toFun s := ⟨e.val * s.val, e.transport s.isSection⟩
  invFun s := ⟨e.symm.val * s.val, e.symm.transport s.isSection⟩
  left_inv s := Subtype.ext (by simp [← mul_assoc])
  right_inv s := Subtype.ext (by simp [← mul_assoc])
  map_add' _ _ := Subtype.ext (mul_add ..)
  map_smul' a s := Subtype.ext (mul_smul_comm a e.val s.val)

@[simp] theorem Γ_val (e : L.Iso M) (s : L.Γ) : (e.Γ s).val = e.val * s.val := rfl

theorem symm_Γ (e : L.Iso M) : e.symm.Γ = e.Γ.symm := rfl

@[simp] theorem eval_Γ (e : L.Iso M) (s : L.Γ) :
    M.eval p (e.Γ s) = e.val p.x * L.eval p s := rfl

theorem Γpull_Γ (e : L.Iso M) (s : L.Γ) (f : Hom Y X) :
    M.Γpull f (e.Γ s) = (e.pull f).Γ (L.Γpull f s) := rfl

theorem trans_Γ (e : L.Iso M) (d : M.Iso N) :
    (e.trans d).Γ = e.Γ.trans d.Γ :=
  LinearEquiv.ext fun _ => Subtype.ext (mul_assoc ..)

end Iso

/-! ## Finite sums and products -/

variable {ι : Type*}

theorem RegAt.sum {I : Finset ι} {a : ι → Val X} (h : ∀ i ∈ I, L.RegAt p (a i)) :
    L.RegAt p (∑ i ∈ I, a i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem Section.sum {I : Finset ι} {a : ι → Val X} (h : ∀ i ∈ I, L.Section (a i)) :
    L.Section (∑ i ∈ I, a i) :=
  fun p => RegAt.sum (fun i hi => h i hi p)

theorem RegAt.prod {I : Finset ι} {a : ι → Val X} {L : ι → Line X}
    (h : ∀ i ∈ I, (L i).RegAt p (a i)) :
    (∑ i ∈ I, L i).RegAt p (∏ i ∈ I, a i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty]; exact one
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

theorem Section.prod {I : Finset ι} {a : ι → Val X} {L : ι → Line X}
    (h : ∀ i ∈ I, (L i).Section (a i)) :
    (∑ i ∈ I, L i).Section (∏ i ∈ I, a i) :=
  fun p => RegAt.prod (fun i hi => h i hi p)

section
variable {L M : ι → Line X} (I : Finset ι) (e : ∀ i, (L i).Iso (M i))

def Iso.sum : (∑ i ∈ I, L i).Iso (∑ i ∈ I, M i) :=
  ⟨∏ i ∈ I, (e i).unit, by
    rw [← Finset.sum_sub_distrib, Units.coe_prod]
    exact Section.prod fun i _ => (e i).isSection'⟩

@[simp] theorem Iso.sum_val : (Iso.sum I e).val = ∏ i ∈ I, (e i).val := Units.coe_prod ..

theorem sum_pull (f : Hom Y X) :
    (∑ i ∈ I, L i).pull f = ∑ i ∈ I, (L i).pull f := map_sum (pullHom f) ..
end

/-! ## Sections locally -/

def SectionOn (L : Line X) (U : Set (Point X)) (s : Val X) : Prop :=
  ∀ p ∈ U, L.RegAt p s

variable {U V : Set (Point X)}

theorem Section.sectionOn (h : L.Section s) (U) : L.SectionOn U s := fun p _ => h p

@[simp] theorem sectionOn_univ : L.SectionOn Set.univ s ↔ L.Section s :=
  ⟨fun h p => h p trivial, fun h => h.sectionOn _⟩

theorem SectionOn.mono (h : L.SectionOn U s) (hv : V ⊆ U) : L.SectionOn V s :=
  fun p hp => h p (hv hp)

theorem SectionOn.congr (h : L.SectionOn U s) (hu : IsOpen U)
    (he : ∀ p ∈ U, s p.x = t p.x) : L.SectionOn U t :=
  fun p hp => (h p hp).congr (mem_of_superset (hu.mem_nhds hp) (fun _ => he _))

theorem SectionOn.add (h : L.SectionOn U s) (k : L.SectionOn U t) :
    L.SectionOn U (s + t) :=
  fun _ hp => (h _ hp).add (k _ hp)

theorem SectionOn.mul (h : L.SectionOn U s) (k : M.SectionOn U t) :
    (L + M).SectionOn U (s * t) :=
  fun _ hp => (h _ hp).mul (k _ hp)

theorem SectionOn.pull (h : L.SectionOn U s) (f : Hom Y X) :
    (L.pull f).SectionOn (f.point ⁻¹' U) (f.val s) :=
  fun _ hp => (h _ hp).pull

theorem SectionOn.restrict {U : Open X} (h : L.SectionOn U s) :
    (L.pull U.incl).Section (U.incl.val s) :=
  fun p => (h _ p.x.property).pull

theorem regAt_iff : L.RegAt p s ↔ ∃ U : Open X, p ∈ U ∧ L.SectionOn U s := by
  constructor
  · intro h
    obtain ⟨V, hv, ho, hp⟩ := mem_nhds_iff.mp h.eventually
    exact ⟨⟨V, ho⟩, hp, fun _ hq => hv hq⟩
  · rintro ⟨_, hp, h⟩
    exact h p hp

theorem SectionOn.isOpen_unit (h : L.SectionOn U s) (hu : IsOpen U) :
    IsOpen {p | p ∈ U ∧ IsUnit (s p.x)} := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨hp, hs⟩
  exact (show ∀ᶠ q in 𝓝 p, q ∈ U from hu.mem_nhds hp).and ((h p hp).eventually_unit hs)

end Line
end OAI.NumberTheory.BSD.AG
