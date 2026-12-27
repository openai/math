module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Finiteness.Finsupp
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath

variable {X : Type} [TopologicalSpace X] {a b : X}

open Path.Homotopic.Quotient

section
variable {M : Type*} [AddCommGroup M]

theorem Order.add {f g : Arc a b → M} {n} (hf : Order n f) (hg : Order n g) :
    Order n (fun p => f p + g p) := by
  induction n generalizing f g with
  | zero => simp only [order_zero] at *; simp [hf, hg]
  | succ n ih =>
    rw [order_succ] at hf hg ⊢
    intro x
    simpa only [add_sub_add_comm] using ih (hf x) (hg x)

theorem Order.neg {f : Arc a b → M} {n} (hf : Order n f) :
    Order n (fun p => -f p) := hf.post (AddEquiv.neg M)

theorem Order.zero (n : ℕ) : Order n (fun _ : Arc a b => (0:M)) :=
  (order_zero.mpr fun _ => rfl).mono (Nat.zero_le n)

theorem Order.smul (g : Loop a) {f : Arc a b → M} {n} (hf : Order n f) :
    Order n (fun p => f (g • p)) :=
  hf.pullback _ fun x =>
    ⟨(Loop.arc g).trans (x.trans (Loop.arc g).symm), fun p => by simp [smul_def, trans_assoc]⟩

theorem order_succ_of_generators {f : Arc a b → M} {n} {ι : Type*} (g : ι → Loop a)
    (hg : Subgroup.closure (Set.range g) = ⊤)
    (h : ∀ i, Order n (fun p => f (g i • p) - f p)) :
    Order (n+1) f := by
  rw [order_succ]
  intro x
  obtain ⟨x,rfl⟩ := Loop.arc.surjective x
  change Order n (fun p => f (x • p) - f p)
  have hx : x ∈ Subgroup.closure (Set.range g) := hg ▸ Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact h i
  | one => simpa using Order.zero n
  | mul x y _ _ hx hy => simpa [mul_smul] using (hx.smul y).add hy
  | inv x _ hx => simpa using (hx.smul x⁻¹).neg

/-- Discrete integration along free generators. -/
private theorem integrate {ι : Type*} (e : FreeGroup ι ≃* Loop a) (p₀ : Arc a b) (x : M)
    (f : ι → Arc a b → M) :
    ∃ h : Arc a b → M, h p₀ = x ∧ ∀ i p, h (e (.of i) • p) - h p = f i p := by
  let S := Arc a b × M
  let gen (i : ι) : Equiv.Perm S :=
    { toFun := fun s => let p := s.1; let y := s.2; (e (.of i) • p, y + f i p)
      invFun := fun s => let p := s.1; let y := s.2; ((e (.of i))⁻¹ • p, y - f i ((e (.of i))⁻¹ • p))
      left_inv := by rintro ⟨_,_⟩; simp
      right_inv := by rintro ⟨_,_⟩; simp }
  let act := FreeGroup.lift gen
  have base (g) (s) : (act g s).1 = e g • s.1 := by
    induction g using FreeGroup.induction_on generalizing s with
    | one => simp
    | of i => simp [act, gen]
    | inv_of i _ => simp [act, gen]
    | mul g k hg hk => simp [mul_smul, hg, hk]
  let c (p : Arc a b) := e.symm (Loop.arc.symm (p.trans p₀.symm))
  refine ⟨fun p => (act (c p) (p₀,x)).2, ?_, fun i p => ?_⟩
  · dsimp only; rw [show c p₀ = 1 by simp [c, ← Loop.arc_one]]; simp
  · dsimp only; rw [show c (e (.of i) • p) = .of i * c p by
      apply e.injective; apply Loop.arc.injective; simp [c, smul_def, trans_assoc]]
    rw [map_mul, Equiv.Perm.mul_apply, show act (.of i) = gen i by simp [act]]
    have hb : (act (c p) (p₀,x)).1 = p := by simp [base,c,smul_def,trans_assoc]
    simp [gen,hb]

end

variable (R : Type*) [CommRing R]

def augZeroEquiv (p : Arc a b) : P R 0 a b ≃ₗ[R] R :=
  _root_.LinearEquiv.ofLinearMap aug (LinearMap.toSpanSingleton R _ (cls R 0 p))
    (by ext; simp)
    (by
      ext q; simp
      obtain ⟨g,rfl⟩ := transitive p q
      exact (sub_eq_zero.mp
        (order_zero.mp ((order_succ 0).mp (order_cls R (a:=a) (b:=b) 0) (Loop.arc g)) p)).symm)

variable (d : ℕ)

/-- Multiplication by a loop difference raises degree. -/
def step (g : Loop a) : P R d a b →ₗ[R] P R (d+1) a b :=
  lift R d (fun p => cls R (d+1) (g • p) - cls R (d+1) p)
    ((order_succ _).mp (order_cls R _) _)

@[simp]
theorem step_cls (g : Loop a) (p : Arc a b) :
    step R d g (cls R d p) = cls R (d+1) (g • p) - cls R (d+1) p := lift_cls ..

variable {ι : Type*}

/-- Assemble augmentation + differences. -/
def stepFamily (p : Arc a b) (g : ι → Loop a) :
    R × (ι →₀ P R d a b) →ₗ[R] P R (d+1) a b :=
  (LinearMap.toSpanSingleton R _ (cls R _ p)).coprod
    (Finsupp.lsum R (fun i => step R d (g i)))

theorem stepFamily_surjective (p : Arc a b) (g : ι → Loop a)
    (hg : Subgroup.closure (Set.range g) = ⊤) :
    Function.Surjective (stepFamily R d p g) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← span_cls]
  set S := LinearMap.range (stepFamily R d p g)
  have h : Order 1 (fun q => S.mkQ (cls R (d+1) q)) := by
    apply order_succ_of_generators g hg; intro i
    rw [order_zero]; intro q; rw [← map_sub]
    apply (Submodule.Quotient.mk_eq_zero S).2
    exact ⟨(0,Finsupp.single i (cls R d q)), by simp [stepFamily]⟩
  apply Submodule.span_le.mpr; rintro _ ⟨q,rfl⟩
  obtain ⟨k,rfl⟩ := transitive p q
  apply (Submodule.Quotient.mk_eq_zero S).1
  rw [smul_def]
  refine (sub_eq_zero.mp (order_zero.mp ((order_succ 0).mp h (Loop.arc k)) p)).trans ?_
  exact (Submodule.Quotient.mk_eq_zero S).2 ⟨(1,0), by simp [stepFamily]⟩

theorem freeGen (e : FreeGroup ι ≃* Loop a) :
    Subgroup.closure (Set.range fun i => e (.of i)) = ⊤ := by
  apply top_unique; rintro x -
  obtain ⟨x,rfl⟩ := e.surjective x
  induction x using FreeGroup.induction_on with
  | one => simp
  | of i => exact Subgroup.subset_closure ⟨i,rfl⟩
  | inv_of i hi => simpa
  | mul x y hx hy => rw [map_mul]; exact mul_mem hx hy

theorem stepFamily_bijective (p : Arc a b) (e : FreeGroup ι ≃* Loop a) :
    Function.Bijective (stepFamily R d p fun i => e (.of i)) := by
  refine ⟨?_, stepFamily_surjective R d p _ (freeGen e)⟩
  let j (i : ι) : P R d a b →ₗ[R] R × (ι →₀ P R d a b) :=
    (LinearMap.inr _ _ _).comp (Finsupp.lsingle i)
  obtain ⟨h,hp,hq⟩ := integrate e p (1,0) fun i q => j i (cls R d q)
  have hh : Order (d+1+1) h := by
    apply order_succ_of_generators _ (freeGen e); intro i
    simp only [hq]
    exact (order_cls R d).post _
  have hinv : (lift R (d+1) h hh).comp (stepFamily R d p fun i => e (.of i)) =
      LinearMap.id := by
    ext <;> simp [stepFamily, hp, hq, j]
  exact Function.LeftInverse.injective (g:=lift R (d+1) h hh) (LinearMap.congr_fun hinv)

instance instSubsingleton [IsEmpty (Arc a b)] : Subsingleton (P R d a b) :=
  Subsingleton.intro fun x y => by
    have h (x : P R d a b) : x = 0 := by
      induction x with
      | cls => exact isEmptyElim ‹Arc a b›
      | _ => simp_all
    rw [h x,h y]

theorem isFree (b : X) (e : FreeGroup ι ≃* Loop a) : Module.Free R (P R d a b) := by
  cases isEmpty_or_nonempty (Arc a b) with
  | inl _ => infer_instance
  | inr h =>
    obtain ⟨p⟩ := h
    induction d with
    | zero => exact Module.Free.of_equiv (augZeroEquiv R p).symm
    | succ d ih =>
      exact Module.Free.of_equiv (.ofBijective _ (stepFamily_bijective R d p e))

instance isFinite [h : Group.FG (Loop a)] : Module.Finite R (P R d a b) := by
  cases isEmpty_or_nonempty (Arc a b) with
  | inl _ => infer_instance
  | inr hab =>
    obtain ⟨p⟩ := hab
    obtain ⟨S,hg,hfin⟩ := Group.fg_iff.mp h
    let : Finite S := hfin
    induction d with
    | zero => exact Module.Finite.equiv (augZeroEquiv R p).symm
    | succ d ih =>
      exact Module.Finite.of_surjective _ (stepFamily_surjective R d p ((↑) : S → Loop a)
        (by simpa))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath
