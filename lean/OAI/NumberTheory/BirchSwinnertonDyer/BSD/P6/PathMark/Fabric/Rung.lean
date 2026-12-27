module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Patch

/-!
# Polynomial reach and degree control
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology

namespace BSD.P6.PathMark.Fabric

variable {A B M N : Type} [CommRing A] [CommRing B] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module B N]
  {r : A →+* B}

/-- A polynomial with coefficients in the image, with a degree bound. -/
inductive Rung (f : M →ₛₗ[r] N) (t : B) (P : Submodule A M) : ℕ → N → Prop
  | void : Rung f t P 0 0
  | step {n x v} (hx : x ∈ P) (hv : Rung f t P n v) : Rung f t P (n+1) (f x + t • v)

/-- Polynomial with coefficients in the image. -/
def Reach (f : M →ₛₗ[r] N) (t : B) (P : Submodule A M) (v : N) :=
  ∃ n, Rung f t P n v

variable {f : M →ₛₗ[r] N} {t : B} {P Q : Submodule A M} {n m : ℕ} {v w : N}

namespace Rung

theorem zero : Rung f t P n 0 := by
  induction n with
  | zero => exact .void
  | succ n ih => simpa using step P.zero_mem ih

theorem of_mem {x} (hx : x ∈ P) : Rung f t P 1 (f x) := by
  simpa using step hx (void (f := f) (t := t))

theorem mono (h : Rung f t P n v) (e : n ≤ m) : Rung f t P m v := by
  induction h generalizing m with
  | void => exact .zero
  | step hx _ ih => cases m with
    | zero => omega
    | succ m => exact step hx (ih (by omega))

theorem mono_coeff (h : Rung f t P n v) (e : P ≤ Q) : Rung f t Q n v := by
  induction h with
  | void => exact .void
  | step hx _ ih => exact step (e hx) ih

theorem add (h : Rung f t P n v) (k : Rung f t P n w) : Rung f t P n (v+w) := by
  induction h generalizing w with
  | void => rwa [zero_add]
  | step hx _ ih =>
    cases k with
    | step hy k => rw [add_add_add_comm,←map_add,←smul_add]; exact step (P.add_mem hx hy) (ih k)

theorem smul (h : Rung f t P n v) (a : A) : Rung f t P n (r a • v) := by
  induction h with
  | void => rw [smul_zero]; exact .void
  | step hx _ ih =>
    rw [smul_add,←f.map_smulₛₗ,smul_comm]
    exact step (P.smul_mem a hx) ih

theorem shift (h : Rung f t P n v) : Rung f t P (n+1) (t • v) := by
  simpa using step P.zero_mem h

theorem sub (h : Rung f t P n v) (k : Rung f t P n w) : Rung f t P n (v-w) := by
  simpa [sub_eq_add_neg] using h.add (k.smul (-1))

theorem shifts (h : Rung f t P n v) (i) : Rung f t P (n+i) (t^i • v) := by
  induction i with
  | zero => simpa
  | succ i ih => rw [pow_succ',mul_smul]; exact ih.shift

theorem leading (h : Rung f t P (n+1) v) :
    ∃ x ∈ P, Rung f t P n (v - t^n • f x) := by
  induction n generalizing v with
  | zero =>
    cases h with
    | step hx k =>
      cases k
      exact ⟨_,hx,by simp; exact .void⟩
  | succ n ih =>
    cases h with
    | step hx k =>
      obtain ⟨y,hy,r⟩ := ih k
      exact ⟨y,hy,by rw [pow_succ',mul_smul, add_sub_assoc, ←smul_sub]; exact step hx r⟩

end Rung

namespace Reach

theorem zero : Reach f t P 0 := ⟨0,.void⟩

theorem of_mem {x} (hx : x ∈ P) : Reach f t P (f x) := ⟨_,.of_mem hx⟩

theorem mono (h : Reach f t P v) (e : P ≤ Q) : Reach f t Q v :=
  have ⟨_,k⟩ := h; ⟨_,k.mono_coeff e⟩

theorem add (h : Reach f t P v) (k : Reach f t P w) : Reach f t P (v+w) :=
  have ⟨_,h⟩ := h; have ⟨_,k⟩ := k
  ⟨_,(h.mono (le_max_left ..)).add (k.mono (le_max_right ..))⟩

theorem smul (h : Reach f t P v) (a : A) : Reach f t P (r a • v) :=
  have ⟨_,h⟩ := h; ⟨_,h.smul a⟩

theorem sub (h : Reach f t P v) (k : Reach f t P w) : Reach f t P (v-w) := by
  simpa [sub_eq_add_neg] using h.add (k.smul (-1))

theorem shift (h : Reach f t P v) : Reach f t P (t • v) :=
  have ⟨_,h⟩ := h; ⟨_,h.shift⟩

open Polynomial in
theorem scale (h : Reach f t P v) (p : Polynomial A) :
    Reach f t P (eval₂ r t p • v) := by
  induction p using Polynomial.induction_on with
  | C a => rw [eval₂_C]; exact h.smul a
  | add _ _ i j => rw [eval₂_add,add_smul]; exact i.add j
  | monomial _ _ i =>
    rw [pow_succ,←mul_assoc,eval₂_mul_X,mul_comm,mul_smul]
    exact i.shift

theorem span (h : Reach f t P v) : v ∈ Submodule.span B (Set.range f) := by
  obtain ⟨_,h⟩ := h
  induction h with
  | void => exact Submodule.zero_mem _
  | step _ _ ih =>
    exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_range_self _)) (Submodule.smul_mem _ _ ih)

private theorem test {S : Set N} (k : Submodule.span B S = ⊤) (p : N → Prop)
    (gen : ∀ x ∈ S, ∀ b : B, p (b • x))
    (zero : p 0) (add : ∀ x y, p x → p y → p (x+y)) : ∀ v, p v := by
  intro v
  suffices ∀ b : B, p (b • v) by simpa using this 1
  have : v ∈ Submodule.span B S := k.symm ▸ trivial
  induction this using Submodule.span_induction with
  | mem x h => exact gen x h
  | zero => simpa
  | add _ _ _ _ i j => exact fun _ ↦ by rw [smul_add]; exact add _ _ (i _) (j _)
  | smul _ _ _ i => exact fun _ ↦ by rw [←mul_smul]; exact i _

theorem of_span {S : Set N} (k : Submodule.span B S = ⊤) {e}
    (s : Function.Surjective (pairing r t e))
    (gen : ∀ x ∈ S, Reach f t P x ∧ Reach f t P (e • x)) : ∀ v, Reach f t P v := by
  refine test k _ ?_ zero (fun _ _ ↦ add)
  intro x hx b
  obtain ⟨⟨p,q⟩,rfl⟩ := s b
  rw [pairing, add_smul,mul_comm,mul_smul]
  exact ((gen x hx).1.scale p).add ((gen x hx).2.scale q)

theorem pairs (k : Submodule.span B (Set.range f) = ⊤) {e}
    (s : Function.Surjective (pairing r t e)) :
    ∀ v, ∃ x y, Reach f t ⊤ x ∧ Reach f t ⊤ y ∧ x + e • y = v := by
  apply test k
  · rintro _ ⟨x,rfl⟩ b
    obtain ⟨⟨p,q⟩,rfl⟩ := s b
    have h : Reach f t ⊤ (f x) := .of_mem trivial
    exact ⟨_,_,h.scale p,h.scale q,by rw [pairing,add_smul,mul_smul]⟩
  · exact ⟨_,_,zero,zero,by simp⟩
  · rintro _ _ ⟨x,y,h,i,rfl⟩ ⟨x',y',h',i',rfl⟩
    exact ⟨_,_,h.add h',i.add i',by rw [smul_add,add_add_add_comm]⟩

end Reach

variable [IsNoetherianRing A]

/-- Degree control from the opposite end. -/
private theorem bound (f : M →ₛₗ[r] N) (t : B) (h : P.FG) :
    ∃ n, ∀ v, Reach f t P v →
      ∀ k : ℕ, Rung f t P (k+1) (t^k • v) → Rung f t P n v := by
  have := Module.Finite.iff_fg.mpr h
  let D (n : ℕ) : Submodule A P :=
    { carrier := {x | Rung f t P n (t^n • f x.val)}
      zero_mem' := by simp; exact .zero
      add_mem' := fun hx hy ↦ by
        simp only [_root_.Set.mem_ofPred_eq,Submodule.coe_add,map_add,smul_add]
        exact Rung.add hx hy
      smul_mem' := fun a _ hx ↦ by
        simp only [_root_.Set.mem_ofPred_eq,Submodule.coe_smul_of_tower]
        rw [f.map_smulₛₗ,smul_comm]
        exact Rung.smul hx a }
  have d : Monotone D :=
    monotone_nat_of_le_succ fun n x hx ↦ show Rung _ _ _ _ _ from by
      rw [pow_succ',mul_smul]; exact Rung.shift hx
  obtain ⟨b,e⟩ : ∃ b, ∀ m, b ≤ m → D b = D m :=
    WellFoundedGT.monotone_chain_condition ⟨D,d⟩
  refine ⟨b+1,?_⟩
  rintro v ⟨n,l⟩ k k'
  induction n with
  | zero => exact l.mono (by omega)
  | succ n ih =>
    by_cases i : n ≤ b
    · exact l.mono (by omega)
    apply ih
    obtain ⟨x,hx,c⟩ := l.leading
    have r : (⟨x,hx⟩ : P) ∈ D (n+k) := by
      change Rung _ _ _ _ (_ • f x)
      have := (k'.mono (by omega : k+1 ≤ n+k)).sub (c.shifts k)
      rwa [smul_sub,sub_sub_cancel,←mul_smul,mul_comm,←pow_add] at this
    rw [←e (n+k) (by omega),e n (by omega)] at r
    exact (sub_add_cancel v _ ▸ c.add (show Rung _ _ _ _ (t^n • f x) from r))

/-- Finitely through a finite base-module. -/
private theorem factor (h : P.FG) (gen : ∀ v, Reach f t P v)
    (opp : ∀ x, ∃ k : ℕ, Rung f t P (k+1) (t^k • f x)) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module A V), Module.Finite A V ∧
      ∃ p : M →ₗ[A] V, ∀ x y, p x = p y → f x = f y := by
  obtain ⟨b,e⟩ := bound f t h
  let := Module.compHom N r
  let g : M →ₗ[A] N := {f with map_smul' := f.map_smul'}
  let T : N →ₗ[A] N :=
    ⟨⟨(t • ·),smul_add t⟩,fun a ↦ smul_comm t (r a)⟩
  have fg (n) : ∃ D : Submodule A N, D.FG ∧ ∀ v, Rung f t P n v → v ∈ D := by
    induction n with
    | zero =>
      exact ⟨⊥,Submodule.fg_bot,fun _ k ↦ by cases k; exact Submodule.zero_mem _⟩
    | succ n ih =>
      obtain ⟨_,m,l⟩ := ih
      refine ⟨_,(h.map g).sup (m.map T),?_⟩
      intro v k
      cases k with
      | step hx k =>
        exact Submodule.mem_sup.mpr ⟨_,⟨_,hx,rfl⟩,_,⟨_,l _ k,rfl⟩,rfl⟩
  obtain ⟨D,m,l⟩ := fg b
  refine ⟨D,_,_,Module.Finite.iff_fg.mpr m,g.codRestrict D (fun x ↦ ?_),
    fun x y eq ↦ congrArg Subtype.val eq⟩
  obtain ⟨k,v⟩ := opp x
  exact l _ (e _ (gen _) k v)

variable {C L : Type} [CommRing C] [AddCommGroup L] [Module C L]
  {s : A →+* C} {g : M →ₛₗ[s] L} {u : C}

/-- A pair of polynomial presentations constraining each other's degrees. -/
theorem finite_of_opposites (h : P.FG) (gen : ∀ v, Reach f t P v)
    (gen' : ∀ w, Reach g u P w)
    (opp : ∀ x, ∃ k : ℕ, Rung f t P (k+1) (t^k • f x))
    (opp' : ∀ x, ∃ k : ℕ, Rung g u P (k+1) (u^k • g x))
    (ext : ∀ x y, f x = f y → g x = g y → x = y) :
    Module.Finite A M := by
  obtain ⟨_,_,_,_,p,i⟩ := factor h gen opp
  obtain ⟨_,_,_,_,q,j⟩ := factor h gen' opp'
  exact Module.Finite.of_injective (p.prod q) fun _ _ e ↦
    ext _ _ (i _ _ (congrArg Prod.fst e)) (j _ _ (congrArg Prod.snd e))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric
