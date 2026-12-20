module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LeadingCoefficient.ScoreFiber
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LeadingCoefficient.DetSquare
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Square

/-!
# Computing scores via finite squares
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Index

open Function OAI.NumberTheory.Transcendence Cx Syn

universe u v

variable (p : ℕ) [Fact p.Prime]

private lemma len_H (X : Cx) {i j k : ℤ} [Finite (X.E j)]
    (h : i+1=j) (g : j+1=k) :
    len p (X.H j) = len p (X.E j) - len p (X.d h).range - len p (X.d g).range := by
  subst k
  rw [len_ker_add_range p (X.d rfl)]
  let ι := AddSubgroup.inclusion (show (X.d h).range ≤ X.cycles j from by
    rintro _ ⟨x,rfl⟩; exact cycle_d ..)
  have ex : Exact ι (X.cyclesCl j) := by
    intro x
    rw [cyclesCl_apply, cl_eq_zero x.property, bdry_iff h]
    constructor
    · exact fun hx => ⟨⟨x.1,hx⟩,rfl⟩
    · rintro ⟨y,rfl⟩
      exact y.property
  have e := len_short p (AddSubgroup.inclusion_injective _) ex (by
    intro a
    obtain ⟨x,hx,rfl⟩ := cl_surj a
    exact ⟨⟨x,hx⟩, cyclesCl_apply _⟩)
  rw [show (X.d rfl).ker = X.cycles j from rfl, e]
  omega

variable {U V : Type u} [AddCommGroup U] [AddCommGroup V]

private lemma measure [Finite U] [Finite V] (S : Square U V) (C : Cx)
    (e : ∀ i, Nonempty (C.H i ≃ S.cx.H (i-1))) :
    Profile p C ∧ net p C = len p S.d₀.ker - len p (V ⧸ S.d₁.range) := by
  have fin i : Finite (S.cx.E i) := by
    by_cases h₀ : i=0
    · subst i; exact inferInstanceAs (Finite U)
    by_cases h₁ : i=1
    · subst i; exact inferInstanceAs (Finite (U × V))
    by_cases h₂ : i=2
    · subst i; exact inferInstanceAs (Finite V)
    have := S.ss h₀ h₁ h₂
    infer_instance
  have sur i : Surjective (fun x : S.cx.E i => S.cx.cl x) := by
    intro a; obtain ⟨x,_,hx⟩ := cl_surj a; exact ⟨x,hx⟩
  have ss i (h : i=0 ∨ i=4) : Subsingleton (C.H i) := by
    have := S.ss (i:=i-1) (by omega) (by omega) (by omega)
    have := (sur (i-1)).subsingleton
    exact (e i).some.injective.subsingleton
  have h₀ : len p (C.H 1) = len p U - len p S.d₀.range := by
    rw [len_congr p (e 1).some, show (1:ℤ)-1=0 from rfl,
      len_H p _ (show -1+1=0 from rfl) (show 0+1=1 from rfl),
      S.d_other _ (by decide) (by decide)]
    rw [AddMonoidHom.range_zero, len_subsingleton _ ↥(⊥ : AddSubgroup _), sub_zero]
    rfl
  have h₂ : len p (C.H 3) = len p V - len p S.d₁.range := by
    rw [len_congr p (e 3).some, show (3:ℤ)-1=2 from rfl,
      len_H p _ (show 1+1=2 from rfl) (show 2+1=3 from rfl),
      S.d_other (show 2+1=3 from rfl) (by decide) (by decide)]
    rw [AddMonoidHom.range_zero, len_subsingleton _ ↥(⊥ : AddSubgroup _), sub_zero]
    rfl
  refine ⟨⟨fun i => Finite.of_surjective _ ((e i).some.symm.surjective.comp (sur _)),
    ss 0 (.inl rfl), ss 4 (.inr rfl), ?_⟩,?_⟩
  · rw [h₀,h₂,len_congr p (e 2).some,show (2:ℤ)-1=1 from rfl,
      len_H p _ (show 0+1=1 from rfl) (show 1+1=2 from rfl)]
    change len p (U × V) - len p S.d₀.range - len p S.d₁.range = _
    rw [len_prod]; omega
  · rw [net,h₀,h₂,len_subgroup p S.d₁.range,len_ker_add_range p S.d₀]
    omega

/-- Twisted Lang sequence on terms. -/
def LangSES {K M : Type*} [AddCommGroup K] [AddCommGroup M] (z : ℕ)
    (j : K →+ M) (φ : M →+ M) : Prop :=
  Injective j ∧ Exact j (fun x => x - z • φ x) ∧ Surjective (fun x => x - z • φ x)

variable {N R : Type v} [AddCommGroup N] [AddCommGroup R] {z : ℕ}

private lemma LangSES.restrict {i : N →+ U} {j : R →+ V}
    {f : U →+ U} {g : V →+ V}
    (a : LangSES z i f) (b : LangSES z j g)
    (h : U →+ V) (c : ∀ x, h (f x) = g (h x)) :
    ∃ k : N →+ R, ∀ x, h (i x) = j (k x) := by
  choose k e using fun x => (b.2.1 (h (i x))).mp (by
    dsimp only
    have hh : i x - z • f (i x) = 0 := (a.2.1 _).mpr ⟨x,rfl⟩
    rw [← c, ← map_nsmul, ← map_sub,hh,map_zero])
  exact ⟨{
    toFun := k
    map_zero' := b.1 (by rw [e]; simp)
    map_add' x y := b.1 (by simp [e]) },fun x => (e x).symm⟩

private lemma exact_cx {S : Square U V} {D : Square N R}
    (φ : S.Hom S) (j : D.Hom S)
    (a : LangSES z j.top φ.top) (b : LangSES z j.bot φ.bot) :
    ShortExact j.cx (Hom.id _ - z • φ.cx) := by
  suffices h : ∀ i, LangSES z (j.cx.f i) (φ.cx.f i) from
    ⟨fun i => (h i).1,fun i => (h i).2.1,fun i => (h i).2.2⟩
  intro i
  by_cases h₀ : i=0
  · subst i; exact a
  by_cases h₂ : i=2
  · subst i; exact b
  by_cases h₁ : i=1
  · subst i
    refine ⟨a.1.prodMap b.1, ?_, a.2.2.prodMap b.2.2⟩
    rintro ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨x,rfl⟩ := (a.2.1 x).mp (congrArg Prod.fst h)
      obtain ⟨y,rfl⟩ := (b.2.1 y).mp (congrArg Prod.snd h)
      exact ⟨(x,y),rfl⟩
    · rintro ⟨⟨x,y⟩,h⟩
      rw [← h]
      exact Prod.ext ((a.2.1 _).mpr ⟨x,rfl⟩) ((b.2.1 _).mpr ⟨y,rfl⟩)
  have := S.ss h₀ h₁ h₂
  have := D.ss h₀ h₁ h₂
  exact ⟨injective_of_subsingleton _, fun _ => iff_of_true (Subsingleton.elim ..)
    ⟨0,Subsingleton.elim ..⟩,fun _ => ⟨0,Subsingleton.elim ..⟩⟩

variable {p}

/-- Read a profile and value via a Frobenius-equivariant square,
given termwise Lang sequences trivializing the terms and ℤ_p matrix
lifts for the horizontal maps. -/
theorem profile_square {F : Sel.Frame} {k m : ℕ} {S : Square U V} (φ : S.Hom S)
    (eq : ∀ i, ∃ e : (T F (p^k)).H i ≃+ S.cx.H (i-1),
      ∀ x, e ((TΦ F (p^k)).H i x) = φ.cx.H (i-1) (e x))
    {ι κ : Type v} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℤ_[p]) (B : Matrix κ κ ℤ_[p])
    (i : (ι → ZMod (p^k)) →+ U) (j : (κ → ZMod (p^k)) →+ V)
    (a : LangSES (probe p m) i φ.top) (b : LangSES (probe p m) j φ.bot)
    (ha : ∀ x, S.top (i x) = i (redMat k A x))
    (hb : ∀ x, S.bot (j x) = j (redMat k B x)) :
    Profile p (runCx F p m k) ∧
    (InvCost A (k/2) → InvCost B (k/2) →
     net p (runCx F p m k) = (A.det.valuation : ℤ) - B.det.valuation) := by
  obtain ⟨u,hu⟩ := a.restrict b S.left φ.comm_left
  obtain ⟨v,hv⟩ := a.restrict b S.right φ.comm_right
  have comm x : v (redMat k A x) = redMat k B (u x) :=
    b.1 (by rw [← hv,← ha,S.comm,hu,hb])
  let D : Square _ _ := ⟨_,_,u,v,comm⟩
  let lift : D.Hom S := ⟨i,j,ha,hb,hu,hv⟩
  obtain ⟨prof,val⟩ := measure p D (runCx F p m k) (fun t =>
    (run_shift eq t).map fun e => e.trans (Equiv.ofBijective _
      ((exact_cx φ lift a b).qiso_toFiber _)).symm)
  refine ⟨prof,fun ca cb => val.trans ?_⟩
  have ker : D.d₀.ker = D.top.ker ⊓ D.left.ker := by
    ext; exact Prod.ext_iff
  have ran : D.d₁.range = D.bot.range ⊔ D.right.range := by
    ext
    rw [AddSubgroup.mem_sup]
    constructor
    · rintro ⟨⟨x,y⟩,rfl⟩
      exact ⟨_,⟨-y,rfl⟩,_,⟨x,rfl⟩, by rw [D.d₁_apply,map_neg,add_comm,sub_eq_add_neg]⟩
    · rintro ⟨_,⟨y,rfl⟩,_,⟨x,rfl⟩,rfl⟩
      exact ⟨(x,-y), by simp [add_comm]⟩
  rw [ker,ran]
  exact len_square A B u v comm ca cb

end OAI.AlgebraicGeometry.FunctionFieldBSD.Index
