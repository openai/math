module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Music
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Prod

/-!
# Three-term free models and lifting

This file defines `Trio.Melodic`, the predicate that an abstract
trio has a finite free model of given charge (negative Euler
characteristic), in the concrete form of a quasi-isomorphism **from**
a music of that charge. It is invariant along quasi-isomorphisms.
For this we show:

* `Trio.Map.quasi_iff_exact`: cone criterion for quasi-isomorphism.
* `Trio.Map.lift`: a map out of a music lifts up to chain homotopy
  along a quasi-isomorphism.

This is the algebraic part of the proof of CY-Free. The exact cone
criterion will also be convenient for analytic arguments; we include
the signs in the API so as to require no convention on cones, etc.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Trio

open Function

variable {R : Type} [CommRing R]

/-- Has a finite free model of charge `n`. -/
def Melodic (A : Trio R) (n : ℤ) : Prop :=
  ∃ (I : Tracks) (M : Music R I) (f : Hom M.C A), I.charge = n ∧ f.Quasi

/-- A short list of linear maps forming an exact sequence, also
exact at both endpoints. -/
structure ExactFour
    {X Y Z W : Type} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] [AddCommGroup W] [Module R X] [Module R Y] [Module R Z] [Module R W]
    (u : X →ₗ[R] Y) (v : Y →ₗ[R] Z) (w : Z →ₗ[R] W) : Prop where
  inj : Injective u
  head : Exact u v
  tail : Exact v w
  surj : Surjective w

variable {A B : Trio R}

namespace Map

/-! Cone algebra -/

section
variable (f : Hom A B)

def cone0 : A.X0 →ₗ[R] B.X0 × A.X1 :=
  f.f0.prod (-A.d0)

def cone1 : B.X0 × A.X1 →ₗ[R] B.X1 × A.X2 :=
  (B.d0.coprod f.f1).prod ((-A.d1).comp (LinearMap.snd ..))

def cone2 : B.X1 × A.X2 →ₗ[R] B.X2 :=
  B.d1.coprod f.f2

@[simp] lemma cone0_apply (x) :
    f.cone0 x = (f.f0 x, -A.d0 x) := rfl

@[simp] lemma cone1_apply (x) :
    f.cone1 x = (B.d0 x.1 + f.f1 x.2, -A.d1 x.2) := rfl

@[simp] lemma cone2_apply (x) : f.cone2 x = B.d1 x.1 + f.f2 x.2 := rfl

lemma cone1_cone0 (x) : f.cone1 (f.cone0 x) = 0 := by simp [f.comm0]
lemma cone2_cone1 (x) : f.cone2 (f.cone1 x) = 0 := by simp [f.comm1]
end

lemma Quasi.exactCone {f : Hom A B} (hf : f.Quasi) : ExactFour f.cone0 f.cone1 f.cone2 := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    simp at hx
    have : (⟨x,hx.2⟩ : A.H0) = 0 :=
      hf.bij0.1 (by rw [map_zero]; exact Subtype.ext hx.1)
    exact congrArg Subtype.val this
  · rintro ⟨y,x⟩
    refine ⟨fun h => ?_, by rintro ⟨a,e⟩; rw [← e,cone1_cone0]⟩
    simp at h
    have : A.q1 ⟨x,h.2⟩ = 0 := by
      apply hf.bij1.1
      rw [map_zero,h1_q1,B.q1_eq_zero]
      exact ⟨-y, by rw [map_neg]; exact neg_eq_of_add_eq_zero_right h.1⟩
    obtain ⟨a,ha⟩ := A.q1_eq_zero.mp this
    change A.d0 a = x at ha
    subst x
    have : B.d0 (y + f.f0 a) = 0 := by rw [map_add, f.comm0]; exact h.1
    obtain ⟨⟨z,hz⟩, he⟩ := hf.bij0.2 ⟨_, this⟩
    have e0 : f.f0 z = y + f.f0 a := congrArg Subtype.val he
    change A.d0 z = 0 at hz
    exact ⟨z - a, by simp [e0, hz]⟩
  · rintro ⟨y,x⟩
    refine ⟨fun h => ?_, by rintro ⟨a,e⟩; rw [← e,cone2_cone1]⟩
    simp at h
    have : A.q2 x = 0 := by
      apply hf.bij2.1
      rw [map_zero,h2_q2,B.q2_eq_zero]
      exact ⟨-y, by rw [map_neg]; exact neg_eq_of_add_eq_zero_right h⟩
    obtain ⟨a,rfl⟩ := A.q2_eq_zero.mp this
    have : B.d1 (y + f.f1 a) = 0 := by rw [map_add,f.comm1]; exact h
    obtain ⟨b,hb⟩ := hf.bij1.2 (B.q1 ⟨_, this⟩)
    obtain ⟨z,rfl⟩ := A.q1_surjective b
    rw [h1_q1] at hb
    obtain ⟨t,ht⟩ := B.q1_eq.mp hb.symm
    change B.d0 t = y + f.f1 a - f.f1 z at ht
    have hz : A.d1 z = 0 := z.2
    refine ⟨(t,z - a), ?_⟩
    simp [ht,hz,← add_sub_assoc]
  · intro y
    obtain ⟨x,hx⟩ := hf.bij2.2 (B.q2 y)
    obtain ⟨a,rfl⟩ := A.q2_surjective x
    rw [h2_q2] at hx
    obtain ⟨t,ht⟩ := B.q2_eq.mp hx.symm
    exact ⟨(t,a), by simp [ht]⟩

lemma quasi_iff_exact (f : Hom A B) : f.Quasi ↔ ExactFour f.cone0 f.cone1 f.cone2 := by
  refine ⟨fun h => h.exactCone, fun h => ⟨⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hx : f.f0 x = 0 := congrArg Subtype.val hx
    have hz : A.d0 x = 0 := x.2
    exact Subtype.ext (h.inj (by simp [hx,hz]))
  · intro y
    have hy : B.d0 y = 0 := y.2
    obtain ⟨x,hx⟩ := (h.head (y,0)).mp (by simp [hy])
    simp at hx
    exact ⟨⟨_,hx.2⟩,Subtype.ext hx.1⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z,rfl⟩ := A.q1_surjective x
    rw [h1_q1,B.q1_eq_zero] at hx
    obtain ⟨y,hy⟩ := hx
    have hz : A.d1 z = 0 := z.2
    obtain ⟨w,hw⟩ := (h.head (y,-z.val)).mp (by simp [hy,hz])
    simp at hw
    exact A.q1_eq_zero.mpr ⟨_,hw.2⟩
  · intro y
    obtain ⟨z,rfl⟩ := B.q1_surjective y
    have hz : B.d1 z = 0 := z.2
    obtain ⟨⟨x,y⟩, he⟩ := (h.tail (z,0)).mp (by simp [hz])
    simp at he
    refine ⟨A.q1 ⟨_,he.2⟩, ?_⟩
    rw [h1_q1]
    exact (B.q1_eq.mpr ⟨x, eq_sub_of_add_eq he.1⟩).symm
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z,rfl⟩ := A.q2_surjective x
    rw [h2_q2,B.q2_eq_zero] at hx
    obtain ⟨y,hy⟩ := hx
    obtain ⟨w,hw⟩ := (h.tail (y,-z)).mp (by simp [hy])
    simp at hw
    exact A.q2_eq_zero.mpr ⟨_,hw.2⟩
  · intro y
    obtain ⟨z,rfl⟩ := B.q2_surjective y
    obtain ⟨w,rfl⟩ := h.surj z
    exact ⟨A.q2 w.2, by simp⟩

/-! ### Lifting -/

variable {S : Type} [CommRing S] {C : Trio S} {σ : R →+* S}

/-- Semilinear maps are homotopic if there are degree `-1` maps `D`
with the usual formula `f = g + dD + Dd`. -/
def Homotopic (f g : Map σ A C) : Prop :=
  ∃ (D : A.X1 →ₛₗ[σ] C.X0) (E : A.X2 →ₛₗ[σ] C.X1),
    (∀ x, f.f0 x = g.f0 x + D (A.d0 x)) ∧
    (∀ x, f.f1 x = g.f1 x + C.d0 (D x) + E (A.d1 x)) ∧
    (∀ x, f.f2 x = g.f2 x + C.d1 (E x))

section
variable {f g : Map σ A C}

lemma Homotopic.h0 (h : f.Homotopic g) : f.h0 = g.h0 := by
  obtain ⟨D, E, h₀, -, -⟩ := h
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [h0_val,h0_val,h₀,(x.2 : A.d0 x = 0),map_zero,add_zero]

lemma Homotopic.h1 (h : f.Homotopic g) : f.h1 = g.h1 := by
  obtain ⟨D, E, -, h₁, -⟩ := h
  refine LinearMap.ext fun x => ?_
  obtain ⟨z,rfl⟩ := A.q1_surjective x
  rw [h1_q1,h1_q1,C.q1_eq]
  refine ⟨D z, ?_⟩
  rw [z_val,z_val,h₁,(z.2 : A.d1 z = 0),map_zero,add_zero,add_sub_cancel_left]

lemma Homotopic.h2 (h : f.Homotopic g) : f.h2 = g.h2 := by
  obtain ⟨D, E, -, -, h₂⟩ := h
  refine LinearMap.ext fun x => ?_
  obtain ⟨z,rfl⟩ := A.q2_surjective x
  rw [h2_q2,h2_q2,h₂,map_add,C.q2_d1,add_zero]

lemma Homotopic.quasi (h : f.Homotopic g) : f.Quasi ↔ g.Quasi := by
  rw [quasi_iff,quasi_iff,h.h0,h.h1,h.h2]

end

private lemma lift_term {V X Y ι : Type} [Fintype ι] [AddCommGroup V] [Module R V]
    [AddCommGroup X] [AddCommGroup Y] [Module S X] [Module S Y]
    (b : Module.Basis ι R V) (f : X →ₗ[S] Y) (g : V →ₛₗ[σ] Y)
    (h : ∀ v, g v ∈ Set.range f) :
    ∃ k : V →ₛₗ[σ] X, ∀ v, f (k v) = g v := by
  choose k hk using fun i => h (b i)
  have : f.comp (byEar σ b k) = g := b.ext (fun i => by simp [hk])
  exact ⟨_, fun v => DFunLike.congr_fun this v⟩

lemma lift {D : Trio S} {f : Hom C D} (hf : f.Quasi) {I : Tracks} {M : Music R I}
    (g : Map σ M.C D) :
    ∃ k : Map σ M.C C, g.Homotopic (f.comp k) := by
  have h := hf.exactCone
  -- lift backwards through the exact cone
  obtain ⟨t,ht⟩ := lift_term M.b2 f.cone2 g.f2 (fun _ => h.surj _)
  let v : M.C.X1 →ₛₗ[σ] D.X1 × C.X2 := (LinearMap.inl _ _ _).comp g.f1 - t.comp M.C.d1
  have hv (x) : v x ∈ Set.range f.cone1 := by
    apply (h.tail _).mp
    rw [LinearMap.sub_apply,map_sub,LinearMap.comp_apply (f := t),ht]
    simp [g.comm1]
  obtain ⟨s,hs⟩ := lift_term M.b1 f.cone1 v hv
  let u : M.C.X0 →ₛₗ[σ] D.X0 × C.X1 := (LinearMap.inl _ _ _).comp g.f0 - s.comp M.C.d0
  have hu (x) : u x ∈ Set.range f.cone0 := by
    apply (h.head _).mp
    rw [LinearMap.sub_apply,map_sub,LinearMap.comp_apply (f := s),hs]
    simp [g.comm0,v]
  obtain ⟨r,hr⟩ := lift_term M.b0 f.cone0 u hu
  let k : Map σ M.C C := {
    f0 := r
    f1 := (LinearMap.snd ..).comp s
    f2 := (LinearMap.snd ..).comp t
    comm0 x := by simpa [u] using congrArg Prod.snd (hr x)
    comm1 x := by simpa [v] using congrArg Prod.snd (hs x)
  }
  refine ⟨k,(LinearMap.fst ..).comp s, (LinearMap.fst ..).comp t, ?_,?_,?_⟩
  · intro x
    symm
    apply add_eq_of_eq_sub
    exact congrArg Prod.fst (hr x)
  · intro x
    rw [add_comm ((f.comp k).f1 x)]
    symm
    apply add_eq_of_eq_sub
    exact congrArg Prod.fst (hs x)
  · intro x
    rw [add_comm]
    exact (ht x).symm

lemma Quasi.melodic_iff {f : Hom A B} (h : f.Quasi) (n : ℤ) :
    A.Melodic n ↔ B.Melodic n := by
  constructor
  · rintro ⟨I,M,g,rfl,hg⟩
    exact ⟨I,M,_,rfl,h.comp hg⟩
  · rintro ⟨I,M,g,rfl,hg⟩
    obtain ⟨k,hk⟩ := lift (M := M) h g
    exact ⟨I,M,k,rfl,(comp_quasi_iff_right h).mp (hk.quasi.mp hg)⟩

end Map
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Trio
