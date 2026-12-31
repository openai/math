module

public import OAI.AlgebraicGeometry.Langlands.TrCurve.Catalog
public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Regular representation test for trace identities

The lemma `Regular.test` reduces a finite-coefficient trace identity to testing
on the regular representation of a finite quotient, with right-translation twists.
Used to bootstrap a rational ℓ-adic trace identity from the permutation case.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.TrCurve
open Function

variable {R : Type*} [CommRing R] {r : R}
variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

abbrev Residue (r : R) := R ⧸ (Ideal.span {r})

abbrev rem (r : R) : R →+* Residue r := Ideal.Quotient.mk _

theorem rem_zero {x : R} : rem r x = 0 ↔ r ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

/-- Presentation as the reduction of a finite free module. -/
structure Reduction (r : R) (M : Type*) [AddCommGroup M] [Module R M] where
  L : Type*
  [add : AddCommGroup L]
  [modl : Module R L]
  [free : Module.Free R L]
  [finite : Module.Finite R L]
  π : L →ₗ[R] M
  surj : Surjective π
  ker : ∀ x, π x = 0 ↔ ∃ y, x = r • y

attribute [instance] Reduction.add Reduction.modl Reduction.free Reduction.finite

namespace Reduction
variable (A : Reduction r M) (B : Reduction r N)

include A in
theorem annihilates (x : M) : r • x = 0 := by
  obtain ⟨x,rfl⟩ := A.surj x
  rw [← map_smul]
  exact (A.ker _).mpr ⟨_,rfl⟩

theorem lift (f : M →ₗ[R] N) :
    ∃ u : A.L →ₗ[R] B.L, ∀ x, B.π (u x) = f (A.π x) := by
  obtain ⟨u,hu⟩ := Module.projective_lifting_property B.π (f.comp A.π) B.surj
  exact ⟨u, LinearMap.congr_fun hu⟩

private theorem trace_zero (f : Module.End R A.L) (hf : ∀ x, A.π (f x) = 0) :
    rem r (LinearMap.trace R _ f) = 0 := by
  classical
  let b := Module.Free.chooseBasis R A.L
  rw [rem_zero, LinearMap.trace_eq_matrix_trace R b, Matrix.trace]
  apply Finset.dvd_sum
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  obtain ⟨y,hy⟩ := (A.ker _).mp (hf (b i))
  rw [hy, map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

theorem trace_fun :
    ∃ T : Module.End R M →ₗ[R] Residue r,
      ∀ (f : Module.End R M) (u : Module.End R A.L), (∀ x, A.π (u x) = f (A.π x)) → T f = rem r (LinearMap.trace R _ u) := by
  choose v hv using A.lift A
  let T f := rem r (LinearMap.trace R _ (v f))
  have h (f : Module.End R M) (u : Module.End R A.L) (hu : ∀ x, A.π (u x) = f (A.π x)) :
      T f = rem r (LinearMap.trace R _ u) := by
    unfold T
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    exact A.trace_zero _ (by simp [hv, hu])
  refine ⟨⟨⟨T, ?_⟩, ?_⟩, h⟩
  · intro f g
    rw [h _ (v f + v g) (by simp [hv]), map_add, map_add]
  · intro c f
    change T (c • f) = c • T f
    rw [h _ (c • v f) (by simp [hv]), map_smul, Algebra.smul_def]
    exact map_mul (rem r) c _

def tr : Module.End R M →ₗ[R] Residue r := A.trace_fun.choose

theorem tr_eq {f : Module.End R M} (u : Module.End R A.L) (h : ∀ x, A.π (u x) = f (A.π x)) :
    A.tr f = rem r (LinearMap.trace R _ u) :=
  A.trace_fun.choose_spec _ _ h

theorem tr_comp (f : M →ₗ[R] N) (g : N →ₗ[R] M) :
    A.tr (g.comp f) = B.tr (f.comp g) := by
  obtain ⟨u,hu⟩ := A.lift B f
  obtain ⟨v,hv⟩ := B.lift A g
  rw [A.tr_eq (v.comp u) (by simp [hu,hv]), B.tr_eq (u.comp v) (by simp [hu,hv])]
  congr 1
  exact LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.trace_comp_comm R _ _) v) u

/-- Lift a map to another module when the target is annihilated modulo r. -/
theorem desc (f : A.L →ₗ[R] N) (h : ∀ y : N, r • y = 0) :
    ∃ g : M →ₗ[R] N, ∀ x, g (A.π x) = f x := by
  choose s hs using A.surj
  let g y := f (s y)
  have h' x : g (A.π x) = f x := by
    rw [← sub_eq_zero]
    unfold g
    rw [← map_sub]
    obtain ⟨y,hy⟩ := (A.ker (s (A.π x)-x)).mp (by rw [map_sub, hs, sub_self])
    rw [hy, map_smul, h]
  refine ⟨⟨⟨g, ?_⟩, ?_⟩, h'⟩
  · intro x y
    obtain ⟨x,rfl⟩ := A.surj x
    obtain ⟨y,rfl⟩ := A.surj y
    rw [← map_add, h', h', h', map_add]
  · intro c x
    obtain ⟨x,rfl⟩ := A.surj x
    change g (c • A.π x) = c • g (A.π x)
    rw [← map_smul, h', h', map_smul]

theorem tr_coeff {ι : Type*} [Fintype ι] (b : Module.Basis ι R A.L)
    (f : Module.End R M) (c : ι → ι → R)
    (h : ∀ i, f (A.π (b i)) = ∑ j, c i j • A.π (b j)) :
    A.tr f = rem r (∑ i, c i i) := by
  classical
  let u := b.constr R (fun i => ∑ j, c i j • b j)
  have : A.π.comp u = f.comp A.π := b.ext (by simp [u, h, map_sum])
  rw [A.tr_eq u (LinearMap.congr_fun this), LinearMap.trace_eq_matrix_trace R b,
    Matrix.trace]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  simp [u, map_sum, Finsupp.single_apply]

end Reduction
end OAI.AlgebraicGeometry.Langlands.TrCurve

namespace OAI.AlgebraicGeometry.Langlands.TrCurve
open Function
universe u

variable {R Γ G : Type*} [CommRing R] [Group Γ] [Group G]
variable {C : Catalog R Γ} {s : R} {q : Γ →* G} {X A : C.Obj}

def Seen (C : Catalog R Γ) (q : Γ →* G) (X : C.Obj) : Prop :=
  ∀ ⦃γ δ⦄, q γ = q δ → C.act X γ = C.act X δ

/-- Data exhibiting the regular representation modulo s. -/
structure Regular (C : Catalog R Γ) (s : R) (q : Γ →* G) (A : C.Obj) where
  surj : Surjective q
  red : Reduction.{_,_,u} s (C.V A)
  basis : Module.Basis G R red.L
  action : ∀ γ g, C.act A γ (red.π (basis g)) = red.π (basis (q γ * g))

namespace Regular
variable (U : Regular C s q A)

def el (g : G) : C.V A := U.red.π (U.basis g)

theorem ext_el {M : Type*} [AddCommGroup M] [Module R M] (f f' : C.V A →ₗ[R] M)
    (h : ∀ g, f (U.el g) = f' (U.el g)) : f = f' := by
  have : f.comp U.red.π = f'.comp U.red.π := U.basis.ext h
  exact LinearMap.ext (fun x => by
    obtain ⟨x,rfl⟩ := U.red.surj x; exact LinearMap.congr_fun this x)

theorem act_el γ g : C.act A γ (U.el g) = U.el (q γ * g) := U.action ..

include U in
theorem seen : Seen C q A := fun _ _ h => U.ext_el _ _ (by simp [U.act_el, h])

def rep (g : G) : Γ := (U.surj g).choose

@[simp] theorem q_rep (g : G) : q (U.rep g) = g := (U.surj g).choose_spec

theorem map_el (f : C.Hom A X) g : f.val (U.el g) = C.act X (U.rep g) (f.val (U.el 1)) := by
  rw [← C.commutes, U.act_el, U.q_rep, mul_one]

theorem eval (hs : Seen C q X) (ha : ∀ x : C.V X, s • x = 0) :
    Bijective (C.ev (U.el 1) X) := by
  constructor
  · intro f f' (h : f.val (U.el 1) = f'.val (U.el 1))
    exact Subtype.ext (U.ext_el _ _ fun g => by rw [U.map_el f g, U.map_el f' g, h])
  · intro x
    let y g := C.act X (U.rep g) x
    obtain ⟨f,hf⟩ := U.red.desc (U.basis.constr R y) ha
    have h g : f (U.el g) = y g := by simp [el, hf]
    have nat γ : f.comp (C.act A γ) = (C.act X γ).comp f := by
      apply U.ext_el
      intro g
      rw [LinearMap.comp_apply, LinearMap.comp_apply, U.act_el, h, h]
      unfold y
      rw [hs (δ := γ * U.rep g) (by simp), map_mul]
      rfl
    refine ⟨⟨f,fun γ => LinearMap.congr_fun (nat γ)⟩, (h 1).trans ?_⟩
    unfold y
    rw [hs (δ := 1) (by simp), map_one]
    rfl

theorem gen (P) (n : ℕ) (p : Fin n → C.Hom P A)
    (hp : Injective (fun y i => (p i).val y)) :
    Surjective (C.ev (U.el 1) P) := by
  refine (U.eval ?_ ?_).2
  · intro γ δ h
    apply LinearMap.ext
    intro x
    apply hp
    funext i; dsimp only
    rw [C.commutes, C.commutes (p i) δ, U.seen h]
  · intro x
    apply hp
    funext i; dsimp only
    rw [map_smul, U.red.annihilates, map_zero]

def Cred (E : ExactOp C) (c : C.V A) : Prop :=
  ∀ X, Bijective (C.ev (U.el 1) X) → ∀ h : C.Hom X X,
    ∃ (n : ℕ) (α : Fin n → C.V X →ₗ[R] E.V X) (β : Fin n → E.V X →ₗ[R] C.V X),
      (E.map h).comp (E.op X) = (∑ i, (α i).comp (β i)) ∧
      ∀ g : C.Hom A X, (∑ i, (β i).comp (α i)) (g.val (U.el 1)) = h.val (g.val c)

theorem get (hC : C.Rich) (E : ExactOp C) : ∃ c, U.Cred E c :=
  E.coefficient hC (U.el 1) U.gen

private theorem trace_one {r : R} {E : ExactOp C} {c : C.V A} (hc : U.Cred E c)
    (he : Bijective (C.ev (U.el 1) X)) (h : C.Hom X X)
    (V : Reduction r (C.V X)) (L : Reduction r (E.V X)) :
    ∃ f : Module.End R (C.V X), L.tr ((E.map h).comp (E.op X)) = V.tr f ∧
      ∀ g : C.Hom A X, f (g.val (U.el 1)) = h.val (g.val c) := by
  obtain ⟨n,α,β,h1,h2⟩ := hc X he h
  refine ⟨_, ?_, h2⟩
  rw [h1,map_sum,map_sum]
  exact Finset.sum_congr rfl fun _ _ => L.tr_comp V _ _

variable [Fintype G]

theorem expand (x : C.V A) : ∃ d : G → R, x = ∑ i, d i • U.el i := by
  obtain ⟨x,rfl⟩ := U.red.surj x
  exact ⟨U.basis.repr x, by simpa only [map_sum,map_smul,el] using
    (congrArg U.red.π (U.basis.sum_repr x)).symm⟩

def actionSum (d : G → R) (h : C.Hom X X) : Module.End R (C.V X) :=
  ∑ i, d i • h.val.comp (C.act X (U.rep i))

theorem difference {r : R} {E F : ExactOp C}
    {c c' : C.V A} (hc : U.Cred E c) (hc' : U.Cred F c')
    {b : C.V A} {d : G → R} (hd : c - c' - b = ∑ i, d i • U.el i)
    (he : Bijective (C.ev (U.el 1) X))
    (p : Module.End R (C.V X)) (hp : ∀ g : C.Hom A X, p (g.val (U.el 1)) = g.val b)
    (V : Reduction r (C.V X)) (L : Reduction r (E.V X)) (M : Reduction r (F.V X))
    (h : C.Hom X X) :
    L.tr ((E.map h).comp (E.op X)) - M.tr ((F.map h).comp (F.op X)) -
      V.tr (h.val.comp p) = V.tr (U.actionSum d h) := by
  obtain ⟨f,hf,hf'⟩ := U.trace_one hc he h V L
  obtain ⟨f',hf2,hf2'⟩ := U.trace_one hc' he h V M
  rw [hf,hf2, ← map_sub, ← map_sub]
  apply congrArg
  apply LinearMap.ext
  intro x
  obtain ⟨g,hg⟩ := he.2 x
  change g.val (U.el 1) = x at hg
  rw [← hg, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.comp_apply, hf',hf2',hp,
    ← map_sub, ← map_sub, ← map_sub, ← map_sub, hd, map_sum, map_sum, actionSum,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul,map_smul,U.map_el g i]
  rfl

end Regular
end OAI.AlgebraicGeometry.Langlands.TrCurve

namespace OAI.AlgebraicGeometry.Langlands.TrCurve
open Function

variable {R Γ G : Type*} [CommRing R] [Group Γ] [Group G]
variable {C : Catalog R Γ} {s : R} {q : Γ →* G} {X A : C.Obj}

variable [Fintype G]

namespace Regular
variable (U : Regular C s q A)

/-- Characterizing a right translation. -/
def Deck (g : G) (h : C.Hom A A) : Prop := ∀ x, h.val (U.el x) = U.el (x * g)

omit [Fintype G] in
theorem deck (g : G) : ∃ h, U.Deck g h := by
  obtain ⟨h,hh⟩ := (U.eval U.seen U.red.annihilates).2 (U.el g)
  change h.val (U.el 1) = _ at hh
  exact ⟨h, fun x => by rw [U.map_el, hh, U.act_el, U.q_rep]⟩

private def conjugate (x : G) : Equiv.Perm G :=
  (Equiv.mulLeft x).trans (Equiv.mulRight x⁻¹)

private def normSum (d : G → R) (g : G) : R :=
  ∑ x, d (conjugate x g)

private theorem deck_trace {g : G} {h : C.Hom A A} (hh : U.Deck (g⁻¹) h) (d : G → R) :
    U.red.tr (U.actionSum d h) = rem s (normSum d g) := by
  refine U.red.tr_coeff U.basis _ (fun i j => d (j * g * i⁻¹)) ?_
  intro i
  rw [actionSum, LinearMap.sum_apply]
  apply Fintype.sum_equiv (Equiv.mulRight (i * g⁻¹))
  intro x
  change d x • h.val (C.act A _ (U.el i)) =
    d (x * (i*g⁻¹) * g * i⁻¹) • U.el (x * (i*g⁻¹))
  rw [U.act_el, U.q_rep, hh]
  simp [← mul_assoc]

variable [IsDomain R] [CharZero R]

private theorem norm_vanish {r : R} (hrs : (Fintype.card G : R) * r ∣ s) (d : G → R)
    (hd : ∀ g, rem s (normSum d g) = 0)
    (v : G → Residue r) (hv : ∀ x g, v (conjugate x g) = v g) :
    ∑ g, d g • v g = 0 := by
  choose u hu using fun y : Residue r => Ideal.Quotient.mk_surjective y
  let z (g : G) := u (v g)
  have hz (g) : rem r (z g) = v g := hu _
  let a := ∑ g, d g * z g
  have eq : (Fintype.card G : R) * a = ∑ g, normSum d g * z g := by
    unfold normSum
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have eq' (x) : ∑ g, d (conjugate x g) * z g = a := by
      exact Fintype.sum_equiv (conjugate x) _ _ (fun g => by simp [z,hv])
    simp_rw [eq']
    simp
  have hcard : (Fintype.card G : R) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have dvd : r ∣ a := by
    rw [← mul_dvd_mul_iff_left hcard, eq]
    exact Finset.dvd_sum fun g _ => dvd_mul_of_dvd_left (hrs.trans (rem_zero.mp (hd g))) _
  calc
    _ = rem r a := by
      unfold a
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hz, Algebra.smul_def]; rfl
    _ = 0 := rem_zero.mpr dvd

private theorem vanish {r : R} (hrs : (Fintype.card G : R) * r ∣ s)
    (d : G → R) (hd : ∀ g, rem s (normSum d g) = 0)
    (hX : Seen C q X) (V : Reduction r (C.V X)) (h : C.Hom X X) :
    V.tr (U.actionSum d h) = 0 := by
  rw [actionSum,map_sum]
  simp_rw [map_smul]
  apply norm_vanish hrs d hd
  intro x g
  let δ := U.rep x
  have heq : C.act X (U.rep (conjugate x g)) = C.act X (δ * U.rep g * δ⁻¹) :=
    hX (by simp [δ, conjugate])
  rw [heq,map_mul,map_mul]
  let b := C.act X δ
  let c := C.act X δ⁻¹
  let a := C.act X (U.rep g)
  calc
    _ = V.tr (c.comp (h.val.comp (b.comp a))) :=
      V.tr_comp V c (h.val.comp (b.comp a))
    _ = V.tr (h.val.comp a) := by
      apply congrArg
      have hcb : c.comp b = LinearMap.id := by
        change C.act X δ⁻¹ * C.act X δ = 1
        rw [← map_mul, inv_mul_cancel, map_one]
      exact LinearMap.ext fun t =>
        (C.commutes h (δ⁻¹) (b (a t))).symm.trans
          (congrArg h.val (LinearMap.congr_fun hcb (a t)))

/-- Trace identity test on one regular representation.

Compare a formal difference of exact functors with the forgetful functor; all
equipped with natural endomorphisms, and we allow twisting by an endomorphism
of the coefficient object. If the traces agree on the regular coefficient modulo s
with all right translation twists, they agree on all coefficients free modulo r
acted on through that finite quotient, with all twists. Need |G| r dividing s.
-/
theorem test (hC : C.Rich) {r : R} (hrs : (Fintype.card G : R) * r ∣ s)
    (E F : ExactOp C) (p : ∀ Y, Module.End R (C.V Y))
    (hp : ∀ {Y Z} (f : C.Hom Y Z) y, p Z (f.val y) = f.val (p Y y))
    (L : Reduction s (E.V A)) (M : Reduction s (F.V A))
    (ht : ∀ g h, U.Deck g h →
      L.tr ((E.map h).comp (E.op A)) - M.tr ((F.map h).comp (F.op A)) =
        U.red.tr (h.val.comp (p A)))
    (hX : Seen C q X)
    (V : Reduction r (C.V X)) (L' : Reduction r (E.V X)) (M' : Reduction r (F.V X))
    (h : C.Hom X X) :
    L'.tr ((E.map h).comp (E.op X)) - M'.tr ((F.map h).comp (F.op X)) =
      V.tr (h.val.comp (p X)) := by
  obtain ⟨c,hc⟩ := U.get hC E
  obtain ⟨c',hc'⟩ := U.get hC F
  obtain ⟨d,hd⟩ := U.expand (c - c' - p A (U.el 1))
  have norm g : rem s (normSum d g) = 0 := by
    obtain ⟨m,hm⟩ := U.deck (g⁻¹)
    rw [← U.deck_trace hm, ← U.difference hc hc' hd (U.eval U.seen U.red.annihilates)
      (p A) (fun f => hp f _) U.red L M m, ht _ _ hm, sub_self]
  have ha (x : C.V X) : s • x = 0 := by
    obtain ⟨t,ht⟩ : r ∣ s := (dvd_mul_left _ _).trans hrs
    rw [ht, mul_comm, mul_smul, V.annihilates, smul_zero]
  rw [← sub_eq_zero, U.difference hc hc' hd (U.eval hX ha) (p X) (fun f => hp f _)]
  exact U.vanish hrs d norm hX V h

end Regular
end OAI.AlgebraicGeometry.Langlands.TrCurve
