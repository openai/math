module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Square
public import OAI.NumberTheory.Transcendence.Geo.Cx.Cart

/-!
# Homological algebra for syntomic comparison

Suppose an endomorphism factors through a complex Q:
A → Q → A. Further suppose exact sequences
```
0 → A → Q → Z → 0,
0 → T → Q → A → 0.
```
Then the fiber of A → A identifies naturally with the fiber of
T → Q → Z (on cohomology). We use a common bigger fiber, avoiding
sign choices. Next suppose
```
0 → Z → M → B → 0,
```
with T,M,B concentrated in degree 1. Then this last fiber has
cohomology given by the three-term complex H¹(T) → H¹(M) → H¹(B),
placed starting in degree 1. In our application it is a square.

We track endomorphisms.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Syn.Chase
open Function OAI.NumberTheory.Transcendence Cx

def Match {A : Type*} {B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ A) (g : B →+ B) : Prop :=
  ∃ e : A ≃+ B, ∀ x, e (f x) = g (e x)

namespace Match

variable {A : Type*} {B : Type*} {C : Type*}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {f : A →+ A} {g : B →+ B} {h : C →+ C}

lemma symm (t : Match f g) : Match g f := by
  obtain ⟨e,p⟩ := t
  exact ⟨e.symm, fun _ => e.injective (by rw [p, e.apply_symm_apply, e.apply_symm_apply])⟩

lemma trans (s : Match f g) (t : Match g h) : Match f h := by
  obtain ⟨e,p⟩ := s
  obtain ⟨d,q⟩ := t
  exact ⟨e.trans d, fun _ => (congrArg d (p _)).trans (q _)⟩

lemma zero (a : Subsingleton A) (b : Subsingleton B) : Match f g :=
  ⟨.ofBijective (0 : A →+ B) ⟨fun _ _ _ => a.elim .., fun _ => ⟨0,b.elim ..⟩⟩, fun _ => b.elim ..⟩

lemma ofQiso {X : Cx} {Y : Cx} {φ : X ⟶ₖ X} {ψ : Y ⟶ₖ Y} {u : X ⟶ₖ Y}
    (q : u.Qiso) (c : u.comp φ = ψ.comp u) (i : ℤ) :
    Match (φ.H i) (ψ.H i) :=
  ⟨.ofBijective (u.H i) (q i), DFunLike.congr_fun (by rw [← Hom.comp_H,
    ← Hom.comp_H, c] : (u.H i).comp (φ.H i) = (ψ.H i).comp (u.H i))⟩

end Match

/-! ## Passing to the kernel -/

private lemma kernel_cmp
    {A : Cx} {B : Cx} {A' : Cx} {B' : Cx} {C : Cx}
    {f : A ⟶ₖ B} {g : B ⟶ₖ C} {f' : A' ⟶ₖ B'} {g' : B' ⟶ₖ C}
    (s : ShortExact f g) (s' : ShortExact f' g')
    {a : A ⟶ₖ A'} {b : B ⟶ₖ B'}
    (hf : b.comp f = f'.comp a) (hg : g'.comp b = g)
    {x : A ⟶ₖ A} {y : A' ⟶ₖ A'} {x' : B ⟶ₖ B} {y' : B' ⟶ₖ B'}
    (wa : a.comp x = y.comp a) (wb : b.comp x' = y'.comp b)
    (wx : f.comp x = x'.comp f) (wy : f'.comp y = y'.comp f')
    (i : ℤ) :
    Match ((fiber.map x y wa).H i) ((fiber.map x' y' wb).H i) := by
  apply Match.ofQiso ((s.fiber_maps a b (.id C) hf.symm hg s').qiso_f_iff.mpr
    (fiber.acyclic_iff.mpr Hom.qiso_id))
  rw [fiber.map_comp, fiber.map_comp]
  congr 1

/-- If two short exact sequences share a middle complex, then the
two fibers, of each kernel mapping into the opposite quotient, have
matching cohomology. -/
lemma exchange {A : Cx} {T : Cx} {Q : Cx} {Z : Cx} {P : Cx}
    {i : A ⟶ₖ Q} {j : Q ⟶ₖ Z} {k : T ⟶ₖ Q} {l : Q ⟶ₖ P}
    (s : ShortExact i j) (r : ShortExact k l)
    {p : A ⟶ₖ P} (wp : l.comp i = p)
    {a : A ⟶ₖ A} {t : T ⟶ₖ T} {q : Q ⟶ₖ Q} {z : Z ⟶ₖ Z} {b : P ⟶ₖ P}
    (hi : i.comp a = q.comp i) (hj : j.comp q = z.comp j)
    (hk : k.comp t = q.comp k) (hl : l.comp q = b.comp l)
    (hp : p.comp a = b.comp p) (ht : (j.comp k).comp t = z.comp (j.comp k)) (n : ℤ) :
    Match ((fiber.map a b hp).H n) ((fiber.map t z ht).H n) := by
  have e : (prod.lift l j).comp q = (prod.map b z).comp (prod.lift l j) := by
    ext i x
    · exact congrArg (fun f => f.f i x) hl
    · exact congrArg (fun f => f.f i x) hj
  have left : ShortExact (prod.inl P Z) (prod.π₂ P Z) :=
    ⟨fun _ _ _ => congrArg prod.fst,
      fun _ x => ⟨fun h => ⟨_,prod.ext rfl h.symm⟩, by rintro ⟨_,rfl⟩; rfl⟩,
      fun _ x => ⟨prod.mk 0 x,rfl⟩⟩
  have right : ShortExact (prod.inr P Z) (prod.π₁ P Z) :=
    ⟨fun _ _ _ => congrArg prod.snd,
      fun _ x => ⟨fun h => ⟨_,prod.ext h.symm rfl⟩, by rintro ⟨_,rfl⟩; rfl⟩,
      fun _ x => ⟨prod.mk x 0,rfl⟩⟩
  refine (kernel_cmp s left ?_ rfl hp e hi ?_ n).trans
    (kernel_cmp r right ?_ rfl ht e hk ?_ n).symm
  · rw [← wp]
    ext i x
    · rfl
    · exact s.zero _
  · ext <;> simp
  · ext i x
    · exact r.zero _
    · rfl
  · ext <;> simp

/-! ## Presenting an abelian group as cohomology -/

private lemma present {A : Type*} {R : Type*} [AddCommGroup A] [AddCommGroup R]
    {C : Cx} {f : A →+ A} {g : C ⟶ₖ C} {i : ℤ}
    (q : R →+ A) (k : R →+ C.E i) (u : R →+ R)
    (hq : Surjective q)
    (hk : ∀ x, C.Cycle x ↔ ∃ r, k r = x)
    (b : ∀ r, C.Bdry (k r) ↔ q r = 0)
    (uq : ∀ r, q (u r) = f (q r))
    (uk : ∀ r, k (u r) = g.f i (k r)) :
    Match f (g.H i) := by
  have c (r) : C.Cycle (k r) := (hk _).mpr ⟨_,rfl⟩
  let p : R →+ C.H i := .mk' (fun r => C.cl (k r)) (by intros; rw [map_add, cl_add (c _) (c _)])
  let v := q.liftOfSurjective hq
    ⟨p,fun r h => (cl_eq_zero (c r)).mpr ((b r).mpr h)⟩
  have e (r) : v (q r) = C.cl (k r) := by simp [v]; rfl
  have hv : Bijective v := by
    refine ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩
    · intro x hx
      obtain ⟨r,rfl⟩ := hq x
      exact (b r).mp ((cl_eq_zero (c r)).mp ((e r).symm.trans hx))
    · intro y
      obtain ⟨x,hx,rfl⟩ := cl_surj y
      obtain ⟨r,rfl⟩ := (hk _).mp hx
      exact ⟨_,e r⟩
  refine ⟨.ofBijective v hv, fun x => ?_⟩
  obtain ⟨r,rfl⟩ := hq x
  change v _ = g.H i (v _)
  rw [← uq, e, e, g.H_cl (c _), uk]

/-! ## Three terms pure of degree one -/

variable {T : Cx} {Z : Cx} {M : Cx} {B : Cx} {C : Cx} {ν : C ⟶ₖ C}

structure Shape (a : T ⟶ₖ Z) (b : Z ⟶ₖ M) (c : M ⟶ₖ B)
    (t : T ⟶ₖ T) (z : Z ⟶ₖ Z) (m : M ⟶ₖ M) (n : B ⟶ₖ B)
    (ν : C ⟶ₖ C) where
  ses : ShortExact b c
  ha : a.comp t = z.comp a
  hb : b.comp z = m.comp b
  hc : c.comp m = n.comp c
  ssT (i : ℤ) : i ≠ 1 → Subsingleton (T.H i)
  ssM (i : ℤ) : i ≠ 1 → Subsingleton (M.H i)
  ssB (i : ℤ) : i ≠ 1 → Subsingleton (B.H i)
  ssC {i : ℤ} : i ≠ 0 → i ≠ 1 → i ≠ 2 → Subsingleton (C.E i)
  e0 : T.H 1 ≃+ C.E 0
  e1 : M.H 1 ≃+ C.E 1
  e2 : B.H 1 ≃+ C.E 2
  phi0 (x) : ν.f 0 (e0 x) = e0 (t.H 1 x)
  phi1 (x) : ν.f 1 (e1 x) = e1 (m.H 1 x)
  phi2 (x) : ν.f 2 (e2 x) = e2 (n.H 1 x)
  d0 (x) : C.d (show (0:ℤ)+1=1 from rfl) (e0 x) = e1 (b.H 1 (a.H 1 x))
  d1 (x) : C.d (show (1:ℤ)+1=2 from rfl) (e1 x) = e2 (c.H 1 x)

namespace Shape

variable {a : T ⟶ₖ Z} {b : Z ⟶ₖ M} {c : M ⟶ₖ B}
  {t : T ⟶ₖ T} {z : Z ⟶ₖ Z} {m : M ⟶ₖ M} {n : B ⟶ₖ B}
  (s : Shape a b c t z m n ν)
include s

private lemma inj_b {i : ℤ} (h : i ≠ 2) : Injective (b.H i) :=
  inj_of_exact_zero (s.ses.exact_left (sub_add_cancel i 1)) (s.ssB _ (by omega))

private lemma ssZ {i : ℤ} (h : i ≠ 1) (k : i ≠ 2) : Subsingleton (Z.H i) := by
  have := s.ssM i h
  exact (s.inj_b k).subsingleton

private lemma inj_π {i : ℤ} (h : i ≠ 2) (k : i ≠ 3) : Injective ((fiber.π a).H i) :=
  inj_of_exact_zero ((fiber.les a).left (sub_add_cancel i 1)) (s.ssZ (by omega) (by omega))

private lemma surj_δ {i j : ℤ} (h : i+1=j) (k : j ≠ 1) :
    Surjective (fiber.δ a h) :=
  surj_of_exact_zero ((fiber.les a).left h) (s.ssT _ k)

private lemma degree1 : Match ((fiber.map t z s.ha).H 1) (ν.H 0) := by
  refine present (.id _) (s.e0.toAddMonoidHom.comp ((fiber.π a).H 1)) ((fiber.map t z s.ha).H 1)
    (fun x => ⟨x,rfl⟩) ?_ ?_ (fun _ => rfl) ?_
  · intro x
    obtain ⟨x,rfl⟩ := s.e0.surjective x
    rw [cycle_iff (show (0:ℤ)+1=1 from rfl), s.d0, AddEquiv.map_eq_zero_iff,
      map_eq_zero_iff _ (s.inj_b (by decide)), (fiber.les a).mid]
    exact exists_congr fun _ => s.e0.injective.eq_iff.symm
  · intro r
    constructor
    · rintro h
      obtain ⟨x,hx⟩ := (bdry_iff (show (-1:ℤ)+1=0 from rfl) _).mp h
      have : x = 0 := (s.ssC (by decide) (by decide) (by decide)).elim ..
      rw [this, map_zero] at hx
      exact (map_eq_zero_iff _ (s.inj_π (by decide) (by decide))).mp
        (s.e0.map_eq_zero_iff.mp hx.symm)
    · intro h
      rw [AddMonoidHom.id_apply] at h
      rw [h, map_zero, bdry_iff (show (-1:ℤ)+1=0 from rfl)]
      exact ⟨0,map_zero _⟩
  · intro r
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [s.phi0, ← AddMonoidHom.comp_apply, ← Hom.comp_H,
      fiber.π_map, Hom.comp_H, AddMonoidHom.comp_apply]

private lemma degree2 : Match ((fiber.map t z s.ha).H 2) (ν.H 1) := by
  refine present (fiber.δ a rfl) (s.e1.toAddMonoidHom.comp (b.H 1)) (z.H 1)
    (s.surj_δ _ (by decide)) ?_ ?_ (fiber.naturality _ _ _ _) ?_
  · intro x
    obtain ⟨x,rfl⟩ := s.e1.surjective x
    rw [cycle_iff (show (1:ℤ)+1=2 from rfl), s.d1, AddEquiv.map_eq_zero_iff, s.ses.les.mid]
    exact exists_congr fun _ => s.e1.injective.eq_iff.symm
  · intro r
    rw [bdry_iff (show (0:ℤ)+1=1 from rfl), (fiber.les a).right]
    rw [s.e0.surjective.exists]
    refine exists_congr fun _ => ?_
    rw [s.d0, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, s.e1.injective.eq_iff,
      (s.inj_b (by decide)).eq_iff]
  · intro r
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [s.phi1, ← AddMonoidHom.comp_apply, ← Hom.comp_H, s.hb, Hom.comp_H,
      AddMonoidHom.comp_apply]

private lemma degree3 : Match ((fiber.map t z s.ha).H 3) (ν.H 2) := by
  have f : (1:ℤ)+1=2 := rfl
  have g : (2:ℤ)+1=3 := rfl
  refine present ((fiber.δ a g).comp (s.ses.δ f)) s.e2.toAddMonoidHom (n.H 1)
    ((s.surj_δ g (by decide)).comp (surj_of_exact_zero (s.ses.exact_left f)
      (s.ssM _ (by decide)))) ?_ ?_ ?_ (fun _ => (s.phi2 _).symm)
  · intro x
    rw [cycle_iff g]
    exact iff_of_true ((s.ssC (by decide) (by decide) (by decide)).elim ..) (s.e2.surjective x)
  · intro r
    have inj := inj_of_exact_zero ((fiber.les a).right g) (s.ssT _ (by decide))
    rw [bdry_iff f, AddMonoidHom.comp_apply, map_eq_zero_iff _ inj, s.ses.les.right,
      s.e1.surjective.exists]
    refine exists_congr fun _ => ?_
    rw [s.d1, AddEquiv.coe_toAddMonoidHom, s.e2.injective.eq_iff]
  · intro r
    rw [AddMonoidHom.comp_apply, s.ses.naturality s.ses z m n s.hb s.hc]
    exact fiber.naturality _ _ _ _ _

lemma total (i : ℤ) : Match ((fiber.map t z s.ha).H i) (ν.H (i-1)) := by
  by_cases h1 : i = 1
  · subst i; exact s.degree1
  by_cases h2 : i = 2
  · subst i; exact s.degree2
  by_cases h3 : i = 3
  · subst i; exact s.degree3
  have := s.ssT i h1
  have : Subsingleton (C.E (i-1)) := s.ssC (by omega) (by omega) (by omega)
  exact Match.zero (s.inj_π h2 h3).subsingleton inferInstance

end Shape
end OAI.AlgebraicGeometry.FunctionFieldBSD.Syn.Chase
