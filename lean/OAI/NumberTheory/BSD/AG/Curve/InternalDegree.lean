module
public import OAI.NumberTheory.BSD.AG.Curve.PointDiv
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Internal degree and point classes

We state the remaining unary curve inputs to Picard law and
rigidity:
* Field-theoretic degree calculus and Riemann-Roch (`FieldAPI`),
  before constructing a group law.
* Identification of degree-one classes with points, locally
  over the base (`PicAPI`).

Also some deductions including a criterion for local triviality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve

open RankCircuits.EC (Geo)
open scoped Ring

namespace Model

open Module (finrank)

variable {E : Geo} {m : Model E} {S T : Space}
variable {A B K F : Type} [CommRing A] [CommRing B] [Field K] [Field F]

def h (L : Line (m.over (Spec K))) : ℤ := finrank K L.Γ

theorem h_iso {L M : Line (m.over (Spec K))} (e : L.Iso M) : h L = h M :=
  congrArg Int.ofNat (e.Γ.restrictScalars K).finrank_eq

/-- Degree via h minus dual h. -/
def deg (L : Line (m.over (Spec K))) : ℤ := h L - h (-L)

@[simp] theorem deg_neg (L : Line (m.over (Spec K))) :
    deg (-L) = -deg L := by rw [deg, deg, neg_sub, neg_neg]

@[simp] theorem deg_zero : deg (0 : Line (m.over (Spec K))) = 0 := by
  rw [deg, neg_zero, sub_self]

theorem deg_iso {L M : Line (m.over (Spec K))} (e : L.Iso M) : deg L = deg M :=
  congrArg₂ (· - ·) (h_iso e) (h_iso e.neg)

/-- Constant fiber degree. -/
def Has (L : Line (m.over S)) (d : ℤ) : Prop :=
  ∀ ⦃K : Type⦄ [Field K] [IsAlgClosed K] [Smooth E K] (g : Hom (Spec K) S),
    deg (L.pull (m.bc g)) = d

/-- The field degree package required at a particular good field.
The wrapper API provides this uniformly. -/
structure FieldData (m : Model E) (K : Type) [Field K] : Prop where
  bc (L : Line (m.over (Spec K))) {F : Type} [Field F]
      (g : Hom (Spec F) (Spec K)) :
    deg (L.pull (m.bc g)) = deg L
  add (L M : Line (m.over (Spec K))) : deg (L+M) = deg L + deg M
  point {p : Hom (Spec K) m.C} {L : Line (m.over (Spec K))} {s}
      (h : m.PointDiv p L s) : deg L = 1
  finite (L : Line (m.over (Spec K))) : Module.Finite K L.Γ
  rank {L : Line (m.over (Spec K))} (hd : 0 < deg L) : h L = deg L
  nonneg {L : Line (m.over (Spec K))} {s} :
    L.Section s → s ≠ 0 → 0 ≤ deg L
  unit {L : Line (m.over (Spec K))} {s} :
    L.Section s → s ≠ 0 → deg L = 0 → IsUnit s
  generate {L : Line (m.over (Spec K))} (hd : 2 ≤ deg L)
      {R : LR} (p : m.over (Spec K) R) :
    ∃ s, L.Section s ∧ IsUnit (s p)
  mul_ne {L M : Line (m.over (Spec K))} {s t} :
    L.Section s → M.Section t → s ≠ 0 → t ≠ 0 → s*t ≠ 0

class FieldAPI : Prop where
  data {E : Geo} (m : Model E) (K : Type) [Field K] [Smooth E K] : FieldData m K

class PicAPI : Prop where
  surj {E : Geo} {m : Model E} {A : Type} [CommRing A] [Smooth E A]
      {L : Line (m.over (Spec A))} (h : Has L 1) :
    Around A (fun f => ∃ p s, m.PointDiv p (L.pull (m.bc (Spec.map f))) s)
  inj {E : Geo} {m : Model E} {A : Type} [CommRing A] [IsLocalRing A] [Smooth E A]
      {L : Line (m.over (Spec A))} {p q : Hom (Spec A) m.C} {s t} :
    m.PointDiv p L s → m.PointDiv q L t → p = q

variable {d e : ℤ}

theorem Has.bc {L : Line (m.over S)} (h : Has L d) (g : Hom T S) :
    Has (L.pull (m.bc g)) d :=
  fun _ _ _ _ f => h (g.comp f)

theorem Has.of_cl {L M : Line (m.over S)} (h : Has L d) (e : Pic.cl L = Pic.cl M) :
    Has M d := by
  obtain ⟨i⟩ := Pic.cl_eq.mp e
  intro K _ _ _ g
  exact (deg_iso (i.symm.pull _)).trans (h g)

variable [FieldAPI]

theorem field (m : Model E) (K : Type) [Field K] [Smooth E K] : FieldData m K :=
  FieldAPI.data m K

section

variable [Smooth E K]

def degHom (m : Model E) (K : Type) [Field K] [Smooth E K] :
    Line (m.over (Spec K)) →+ ℤ where
  toFun := deg
  map_zero' := deg_zero
  map_add' := (m.field K).add

@[simp] theorem degHom_apply (L : Line (m.over (Spec K))) : m.degHom K L = deg L := rfl

@[simp] theorem deg_theta : deg (m.thetaO (Spec K)) = 1 := (m.field K).point (m.thetaDiv _)

variable (L M : Line (m.over (Spec K)))

@[simp] theorem deg_add : deg (L+M) = deg L + deg M :=
  (m.field K).add L M

@[simp] theorem deg_sub : deg (L-M) = deg L - deg M :=
  map_sub (m.degHom K) L M

@[simp] theorem deg_nsmul (n : ℕ) : deg (n • L) = n * deg L := by
  simpa using map_nsmul (m.degHom K) n L

@[simp] theorem deg_zsmul (n : ℤ) : deg (n • L) = n * deg L := by
  simpa using map_zsmul (m.degHom K) n L

def pdeg : Pic (m.over (Spec K)) →+ ℤ :=
  Pic.lift (m.degHom K) deg_iso

@[simp] theorem pdeg_cl : pdeg (Pic.cl L) = deg L := rfl

@[simp] theorem pdeg_bc [Smooth E F] (g : Hom (Spec F) (Spec K))
    (x : Pic (m.over (Spec K))) :
    pdeg (Pic.pull (m.bc g) x) = pdeg x := by
  obtain ⟨L,rfl⟩ := Pic.cl_surjective x
  exact (m.field K).bc L g

theorem has_field : Has L (deg L) :=
  fun _ _ _ _ => (m.field K).bc L

end

/-- The corresponding degree predicate on classes. -/
def HasClass (x : Pic (m.over S)) (d : ℤ) : Prop :=
  ∀ ⦃K : Type⦄ [Field K] [IsAlgClosed K] [Smooth E K] (g : Hom (Spec K) S),
    pdeg (Pic.pull (m.bc g) x) = d

namespace HasClass

variable {x y : Pic (m.over S)}

theorem bc (h : HasClass x d) (g : Hom T S) :
    HasClass (Pic.pull (m.bc g) x) d := by
  intro K _ _ _ f
  rw [← Pic.pull_comp]
  exact h (g.comp f)

theorem zero : HasClass (0 : Pic (m.over S)) 0 := by intro K _ _ _ g; simp

theorem add (h : HasClass x d) (k : HasClass y e) : HasClass (x+y) (d+e) := by
  intro K _ _ _ g; rw [map_add, map_add, h g, k g]

theorem neg (h : HasClass x d) : HasClass (-x) (-d) := by
  intro K _ _ _ g; rw [map_neg, map_neg, h g]

theorem sub (h : HasClass x d) (k : HasClass y e) : HasClass (x-y) (d-e) := by
  intro K _ _ _ g; rw [map_sub, map_sub, h g, k g]

theorem zsmul (h : HasClass x d) (n : ℤ) : HasClass (n • x) (n*d) := by
  intro K _ _ _ g; rw [map_zsmul, map_zsmul, h g, smul_eq_mul]

@[simp] theorem cl {L : Line (m.over S)} : HasClass (Pic.cl L) d ↔ Has L d := .rfl

theorem eval [Smooth E K] (h : HasClass x d) (g : Hom (Spec K) S) :
    pdeg (Pic.pull (m.bc g) x) = d := by
  have := Smooth.baseChange E K (AlgebraicClosure K)
  rw [← pdeg_bc (Spec.map (algebraMap K (AlgebraicClosure K)))]
  exact h.bc g _

end HasClass

theorem Has.eval [Smooth E K] {L : Line (m.over S)} (h : Has L d) (g : Hom (Spec K) S) :
    deg (L.pull (m.bc g)) = d := (HasClass.cl.mpr h).eval g

theorem PointDiv.has {p : Hom S m.C} {L : Line (m.over S)} {s}
    (h : m.PointDiv p L s) : Has L 1 :=
  fun K _ _ _ g => (m.field K).point (h.bc g)

theorem has_theta : Has (m.thetaO S) 1 := (m.thetaDiv S).has

variable [CartierAPI] [Smooth E A]

theorem cp_has (p : Hom (Spec A) m.C) : HasClass (m.cp p) 1 :=
  (m.pointDiv p).has

@[simp] theorem pdeg_cp [Smooth E K] (p : Hom (Spec K) m.C) : pdeg (m.cp p) = 1 :=
  (m.field K).point (m.pointDiv p)

variable [PicAPI]

theorem HasClass.represent {x : Pic (m.over (Spec A))} (h : HasClass x 1) :
    Around A (fun f => ∃ p, m.cp p = Pic.pull (m.bc (Spec.map f)) x) := by
  obtain ⟨L,rfl⟩ := Pic.cl_surjective x
  refine (PicAPI.surj (HasClass.cl.mp h)).mono ?_
  rintro B _ f ⟨p,s,hp⟩
  have := Smooth.map E f
  exact ⟨p,hp.cl.symm⟩

theorem HasClass.cp [IsLocalRing A] {x : Pic (m.over (Spec A))} (h : HasClass x 1) :
    ∃ p, m.cp p = x := by
  have := h.represent.local_id
  rw [Spec.map_id, m.bc_id, Pic.pull_id] at this
  exact this

omit [FieldAPI] in
theorem cp_injective : Function.Injective (m.cp (S := Spec A)) := by
  intro p q h
  obtain ⟨s,hs⟩ := (m.cl_cp (p := q)).mp (show Pic.cl (m.divisor p) = _ from h)
  refine Hom.ext _ _ ?_
  intro R i
  have := Smooth.map E i
  have e := PicAPI.inj ((m.pointDiv p).bc (Spec.map i)) (hs.bc (Spec.map i))
  exact congrArg (fun g : Hom (Spec R) m.C => g (RingHom.id _ : Spec R R)) e

/-- Trivial over test local rings implies trivial locally on the base. -/
theorem around_zero (x : Pic (m.over (Spec A)))
    (h : ∀ (R : LR) (i : Spec A R), Pic.pull (m.bc (Spec.map i)) x = 0) :
    Around A (fun f => Pic.pull (m.bc (Spec.map f)) x = 0) := by
  have hx : HasClass x 0 := by
    intro K _ _ _ g
    rw [← Spec.map_ring g, h (LR.of K), map_zero]
  have hp := hx.add (cp_has (m.zero (Spec A)))
  rw [zero_add] at hp
  refine hp.represent.mono ?_
  rintro B _ f ⟨p,he⟩
  have := Smooth.map E f
  rw [map_add, cp_pull, zero_comp] at he
  have e : p = m.zero (Spec B) := by
    refine Hom.ext _ _ ?_
    intro R i
    have := Smooth.map E i
    have t := congrArg (Pic.pull (m.bc (Spec.map i))) he
    rw [cp_pull, map_add, cp_pull, ← Pic.pull_comp,
      ← bc_comp, ← Spec.map_comp, h R, zero_add] at t
    exact congrArg (fun g : Hom (Spec R) m.C => g (RingHom.id _ : Spec R R)) (cp_injective t)
  rwa [e, eq_comm, add_eq_right] at he

end Model
end OAI.NumberTheory.BSD.AG.Curve
