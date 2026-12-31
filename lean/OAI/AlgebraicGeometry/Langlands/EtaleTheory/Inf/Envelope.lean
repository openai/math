module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Infinitesimal envelopes

Auxiliary algebra for the comparison morphism.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

variable {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  (s : R) (d : ℕ) (x : R →+* A) (I : Type)

/-- Quotient of `A` modulo `s`. -/
def Red : Type := A ⧸ Ideal.span {x s}

namespace Red

instance : CommRing (Red s x) := inferInstanceAs (CommRing (_ ⧸ _))

def mk : A →+* Red s x := Ideal.Quotient.mk _

lemma surj : Function.Surjective (mk s x) := Ideal.Quotient.mk_surjective

lemma mk_eq_zero (a : A) : mk s x a = 0 ↔ x s ∣ a :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

lemma mk_s : mk s x (x s) = 0 := (mk_eq_zero s x _).2 dvd_rfl

def lift (f : A →+* B) (h : f (x s) = 0) : Red s x →+* B :=
  Ideal.Quotient.lift _ f (fun _ ha ↦
    (show Ideal.span {x s} ≤ RingHom.ker f from (Ideal.span_singleton_le_iff_mem _).mpr h) ha)

lemma lift_mk (f : A →+* B) (h : f (x s) = 0) (a : A) : lift s x f h (mk s x a) = f a := rfl

end Red

def test : MvPolynomial (I × A) R →+* Red s x :=
  MvPolynomial.eval₂Hom ((Red.mk s x).comp x) (fun i ↦ Red.mk s x i.2)

def rel : Ideal (MvPolynomial (I × A) R) :=
  Ideal.span {MvPolynomial.C s} ⊔ RingHom.ker (test s x I) ^ d

/-- The universal `I`-tuple of polynomial lifts of (the elements of) `A`
agreeing with the tautological map modulo an ideal with `d`th power zero.
All mod `s`. See `lift`. -/
def Env : Type := MvPolynomial (I × A) R ⧸ rel s d x I

namespace Env

instance : CommRing (Env s d x I) := inferInstanceAs (CommRing (_ ⧸ _))

def mk : MvPolynomial (I × A) R →+* Env s d x I := Ideal.Quotient.mk _

lemma surj : Function.Surjective (mk s d x I) := Ideal.Quotient.mk_surjective

lemma mk_eq_zero (p) : mk s d x I p = 0 ↔ p ∈ rel s d x I :=
  Ideal.Quotient.eq_zero_iff_mem

def c : R →+* Env s d x I := (mk s d x I).comp MvPolynomial.C

lemma c_s : c s d x I s = 0 :=
  (mk_eq_zero ..).2 ((show Ideal.span {_} ≤ rel s d x I from le_sup_left) <|
    Ideal.subset_span (Set.mem_singleton _))

def v (i : I) (a : A) : Env s d x I := mk s d x I (MvPolynomial.X (i,a))

lemma ext {s : R} {d : ℕ} {x : R →+* A} {I : Type}
    {f g : Env s d x I →+* B}
    (hc : ∀ r, f (c s d x I r) = g (c s d x I r))
    (hv : ∀ i a, f (v s d x I i a) = g (v s d x I i a)) : f = g := by
  have : f.comp (mk s d x I) = g.comp (mk s d x I) :=
    MvPolynomial.ringHom_ext hc (fun _ ↦ hv _ _)
  ext z
  obtain ⟨p,rfl⟩ := surj s d x I z
  exact DFunLike.congr_fun this p

instance : Subsingleton (Env s 0 x I) where
  allEq z z' := sub_eq_zero.mp (by
    obtain ⟨p,hp⟩ := surj s 0 x I (z - z')
    rw [← hp, mk_eq_zero]
    simp [rel, Ideal.one_eq_top])

section lift

variable (r : R →+* B) (w : I → A → B) (p : B →+* C) (f : A →+* C)
  (hs : r s = 0) (hc : ∀ t, p (r t) = f (x t)) (hv : ∀ i a, p (w i a) = f a)
  (hn : RingHom.ker p ^ d = ⊥)

include hs hc hv hn in
lemma lifts : rel s d x I ≤ RingHom.ker (MvPolynomial.eval₂Hom r (fun ia ↦ w ia.1 ia.2)) := by
  let g := MvPolynomial.eval₂Hom r (fun ia : I × A ↦ w ia.1 ia.2)
  let h := Red.lift s x f (by rw [← hc,hs,map_zero])
  have e : p.comp g = h.comp (test s x I) := by
    refine MvPolynomial.ringHom_ext (fun t ↦ ?_) (fun ia ↦ ?_)
    · simpa [test,g,h,Red.lift_mk] using hc t
    · simpa [test,g,h,Red.lift_mk] using hv ia.1 ia.2
  have j : Ideal.map g (RingHom.ker (test s x I)) ≤ RingHom.ker p := by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    change test s x I y = 0 at hy
    change p.comp g y = 0
    rw [e,RingHom.comp_apply,hy,map_zero]
  rw [rel,sup_le_iff,Ideal.span_singleton_le_iff_mem]
  refine ⟨by simpa using hs, ?_⟩
  change _ ≤ Ideal.comap g ⊥
  rw [← Ideal.map_le_iff_le_comap,Ideal.map_pow]
  exact (Ideal.pow_right_mono j _).trans hn.le

def lift : Env s d x I →+* B :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom r (fun ia ↦ w ia.1 ia.2)) (fun _ h ↦ lifts s d x I r w p f hs hc hv hn h)

lemma lift_c (t) : lift s d x I r w p f hs hc hv hn (c s d x I t) = r t :=
  MvPolynomial.eval₂Hom_C ..

lemma lift_v (i a) : lift s d x I r w p f hs hc hv hn (v s d x I i a) = w i a :=
  MvPolynomial.eval₂Hom_X' ..

end lift

def red : Env s (d+1) x I →+* Red s x :=
  Ideal.Quotient.lift _ (test s x I) <| by
    change rel s (d+1) x I ≤ RingHom.ker _
    rw [rel,sup_le_iff,Ideal.span_singleton_le_iff_mem]
    exact ⟨by simp [test,Red.mk_s], Ideal.pow_le_self (by omega)⟩

lemma red_mk (p) : red s d x I (mk s (d+1) x I p) = test s x I p := rfl

lemma red_c (r) : red s d x I (c s (d+1) x I r) = Red.mk s x (x r) := by
  simp [c,red_mk,test]

lemma red_v (i a) : red s d x I (v s (d+1) x I i a) = Red.mk s x a := by
  simp [v,red_mk,test]

lemma red_surj [Nonempty I] : Function.Surjective (red s d x I) := by
  intro z
  obtain ⟨a,rfl⟩ := Red.surj s x z
  exact ⟨_, red_v s d x I (Classical.ofNonempty) a⟩

lemma ker_red : RingHom.ker (red s d x I) =
    Ideal.map (mk s (d+1) x I) (RingHom.ker (test s x I)) :=
  (Ideal.map_comap_of_surjective _ (surj _ _ _ _) _).symm

lemma nil : RingHom.ker (red s d x I) ^ (d+1) = ⊥ := by
  rw [ker_red,← Ideal.map_pow]
  refine bot_unique (Ideal.map_le_iff_le_comap.mpr ?_)
  intro y hy
  exact (mk_eq_zero ..).mpr ((show _ ≤ rel s (d+1) x I from le_sup_right) hy)

section push

variable {s d} {t : R} {e : ℕ} {I} {J : Type}
  (y : R →+* B) (f : A →+* B) (h : ∀ r, f (x r) = y r) (g : I → J)
  (hs : t ∣ s)

def push (hd : e ≤ d) : Env s d x I →+* Env t e y J :=
  match e with
  | 0 => {
      toFun := fun _ ↦ 0
      map_one' := Subsingleton.elim ..
      map_zero' := rfl
      map_mul' := fun _ _ ↦ Subsingleton.elim ..
      map_add' := fun _ _ ↦ Subsingleton.elim .. }
  | e+1 =>
    lift s d x I (c t _ y J) (fun i a ↦ v t _ y J (g i) (f a))
      (red t _ y J) ((Red.mk t y).comp f)
      (zero_dvd_iff.mp (c_s t _ y J ▸ map_dvd _ hs))
      (fun r ↦ by rw [red_c, RingHom.comp_apply, h])
      (fun _ _ ↦ red_v ..)
      (bot_unique ((Ideal.pow_le_pow_right hd).trans (nil t _ y J).le))

lemma push_c (hd : e ≤ d) (r) :
    push x y f h g hs hd (c s d x I r) = c t e y J r := by
  cases e
  · exact Subsingleton.elim ..
  · simp [push,lift_c]

lemma push_v (hd : e ≤ d) (i a) :
    push x y f h g hs hd (v s d x I i a) = v t e y J (g i) (f a) := by
  cases e
  · exact Subsingleton.elim ..
  · simp [push,lift_v]

end push

def cut : Env s (d+1) x I →+* Env s d x I :=
  push x x (RingHom.id _) (fun _ ↦ rfl) id dvd_rfl (Nat.le_succ _)

lemma cut_mk (p) : cut s d x I (mk s (d+1) x I p) = mk s d x I p := by
  refine DFunLike.congr_fun (f := (cut ..).comp (mk ..)) ?_ p
  apply MvPolynomial.ringHom_ext
  · exact fun _ ↦ push_c ..
  · exact fun _ ↦ push_v ..

lemma cut_surj : Function.Surjective (cut s d x I) := by
  intro z
  obtain ⟨p,rfl⟩ := surj s d x I z
  exact ⟨_, cut_mk ..⟩

lemma ker_cut_le : RingHom.ker (cut s d x I) ≤ RingHom.ker (red s d x I) ^ d := by
  rw [ker_red, ← Ideal.map_pow]
  rw [← Ideal.map_comap_of_surjective _ (surj _ _ _ _) (RingHom.ker (cut s d x I)),
    Ideal.map_le_iff_le_comap]
  have h : Ideal.comap (mk ..) (RingHom.ker (cut s d x I)) = rel s d x I := by
    ext p
    simp [cut_mk,mk_eq_zero]
  rw [h,rel,sup_le_iff,Ideal.span_singleton_le_iff_mem]
  refine ⟨?_, Ideal.le_comap_map⟩
  rw [Ideal.mem_comap,show mk s (d+1) x I (MvPolynomial.C s) = 0 from c_s s (d+1) x I]
  exact Ideal.zero_mem _

end Env

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf
