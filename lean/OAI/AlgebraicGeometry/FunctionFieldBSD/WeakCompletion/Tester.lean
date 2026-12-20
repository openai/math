module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.WC
public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.RingPushout
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Interpolation

/-!
# Affine probes evaluated on weak tests

Given an affine scheme `Spec A` over `Spec K`, its functor on weakly complete
rings over a fixed `K`-algebra `R` is represented by the dagger completion
of the base-changed algebra.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

variable {p : ℕ} {K A R T S : Type} [CommRing K] [CommRing A] [CommRing R]
    [CommRing T] [CommRing S]

lemma over_comp {a : K →+* A} {s : K →+* R} {i : R →+* T} {x : A →+* T}
    (h : x.comp a = i.comp s) (φ : T →+* S) :
    (φ.comp x).comp a = (φ.comp i).comp s := by rw [RingHom.comp_assoc,h]; rfl

structure Tester (p : ℕ) (s : K →+* R) (a : K →+* A) where
  Alg : Type
  [ring : CommRing Alg]
  base : R →+* Alg
  point : A →+* Alg
  push : RingPushout a s point base

attribute [instance] Tester.ring

namespace Tester

open DaggerRing

variable {s : K →+* R} {a : K →+* A} (F : Tester p s a)

instance : Nonempty (Tester p s a) := by
  obtain ⟨_,_,_,_,h⟩ := RingPushout.mount a s
  exact ⟨⟨_,_,_,h⟩⟩

abbrev W := DaggerRing p F.Alg

def i : R →+* F.W := (unit p _).comp F.base

def x : A →+* F.W := (unit p _).comp F.point

lemma over : F.x.comp a = F.i.comp s := over_comp F.push.eq _

lemma wc : WC p F.W := DaggerRing.wc ..

lemma test (ha : a.Flat) (hR : WTest p R) : WTest p F.W := by
  let := F.base.toAlgebra
  have : Module.Flat R F.Alg := RingPushout.flat F.push ha
  exact DaggerRing.test (hR.regularFlat _)

lemma ext (t : WC p T) {f g : F.W →+* T}
    (hi : f.comp F.i = g.comp F.i) (hx : f.comp F.x = g.comp F.x) : f = g := by
  apply t.hom_ext
  exact RingHom.congr_fun (RingPushout.uniq F.push (u := f.comp _) (v := g.comp _) hx hi)

section

variable (t : WC p T) (i : R →+* T) (x : A →+* T) (h : x.comp a = i.comp s)

include h t in
lemma exists_eval : ∃ φ : F.W →+* T, φ.comp F.i = i ∧ φ.comp F.x = x := by
  obtain ⟨g,rfl,rfl⟩ := RingPushout.liftExists F.push _ _ h
  exact ⟨t.lift g,by rw [Tester.i,← RingHom.comp_assoc,t.lift_comp_unit],
    by rw [Tester.x,← RingHom.comp_assoc,t.lift_comp_unit]⟩

def eval : F.W →+* T := (F.exists_eval t i x h).choose

lemma eval_i : (F.eval t i x h).comp F.i = i :=
  (F.exists_eval t i x h).choose_spec.1

lemma eval_x : (F.eval t i x h).comp F.x = x :=
  (F.exists_eval t i x h).choose_spec.2

lemma eval_nat (d : WC p S) (φ : T →+* S) :
    φ.comp (F.eval t i x h) = F.eval d (φ.comp i) (φ.comp x) (over_comp h φ) :=
  F.ext d (by rw [RingHom.comp_assoc,eval_i,eval_i])
    (by rw [RingHom.comp_assoc,eval_x,eval_x])

end

lemma eval_self : F.eval F.wc F.i F.x F.over = .id _ :=
  F.ext F.wc (F.eval_i ..) (F.eval_x ..)

end Tester
end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer
