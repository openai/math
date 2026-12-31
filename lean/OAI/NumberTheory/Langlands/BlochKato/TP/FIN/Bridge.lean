module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Hilt
import Mathlib.Tactic.Abel

/-!
## The FIN kernel argument

After localization. In a Hilt, we have
* exam represented by a pair (t,y) with d y=flash t.
* visible y in Q : y∈obs ∩ image d.
* engine output: obs injections solve periodic equation uniquely.
* Our map into the Hilt target uses y+μ t modulo read.
* Hilt compared in Q using obs.

This gives the two conclusions (inclusion; bijection, if strict).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Function

variable {R : Type} [Ring R]

structure Bridge (J : Hilt R) where
  P : Ob R
  Q : Ob R
  d : P →ₗ[R] Q
  read : Submodule R P
  obs : Submodule R Q
  a : J.A →ₗ[R] P
  b : J.B →ₗ[R] Q
  T : Ob R
  μ : T →ₗ[R] P
  flash : T →ₗ[R] Q
  E : Ob R
  nom : E →ₗ[R] T
  paper : E →ₗ[R] P

namespace Bridge
variable {J : Hilt R} (F : Bridge J)

def base := F.paper + F.μ ∘ₗ F.nom
/-- This equals minus the edge period. -/
def beta := F.flash + F.d ∘ₗ F.μ

structure Settled : Prop where
  send (x) : x ∈ F.read → F.d x ∈ F.obs
  period (t) : F.beta t ∈ F.obs
  solve (y) : y ∈ F.obs → y ∈ LinearMap.range F.d →
    ∃! t, y - F.beta t ∈ F.read.map F.d
  rigid (x) : x ∈ F.read → F.d x = 0 → x = 0


structure Rules : Prop where
  exam (t y) : F.d y = F.flash t ↔ ∃ e, F.nom e = t ∧ F.paper e = y
  joint (e) : F.nom e = 0 → F.paper e = 0 → e = 0
  cover (y) : ∃ a, F.a a - y ∈ F.read
  zero (a) : F.a a ∈ F.read → J.o a = 0
  move (a) : F.b (J.d a) = F.d (F.a a)
  ample (f) : F.b (J.f f) ∈ F.obs

structure Strict : Prop extends F.Rules where
  reflect (a) : J.o a = 0 → F.a a ∈ F.read
  lift (b) : F.b b ∈ F.obs → b ∈ LinearMap.range J.f

namespace Rules
variable {F} (G : F.Rules)
include G

lemma exam_beta (t y) : F.d y = F.beta t ↔ ∃ e, F.nom e = t ∧ F.base e = y := by
  have key : F.d y = F.beta t ↔ F.d (y-F.μ t) = F.flash t := by
    rw [map_sub, sub_eq_iff_eq_add]; rfl
  rw [key,G.exam]
  constructor
  · rintro ⟨e,rfl,p⟩
    refine ⟨_,rfl,?_⟩
    rw [base,LinearMap.add_apply,LinearMap.comp_apply,p,sub_add_cancel]
  · rintro ⟨e,rfl,rfl⟩
    refine ⟨_,rfl,?_⟩
    rw [base,LinearMap.add_apply,LinearMap.comp_apply,add_sub_cancel_right]

lemma base_eq (e) : F.d (F.base e) = F.beta (F.nom e) :=
  (G.exam_beta ..).mpr ⟨e,rfl,rfl⟩

def rep (G : F.Rules) (e : F.E) := (G.cover (F.base e)).choose

lemma rep_ok (e) : F.a (G.rep e) - F.base e ∈ F.read :=
  (G.cover (F.base e)).choose_spec

lemma out_ok {e a} (h : F.a a - F.base e ∈ F.read) : J.o (G.rep e) = J.o a := by
  rw [← sub_eq_zero,← map_sub]; apply G.zero
  rw [map_sub]
  convert F.read.sub_mem (G.rep_ok e) h using 1
  rw [sub_sub_sub_cancel_right]

def proj (G : F.Rules) : F.E →ₗ[R] J.T where
  toFun e := J.o (G.rep e)
  map_add' x y := by
    rw [← map_add]
    apply G.out_ok
    rw [map_add,map_add,add_sub_add_comm]
    exact F.read.add_mem (G.rep_ok x) (G.rep_ok y)
  map_smul' r x := by
    rw [RingHom.id_apply,← map_smul]
    apply G.out_ok
    rw [map_smul,map_smul,← smul_sub]
    exact F.read.smul_mem _ (G.rep_ok x)

lemma proj_eq {e a} (h : F.a a - F.base e ∈ F.read) : G.proj e = J.o a :=
  G.out_ok h


/-- Engine recovers the period coordinate of a visible edge residual. -/
theorem le_range (S : F.Settled) : J.K ≤ LinearMap.range G.proj := by
  rintro _ ⟨a,ha,rfl⟩
  have vis : F.d (F.a a) ∈ F.obs := by
    obtain ⟨f,hf⟩ := (J.mem_Z).mp ha
    rw [← G.move, hf]
    exact G.ample f
  obtain ⟨t,⟨x,hx,eq⟩,-⟩ := S.solve _ vis ⟨_,rfl⟩
  obtain ⟨e,-,he⟩ := (G.exam_beta t (F.a a - x)).mp (by rw [map_sub,eq,sub_sub_cancel])
  exact ⟨e,G.proj_eq (by rw [he,sub_sub_cancel]; exact hx)⟩

end Rules

namespace Strict
variable {F} (G : F.Strict)

/-- Reverse by lift. -/
theorem range (S : F.Settled) : LinearMap.range G.toRules.proj = J.K := by
  refine le_antisymm ?_ (G.toRules.le_range S)
  rintro _ ⟨e,rfl⟩
  refine ⟨G.toRules.rep e, ?_, rfl⟩
  apply G.lift
  rw [G.move]
  have h := S.send _ (G.toRules.rep_ok e)
  rw [map_sub,G.toRules.base_eq] at h
  exact (F.obs.sub_mem_iff_left (S.period _)).mp h


theorem injective (S : F.Settled) : Injective G.toRules.proj := by
  rw [injective_iff_map_eq_zero]
  intro e he
  have r : F.base e ∈ F.read := by
    have h := F.read.sub_mem (G.reflect (G.toRules.rep e) he) (G.toRules.rep_ok e)
    rwa [sub_sub_cancel] at h
  have eq := G.toRules.base_eq e
  have t : F.nom e = 0 := by
    have vis := S.send _ r
    exact (S.solve _ vis ⟨_,rfl⟩).unique
      (by rw [eq,sub_self]; exact Submodule.zero_mem _)
      ⟨F.base e,r,by rw [map_zero,sub_zero]⟩
  rw [t,map_zero] at eq
  have v := S.rigid _ r eq
  rw [base, LinearMap.add_apply, LinearMap.comp_apply, t,map_zero,add_zero] at v
  exact G.joint _ t v

end Strict
end Bridge

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
