module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.Gluing

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Filtered classes
-/
open LaurentPolynomial
open Polynomial hiding C eval₂
variable {R S : Type} [CommRing R] [CommRing S]
open Matrix
variable {n : Type} [DecidableEq n] [Fintype n] {d : ℕ}

namespace LaurentComplex
variable (U : LaurentComplex R d n)

/-- A filtered cycle. -/
structure At (p : ℤ) (a f : Col n R) : Prop extends U.Cycle a f where
  ha : a ∈ U.step (p-1)
  hf : f ∈ U.step p

namespace At
variable {U} {a f b g : Col n R} {p q : ℤ}

lemma mono (h : U.At p a f) (l : q ≤ p) : U.At q a f :=
  ⟨h.toCycle, U.step_anti (by omega) h.ha, U.step_anti l h.hf⟩

lemma zero : U.At p 0 0 :=
  ⟨Cycle.zero, Submodule.zero_mem _, Submodule.zero_mem _⟩

lemma add (h : U.At p a f) (k : U.At p b g) : U.At p (a+b) (f+g) :=
  ⟨h.toCycle.add k.toCycle, Submodule.add_mem _ h.ha k.ha, Submodule.add_mem _ h.hf k.hf⟩

lemma sub (h : U.At p a f) (k : U.At p b g) : U.At p (a-b) (f-g) :=
  ⟨h.toCycle.sub k.toCycle, Submodule.sub_mem _ h.ha k.ha, Submodule.sub_mem _ h.hf k.hf⟩

lemma smul (h : U.At p a f) (c : R) : U.At p (c • a) (c • f) :=
  ⟨h.toCycle.smul _, Submodule.smul_of_tower_mem _ _ h.ha, Submodule.smul_of_tower_mem _ _ h.hf⟩

end At

/-- Filtered cohomology in low coordinates. -/
def F (p : ℤ) : Submodule R (Idx n d → R) where
  carrier := {v | ∃ x f, Plus x ∧ U.At p (pack 0 v + U.D x) f}
  zero_mem' := ⟨0, 0, Caps.zero, by rw [map_zero, map_zero, add_zero]; exact At.zero⟩
  add_mem' := by
    rintro _ _ ⟨x,f,hx,h⟩ ⟨y,g,hy,k⟩
    exact ⟨x+y, f+g, hx.add hy, by rw [map_add, map_add, add_add_add_comm]; exact h.add k⟩
  smul_mem' := by
    rintro c _ ⟨x,f,hx,h⟩
    exact ⟨c • x, c • f, hx.smul _, by rw [map_smul, map_smul, ← smul_add]; exact h.smul _⟩

lemma F_anti : Antitone U.F := by
  rintro _ _ l _ ⟨x,f,hx,h⟩
  exact ⟨x,f,hx,h.mono l⟩

/-- Strictness property needed below; analytic. -/
def Strict : Prop :=
  ∀ ⦃p x f⦄, Plus x → U.At p (U.D x) f → x ∈ U.step p

namespace Reg
variable {U} [Algebra ℚ R] (r : U.Reg) {p : ℤ}
include r

lemma cl_mem {a f} (h : U.At p a f) : U.cl a ∈ U.F p :=
  ⟨_, f, U.solve_plus a, by rw [r.pack_cl h.plus, sub_add_cancel]; exact h⟩

lemma mem_F {v} :
    v ∈ U.F p ↔ ∃ a f, U.At p a f ∧ U.cl a = v := by
  constructor
  · rintro ⟨x,f,hx,h⟩
    exact ⟨_, f, h, by rw [r.cl_add, r.cl_pack, r.cl_D hx, add_zero]⟩
  · rintro ⟨a,f,h,rfl⟩; exact r.cl_mem h

lemma F_top (h : ∀ i, p ≤ U.grade i) : U.F p = ⊤ :=
  eq_top_iff.mpr fun v _ =>
    r.mem_F.mpr ⟨_, _, ⟨r.cycle_pack v,
      U.step_all (fun i => by have := h i; omega) _, U.step_all h _⟩, r.cl_pack v⟩

lemma F_bot (h : ∀ i, U.grade i < p-1) : U.F p = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  obtain ⟨a,f,ha,rfl⟩ := r.mem_F.mp hv
  rw [U.step_zero h ha.ha, r.cl_zero]
  exact Submodule.zero_mem _
