module
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Gallery
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Law
public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Variation
import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Reading

/-!
# Interpretation of gallery evaluations

Lattice and rank consequences at slot realizations; reads the score
inputs (horizontal fees and degree) at zero.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Gallery
open Sheet OAI.NumberTheory.HeckeWeil.AR
attribute [local instance_reducible] Scale.raw

variable {s : Kit} {G : Sheet} {Φ : s.N.Map G}
  [G.Tensor] [G.Rectangle] [G.Length] [Φ.Sym] [Φ.PP]
variable (g : Gallery Φ)

variable {C D : Type} [Fintype C] [Fintype D] (a : D ↪ C) (y : Φ.Link)

@[simp] theorem ends_lo (e : Ends (g.Tpl C y)) : (g.ends y e).lo = g.eval y e.lo := rfl

@[simp] theorem ends_hi (e : Ends (g.Tpl C y)) : (g.ends y e).hi = g.eval y e.hi := rfl

theorem shows (U : g.Tpl C y) : g.Shows C y (g.eval y U) := ⟨U, rfl⟩

variable [Nonempty C] [Nonempty D]

theorem run_eval :
    ∃ b : Run s (g.d.r.Ω.power C) (a : D → C) G.Cut,
      b.Law (g.S.read a y) (g.host C y).full ∧ b.Contains (g.stage a y) (g.eval y) :=
  g.run a y

theorem read : (g.S.read a y).Law (g.host C y).full := g.slots.read a y

theorem eval_bot : g.eval (C := C) y ⊥ = ⊥ := by
  obtain ⟨_, r, h⟩ := g.run_eval (.refl C) y; exact h.bot r

theorem eval_top : g.eval (C := C) y ⊤ = (g.host C y).full := by
  obtain ⟨_, r, h⟩ := g.run_eval (.refl C) y; exact h.top r

theorem eval_sup (U V : g.Tpl C y) : g.eval y (U ⊔ V) = g.eval y U ⊔ g.eval y V := by
  obtain ⟨_, r, h⟩ := g.run_eval (.refl C) y; exact h.sup r U V

theorem eval_inf (U V : g.Tpl C y) : g.eval y (U ⊓ V) = g.eval y U ⊓ g.eval y V := by
  obtain ⟨_, r, h⟩ := g.run_eval (.refl C) y; exact h.inf r U V

theorem eval_mono : Monotone (g.eval (C := C) y) := by
  obtain ⟨_, r, h⟩ := g.run_eval (.refl C) y; exact h.mono r

theorem eval_le (U : g.Tpl C y) : g.eval y U ≤ (g.host C y).full :=
  (g.eval_mono y le_top).trans_eq (g.eval_top _)

theorem valid_ends {e : Ends (g.Tpl C y)} (he : e.lo ≤ e.hi) :
    (g.ends y e).Valid (g.host C y).full :=
  ⟨g.eval_mono _ he, g.eval_le ..⟩

theorem valid_pair : g.pair.Valid (g.host Bool 1).full :=
  g.valid_ends 1 g.laws.pair.le

theorem valid_joint (R : Type) [Fintype R] [Nonempty R] :
    (g.joint R).Valid (g.host (R × Bool) 1).full :=
  g.valid_ends 1 (g.laws.joint R).le

theorem eval_sup_finset {ι : Type*} (t : Finset ι) (f : ι → g.Tpl C y) :
    g.eval y (t.sup f) = t.sup (fun i => g.eval y (f i)) :=
  Finset.apply_sup_eq_sup_comp _ (g.eval_sup y) (g.eval_bot y)

theorem eval_inf' {ι : Type*} {t : Finset ι} (ht : t.Nonempty) (f : ι → g.Tpl C y) :
    g.eval y (t.inf' ht f) = t.inf' ht (fun i => g.eval y (f i)) :=
  Finset.apply_inf'_eq_inf'_comp ht _ (g.eval_inf y)

theorem ends_mix {Λ : Type} [Fintype Λ] (e : Λ → Ends (g.Tpl C y)) :
    g.ends y (.mix e) = .mix (fun i => g.ends y (e i)) :=
  Ends.ext (g.eval_sup_finset ..) (g.eval_sup_finset ..)

theorem shows_full : g.Shows C y (g.host C y).full := ⟨⊤, g.eval_top _⟩
theorem shows_bot : g.Shows C y ⊥ := ⟨⊥, g.eval_bot _⟩

namespace Shows
variable {g y} {A B : G.Cut}

theorem le (h : g.Shows C y A) : A ≤ (g.host C y).full := by
  obtain ⟨_, rfl⟩ := h; exact g.eval_le ..

theorem inf (h : g.Shows C y A) (h' : g.Shows C y B) : g.Shows C y (A ⊓ B) := by
  obtain ⟨_, rfl⟩ := h; obtain ⟨_, rfl⟩ := h'
  exact ⟨_, g.eval_inf ..⟩

theorem sup (h : g.Shows C y A) (h' : g.Shows C y B) : g.Shows C y (A ⊔ B) := by
  obtain ⟨_, rfl⟩ := h; obtain ⟨_, rfl⟩ := h'
  exact ⟨_, g.eval_sup ..⟩
end Shows

variable [s.Law]

theorem len_eval (U : g.Tpl C y) : len (g.eval y U) = (g.stage a y).ρ 0 U := by
  obtain ⟨_, r, h⟩ := g.run_eval a y; exact h.rank r _

theorem d1_eval (U V : g.Tpl C y) : d1 (g.eval y U) (g.eval y V) = (g.stage a y).dist 0 U V := by
  obtain ⟨_, r, h⟩ := g.run_eval a y; exact h.d1_eq r ..

theorem mass_ends (e : Ends (g.Tpl C y)) :
    (g.ends y e).mass = (g.stage a y).mass e.lo e.hi 0 := by
  rw [Ends.mass, ends_hi, ends_lo, g.len_eval a, g.len_eval a]; rfl

theorem mass_pair : g.pair.mass = g.d.m :=
  g.mass_ends (.refl Bool) 1 _

theorem mass_joint (R : Type) [Fintype R] [Nonempty R] :
    (g.joint R).mass = (g.d.joint R).mass 0 :=
  g.mass_ends (.refl _) 1 _

theorem pinCost_eval (U : g.Tpl C y) (x) {t r} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    ((g.S.read a y).h x).pinCost (g.eval y U) t r = (g.stage a y).F 0 x U t r := by
  obtain ⟨_, l, h⟩ := g.run_eval a y; exact h.pin l U x ht hr

variable [s.CostLimit]

theorem ok_eval (U : g.Tpl C y) : (g.S.read a y).OK (g.eval y U) := by
  obtain ⟨_, r, h⟩ := g.run_eval a y; exact h.ok r _

theorem deg_eval (U : g.Tpl C y) (x) :
    ((g.S.read a y).h x).deg (g.eval y U) = (g.stage a y).h 0 x U := by
  obtain ⟨_, r, h⟩ := g.run_eval a y; exact h.deg r _ x

theorem q_eval (U : g.Tpl C y) (x) :
    ((g.S.read a y).q (g.eval y U)).quad x = (g.stage a y).h 0 x U :=
  ((g.read a y).quadratic (g.ok_eval ..) x).trans (g.deg_eval ..)

theorem regular_ends {e : Ends (g.Tpl C y)} (he : e.lo ≤ e.hi) (x) :
    (g.ends y e).Regular ((g.S.read a y).h x) :=
  ⟨g.eval_mono _ he, (g.ok_eval ..).reg x, (g.ok_eval ..).reg x⟩

theorem Shows.ok {g : Gallery Φ} {y A} (h : g.Shows C y A) :
    (g.S.read a y).OK A := by
  obtain ⟨_, rfl⟩ := h; exact g.ok_eval ..

end OAI.NumberTheory.BSD.RADCOM.C10.Gallery
