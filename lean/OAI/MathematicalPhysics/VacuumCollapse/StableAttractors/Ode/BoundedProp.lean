module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.BoxDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Box -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Sym

-- internal

/-!
# Symbol estimates for propagators on bounded intervals

Simple consequences of `Ode.sym_prop` with unit amplitude and
constant time cost.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode

set_option autoImplicit false

open Set Gauge

variable {G : Gauge} {k : ℕ∞} {s t : ℋ ℝ}
  {P E ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {p : ℋ P} {c : ℋ (ι → ℝ)}
  {A : ℋ (P → ℝ → E →L[ℝ] E)}

/-- Propagator symbol estimate jointly in parameter and both endpoint times.
Given propagator bounds on subintervals. -/
theorem sym_prop_one (hl : G.Dom (t-s) 1) {τ : ℋ ℝ} (ht : G.Dom (1 : ℋ ℝ) τ)
    (hs : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      G.Sym k (Function.uncurry A) (p, r) (Sum.elim c (fun _ => τ)) 1)
    (hp : PropSmall G (A p) s t) :
    G.Sym k (fun z : P × ℝ × ℝ => prop (A z.1) z.2.1 z.2.2)
      (p, s, t) (Sum.elim c (fun _ => τ)) 1 := /-impl-/ by
  simpa only [Sum.elim_lam_const_lam_const, div_one] using!
    sym_prop (k := k) (m := ⊤) (A := A) (p := p) (c := c) (τ := fun _ => τ) (w := fun _ => 1)
      (Mass.one hl) (Ev.all fun _ _ => one_ne_zero) (by simpa only [div_one] using! hp)
      (fun r hr => ⟨(hs r hr).mono ht, ((hs r hr).comp (f := fun p => (p, r))
        (Fits.id.prodMk (Fits.const r))).drift⟩)

/-- With ordinary bounds on coefficient values and interval length. Unit time cost. -/
theorem sym_prop_bounded (hl : ordinary.Dom (t-s) 1)
    (hs : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      G.Sym k (Function.uncurry A) (p, r) (Sum.elim c 1) 1)
    (hb : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ordinary.Dom (A p r) 1) :
    G.Sym k (fun z : P × ℝ × ℝ => prop (A z.1) z.2.1 z.2.2)
      (p, s, t) (Sum.elim c 1) 1 := /-impl-/ by
  have coeff : Ev (Coeff (A p) s t) := Ev.forall_iff.mpr fun r => Ev.imp_iff.mpr fun hr =>
    ((hs r hr).uc 0 bot_le).mono fun h =>
      h.comp r (contDiffAt_const.prodMk contDiffAt_id)
  exact sym_prop_one hl.of_ordinary Dom.refl hs ((Mass.one hl).propSmall coeff hb)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode
