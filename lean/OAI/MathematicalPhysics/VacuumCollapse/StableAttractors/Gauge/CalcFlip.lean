module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts

/-!
# Passing derivatives through a change of coordinates

A `Flip` is an invertible smooth change of variables `(p,x) ↦ (p, a p x)` (germ).
Transport fiber derivatives through such a change, `E` = new coordinates,
`F` = original:

* `Flip.undo`: recover regularity in the original coordinates.
* `Flip.formula`: derivative in the original coordinates.
* `Flip.cross_row`, `Flip.cross`: symbol bounds for iterated derivatives
  in original coordinates,
  measured **in the new coordinates**. Pay a bound on the Jacobian of the
  inverse (also measured in the new coordinates) times a derivative cost
  in the new coordinates, per derivative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge

set_option autoImplicit false

public section

open Filter Topology Function

variable {P E F G μ ι κ : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : ℋ E} {l : ℕ∞}

lemma slices {p : ℋ P} {f : ℋ (P → E → F)}
    (hf : UCAt l (uncurry f) (p, x)) (k : ℕ) (hk : k ≤ l := by exact le_top) :
    Ev (∀ᶠ z in 𝓝 (p, x), CAt k (f z.1) z.2) :=
  (hf k hk).mono fun h => h.ev_nat.mono fun _ h => h.right

/-- Invertible jointly smooth germ of a chart (preserving plot parameter). -/
structure Flip (p : ℋ P) (x : ℋ E) (a : ℋ (P → E → F)) (b : ℋ (P → F → E)) : Prop where
  fw : UCAt ⊤ (uncurry a) (p, x)
  back : UCAt ⊤ (uncurry b) (p, a p x)
  left : Ev (∀ᶠ z in 𝓝 (p, x), b z.1 (a z.1 z.2) = z.2)
  right : Ev (∀ᶠ z in 𝓝 (p, a p x), a z.1 (b z.1 z.2) = z.2)

namespace Flip

variable {p : ℋ P} {a : ℋ (P → E → F)} {b : ℋ (P → F → E)}
  {f : ℋ (P → F → G)} {k : ℕ∞}

lemma limit (h : Flip p x a b) :
    Ev (Tendsto (fun z => (z.1, a z.1 z.2)) (𝓝 (p, x)) (𝓝 (p, a p x))) :=
  h.fw.continuous.mono (fun h => continuousAt_fst.prodMk h)

lemma undo (h : Flip p x a b)
    (hf : UCAt k (uncurry fun q y => f q (a q y)) (p, x)) :
    UCAt k (uncurry f) (p, a p x) := by
  intro n hn
  evt [hf n hn, h.back n le_top, h.left, h.right] with u v l r
  have e : (p, b p (a p x)) = (p, x) := Prod.ext rfl l.self_of_nhds
  rw [← e] at u
  apply ContDiffAt.congr_of_eventuallyEq
    (u.chain (f := fun z => (z.1, b z.1 z.2)) (contDiffAt_fst.prodMk v))
  exact r.mono fun z hz => (congrArg (f _) hz).symm

variable [Axes E ι] [Fintype ι] [Axes F κ]

lemma formula (h : Flip p x a b)
    (hf : UCAt k (uncurry fun q y => f q (a q y)) (p, x)) (j : κ)
    (hk : 1 ≤ k := by exact le_top) :
    Ev (∀ᶠ z in 𝓝 (p, x),
      pd j (f z.1) (a z.1 z.2) =
      ∑ i : ι, Axes.coord i (pd j (b z.1) (a z.1 z.2)) • pd i (f z.1 ∘ a z.1) z.2) := by
  evt [slices hf 1 hk, slices h.back 1, h.limit, h.left, h.right] with u v l e r
  filter_upwards [u, l.eventually v, e, l.eventually r.eventually_nhds] with z d d' he hr
  have eq : f z.1 =ᶠ[𝓝 (a z.1 z.2)] (f z.1 ∘ a z.1) ∘ b z.1 :=
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hr).mono
      (fun _ h => (congrArg (f z.1) h).symm)
  rw [pd_congr _ eq]
  simpa only [he] using! pd_comp j (g := f z.1 ∘ a z.1) (f := b z.1)
    (x := a z.1 z.2) (by rw [he]; exact d.diff1) d'.diff1

variable [Axes P μ] {g : Gauge} {c : ℋ (ι → ℝ)} {pc : ℋ (μ → ℝ)}
  {s b₀ c₀ : ℋ ℝ} {m : Mask μ}

/-- If `f` has symbol bounds in the new coordinates, so do its derivatives
in the original coordinates. Row prices: symbol size `β i` for entries of
row i of the inverse Jacobian; a row always gets paired with differentiation
in direction i (cost `c i`). -/
lemma cross_row {β : ℋ (ι → ℝ)} {L : ℋ ℝ} (h : Flip p x a b)
    (hf : g.Sym l (uncurry fun q y => f q (a q y)) (p, x) (Sum.elim pc c) s m.left)
    (hb : ∀ j i, g.Sym ⊤ (uncurry fun q y => Axes.coord i (pd j (b q) (a q y)))
      (p, x) (Sum.elim pc c) (β i) m.left)
    (hc : ∀ i, g.Dom (β i * c i) L) (w : List κ) (hl : k + w.length ≤ l) :
    g.Sym k (uncurry fun q y => pds w (f q) (a q y)) (p, x)
      (Sum.elim pc c) (s * L ^ w.length) m.left := by
  induction w generalizing k with
  | nil =>
    have : k ≤ l := by simpa using hl
    simpa using hf.lower this
  | cons j w ih =>
    have hw : k + 1 + w.length ≤ l := by rw [add_right_comm]; simpa [add_assoc] using hl
    have u := ih hw
    let term : ℋ (ι → P × E → G) :=
      fun i z => Axes.coord i (pd j (b z.1) (a z.1 z.2)) • pd i (pds w (f z.1) ∘ a z.1) z.2
    refine (Sym.sum (f := term) Finset.univ ?_).congr (h.formula u.uc j le_add_self)
    intro i _
    apply (((hb j i).lower le_top).smul (u.pd_fiber i le_rfl)).mono
    simpa only [List.length_cons, pow_succ, mul_assoc, mul_left_comm] using
      (hc i).mul_left (s * L ^ w.length)

/-- Uniform version (column bound and common fiber cost bound). -/
lemma cross (h : Flip p x a b)
    (hf : g.Sym ⊤ (uncurry fun q y => f q (a q y)) (p, x) (Sum.elim pc c) s m.left)
    (hb : ∀ j, g.Sym ⊤ (uncurry fun q y => pd j (b q) (a q y))
      (p, x) (Sum.elim pc c) b₀ m.left)
    (hc : ∀ i, g.Dom (c i) c₀) (w : List κ) :
    g.Sym ⊤ (uncurry fun q y => pds w (f q) (a q y)) (p, x)
      (Sum.elim pc c) (s * (b₀ * c₀) ^ w.length) m.left :=
  h.cross_row (β := fun _ => b₀) hf (fun j i => (hb j).coord i)
    (fun i => (hc i).mul_left _) w le_top

end Flip

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge
