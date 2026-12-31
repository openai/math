module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitSpec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterCollision
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotFine
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord

/-!
# Blending along a row

The ideal mismatch in width coordinates as a signed sum along a row.
Symbol bounds from the gate's validity (`GateValid.mismatch_sym`),
used both to check screen compatibility and when comparing actual
with ideal phases.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Dominance

open scoped Accelerate FastAdditive

/-! ### Combining a row -/

section
namespace Far.Row

variable {E F : Type*} [AddCommGroup E] [AddCommGroup F]

/-- Signed combination along one row. -/
def blend (r : Row) (f : Addr → E) : E :=
  (∑ i, sign i • f (r.leaf i)) - f r.out

theorem map_blend (r : Row) (f : Addr → E) {G : Type*} [FunLike G E F] [AddMonoidHomClass G E F]
    (L : G) :
    L (r.blend f) = r.blend (fun i => L (f i)) := by
  simp only [blend, map_sub, map_sum, map_zsmul]

theorem blend_add (r : Row) (f g : Addr → E) :
    r.blend (fun i => f i + g i) = r.blend f + r.blend g := by
  simp only [blend, smul_add, Finset.sum_add_distrib]
  exact add_sub_add_comm ..

theorem blend_sub (r : Row) (f g : Addr → E) :
    r.blend (fun i => f i - g i) = r.blend f - r.blend g := by
  simp only [blend, smul_sub, Finset.sum_sub_distrib]
  exact sub_sub_sub_comm ..

theorem blend_apply (r : Row) {X : Type*} (f : Addr → X → E) (x : X) :
    r.blend f x = r.blend (fun i => f i x) := by
  exact r.map_blend f (Pi.evalAddMonoidHom _ x)

theorem blend_mul (r : Row) (f : Addr → ℝ) (t : ℝ) :
    r.blend (fun i => t * f i) = t * r.blend f :=
  (r.map_blend f (AddMonoidHom.mulLeft t)).symm

variable {r : ℋ Row} {ins outs : ℋ (Finset Addr)}

/-- Replace a sequence of rows eventually by one of fixed arity. -/
theorem slice (h : Ev (r.WF ins outs)) :
    ∃ n : ℕ, ∃ l : ℋ (Fin n → Addr), Ev (r = ⟨n, l, r.out⟩) := by
  have : ∃ n : ℕ, Ev (r.n = n) := by
    rcases Ev.or_iff.mp (h.mono WF.arity) with h | h <;> exact ⟨_, h⟩
  obtain ⟨n, hn⟩ := this
  refine ⟨n, ?_⟩
  suffices Ev (∃ l, r = ⟨n, l, r.out⟩) from Ev.exists_iff.mp this
  evt [hn]
  subst n; exact ⟨_, rfl⟩

/-- A sub-property satisfied on each of the slots also holds for the blend.
Pointwise finite sums suffice, by reduction to fixed arity. -/
theorem on_blend {P : ℋ E → Prop}
    (h : Ev (r.WF ins outs))
    (cong : ∀ {a b : ℋ E}, P a → Ev (a = b) → P b)
    (sub : ∀ {a b : ℋ E}, P a → P b → P (a - b))
    {f : ℋ (Addr → E)}
    (hf : ∀ i : ℋ Addr, Ev (i ∈ Set.range r.leaf ∨ i = r.out) → P (f i)) :
    P (r.blend f) := by
  have out := hf r.out (Ev.all (.inr rfl))
  obtain ⟨n, l, he⟩ := slice h
  let G : AddSubgroup (Cur → E) :=
    .ofSub P ⟨_, out⟩ fun a ha b hb => by rw [← sub_eq_add_neg]; exact sub ha hb
  have sum : P (∑ i, sign i • f (l i)) := by
    rw [← Finset.sum_fn]
    exact G.sum_mem fun i _ => G.zsmul_mem (hf (l i)
      (by evt [he]; rw [he]; exact .inl ⟨i, rfl⟩)) _
  exact cong (sub sum out) (by evt [he]; rw [he]; rfl)

end Far.Row
end

section
namespace Fifth.Gate

open Far

/-- Row occurs. Definitionally `Ev (g.HasRow r)` (but avoids a beam import). -/
abbrev RowAt (g : ℋ Gate) (r : ℋ Row) :=
  Ev (∃ k ∈ g.recipe.keys, g.recipe.row k = r)

/-- Ideal chirp on one slot, as function of the width coordinate vector. -/
def chirpAt (g : Gate) (i : Addr) (w : X 4) : ℝ :=
  (g.chirp i).eval ((g.label i).proj.mv w)

theorem ideal_blend (g : Gate) (r : Row) (w : X 4) :
    r.mismatch g.label g.chirp w = r.blend (fun i => chirpAt g i w) := rfl

end Fifth.Gate
end

/-! ### Bounds on the ideal mismatch

These also serve `Twist.ScreenAPI` (independent of any particular cell).
-/

section
namespace Scale
open scoped VDom

open Gauge

variable {K : Scale} {d b : ℝ} {x y : ℋ (X 4)}

theorem sym_variable (hx : K.Bd 0 x) : K.Sym 0 0 (fun x => x) x :=
  ((Drift.kid (K := K) (d := 0) x).kmono neg_zero.le).ksym hx

theorem quadratic_sym {n : ℕ} {f : ℋ (X 4 → X n)} (hf : K.Sym 0 0 f x)
    {p : ℋ (X n)} {a : ℋ (Mat n)} (hp : K.Bd d p) (ha : K.Bd d a) :
    K.Sym 0 d (fun x => p ⬝ᵥ f x + a.bil (f x) (f x)) x := by
  have hz := (Sym.kconst (K.const_bd (Mat.one n))).bil (Sym.kconst hp) hf
  simp only [Mat.bil_eq_dot, Mat.one_mv] at hz
  exact (hz.mono (by dominance only)).add
    (((Sym.kconst ha).bil hf hf).mono (by dominance only))

/-- Mean value bound on width-scale ball. -/
theorem width_lip {f : ℋ (X 4 → ℝ)}
    (hf : ∀ {z}, K.Bd 0 z → K.g.Drift ⊤ f z (fun _ => K.val ^ (0 : ℝ)) (K.val ^ d))
    (hx : K.Bd 0 x) (hb : b ≤ 0) (he : K.Bd b (y - x)) :
    K.Bd (b + d) (f y - f x) := by
  exact (he.wander_lip fun z hz => hf (by vdom [hx, hz, hb])).mono (by rw [add_zero, add_comm])

end Scale
end

namespace Fifth.GateValid

open Far Scale Ep Gauge
open Fifth.Gate (RowAt chirpAt)

variable [Epoch] {g : ℋ Gate} (h : GateValid g)
  {i : ℋ Addr} {r : ℋ Row} {x : ℋ (X 4)} {d : ℝ}

include h

theorem rowWF (hr : RowAt g r) : Ev (r.WF g.ins g.outs) := by
  evt [hr, h.clear.wf] with hr hw
  obtain ⟨k, hk, e⟩ := hr
  exact e ▸ hw.row k hk

theorem resonantRow (hr : RowAt g r) : Ev (r.Resonant g.label) := by
  evt [hr, h.clear.resonant] with hr hw
  obtain ⟨k, hk, e⟩ := hr
  exact e ▸ hw k hk

theorem on_blend (hr : RowAt g r)
    {E : Type*} [AddCommGroup E] {P : ℋ E → Prop}
    (cong : ∀ {a b : ℋ E}, P a → Ev (a = b) → P b)
    (sub : ∀ {a b : ℋ E}, P a → P b → P (a - b))
    {f : ℋ (Addr → E)}
    (hf : ∀ i : ℋ Addr, Ev (i ∈ g.ports) → P (f i)) : P (r.blend f) := by
  refine Row.on_blend (h.rowWF hr) cong sub (fun i hi => hf i ?_)
  evt [hi, h.rowWF hr] with hi hw
  apply Finset.mem_union.mpr
  rcases hi with ⟨j, e⟩ | e
  · rw [← e]; exact .inl (hw.in_mem j)
  · rw [e]; exact .inr hw.out_mem

private theorem chirpAt_sym (hi : Ev (i ∈ g.ports)) (hd : ChirpBound d (g.chirp i))
    (hx : K.Bd 0 x) : K.Sym 0 d (chirpAt g i) x := by
  have hy : K.Sym 0 0 (g.label i).proj.mv x :=
    ((Sym.kconst (h.clear.label hi).proj).mv (sym_variable hx)).mono (by dominance only)
  unfold chirpAt
  simp only [Chirp.eval, add_assoc]
  exact (Sym.kconst hd.c).add (quadratic_sym hy hd.b hd.a)

theorem mismatch_sym (hr : RowAt g r)
    (hd : ∀ i : ℋ Addr, Ev (i ∈ g.ports) → ChirpBound d (g.chirp i)) (hx : K.Bd 0 x) :
    K.Sym 0 d (r.mismatch g.label g.chirp) x :=
  (h.on_blend hr (P := fun f => K.Sym 0 d f x)
    (fun hp he => hp.congr (by evt [he]; rw [he]))
    (fun hp hq => hp.sub hq)
    (fun i hi => h.chirpAt_sym hi (hd i hi) hx)).congr (by
      evt []; apply Filter.Eventually.of_forall
      intro; rw [Row.blend_apply]; rfl)

end Fifth.GateValid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
