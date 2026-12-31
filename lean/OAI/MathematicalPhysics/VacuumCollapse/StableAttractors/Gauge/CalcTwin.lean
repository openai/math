module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Paired symbol arithmetic

Take two fields at the **same** base point; control both jets at size one
and also their difference at size `d`. Here we promote a few basic arithmetic
rules of `Sym` to this `Twin` relation.

This unifies:
* estimates with error for pairs of fields;
* estimates at value level (even at different points): use constant fields (`Twin.pair`);
* estimates without error: pair a field with itself (`Twin.same`);
* small-variation estimates: pair it with its constant value (`Drift.twin`).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge

set_option autoImplicit false
open scoped Accelerate FastAdditive

variable {P : Gauge}
  {E F G H ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {k : ℕ∞} {x : ℋ E} {c : ℋ (ι → ℝ)} {d : ℋ ℝ} {m : Mask ι}

/-- A pair of symbols of size one, with an extra difference bound.
Shared calculus for symbolic and difference estimates; the special
case of pairing with one's own value gives control of the Drift. -/
structure Twin (P : Gauge) (k : ℕ∞) (f g : ℋ (E → F)) (x : ℋ E)
    (c : ℋ (ι → ℝ)) (d : ℋ ℝ) (m : Mask ι := ⊤) : Prop where
  left : P.Sym k f x c 1 m
  right : P.Sym k g x c 1 m
  sub_sym : P.Sym k (fun y => f y - g y) x c d m

variable {f f' g g' : ℋ (E → F)}

open Filter Topology

namespace Twin
open scoped Dominance

lemma same (hf : P.Sym k f x c 1 m) : P.Twin k f f x c d m := /-impl-/
  ⟨hf, hf, by simp only [sub_self]; exact Sym.zero⟩

lemma fixed (a : F) : P.Twin k (fun _ => a) (fun _ => a) x c d m := /-impl-/
  same (.fixed _)

lemma congr {u v : ℋ (E → F)} (h : P.Twin k f g x c d m)
    (hu : Ev (u =ᶠ[𝓝 x] f)) (hv : Ev (v =ᶠ[𝓝 x] g)) :
    P.Twin k u v x c d m := /-impl-/
  ⟨h.left.congr hu, h.right.congr hv, h.sub_sym.congr (by evt [hu, hv]; exact hu.sub hv)⟩

lemma diff (h : P.Twin k f f' x c d m) : P.Dom (f x - f' x) d := /-impl-/
  h.sub_sym.val

lemma drift {a : ℋ F} (h : P.Twin k f (fun _ => a) x c d m) :
    P.Drift k f x c d m := /-impl-/ by
  simpa using h.sub_sym.drift.add (Drift.const a)

lemma const {a b : ℋ F} (ha : P.Dom a 1) (hb : P.Dom b 1) (hd : P.Dom (a-b) d) :
    P.Twin k (fun _ => a) (fun _ => b) x c d m := /-impl-/ by
  exact ⟨Sym.const ha, Sym.const hb, Sym.const hd⟩

/-- Specialization of `const` with dummy inputs, for chaining
two-point bounds. -/
lemma pair {a b : ℋ F} (ha : P.Dom a 1) (hb : P.Dom b 1) (hd : P.Dom (a-b) d) :
    P.Twin 0 (fun _ : ℝ => a) (fun _ => b) 0 (fun _ => 1) d := /-impl-/
  const ha hb hd

lemma add (h : P.Twin k f f' x c d m) (hg : P.Twin k g g' x c d m) :
    P.Twin k (fun y => f y + g y) (fun y => f' y + g' y) x c d m := /-impl-/ by
  exact ⟨h.1.add hg.1, h.2.add hg.2, by
    simpa only [add_sub_add_comm] using h.3.add hg.3⟩

lemma neg (h : P.Twin k f f' x c d m) :
    P.Twin k (fun y => -f y) (fun y => -f' y) x c d m := /-impl-/ by
  exact ⟨h.1.neg, h.2.neg, by simpa only [neg_sub'] using h.3.neg⟩

lemma sub (h : P.Twin k f f' x c d m) (hg : P.Twin k g g' x c d m) :
    P.Twin k (fun y => f y - g y) (fun y => f' y - g' y) x c d m := /-impl-/ by
  simpa only [sub_eq_add_neg] using h.add hg.neg

lemma clm (h : P.Twin k f f' x c d m) (L : F →L[ℝ] G) :
    P.Twin k (fun y => L (f y)) (fun y => L (f' y)) x c d m := /-impl-/ by
  exact ⟨h.1.clm L, h.2.clm L, by simpa using h.3.clm L⟩

variable {J : Type} [Fintype J] {p q : ℋ (E → J → F)}

lemma apply (h : P.Twin k p q x c d m) (i : J) :
    P.Twin k (fun y => p y i) (fun y => q y i) x c d m := /-impl-/
  h.clm (.proj i)

lemma pi (h : ∀ i, P.Twin k (fun y => p y i) (fun y => q y i) x c d m) :
    P.Twin k p q x c d m := /-impl-/
  ⟨.pi (fun i => (h i).left), .pi (fun i => (h i).right), .pi (fun i => (h i).sub_sym)⟩

lemma prodMk {v v' : ℋ (E → G)} (hf : P.Twin k f f' x c d m) (hv : P.Twin k v v' x c d m) :
    P.Twin k (fun y => (f y, v y)) (fun y => (f' y, v' y)) x c d m := /-impl-/
  ⟨hf.1.prodMk hv.1, hf.2.prodMk hv.2, hf.3.prodMk hv.3⟩

lemma bilinear (h : P.Twin k f f' x c d m) {r r' : ℋ (E → G)}
    (hr : P.Twin k r r' x c d m) (B : F →L[ℝ] G →L[ℝ] H) :
    P.Twin k (fun y => B (f y) (r y)) (fun y => B (f' y) (r' y)) x c d m := /-impl-/ by
  refine ⟨by simpa using h.1.bilinear hr.1 B, by simpa using h.2.bilinear hr.2 B, ?_⟩
  have a := h.3.bilinear hr.1 B
  have b := h.2.bilinear hr.3 B
  simp only [mul_one, one_mul] at a b
  refine (a.add b).congr ?_
  evt []
  refine Eventually.of_forall fun y => ?_
  dsimp only
  rw [map_sub, map_sub, sub_apply, sub_add_sub_cancel]

variable {r r' u u' : ℋ (E → ℝ)}

lemma smul (h : P.Twin k r r' x c d m) (hf : P.Twin k f f' x c d m) :
    P.Twin k (fun y => r y • f y) (fun y => r' y • f' y) x c d m := /-impl-/
  h.bilinear hf (ContinuousLinearMap.lsmul ℝ ℝ)

lemma mul (h : P.Twin k r r' x c d m) (hu : P.Twin k u u' x c d m) :
    P.Twin k (fun y => r y * u y) (fun y => r' y * u' y) x c d m := /-impl-/
  h.smul hu

lemma inv (h : P.Twin k r r' x c d m)
    (ha : P.Dom (1 : ℋ ℝ) (r x)) (hb : P.Dom (1 : ℋ ℝ) (r' x)) :
    P.Twin k (fun y => (r y)⁻¹) (fun y => (r' y)⁻¹) x c d m := /-impl-/ by
  have pa := ha.ne_of_ne (Ev.all one_ne_zero)
  have pb := hb.ne_of_ne (Ev.all one_ne_zero)
  have a := h.1.inv ha.abs_right pa
  have b := h.2.inv hb.abs_right pb
  simp only [inv_one] at a b
  have s := (h.3.neg.mul a).mul b
  simp only [mul_one] at s
  refine ⟨a, b, s.congr ?_⟩
  evt [pa, pb, h.1.uc.continuous, h.2.uc.continuous] with pa pb ca cb
  filter_upwards [ca.eventually_ne pa, cb.eventually_ne pb] with y ha hb
  field_simp; ring

lemma sqrt (h : P.Twin k r r' x c d m) (hp : Ev (0 < r x ∧ 0 < r' x))
    (ha : P.Dom (1 : ℋ ℝ) (r x)) (hb : P.Dom (1 : ℋ ℝ) (r' x)) :
    P.Twin k (fun y => Real.sqrt (r y)) (fun y => Real.sqrt (r' y)) x c d m := /-impl-/ by
  obtain ⟨pa, pb⟩ := Ev.and_iff.mp hp
  have a := (h.1.drift.sqrt ha pa).mono (t := 1) (by dominance only [h.1.val, pa])
  have b := (h.2.drift.sqrt hb pb).mono (t := 1) (by dominance only [h.2.val, pb])
  have c : P.Dom (1 : ℋ ℝ) (Real.sqrt (r x) + Real.sqrt (r' x)) := by
    dominance only [pa, pb, ha]
  have s := h.3.div (a.add b) c.abs_right (c.ne_of_ne (Ev.all one_ne_zero))
  simp only [div_one] at s
  refine ⟨a, b, s.congr ?_⟩
  evt [pa, pb, h.1.uc.continuous, h.2.uc.continuous] with pa pb ca cb
  filter_upwards [ca.eventually (lt_mem_nhds pa), cb.eventually (lt_mem_nhds pb)] with y ha hb
  field_simp
  linear_combination Real.sq_sqrt ha.le - Real.sq_sqrt hb.le

end Twin

lemma Sym.twin (h : P.Sym k f x c 1 m) : P.Twin k f f x c 1 m := /-impl-/
  Twin.same h

lemma Drift.twin (h : P.Drift k f x c d m) (hb : P.Dom (f x) 1)
    (hd : P.Dom d 1) : P.Twin k f (fun _ => f x) x c d m := /-impl-/ by
  exact ⟨(h.mono hd).sym hb, Sym.const hb, h.center⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge
