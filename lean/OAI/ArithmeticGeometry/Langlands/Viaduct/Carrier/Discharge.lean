module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Voyage

/-!
# Cost envelope for voyages
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands.ArithmeticIntersections Arith Filter
open scoped NumberTheory.Langlands.Ac _root_.Topology

variable {R : Arith} {V T : R.Bundle}


namespace Fleet

open NumberTheory.Langlands

variable {u : UFrame ℕ} {n : ℕ} (f : Fleet u n)

def row {α : Type*} (x : ℕ → α) (j : f.ι) (k : Fin n) : α := x (f.pull k j)

lemma total {x : ℕ → ℝ} {r : ℝ} (h : Tendsto x u.f (𝓝 r)) :
    Tendsto (fun j => ∑ k, f.row x j k) f.base.f (𝓝 (n * r)) := by
  simpa [row] using tendsto_finsetSum Finset.univ (fun k _ => h.comp (f.pull k).tendsto)

lemma independent {tr : Trip} (f : Fleet tr.u n) (hf : f.Spaced) :
    ∀ᶠ j in f.base.f, Independent (f.row tr.w j) := by
  obtain ⟨d, hd⟩ := tr.same
  have g := hf (fun a b => Disjoint (tr.w a).s (tr.w b).s)
    (fun _ _ h => h.symm) (fun a => tr.fresh _)
  exact g.mono (fun j h => ⟨h, d, hd 0 ▸ (tr.w 0).pos, fun k => hd _⟩)

end Fleet

namespace Voyage

variable [R.Coherent] {S : Scalar R} {P : PrimePlaces R} {tr : Trip}
  (v : Voyage S P tr) (f : Fleet tr.u v.n)

def berth (y : ℕ → V.Cut) (j : f.ι) : (V.tensor v.T).Cut :=
  hull (f.row y j) (f.row v.r j)

variable [R.NeutralTensor]

lemma cheap_berth (hv : V.Neutral) {y : ℕ → V.Cut} (hy : Cheap tr.u.f y) :
    Cheap f.base.f (v.berth f y) :=
  cheapJoint (hv.tensor v.neutral) (fun k =>
    (hy.east v.neutral |>.sup (hv.tensor v.neutral) (v.cheap.north hv)).pull
      (f.pull k).tendsto)

variable {f} [Freight P]

lemma budget (hf : f.Spaced) (hv : V.Neutral)
    {y : ℕ → V.Cut} (hy : Cheap tr.u.f y)
    {z : (V.tensor v.T).Cut} (hz : Paid z) (hs : north V v.s ≤ z)
    {a : ℕ → ℝ} {q : ℝ} (hq : Tendsto a tr.u.f (𝓝 (tr.m * q)))
    (hold : ∀ i b, b ≤ crate (y i) (v.r i) →
      a i ≤ toll P (tr.w i) z b + V.rank * leak P (tr.w i) (v.r i) v.s) :
    Hood f.base.f (fun j => fee (z ⊓ v.berth f y j)) (fee z - v.span * q) := by
  let b := v.berth f y
  have ch : Cheap f.base.f b := v.cheap_berth f hv hy
  let d i := a i - V.rank * leak P (tr.w i) (v.r i) v.s
  have hd : Tendsto d tr.u.f (𝓝 (tr.m * q)) := by
    simpa using! hq.sub (v.leakage.const_mul V.rank)
  have e := ((tendsto_const_nhds (x := fee z)).add ch.fee_lim).sub (f.total hd)
  rw [add_zero, ← mul_assoc] at e
  refine ⟨_, e, ?_⟩
  filter_upwards [ch.paid, v.space f hf, f.independent hf] with j bp br iw
  have top : z ⊔ b j = ⊤ := eq_top_iff.mpr <|
    (br.full (f.row y j)).ge.trans (sup_le_sup hs le_rfl)
  apply le_sub_iff_add_le'.mpr
  apply le_trans _ (iw.toll_le P (hv.tensor v.neutral) hz bp top)
  apply add_le_add _ le_rfl
  exact Finset.sum_le_sum (fun k _ => sub_le_iff_le_add.mpr
    (hold _ _ (hull_le (f.row y j) (f.row v.r j) k)))

lemma roof (hp : P.Valid) (hv : V.Neutral)
    {z : (V.tensor v.T).Cut} (hz : Paid z) (hs : north V v.s ≤ z) :
    v.span * slack z ≤ fee z := by
  obtain ⟨f, hf⟩ := fleet tr.u v.n
  let y (_ : ℕ) := (⊥ : V.Cut)
  have hy : Cheap tr.u.f y := ⟨.of_forall fun _ => .bot _, by simp [y]⟩
  obtain ⟨a, ha, ge⟩ := v.budget hf hv hy hz hs (tr.mass.mul_const (slack z))
    (fun i b hb => toll_roof hp _ (hb.trans (bot_crate (v.r i) V).le) hs)
  exact sub_nonneg.mp (ge_of_tendsto ha (ge.mono (fun _ h =>
    (fee_nn (hv.tensor v.neutral) _).trans h)))

omit [R.NeutralTensor] [Freight P] in
lemma clearance (hf : f.Spaced) (c : Cargo tr V) :
    Tendsto (fun j => slack (tile c.c v.s ⊔ v.berth f c.y j)) f.base.f (𝓝 0) := by
  let u i := slack (c.c ⊔ c.y i) * slack (v.r i)
  have hu : Tendsto u tr.u.f (𝓝 0) := by
    have g := c.room.mul_const v.T.rank
    rw [zero_mul] at g
    exact squeeze_zero (fun i => mul_nonneg (slack_nn _) (slack_nn _))
      (fun i => mul_le_mul_of_nonneg_left (shallow _) (slack_nn _)) g
  have g := f.total hu
  rw [mul_zero] at g
  exact g.congr' ((v.space f hf).mono (fun j h => (h.clearance (f.row c.y j) c.c).symm))

lemma envelope (hp : P.Valid) (hf : f.Spaced) (c : Cargo tr V)
    {x : V.Cut} (hx : Paid x) {p : ℝ}
    (h : Tendsto (fun i => (tr.w i).read P x (c.y i)) tr.u.f (𝓝 (tr.m * p))) :
    Hood f.base.f (fun j => fee (crate x v.s ⊓ v.berth f c.y j))
      (fee (crate x v.s) - v.span * (slack v.s * (slack x - slack c.c + p))) := by
  apply v.budget hf c.neutral c.cheap (hx.crate v.paid) le_sup_right
    (a := fun i => slack v.s * toll P (tr.w i) x (c.y i))
  · rw [mul_left_comm, mul_add]
    simp only [toll_eq hp]
    exact ((tr.mass.mul (tendsto_const_nhds.sub c.size)).add h).const_mul _
  exact fun i b => toll_payload hp _ v.paid x

end Voyage

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
