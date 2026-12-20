module

public import OAI.NumberTheory.BSD.C04.D.Finish.Realization
public import OAI.NumberTheory.BSD.C04.D.Laws
public import OAI.NumberTheory.BSD.C04.D.Cheap
public import OAI.NumberTheory.BSD.Good
public import OAI.NumberTheory.BSD.C04.Assembly.IndexMore
public import OAI.NumberTheory.BSD.Cat.Arrow.Rank
public import OAI.NumberTheory.BSD.C04.D.Diagram
public import OAI.NumberTheory.BSD.C04.RLim.Basic
import OAI.NumberTheory.BSD.C04.D.Transport
import OAI.NumberTheory.BSD.C03.Zero
import OAI.NumberTheory.BSD.C14.Dual.Sat
import OAI.NumberTheory.BSD.C04.Assembly.TapeMeasure
import Mathlib.MeasureTheory.Integral.Average
import OAI.NumberTheory.BSD.C04.D.Finish.Above
import OAI.NumberTheory.BSD.C03.Interval
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Transport
import OAI.NumberTheory.BSD.C04.Wall.Exists
import OAI.NumberTheory.BSD.C04.Herm.Topology

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04.Assembly

open RankCircuits.EC ShaFiniteness Stage Obj HeckeWeil.AR OrderDual
open scoped HeckeWeil.AR.DualLen

structure Params where
  E : Geo
  C : ℝ
  nonneg : 0 ≤ C
  T : AgeError.Output

abbrev Params.pr (P : Params) := goodPrimes P.E

variable (P : Params) (S : ArithSys) (ι : Type)

structure Cell where
  B : S.A.Bundle
  gen : TapeSym ι P.pr → B.DCut

namespace Cell

variable {P S ι}

/-- Primal cut. -/
def cut (c : Cell P S ι) (z : TapeSym ι P.pr) : c.B.Cut := ofDual (c.gen z)

/-- A projection respects profiles wherever valid at both ends. -/
def Projects (c d : Cell P S ι) (x y : State ι) (f : c.B ⟶ᵦ d.B) : Prop :=
  ∀ (z : TapeSym ι P.pr), z.IsProfile → z.Valid P.E x → z.Valid P.E y →
    f.fiber.map (c.cut z) ≤ d.cut z

instance : Nonempty (Cell P S ι) := ⟨0, fun _ => ⊥⟩

variable [Finite ι]

structure Valid (c : Cell P S ι) (test : ExcessLaw) (x : State ι) : Prop where
  neutral : c.B.Neutral
  rank : c.B.rank = x.rank
  laws (h : x.Ok) : TapeLaws P.E P.C x c.B.cost (S.tapeOverlap _) c.gen
  cheap (h : x.Ok) : TapeCheap test P.E P.C P.T x c.B.cost c.gen

namespace Valid

variable {c : Cell P S ι} {test : ExcessLaw} {x : State ι}
variable (h : c.Valid test x)
include h

lemma fiber_zero (hx : ¬ x.Ok) : Subsingleton c.B.fiber :=
  vol_eq_zero.mp (h.rank.trans (State.rank_of_not hx))

lemma top_bot (hx : ¬ x.Ok) : (⊤ : c.B.Cut) = ⊥ :=
  subsingleton_iff_top_eq_bot.mp (h.fiber_zero hx)

lemma cut_eq (hx : ¬ x.Ok) (u v : c.B.Cut) : u = v :=
  le_antisymm (le_top.trans ((h.top_bot hx).trans_le bot_le))
    (le_top.trans ((h.top_bot hx).trans_le bot_le))

lemma dgood (z : TapeSym ι P.pr) : c.B.DGood (c.gen z) := by
  by_cases hx : x.Ok
  · exact (c.B.cost_ne_top _).mp ((h.laws hx).ht_ne_top z)
  · rw [show c.gen z = ⊥ from h.cut_eq hx (c.cut z) ⊤]
    exact c.B.dgood_bot

lemma eval_dgood (t : TapeTerm (TapeSym ι P.pr)) : c.B.DGood (t.eval c.gen) := by
  induction t with
  | gen z => exact h.dgood z
  | bot => exact c.B.dgood_bot
  | sup t u ht hu => exact ht.sup hu
  | inf t u ht hu => exact ht.inf hu

lemma projects_of_notOk (hx : ¬ x.Ok) (d : Cell P S ι) (y : State ι) (f : c.B ⟶ᵦ d.B) :
    c.Projects d x y f := by
  intro z _ _ _
  rw [h.cut_eq hx (c.cut z) ⊥, Hom.map_bot]
  exact bot_le

end Valid
end Cell

variable [Finite ι]

structure IndexTape (b : State ι) where
  cell : TIndex ι P.pr → Cell P S ι
  run {i j} : j ≤ i → ((cell i).B ⟶ᵦ (cell j).B)
  valid (i) (hi : 0 ≤ i) : (cell i).Valid .averaged (b - i.deg)
  refl (i) : run (le_refl i) = (cell i).B.id
  trans {i j k} (h : j ≤ i) (g : k ≤ j) : run g ∘ᵦ run h = run (g.trans h)
  range {i j} (hj : 0 ≤ j) (h : j ≤ i) :
    (run h).fiber.range = (cell j).cut (.inc (i-j))
  projects {i j} (hj : 0 ≤ j) (h : j ≤ i) :
    (cell i).Projects (cell j) (b - i.deg) (b - j.deg) (run h)

structure Sheet where
  cell : State ι → Cell P S ι
  run {x y} : Edge P.pr x y → ((cell x).B ⟶ᵦ (cell y).B)

namespace Sheet

variable {P S ι}

instance : Nonempty (Sheet P S ι) := ⟨fun _ => Classical.ofNonempty, fun _ => 0⟩

structure Perfect (D : Sheet P S ι) : Prop where
  valid (x) : (D.cell x).Valid .selected x
  refl (x) : D.run (.id x) = (D.cell x).B.id
  trans {x y z} (e : Edge P.pr x y) (d : Edge P.pr y z) :
    D.run d ∘ᵦ D.run e = D.run (e.trans d)
  range {x y} (e : Edge P.pr x y) :
    (D.run e).fiber.range = (D.cell y).cut (.inc e.inc)
  projects {x y} (e : Edge P.pr x y) :
    (D.cell x).Projects (D.cell y) x y (D.run e)

/-- Finite tests. Only need to request final state and increment (even
for composition), and zero increment for a validity test. -/
structure Meets (D : Sheet P S ι) (R : Request ι P.pr) (n : ℕ) : Prop where
  valid (x) (hx : (x, 0) ∈ R) : (D.cell x).Valid .averaged x
  refl (x) : D.run (.id x) = (D.cell x).B.id
  comp {x y z} (e : Edge P.pr x y) (d : Edge P.pr y z) (h : (z, d.inc) ∈ R) :
    ((n : ℝ) + 1) * ((D.run d).fiber ∘ₒ (D.run e).fiber - (D.run (e.trans d)).fiber).rk ≤ z.rank
  range {x y} (e : Edge P.pr x y) (h : (y, e.inc) ∈ R) :
    ((n : ℝ) + 1) * d1 (D.run e).fiber.range ((D.cell y).cut (.inc e.inc)) ≤ y.rank
  projects {x y} (e : Edge P.pr x y) (h : (y, e.inc) ∈ R) :
    (D.cell x).Projects (D.cell y) x y (D.run e)

end Sheet
end OAI.NumberTheory.BSD.C04.Assembly

end
end

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR Filter MeasureTheory OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.C04

namespace ExcessLaw

variable {ε a : ℝ} {p : ℝ → ℝ → Prop}

/-- Some threshold has excess at most the estimated average. -/
lemma select (he : 0 < ε) (mp : ∀ t, Monotone (p t))
    (h : averaged ε a p) :
    selected ε a p := by
  obtain ⟨q, hq, hi, hm⟩ := h
  obtain ⟨t,ht,hqt⟩ := exists_le_setAverage
    (by simp [Real.volume_Icc, he]) (by simp [Real.volume_Icc]) hi
  refine ⟨t, ht, mp t (hqt.trans ?_) (hq t ht)⟩
  rw [setAverage_eq, Real.volume_real_Icc_of_le he.le, sub_zero, smul_eq_mul]
  exact (inv_mul_le_iff₀ he).mpr hm

lemma convex_avg {I : Type*} [Fintype I] {w : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {ps : I → ℝ → ℝ → Prop}
    (hs : ∀ i, averaged ε a (ps i))
    (hp : ∀ t ∈ Set.Icc 0 ε, ∀ r : I → ℝ, (∀ i, ps i t (r i)) → p t (∑ i, w i * r i)) :
    averaged ε a p := by
  choose q hq hi hm using hs
  have hh (i) : IntegrableOn (fun t => w i * q i t) (Set.Icc 0 ε) :=
    (hi i).const_mul _
  refine ⟨fun t => ∑ i, w i * q i t, fun t ht => hp t ht _ (fun i => hq i t ht),
    integrable_finsetSum _ (fun i _ => hh i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hh i)]
  simp_rw [integral_const_mul]
  refine (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hm i) (hw i))).trans_eq ?_
  rw [← Finset.sum_mul, hw1, one_mul]

end ExcessLaw

variable {ι : Type} {pr : Set Nat.Primes}
  {L : Type*} [RankLat L]

lemma TapeCheap.to_selected [Finite ι] {E C T X} {ht : L → WithTop ℝ}
    {g : TapeSym ι pr → L} (h : TapeCheap .averaged E C T X ht g) :
    TapeCheap .selected E C T X ht g := by
  intro α _ z v hz
  refine ExcessLaw.select z.ε_pos ?_ (h z v hz)
  intro t a b hab ha
  exact ha.trans (WithTop.coe_le_coe.mpr (by gcongr))

namespace Assembly

variable {I : Type*} [Fintype I] {Ls : I → Type*} [∀ i, RankLat (Ls i)]
  (w : I → ℝ)
  (hts : ∀ i, Ls i → WithTop ℝ)
  (ovs : ∀ i, Sector → ℝ → Ls i → Ls i → ℝ)
  (gs : ∀ i, TapeSym ι pr → Ls i)
  (ht : L → WithTop ℝ)
  (ov : Sector → ℝ → L → L → ℝ)
  (g : TapeSym ι pr → L)

/-- Term evaluation respects the convex average. -/
structure Bary : Prop where
  nn : ∀ i, 0 ≤ w i
  sum : ∑ i, w i = 1
  total_eq : total L = ∑ i, w i * total (Ls i)
  rank (t : TapeTerm (TapeSym ι pr)) :
    len (t.eval g) = ∑ i, w i * len (t.eval (gs i))
  overlap (t u : TapeTerm (TapeSym ι pr)) (s : Sector) (d : ℝ) (hd : 0 < d) :
    ov s d (t.eval g) (u.eval g) =
      ∑ i, w i * ovs i s d (t.eval (gs i)) (u.eval (gs i))
  cost (t : TapeTerm (TapeSym ι pr)) (r : I → ℝ)
    (h : ∀ i, hts i (t.eval (gs i)) ≤ ↑(r i)) :
    ht (t.eval g) ≤ ↑(∑ i, w i * r i)

variable {w hts ovs gs ht ov g}

namespace Bary

variable (b : Bary w hts ovs gs ht ov g)
include b

lemma laws [Finite ι] {E C X}
    (h : ∀ i, TapeLaws E C X (hts i) (ovs i) (gs i)) :
    TapeLaws E C X ht ov g := by
  apply TapeLaws.transfer ⊤ (eventually_top.mpr h)
  · rw [b.total_eq]
    simp_rw [fun i => (h i).rank]
    rw [← Finset.sum_mul, b.sum, one_mul]
  · intro t u he
    rw [← d1_eq_zero, d1_eq_sub]
    change len ((t.sup u).eval g) - len ((t.inf u).eval g) = 0
    rw [b.rank, b.rank]
    simp_rw [TapeTerm.eval, eventually_top.mp he, sup_idem, inf_idem]
    rw [sub_self]
  · intro t r he
    rw [b.rank]
    simp_rw [eventually_top.mp he]
    rw [← Finset.sum_mul, b.sum, one_mul]
  · intro s r he
    change _ ≤ (↑(len ((TapeTerm.gen s).eval g) * r) : WithTop ℝ)
    rw [b.rank, Finset.sum_mul]
    simp_rw [mul_assoc]
    exact b.cost (.gen s) _ (eventually_top.mp he)
  · intro s _ d hd u t r he
    change ov s d ((TapeTerm.gen u).eval g) _ = r * len ((TapeTerm.gen u).eval g)
    rw [b.overlap _ _ _ _ hd, b.rank, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TapeTerm.eval, eventually_top.mp he i, mul_left_comm]

lemma cheap [Finite ι] {E C T X}
    (h : ∀ i, TapeCheap .averaged E C T X (hts i) (gs i)) :
    TapeCheap .averaged E C T X ht g := by
  intro α _ z v hz
  refine ExcessLaw.convex_avg b.nn b.sum (fun i => h i z v hz) ?_
  intro t _ r hr
  rw [← z.cutTerm_eval, b.rank, Finset.sum_mul, ← Finset.sum_add_distrib]
  simp_rw [mul_assoc, ← mul_add]
  apply b.cost
  simp_rw [z.cutTerm_eval]
  exact hr

end Bary

variable {K : Type*} [RankLat K]
  (ht' : K → WithTop ℝ)
  (ov' : Sector → ℝ → K → K → ℝ)
  (g' : TapeSym ι pr → K)

/-- Transfer in the one-summand case. -/
structure OneBary (ht : L → WithTop ℝ) (ov : Sector → ℝ → L → L → ℝ)
    (g : TapeSym ι pr → L) : Prop where
  total_eq : total L = total K
  rank (t : TapeTerm (TapeSym ι pr)) :
    len (t.eval g) = len (t.eval g')
  overlap (t u : TapeTerm (TapeSym ι pr)) (s : Sector) (d : ℝ) (hd : 0 < d) :
    ov s d (t.eval g) (u.eval g) = ov' s d (t.eval g') (u.eval g')
  cost (t : TapeTerm (TapeSym ι pr)) :
    ht (t.eval g) ≤ ht' (t.eval g')

namespace OneBary

variable {ht' ov' g'}
variable (b : OneBary ht' ov' g' ht ov g)
include b

lemma bary :
    Bary (fun _ : Unit => 1) (fun _ => ht') (fun _ => ov') (fun _ => g') ht ov g where
  nn _ := zero_le_one
  sum := by simp
  total_eq := by simpa using b.total_eq
  rank t := by simpa using b.rank t
  overlap t u s d hd := by simpa using b.overlap t u s d hd
  cost t r h := by simpa using (b.cost t).trans (h ())

variable [Finite ι]

lemma laws {E C X} (h : TapeLaws E C X ht' ov' g') :
    TapeLaws E C X ht ov g :=
  b.bary.laws (fun _ => h)

lemma cheap {E C T X} (h : TapeCheap .averaged E C T X ht' g') :
    TapeCheap .averaged E C T X ht g :=
  b.bary.cheap (fun _ => h)

lemma selected {E C T X} (h : TapeCheap .selected E C T X ht' g') :
    TapeCheap .selected E C T X ht g := by
  intro α _ z v hz
  obtain ⟨t, htm, hc⟩ := h z v hz
  refine ⟨t, htm, ?_⟩
  dsimp only
  rw [← z.cutTerm_eval, b.rank]
  refine (b.cost _).trans ?_
  rw [z.cutTerm_eval]
  exact hc

end OneBary
end Assembly
end OAI.NumberTheory.BSD.C04

end
end

noncomputable section

namespace OAI.NumberTheory.BSD.C04.Assembly

open ShaFiniteness Stage Obj HeckeWeil.AR OrderDual
open scoped HeckeWeil.AR.DualLen

variable {P : Params} {S : ArithSys} {a : Ambient Sector}

private abbrev realize {ι : Type} (R : Realization S a) (g : TapeSym ι P.pr → a.L) :
    Cell P S ι :=
  ⟨R.B, R.send ∘ g⟩

private lemma realize_valid {ι : Type} [Finite ι]
    (R : Realization S a) (g : TapeSym ι P.pr → a.L)
    {x : State ι} (rank : total a.L = x.rank)
    (laws : x.Ok → TapeLaws P.E P.C x a.ht a.overlap g)
    (cheap : x.Ok → TapeCheap .averaged P.E P.C P.T x a.ht g) :
    (realize R g).Valid .averaged x := by
  have eval (t : TapeTerm (TapeSym ι P.pr)) :
      t.eval (realize R g).gen = R.send (t.eval g) := by
    induction t with
    | gen => rfl
    | bot => exact R.map_bot.symm
    | sup t u ht hu => rw [TapeTerm.eval, ht, hu, TapeTerm.eval, R.map_sup]
    | inf t u ht hu => rw [TapeTerm.eval, ht, hu, TapeTerm.eval, R.map_inf]
  have b : OneBary a.ht a.overlap g R.B.cost (S.tapeOverlap _) (realize R g).gen := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change total R.B.fiber.Cutᵒᵈ = _
      rw [total_orderDual]
      exact R.rank
    · intro t; rw [eval]; exact R.len_send _
    · intro t u s d _
      rw [eval, eval]
      exact R.overlap_send ..
    · intro t; rw [eval]; exact R.cost_le _
  exact ⟨R.neutral, R.rank.trans rank, fun h => b.laws (laws h), fun h => b.cheap (cheap h)⟩

variable {b : GRW} (P) (R : Realization S a)
  (D : SecondDiagram P.E P.pr P.C P.T b a)

private lemma mono {i j : b.Index P.pr} (hj : 0 ≤ j) (h : j ≤ i) : D.cut j ≤ D.cut i := by
  rw [← sup_eq_right, ← D.sup hj (hj.trans h), sup_eq_right.mpr h]

private def cell (i : b.Index P.pr) (hi : 0 ≤ i) : Cell P S (Fin b.g) :=
  realize (R.above _ (D.height hi)) (D.gen i)

private lemma valid (i : b.Index P.pr) (hi : 0 ≤ i) :
    (cell P R D i hi).Valid .averaged (b.state i) :=
  realize_valid _ _ (D.rank hi) (fun h => D.laws ⟨hi,h⟩) (fun h => D.cheap ⟨hi,h⟩)

private def incl (i : b.Index P.pr) (hi : 0 ≤ i) :
    (cell P R D i hi).B.fiber ⟶ₒ R.B.fiber :=
  (ofDual (R.send (D.cut i))).incl

private lemma inj (i : b.Index P.pr) (hi : 0 ≤ i) :
    Function.Injective (incl P R D i hi) :=
  Cut.incl_injective _

private lemma map_cut (i : b.Index P.pr) (hi : 0 ≤ i) (z) :
    (incl P R D i hi).map ((cell P R D i hi).cut z) =
      ofDual (R.send (D.gen i z).val) :=
  R.map_above_send _ (D.height hi) _

private lemma incl_range (i : b.Index P.pr) (hi : 0 ≤ i) :
    (incl P R D i hi).range = ofDual (R.send (D.cut i)) :=
  Cut.range_incl _

variable {i j : b.Index P.pr}

private def run (hj : 0 ≤ j) (h : j ≤ i) :
    (cell P R D i (hj.trans h)).B ⟶ᵦ (cell P R D j hj).B :=
  R.B.inclusion (R.dclear_send (D.height (hj.trans h))).dgood.good
    (R.dclear_send (D.height hj)).dgood.good
    (R.mono (mono P D hj h))

private lemma incl_run (hj : 0 ≤ j) (h : j ≤ i) :
    incl P R D j hj ∘ₒ (run P R D hj h).fiber = incl P R D i (hj.trans h) :=
  rfl

private lemma range_run (hj : 0 ≤ j) (h : j ≤ i) :
    (run P R D hj h).fiber.range = (cell P R D j hj).cut (.inc (i-j)) := by
  by_cases hx : (b.state j).Ok
  · apply Hom.map_injective (inj P R D j hj)
    rw [← Hom.range_comp, incl_run, incl_range, map_cut,
      D.inc ⟨hj,hx⟩ _ (sub_nonneg.mpr h), add_sub_cancel]
  · exact (valid P R D j hj).cut_eq hx ..

private lemma projects (hj : 0 ≤ j) (h : j ≤ i) :
    (cell P R D i (hj.trans h)).Projects (cell P R D j hj)
      (b.state i) (b.state j) (run P R D hj h) := by
  by_cases hx : (b.state i).Ok
  · intro z hz hi hj'
    apply (Hom.map_le_map_iff (inj P R D j hj)).mp
    rw [← Hom.comp_map, incl_run, map_cut, map_cut]
    have hy : (b.state j).Ok := hx.mono (sub_le_sub_left (TIndex.deg_mono h) _)
    exact R.mono (D.projection ⟨hj,hy⟩ ⟨hj.trans h,hx⟩ h _ hz hj' hi)
  · exact (valid P R D i (hj.trans h)).projects_of_notOk hx _ _ _

include R D in
public theorem indexTape : Nonempty (IndexTape P S (Fin b.g) b.base) := by
  let k (i : b.Index P.pr) := i ⊔ 0
  have nn (i) : 0 ≤ k i := le_sup_right
  have m : Monotone k := fun _ _ h => sup_le_sup h le_rfl
  have eqn {i} (h : 0 ≤ i) : k i = i := sup_eq_left.mpr h
  refine ⟨{
    cell i := cell P R D (k i) (nn i)
    run {i j} h := run P R D (nn j) (m h)
    valid := ?_
    refl _ := by rfl
    trans _ _ := by rfl
    range := ?_
    projects := ?_
  }⟩
  · intro i hi
    convert valid P R D _ (nn i) using 1
    rw [GRW.state, eqn hi]
  · intro i j hj h
    rw [range_run]
    rw [show k i - k j = i - j by rw [eqn hj, eqn (hj.trans h)]]
  · intro i j hj h
    convert projects P R D (nn j) (m h) using 1
    · rw [GRW.state, eqn (hj.trans h)]
    · rw [GRW.state, eqn hj]

end OAI.NumberTheory.BSD.C04.Assembly

end

/-!
## Padding tape symbols

Profile parameters and age trial data (in particular thresholds) are
unchanged upon extending the axes by identity. All single-tape tests
inherit along such an embedding.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04

open RankCircuits RankCircuits.EC HeckeWeil.AR

variable {ι κ α : Type} {pr : Set Nat.Primes} {L : Type*}

namespace TapeSym

def pad (e : ι ↪ κ) : TapeSym ι pr → TapeSym κ pr
| .inc i => .inc (i.pad e)
| .age I t => .age I t
| .pt I v P β t => .pt I (v.pad e) P β t

variable (e : ι ↪ κ)

theorem pad_wall (w : Wall ι) (s) :
    pad (pr := pr) e (.wall w s) = .wall (w.pad e) s :=
  congrArg inc (TIndex.pad_wall ..)

theorem pad_prime (p : pr) (s) :
    pad e (.prime p s) = .prime p s :=
  congrArg inc (TIndex.pad_prime ..)

theorem valid_pad (z : TapeSym ι pr) (E) (X : State ι) :
    (z.pad e).Valid E (X.padI e) ↔ z.Valid E X := by
  cases z <;> simp [Valid, pad]

theorem isProfile_pad (z : TapeSym ι pr) :
    (z.pad e).IsProfile ↔ z.IsProfile := by
  cases z <;> rfl

theorem pad_mixed {γ : Type} (I : Band) (v : Col ι) (P : α → Pt)
    (β : ℝ) (t : α → ℝ) (j : γ → ℤ) (a : γ → ℚ) (i : α ⊕ γ) :
    pad (pr := pr) e (.mixed I v P β t j a i) = .mixed I (v.pad e) P β t j a i := by
  cases i
  · rfl
  · exact pad_wall ..

theorem pad_atom (a : TapeAtom α) (I : Band) (v : α → Col ι) (P : α → Pt) :
    pad (pr := pr) e (a.sym I v P) = a.sym I (fun i => (v i).pad e) P := by
  cases a <;> rfl

end TapeSym

variable (e : ι ↪ κ)

theorem TapeTriangle.padI {A : Herm ι ℚ} {u v w : Wall ι} (h : TapeTriangle A u v w) :
    TapeTriangle (A.padI e) (u.pad e) (v.pad e) (w.pad e) := by
  obtain ⟨y,z,j,ne,hy,hz,rfl,h⟩ := h
  have aux {x} (hx : A.SplitFour x) : (A.padI e).SplitFour (e x) := by
    simpa only [Herm.padI_block, Herm.padEquiv_inl]
      using (hx.block_left 1).reindex (Herm.padEquiv e)
  refine ⟨e y, e z, j, e.injective.ne ne, aux hy, aux hz, by rw [Wall.pad_wall, Col.pad_axis], ?_⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [Wall.pad_wall, Col.pad_axis, Col.pad_pair, and_self, true_or, or_true]

private theorem frame_pad {A : Herm ι ℚ} {v : α → Col ι} (h : ValidFrame A v) :
    ValidFrame (A.padI e) (fun i => (v i).pad e) :=
  (ValidFrame.pad_iff e (by simp [Herm.padI_block])).mpr h

variable [Finite ι] [Finite κ]

theorem State.span_padI (X : State ι) (v : Col ι) :
    (X.padI e).span (v.pad e) = X.span v := by
  have hv : (v.pad e).vec ℚ = vecPad e (v.vec ℚ) :=
    eq_vecPad (fun i => by simp)
      (fun j hj => by simp [Col.pad_apply_of_notMem _ _ hj])
  rw [State.span, hv, State.padI_fst, Herm.span_padI]
  rfl

theorem State.boxRank_padI (X : State ι) (B : Box) :
    (X.padI e).boxRank B = X.boxRank B := by
  simp [State.boxRank, Herm.delta_padI]

variable {E : Geo} {X : State ι} {ov : Sector → ℝ → L → L → ℝ}
  {g : TapeSym κ pr → L}

theorem TapeBase.unpad [RankLat L] (h : TapeBase E (X.padI e) ov g) :
    TapeBase E X ov (fun z => g (z.pad e)) where
  invalid z hz := h.invalid _ ((z.valid_pad e E X).not.mpr hz)
  neg B hu v hv P hP β hβ := by
    simpa only [TapeSym.pad, Col.pad_neg] using h.neg B hu (hv.pad e) hP hβ
  age_parts B hu r hr := h.age_parts B hu hr
  pt_parts B hu v hv P hP β hβ r hr := h.pt_parts B hu (hv.pad e) hP hβ hr
  period s hs h' hh ha r hr hfit := h.period s hs hh ha r hr hfit
  mixed_indep B hu v hv P hP hpi β hβ t ht j hj a ha hspan := by
    simp only [TapeSym.pad_mixed]
    exact h.mixed_indep B hu (hv.pad e) P hP hpi hβ t ht j hj a ha
      (by rw [State.span_padI]; exact hspan)
  prime_incl s hs B u hu hw := by
    rw [TapeSym.pad_prime]
    exact h.prime_incl s hs B hu hw
  age_cross s hs j hj I I' hII t t' ht htt ha :=
    h.age_cross s hs j hj I I' hII ht htt ha
  pt_cross s hs j hj I I' hII v hv P Q hfrob β hβ t t' ht htt ha :=
    h.pt_cross s hs j hj I I' hII (hv.pad e) P Q hfrob hβ ht htt ha
  pt_contact s hs hun I v hv P Q hP hQ hc t t' ht htt ha :=
    h.pt_contact s hs hun I (hv.pad e) hP hQ hc ht htt ha

variable [RankLat L] {C : ℝ} {T : AgeError.Output} {ht : L → WithTop ℝ}

theorem TapeLaws.unpad (h : TapeLaws E C (X.padI e) ht ov g) :
    TapeLaws E C X ht ov (fun z => g (z.pad e)) where
  toTapeBase := h.toTapeBase.unpad e
  rank := h.rank.trans (X.rank_padI e)
  inc_zero := by rw [TapeSym.pad, map_zero, h.inc_zero]
  inc_sup hi hj := by
    rw [TapeSym.pad, TIndex.pad_sup]
    exact h.inc_sup ((TIndex.pad_nonneg ..).mpr hi) ((TIndex.pad_nonneg ..).mpr hj)
  inc_len hi := by
    rw [TapeSym.pad, h.inc_len ((TIndex.pad_nonneg ..).mpr hi),
      ← State.padI_sub_deg, State.rank_padI, State.rank_padI]
  inc_ht hi := h.inc_ht ((TIndex.pad_nonneg ..).mpr hi)
  age_ht B hu := h.age_ht B hu
  pt_ht B hu v hv F _ _ P hP β hβ := by
    simpa only [State.span_padI, State.padI_snd, TapeSym.pad] using
      h.pt_ht B hu (hv.pad e) F hP hβ
  triangle htri s t hs ht' hsum := by
    simp only [TapeSym.pad_wall]
    exact h.triangle (htri.padI e) hs ht' hsum
  pt_add I v hv P hP w hw hsum β hβ t t' ht₁ ht₂ hu := by
    refine h.pt_add I (frame_pad e hv) P hP (hw.pad e) ?_ hβ ht₁ ht₂ hu
    intro i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hi
      simpa using hsum i
    · simp [Col.pad_apply_of_notMem _ _ hi]
  frame_rank B hu v hv P hP t hok := by
    simp only [TapeSym.pad_atom]
    simpa only [State.boxRank_padI, State.span_padI] using
      h.frame_rank B hu (frame_pad e hv) P hP t hok

theorem AgeTrial.Applies.pad [Fintype α] {z : AgeTrial E α} {v : α → Col ι}
    (h : z.Applies T X v) :
    z.Applies T (X.padI e) (fun i => (v i).pad e) where
  valid := frame_pad e h.valid
  span i := (X.span_padI e _).trans (h.span i)
  usable := h.usable
  threshold_le := h.threshold_le

theorem TapeCheap.unpad {test} (h : TapeCheap test E C T (X.padI e) ht g) :
    TapeCheap test E C T X ht (fun z => g (z.pad e)) := by
  intro α _ z v hz
  rw [← State.boxRank_padI e]
  exact h z _ (hz.pad e)

end OAI.NumberTheory.BSD.C04

namespace OAI.NumberTheory.BSD.C04.Assembly

open ShaFiniteness Stage
open scoped HeckeWeil.AR.DualLen

variable {P : Params} {S : ArithSys} {ι κ : Type} (e : ι ↪ κ)

def Cell.unpad (c : Cell P S κ) : Cell P S ι where
  B := c.B
  gen z := c.gen (z.pad e)

lemma Cell.Projects.unpad {c d : Cell P S κ} {x y : State ι} {f}
    (h : c.Projects d (x.padI e) (y.padI e) f) :
    (c.unpad e).Projects (d.unpad e) x y f :=
  fun z hz hx hy => h (z.pad e) ((z.isProfile_pad e).mpr hz)
    ((z.valid_pad ..).mpr hx) ((z.valid_pad ..).mpr hy)

variable [Finite ι] [Finite κ]

lemma Cell.Valid.unpad {c : Cell P S κ} {x : State ι} {test}
    (h : c.Valid test (x.padI e)) :
    (c.unpad e).Valid test x where
  neutral := h.neutral
  rank := h.rank.trans (x.rank_padI e)
  laws hx := (h.laws ((x.ok_padI e).mpr hx)).unpad e
  cheap hx := TapeCheap.unpad (g := c.gen) e (h.cheap ((x.ok_padI e).mpr hx))

/-- Use fewer axes and decrement the base by an offset. -/
theorem IndexTape.restrict {b : State ι} {B : State κ} (T : IndexTape P S κ B)
    {o : TIndex κ P.pr} (ho : 0 ≤ o) (h : B - o.deg = b.padI e) :
    Nonempty (IndexTape P S ι b) := by
  let k (i : TIndex ι P.pr) := o + i.pad e
  have km : Monotone k := fun _ _ hij =>
    add_le_add le_rfl ((TIndex.pad_le_pad ..).mpr hij)
  have kn {i} (hi : 0 ≤ i) : 0 ≤ k i := add_nonneg ho ((TIndex.pad_nonneg ..).mpr hi)
  have eqn (i) : B - (k i).deg = (b - i.deg).padI e := by
    rw [State.padI_sub_deg, ← h, sub_sub, ← map_add]
  refine ⟨{
    cell := fun i => (T.cell (k i)).unpad e
    run := fun hij => T.run (km hij)
    valid := fun i hi => Cell.Valid.unpad e (eqn i ▸ T.valid _ (kn hi))
    refl := fun i => T.refl (k i)
    trans := fun hij hjl => T.trans (km hij) (km hjl)
    range := ?_
    projects := ?_
  }⟩
  · intro i j hj hij
    change (T.run (km hij)).fiber.range = (T.cell (k j)).cut (.inc ((i-j).pad e))
    rw [T.range (kn hj), map_sub]
    congr 2
    exact add_sub_add_left_eq_sub ..
  · intro i j hj hij
    apply Cell.Projects.unpad
    rw [← eqn, ← eqn]
    exact T.projects (kn hj) (km hij)

end OAI.NumberTheory.BSD.C04.Assembly

end
end

@[expose] public section
noncomputable section

open Filter Classical

namespace OAI.NumberTheory.BSD.C04.Assembly

abbrev Ask := Σ g : ℕ, Σ pr : Set Nat.Primes,
  State (Fin g) × TIndex (Fin g) pr

abbrev Step := (Finset Ask × ℕ) × ℕ

local instance : NeBot (α := Step) (atTop.curry atTop) := by
  constructor
  intro h
  have h' : ∀ᶠ _ : Step in atTop.curry atTop, False := by rw [h]; simp
  obtain ⟨_, h''⟩ := (eventually_curry_iff.mp h').exists
  exact h''.exists.choose_spec

def filterU : Ultrafilter Step := Ultrafilter.of (atTop.curry atTop)

theorem eventual {P : Step → Prop}
    (h : ∀ᶠ x in atTop, ∀ᶠ k in atTop, P (x, k)) :
    ∀ᶠ t in (filterU : Filter Step), P t :=
  Ultrafilter.of_le _ (eventually_curry_iff.mpr h)

def accuracy (t : Step) : ℕ := t.1.2

def requests (g : ℕ) (pr : Set Nat.Primes) (s : Finset Ask) :
    Request (Fin g) pr :=
  s.preimage (fun p => ⟨g, pr, p⟩)
    (fun _ _ _ _ h => by
      have k := sigma_mk_injective h
      have l := sigma_mk_injective k
      exact l)

def ask (g : ℕ) (pr : Set Nat.Primes) (t : Step) : Request (Fin g) pr :=
  requests g pr t.1.1

def diag (k : ℕ) : GRW :=
  ⟨k+1, k+1, k+1, Nat.succ_pos k, Nat.succ_pos k, Nat.succ_pos k⟩

def triple (t : Step) : GRW := diag t.2

theorem tendsto_accuracy : Tendsto accuracy filterU atTop := by
  refine tendsto_atTop.mpr fun n => eventual <| eventually_atTop.mpr ?_
  exact ⟨(∅, n), fun _ h => .of_forall fun _ => h.2⟩

instance : UFree filterU := ⟨accuracy, tendsto_accuracy⟩

variable {g : ℕ} {pr : Set Nat.Primes}

set_option backward.isDefEq.respectTransparency false in
theorem eventual_ask (y : State (Fin g)) (i : TIndex (Fin g) pr) :
    ∀ᶠ t in (filterU : Filter Step), (y, i) ∈ ask g pr t := by
  refine eventual <| eventually_atTop.mpr ?_
  refine ⟨({⟨g, pr, y, i⟩}, 0), fun _ h => .of_forall fun _ => ?_⟩
  rw [ask, requests, Finset.mem_preimage]
  exact h.1 (Finset.mem_singleton_self _)

theorem eventual_requests {P : GRW → Request (Fin g) pr → ℕ → Prop}
    (h : ∀ R n, ∀ᶠ k in atTop, P (diag k) R n) :
    ∀ᶠ t in (filterU : Filter Step), P (triple t) (ask g pr t) (accuracy t) :=
  eventual (.of_forall fun x => h (requests g pr x.1) x.2)

end OAI.NumberTheory.BSD.C04.Assembly

/-! ### Hitting large diagonal widths by indices

Instead of explicitly cancelling off-diagonal entries, we use decomposition
of PSD rational symmetric matrices as nonnegative sums of squares.
-/

namespace OAI.NumberTheory.BSD.C04.Assembly

variable {ι κ : Type*} [Finite ι] [Finite κ]

theorem base_diag (k : ℕ) : (diag k).base = (k + 1) • 1 := by
  apply Prod.ext
  · exact Nat.cast_smul_eq_nsmul ℚ _ _
  · exact (nsmul_one _).symm

theorem padI_le (e : ι ↪ κ) (k : ℕ) :
    State.padI ((k+1) • 1) e ≤ (k+1) • 1 := by
  refine ⟨?_, le_rfl⟩
  have h0 : 0 ≤ Herm.padI (0 : Herm ι ℚ) e := Herm.padI_nonneg_iff.mpr le_rfl
  have h1 : Herm.pad (1 : Herm ι ℚ) e ≤ 1 := by
    rwa [Herm.padI, zero_sub, Herm.pad_neg, neg_add_eq_sub, sub_nonneg] at h0
  change Herm.padI ((k+1) • (1 : Herm ι ℚ)) e ≤ (k+1) • 1
  rw [Herm.padI, add_nsmul, add_nsmul, one_nsmul, one_nsmul, add_sub_cancel_right,
    Herm.pad_smul]
  exact add_le_add (nsmul_le_nsmul_right h1 k) le_rfl

variable {pr : Set Nat.Primes}

/-- Plan to meet requests via the finite diagram for b and a schedule on
possibly fewer axes. -/
structure Plan (ι : Type) (pr : Set Nat.Primes) (b : GRW)
    (R : Request ι pr) (n : ℕ) where
  e : ι ↪ Fin b.g
  base : State ι
  offset : TIndex (Fin b.g) pr
  nn : 0 ≤ offset
  eqn : b.state offset = base.padI e
  schedule : Schedule base R n

section
variable {ι : Type} [Finite ι] [Nonempty pr]

private theorem dominates (x : State ι) :
    ∀ᶠ k : ℕ in atTop, x ≤ (k + 1) • 1 := by
  have h : ∀ᶠ k : ℕ in atTop, x ≤ k • 1 := by
    filter_upwards [Herm.pd_one.tendsto_nsmul.eventually (eventually_ge_atTop x.1),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x.2)] with k h1 h2
    exact ⟨h1, h2.trans_eq (nsmul_one k).symm⟩
  exact (tendsto_add_atTop_nat 1).eventually h

theorem hit {x : State ι} (hx : 0 ≤ x) :
    ∃ i : TIndex ι pr, 0 ≤ i ∧ i.deg = x := by
  obtain ⟨w, hw⟩ := WallPos.exists_weight hx.1
  obtain ⟨p⟩ := ‹Nonempty pr›
  exact ⟨(w.val, Finsupp.single p x.2), ⟨w.property, Finsupp.single_nonneg.mpr hx.2⟩,
    Prod.ext hw (Finsupp.degree_single ..)⟩

theorem deg_surjective : Function.Surjective (TIndex.deg (ι := ι) (pr := pr)) := by
  intro x
  obtain ⟨k, h0, hx⟩ := ((dominates (0 : State ι)).and (dominates x)).exists
  obtain ⟨i, -, hi⟩ := hit (pr := pr) h0
  obtain ⟨j, -, hj⟩ := hit (pr := pr) (sub_nonneg.mpr hx)
  exact ⟨i-j, by rw [map_sub, hi, hj, sub_sub_cancel]⟩

theorem plan (g : ℕ) (R : Request (Fin g) pr) (n : ℕ) :
    ∀ᶠ k in atTop, Nonempty (Plan (Fin g) pr (diag k) R n) := by
  obtain ⟨i₀, h⟩ := Schedule.exists_large deg_surjective R n
  filter_upwards [dominates i₀.deg, eventually_ge_atTop g] with k hk hkg
  let e : Fin g ↪ Fin (diag k).g := Fin.castLEEmb (Nat.le_succ_of_le hkg)
  obtain ⟨i, hi, he⟩ := hit (pr := pr) (sub_nonneg.mpr (padI_le e k))
  obtain ⟨j, hj, hw⟩ := hit (pr := pr) (sub_nonneg.mpr hk)
  obtain ⟨s⟩ := h (j + i₀) (le_add_of_nonneg_left hj)
  exact ⟨⟨e, _, i, hi, by
    rw [GRW.state, base_diag, he, sub_sub_cancel, map_add, hw, sub_add_cancel], s⟩⟩

theorem eventual_plan (g : ℕ) :
    ∀ᶠ t in (filterU : Filter Step),
      Nonempty (Plan (Fin g) pr (triple t) (ask g pr t) (accuracy t)) :=
  eventual_requests (P := fun b R n => Nonempty (Plan (Fin g) pr b R n))
    (plan g)

end

end OAI.NumberTheory.BSD.C04.Assembly

end
end
