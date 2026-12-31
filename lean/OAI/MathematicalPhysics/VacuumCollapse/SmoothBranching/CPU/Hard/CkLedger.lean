module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketGreenAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkQueries
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkQuart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkTint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumCoreAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll

/-!
# Charges for mixed coefficients

Here we take care of the estimates on **windows**, for the physical
quartic. We keep two simultaneous accounts:

* Costs (of type 1).
* Packet prices. A narrow packet must have come from narrow packets
  of all the inputs, at exactly the right total frequency, efficiently
  priced.

Thus we use labels (slot sets) for charging. In both accounts we charge
to all the inputs, saving a little surplus so we can afford fees or
derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Hard

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow Ultra.ShowStd Ultra.UPar

section
namespace Ledger
open Ultra Param Finset Test EAlg _root_.Filter
open Event (Arms)
open scoped _root_.ContDiff Topology FastInstances

abbrev Rates := Fin 4 → ℝ

@[upar_def] def coin : Hy ℝ := giant 1181

/-- Charge for slot T (r is remaining surplus). -/
@[upar_def] def due : Hy (Arms → ℝ → Rates → ℝ) :=
  fun T r p => (∑ i ∈ T, (p i - 10 * coin)) + r * coin

variable {T U : Arms} {r s t : ℝ} {d d' : Hy Rates} {a a' : Hy ℝ}

lemma due_mono (h : s ≤ r) : Ev (due T s d ≤ due T r d) := by
  upar [Ev.of_forall h]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Hard.std_bill {I : Type} (z : Hy (I → ℝ)) (J : Finset I)
    (h : ∀ i, Std YY (z i)) :
    Std YY (∑ i ∈ J, z i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .const _
  | @insert i J hi ih =>
    simp only [sum_insert hi]
    show_std [h i, ih]

lemma due_std (sd : ∀ i, Std YY (d i)) : Std YY (due T r d) := by
  have : Std YY (∑ i ∈ T, (d i - 10 * coin)) :=
    std_bill (fun i => d i - 10 * coin) T fun i => by show_std [sd i]
  unfold due
  show_std [this]

lemma due_unit (i : Fin 4) : Ev (due {i} 10 d = d i) :=
  .of_forall (by simp [due])

lemma due_const : Ev (due T r (fun _ => a) = T.card * (a - 10 * coin) + r * coin) :=
  .of_forall (by simp [due, mul_sub])

lemma due_full : Ev (due univ r d = (∑ i, d i) + (r - 40) * coin) :=
  .of_forall (by
    intro
    simp only [due, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring)

lemma due_join (dis : Disjoint T U) :
    Ev (due (T ∪ U) (r + s) d = due T r d + due U s d) :=
  .of_forall (by
    intro
    simp only [due, sum_union dis, add_mul]
    exact add_add_add_comm ..)

variable [Clock] [Drum] [Scale]
  {x k k' : Hy (V 4)} {b : Hy Beam} {w : Hy Terms}

def Trace (w : Hy Terms) (x : Hy (V 4)) (T : Arms) (r : ℝ)
    (k : Hy (V 4)) (a : Hy ℝ) : Prop :=
  ∃ (v : Hy (Fin 4 → V 4)) (p : Hy Rates),
    Ev (∑ i ∈ T, v i = k) ∧
    Ev (due T r p ≤ a) ∧
    ∀ i ∈ T, Ping bent (w i) ⟨x, v i⟩ (p i)

namespace Trace

lemma unit (i : Fin 4) (h : Ping bent (w i) ⟨x, k⟩ a) :
    Trace w x {i} 10 k a :=
  ⟨(fun _ => k), (fun _ => a), .of_forall (by simp),
    (due_unit i).mono le_of_eq, fun j hj => by rw [mem_singleton.mp hj]; exact h⟩

lemma weaken (h : Trace w x T r k a)
    (margin : Ev (a + (s - r) * coin ≤ a')) : Trace w x T s k a' := by
  obtain ⟨v, p, e, b, q⟩ := h
  exact ⟨v, p, e, by upar [margin, b], q⟩

lemma join (h : Trace w x T r k a) (h' : Trace w x U s (k'-k) a')
    (dis : Disjoint T U) :
    Trace w x (T ∪ U) (r + s) k' (a + a') := by
  obtain ⟨v, p, e, b, q⟩ := h
  obtain ⟨v', p', e', b', q'⟩ := h'

  let vs : Hy (Fin 4 → V 4) := fun i => if i ∈ T then v i else v' i
  let ps : Hy Rates := fun i => if i ∈ T then p i else p' i
  have no i (hi : i ∈ U) := Finset.disjoint_left.mp dis.symm hi
  refine ⟨vs, ps, ?_, ?_, ?_⟩
  · exact filter_all _ => by
      rw [sum_union dis]
      refine Eq.trans ?_ ((congrArg₂ (· + ·) (¡e) (¡e')).trans (show k + (k'-k) = k' by abel))
      refine congrArg₂ _ (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i hi => ?_)
      · exact ite_eq_left hi
      · exact ite_eq_right (no i hi)
  · have join : Ev (due (T ∪ U) (r + s) ps = due T r ps + due U s ps) := due_join dis
    exact filter_all _ => by
      rw [¡join]
      refine add_le_add (le_trans (le_of_eq ?_) (¡b)) (le_trans (le_of_eq ?_) (¡b'))
      · exact congrArg (· + _) (sum_congr rfl fun i hi => by simp only [ps, ite_eq_left hi])
      · exact congrArg (· + _) (sum_congr rfl fun i hi => by simp only [ps, ite_eq_right (no i hi)])
  · intro i hi
    rcases mem_union.mp hi with hi | hi
    · simp only [vs, ps, ite_eq_left hi]; exact q i hi
    · simp only [vs, ps, ite_eq_right (no i hi)]; exact q' i hi

end Trace

structure Desk where
  c : Hy ℝ
  w : Hy Terms
  d : Hy Rates
  std : ∀ i, Std YY (d i)

def Here (l : Desk) (x : Hy (V 4)) : Prop :=
  InCh x ∧ NearTime l.c (x 0)

variable {l : Desk} {y : Hy (V 4)}
  {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  {f g : Hy (V 4 → E)}

structure Clear (l : Desk) (T : Arms) (r : ℝ) (f : Hy (V 4 → E)) : Prop where
  typed (x : Hy (V 4)) : Here l x → Typed 1 (due T r l.d) f x
  smooth (x : Hy (V 4)) : Here l x → Ev (ContDiffAt ℝ ∞ f x)
  trace {b : Hy Beam} {a : Hy ℝ} :
    Here l b.x → Ping bent f b a → Trace l.w b.x T r b.k a

omit [Drum] in
lemma Here.mic [ClockOK] (h : Here l x) (m : Mic (1 / 3) x y) : Here l y :=
  ⟨h.1.mic m, h.2.trans (.of_mic h.1.ok m.time)⟩

namespace Clear

lemma weaken (h : Clear l T r f) (e : s ≤ r) : Clear l T s f where
  typed x hx := haveI := hx.1.ok.fact; (h.typed x hx).mono_cost (due_mono e)
  smooth := h.smooth
  trace hx p := (h.trace hx p).weaken (by upar [Ev.of_forall e])

lemma mic [ClockOK] (h : Clear l T r f) (hx : Here l x) :
    MicTyped (1 / 3) 1 f x :=
  ⟨_, due_std l.std, fun y m => h.typed y (hx.mic m)⟩

lemma zero : Clear l T r (0 : Hy (V 4 → E)) where
  typed _ hx := haveI := hx.1.ok.fact; .zero
  smooth _ _ := .of_forall contDiffAt_const
  trace _ p := p.zero.elim

lemma add (h : Clear l T r f) (k : Clear l T r g) : Clear l T r (f + g) where
  typed x hx := haveI := hx.1.ok.fact; (h.typed x hx).add (k.typed x hx)
  smooth x hx := filter_all _ => (¡(h.smooth x hx)).add (¡(k.smooth x hx))
  trace hx p := p.of_add.elim (h.trace hx) (k.trace hx)

lemma sum {I : Type} {s : Finset I} {f : Hy (I → V 4 → E)}
    (h : ∀ i ∈ s, Clear l T r (f i)) : Clear l T r (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma congr (h : Clear l T r f) (e : Ev (f = g)) : Clear l T r g where
  typed x hx := (h.typed x hx).congr (filter_all _ => by rw [← ¡e])
  smooth x hx := filter_all _ => by rw [← ¡e]; exact ¡(h.smooth x hx)
  trace hx p := h.trace hx (p.congr (e.mono Eq.symm))

variable {I : Type} [Fintype I] {v : Hy (V 4 → I → ℂ)}

lemma pi (h : ∀ i, Clear l T r (fun x => v x i)) : Clear l T r v where
  typed x hx := haveI := hx.1.ok.fact; .pi fun i => (h i).typed x hx
  smooth x hx := by
    have : Ev (∀ i, ContDiffAt ℝ ∞ (fun y => v y i) x) :=
      eventually_all.mpr fun i => (h i).smooth x hx
    exact this.mono contDiffAt_pi.mpr
  trace hx p := by
    obtain ⟨i, hp⟩ := p.of_pi
    exact (h i).trace hx hp

lemma app (h : Clear l T r v) (i : I) : Clear l T r (fun x => v x i) where
  typed x hx := haveI := hx.1.ok.fact; (h.typed x hx).apply i
  smooth x hx := (h.smooth x hx).mono fun h => contDiffAt_pi.mp h i
  trace hx p := h.trace hx (p.of_map (ContinuousLinearMap.proj i))

variable [ClockOK] [BoxChartAPI]

lemma replace (h : Clear l T r f)
    (e : ∀ (x : Hy (V 4)), Here l x → Ev (g x = f x)) :
    Clear l T r g := by
  have germ (x : Hy (V 4)) (hx : Here l x) : Ev (g =ᶠ[𝓝 x] f) :=
    haveI := hx.1.ok.fact
    Mic.eventuallyEq fun _ m => e _ (hx.mic m)
  exact {
    typed := fun x hx => (h.typed x hx).congr (germ x hx)
    smooth := fun x hx =>
      filter_all _ => (¡(h.smooth x hx)).congr_of_eventuallyEq (¡(germ x hx))
    trace := fun hx p =>
      h.trace hx ⟨p.hx, p.std, p.box.congr p.hx fun _ m => e _ (hx.mic m)⟩ }

variable [FocusTheory]

section
variable [NarrowAPI]

lemma partial_step (h : Clear l T r f) (i : Fin 4) :
    Clear l T (r - 1) (pd i f) := by
  have typed (x : Hy (V 4)) (hx : Here l x) : Typed 1 (due T (r - 1) l.d) (pd i f) x :=
    haveI := hx.1.ok.fact
    ((h.typed x hx).pd i).mono_cost (by upar)
  refine ⟨typed, fun x hx => (h.smooth x hx).mono fun h => h.pd i (by simp), ?_⟩
  intro b a hx p
  have band : ‖b.k‖ ≲[sub] hh ^ (- (1 : ℝ)) := by
    simpa only [max_eq_right (show (1 : ℝ) / 3 ≤ 1 by norm_num)] using
      p.box.freq p.hx p.std (.const 1) (by upar)
        ⟨_, due_std l.std, fun _ m => typed _ (hx.mic m)⟩

  have q : Ping bent f b (a + 1) :=
    ⟨p.hx, by show_std [p.std], p.box.of_pd p.hx (by upar) band
      (fun _ m => (h.smooth _ (hx.mic m)).mono fun h => h.of_le (by simp))⟩
  exact (h.trace hx q).weaken (by upar)

lemma diff_step (h : Clear l T r v) (i : Fin 4) :
    Clear l T (r - 1) (diff i v) :=
  (h.partial_step i).replace fun _ hx => (h.smooth _ hx).mono fun h =>
    diff_eq (h.differentiableAt (by simp)) i

lemma axis (h : Clear l T 10 v) (j : Cc.JetIx I) :
    Clear l T 8 (fun x => diffJet x v j) := by
  rcases j with ⟨k, i⟩
  cases k with
  | val => exact (h.app i).weaken (by norm_num)
  | d a => exact ((h.diff_step a).app i).weaken (by norm_num)
  | dd a b => exact (((h.diff_step b).diff_step a).app i).weaken (by norm_num)

end

lemma mul {f g : Hy (V 4 → ℂ)} (h : Clear l T r f) (k : Clear l U s g)
    (dis : Disjoint T U) :
    Clear l (T ∪ U) (r + s - 1) (f * g) where
  typed x hx :=
    haveI := hx.1.ok.fact
    ((h.typed x hx).mul (k.typed x hx)).mono_cost
      (by upar [due_join (d := @l.d) (r := r) (s := s) dis])
  smooth x hx := filter_all _ => (¡(h.smooth x hx)).mul (¡(k.smooth x hx))
  trace := by
    intro b a hx p
    obtain ⟨z, c, sc, hz, hz'⟩ := NarrowK.of_bilinear (B := ContinuousLinearMap.mul ℂ ℂ)
      (f := @f) (g := @g) p.box p.hx p.std (.const _) (by upar)
      (h.mic hx) ((k.mic hx).mod p.ok) (.const _)
    norm_num at hz'
    have p₁ : Ping bent f ⟨b.x, z⟩ c := ⟨p.hx, sc, hz⟩
    have p₂ : Ping bent g ⟨b.x, b.k - z⟩ (a + 4 - c) :=
      ⟨p.hx, by show_std [p.std, sc], hz'⟩
    exact ((h.trace (b := ⟨b.x, z⟩) hx p₁).join
      (k.trace (b := ⟨b.x, b.k - z⟩) hx p₂) dis).weaken (by upar)

lemma product {n : ℕ} {p : Fin n → Arms} (hp : Cc.IsPart T p) (hn : 2 ≤ n)
    {f : Hy (Fin n → V 4 → ℂ)}
    (h : ∀ i, Clear l (p i) 8 (f i)) :
    Clear l T 15 (∏ i, f i) := by
  have sub (s : Finset (Fin n)) (hs : s.Nonempty) :
      Clear l (s.biUnion p) (1 + 7 * s.card) (∏ i ∈ s, f i) := by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton i =>
      simp only [singleton_biUnion, card_singleton, prod_singleton]
      exact (h i).weaken (by norm_num)
    | cons i s hi _ ih =>
      have dis : Disjoint (p i) (s.biUnion p) :=
        (disjoint_biUnion_right ..).mpr fun j hj => disjoint_left.mpr fun _ h₁ h₂ =>
          hi (((hp.existsUnique (hp.subset i h₁)).unique h₂ h₁) ▸ hj)
      simp only [prod_insert hi, card_insert_of_notMem hi, cons_eq_insert, biUnion_insert]
      exact ((h i).mul ih dis).weaken (by push_cast; linarith only)
  have e : univ.biUnion p = T := by
    ext i
    simp only [mem_biUnion, mem_univ, true_and]
    exact ⟨fun ⟨j, h⟩ => hp.subset j h, fun hh => (hp.existsUnique hh).exists⟩
  rw [← e]
  apply (sub univ ⟨⟨0, by omega⟩, mem_univ _⟩).weaken
  rw [card_univ, Fintype.card_fin]
  linarith only [show (2 : ℝ) ≤ n by exact_mod_cast hn]

lemma slow {f g : Hy (V 4 → ℂ)} (h : Clear l T r g) (k : Ch b0 0 f) :
    Clear l T r (f * g) where
  typed x hx := by
    have := hx.1.ok.fact
    have t : Typed 1 0 f x := (k.2.now x hx.1).mono_p (by upar)
    exact (t.mul (h.typed x hx)).congr_cost (.of_forall (zero_add _))
  smooth x hx := filter_all _ => (¡(k.1)).contDiffAt.mul (¡(h.smooth x hx))
  trace := by
    intro b a hx p
    have := hx.1.ok.fact
    have n : Narrow g b a := by
      simpa only [sub_zero] using
        NarrowK.of_smul_slow (r := @f) (f := @g) p.box p.hx p.std (.const 0)
          (fun y m => (k.2.now y (p.hx.mic m)).mono_p (by upar)) ((h.mic hx).mod p.ok)
    exact h.trace hx ⟨p.hx, p.std, n⟩

end Clear

variable {I : Type} [Fintype I]

omit [Scale] [Drum] in
def _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Hard.Matte (a : Hy (Rows I)) :=
  ∀ (n : ℕ) (i : Fin n → Cc.JetIx I) (j : I), Ch b0 0 (fun x => (a n i j x : ℂ))

lemma clear_stir [ClockOK] [BoxChartAPI] [FocusTheory] [NarrowAPI]
    {a : Hy (Rows I)} (slow : Matte a)
    {v : Hy (Arms → V 4 → I → ℂ)}
    (h : ∀ U : Arms, U.Nonempty → U ⊂ T → Clear l U 10 (v U)) :
    Clear l T 15 (stir a v T) := by
  simp only [stir_expand]
  refine .sum fun n hn => .sum fun p hp => .sum fun i _ => .pi fun j => ?_
  have nlo := (mem_Icc.mp hn).1
  have part := Cc.mem_parts.mp hp
  let f : Hy (Fin n → V 4 → ℂ) := fun k x => diffJet x (v (p k)) (i k)
  have mono := Clear.product (f := @f) part nlo fun k =>
    (h _ (part.nonempty k) (part.ssubset nlo k)).axis _
  refine (mono.slow (slow _ i j)).congr (.of_forall ?_)
  intro
  funext x
  simp only [Pi.mul_apply, prod_apply]
  rfl

def Entry (l : Desk) :=
  ∀ (x : Hy (V 4)), Here l x → ∀ i : Fin 4,
    Typed 1 (l.d i) (l.w i) x ∧ Ev (ContDiffAt ℝ ∞ (l.w i) x)

lemma leaf (e : Entry l) (i : Fin 4) : Clear l {i} 10 (l.w i) where
  typed x hx := (e x hx i).1.congr_cost ((due_unit i).mono Eq.symm)
  smooth x hx := (e x hx i).2
  trace _ := Trace.unit i

omit [Clock] [Drum] [Scale] in
lemma due_le (h : ∀ i ∈ T, Ev (d i ≤ d' i)) : Ev (due T r d ≤ due T r d') := by
  have e : Ev (∀ i ∈ T, d i ≤ d' i) := (eventually_all_finite T.finite_toSet).mpr h
  exact e.mono fun e => add_le_add_left (sum_le_sum fun i hi =>
    sub_le_sub_right (e i hi) _) _

lemma Clear.tight [ClockOK] [BoxChartAPI] [FocusTheory]
    (h : Clear l T r f) (e : Entry l)
    (hx : Here l x)
    (sd : ∀ i, Std YY (d i))
    (v : ∀ (y : Hy (V 4)), Mic (1 / 3) x y → ∀ i, ‖l.w i y‖ ≲[sub] hh ^ d i) :
    Typed 1 (due T (r - 1) d) f x := by
  have := hx.1.ok.fact
  have sa : Std YY (due T (r - 1) d) := due_std sd
  refine typed_sharpen (due_std l.std) sa (by upar)
    (fun _ m => h.typed _ (hx.mic (m.mono (by upar)))) fun y my => ?_
  have m : Mic (1 / 3) x y := my.mono (by upar)
  have hy := hx.mic m
  by_contra cheap
  obtain ⟨k, p⟩ := exists_narrowK ℂ hy.1 sa (.const 1) (by upar)
    (h.mic hy) (Budget.StrictBound.bound cheap)
  norm_num at p
  obtain ⟨_, ps, _, bill, tr⟩ := h.trace (b := ⟨y, k⟩) hy ⟨hy.1, by show_std [sa], p⟩

  have swell : Ev (due T r d ≤ due T r ps) := due_le fun i hi => by
    have s := (tr i hi).box.price hy.1 (tr i hi).std (sd i)
      (fun z mz => (e z (hy.mic mz) i).2.mono fun h => h.continuousAt)
      (fun z mz => v z (m.trans mz) i)
    upar [s]
  exact ev_const.mp (by upar [bill, swell])

end Ledger
end

section
open Ultra Param Finset EAlg _root_.Filter Ledger
open Event (Arms)
open scoped _root_.ContDiff Topology FastInstances

/-! ## Approximation on a patch

For this alone it's convenient to ignore tiny cost losses (on the A
scale). We compare values to an approximate solution using this simple
relation, compatible with polynomial evaluation.
-/

section

variable [Scale]
  {E : Type} [NormedAddCommGroup E]
  {u v u' v' : Hy E} {r : ℝ}

def Depth (r : ℝ) (u : Hy E) :=
  ∀ s : ℝ, s < r → ‖u‖ ≲[sub] hh ^ (s * (A : ℝ))

structure Echo (u v : Hy E) : Prop where
  own : Depth 0 u
  close : Depth 1.993 (u - v)

namespace Echo

lemma zero : Echo (0 : Hy E) 0 := by
  constructor <;> intro s _ <;> simp <;> exact .zero

lemma add (h : Echo u v) (k : Echo u' v') :
    Echo (u + u') (v + v') where
  own s lt := by vgrow [h.own s lt, k.own s lt]
  close s lt := by
    have e : Ev (u + u' - (v + v') = (u - v) + (u'-v')) := .of_forall (add_sub_add_comm ..)
    vgrow [e, h.close s lt, k.close s lt]

lemma congr (h : Echo u v) (e : Ev (u = u')) (d : Ev (v = v')) : Echo u' v' where
  own s lt := by vgrow [h.own s lt, e]
  close s lt := by vgrow [h.close s lt, (e.and d).mono fun ⟨i, j⟩ => congrArg₂ (· - ·) i j]

lemma their (h : Echo u v) : Depth 0 v := by
  intro s lt
  vgrow! [h.own s lt, h.close s (lt.trans (by norm_num))]

lemma sum {I : Type} {s : Finset I} {f g : Hy (I → E)} (h : ∀ i ∈ s, Echo (f i) (g i)) :
    Echo (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun _ hj => h _ (mem_insert_of_mem hj))

variable [Fact Scale.Ok]

lemma match_self (h : ‖u‖ ≲[sub] hh ^ (0 : ℝ)) : Echo u u where
  own _ lt := h.trans (scaleOk.rpow_le (by upar [Ev.of_forall lt]))
  close _ _ := by simp; exact .zero

private lemma depth_mul {x y : Hy ℂ} {r s : ℝ}
    (h : Depth r x) (k : Depth s y) :
    Depth (r + s) (x * y) := by
  intro t lt
  obtain ⟨p, lo, hi⟩ := exists_between (sub_lt_iff_lt_add.mpr lt)
  have e : Ev (hh ^ (t * A) = hh ^ (p * A) * hh ^ ((t - p) * A)) := by
    filter_upwards [scaleOk.pos] with i h
    rw [← Real.rpow_add h]
    congr 1
    ring
  vgrow [e, h p hi, k (t - p) (sub_lt_comm.mp lo)]

lemma mul {x y x' y' : Hy ℂ}
    (h : Echo x x') (k : Echo y y') : Echo (x * y) (x'*y') where
  own := by simpa only [add_zero] using depth_mul h.own k.own
  close t lt := by
    have e : Ev (x * y - x'*y' = x * (y - y') + (x - x') * y') := .of_forall (by intro; ring)
    vgrow [e, depth_mul h.own k.close t (by simpa using lt),
      depth_mul h.close k.their t (by simpa using lt)]

lemma prod {I : Type} {s : Finset I} {f g : Hy (I → ℂ)} (h : ∀ i ∈ s, Echo (f i) (g i)) :
    Echo (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    apply match_self
    simpa using Budget.Bound.refl (x := 1) (b := sub)
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun _ hj => h _ (mem_insert_of_mem hj))

end Echo

lemma Depth.map [NormedSpace ℝ E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Depth r u) (m : E →L[ℝ] F) : Depth r (m u) := by
  intro s lt
  vgrow [h s lt]

lemma Echo.map [NormedSpace ℝ E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Echo u v) (m : E →L[ℝ] F) : Echo (m u) (m v) where
  own := h.own.map _
  close := by simp only [← map_sub]; exact h.close.map _

lemma Echo.pi {I : Type} [Fintype I] [NormedSpace ℝ E]
    {f g : Hy (I → E)} (h : ∀ i, Echo (f i) (g i)) : Echo f g := by
  classical
  let s : I → E →L[ℝ] (I → E) := fun i => ContinuousLinearMap.single ℝ (fun _ => E) i
  have e (v : I → E) : ∑ i, s i (v i) = v := by
    change ∑ i, Pi.single i (v i) = v
    ext j
    simp [Pi.single_apply]
  refine (Echo.sum (f := fun i => s i (f i)) (g := fun i => s i (g i))
    (s := univ) (fun i _ => (h i).map (s i))).congr (.of_forall (e _)) (.of_forall (e _))

variable [Clock] {I : Type} [Fintype I] {T : Arms} {x : Hy (V 4)}

lemma echo_stir {a : Hy (Rows I)} (slow : Matte a)
    {b : Hy (Cc.Table (Cc.JetIx I) I ℂ)}
    {v : Hy (Arms → V 4 → I → ℂ)}
    {w : Hy (Arms → Cc.JetIx I → ℂ)}
    (hx : InCh x)
    (eq : ∀ (n : ℕ) (i : Fin n → Cc.JetIx I) (j : I),
      Ev (a.atC x n i j = b n i j))
    (h : ∀ U : Arms, U.Nonempty → U ⊂ T → ∀ j : Cc.JetIx I,
      Echo (diffJet x (v U) j) (w U j)) :
    Echo (stir a v T x) (Cc.mix b w T 1) := by
  have := hx.ok.fact
  refine .pi fun j => ?_
  simp only [stir, Cc.mix, Pi.one_apply, one_mul]
  refine .sum fun n hn => .sum fun p hp => .sum fun i _ => .mul ?_ (.prod fun k _ => ?_)
  · have cap : ‖a.atC x n i j‖ ≲[sub] hh ^ (0 : ℝ) := ((slow n i j).2.now x hx).val
    exact (Echo.match_self cap).congr (.of_forall rfl) (eq ..)
  · have part := Cc.mem_parts.mp hp
    exact h _ (part.nonempty k) (part.ssubset (mem_Icc.mp hn).1 k) _
end

/-! ## Smoothness (for global applications) -/

variable {I : Type} [Fintype I]

lemma smooth_diff {v : V 4 → I → ℂ} (h : ContDiff ℝ ∞ v) (i : Fin 4) :
    ContDiff ℝ ∞ (diff i v) := by
  have e : diff i v = pd i v := funext fun _ =>
    diff_eq (h.differentiable (by simp) _) i
  rw [e]
  exact h.pd i (by simp)

lemma smooth_axis {v : V 4 → I → ℂ} (h : ContDiff ℝ ∞ v) (j : Cc.JetIx I) :
    ContDiff ℝ ∞ (fun x => diffJet x v j) := by
  rcases j with ⟨k, i⟩
  cases k with
  | val => exact contDiff_pi.mp h i
  | d a => exact contDiff_pi.mp (smooth_diff h a) i
  | dd a b => exact contDiff_pi.mp (smooth_diff (smooth_diff h b) a) i

lemma smooth_stir [Clock] {T : Arms} {a : Hy (Rows I)} (slow : Matte a)
    {v : Hy (Arms → V 4 → I → ℂ)}
    (h : ∀ U : Arms, U.Nonempty → U ⊂ T → Ev (ContDiff ℝ ∞ (v U))) :
    Ev (ContDiff ℝ ∞ (stir a v T)) := by
  have c : Ev (∀ n ∈ Icc 2 T.card, ∀ i j, ContDiff ℝ ∞ (fun x => (a n i j x : ℂ))) :=
    (eventually_all_finite (Icc 2 T.card).finite_toSet).mpr fun n _ =>
      eventually_all.mpr fun i => eventually_all.mpr fun j => (slow n i j).1
  have d : Ev (∀ U : Arms, U.Nonempty → U ⊂ T → ContDiff ℝ ∞ (v U)) :=
    eventually_all.mpr fun _ => eventually_all.mpr fun ne => eventually_all.mpr (h _ ne)
  exact filter_all _ => by
    refine contDiff_pi.mpr fun j => ?_
    simp only [stir, Cc.mix, Pi.one_apply, one_mul]
    refine .sum fun n hn => .sum fun p hp => .sum fun i _ =>
      ((¡c) n hn i j).mul (contDiff_prod fun k _ => ?_)
    have part := Cc.mem_parts.mp hp
    exact smooth_axis ((¡d) _ (part.nonempty k) (part.ssubset (mem_Icc.mp hn).1 k)) _

/-! ## Substitution into the Taylor table, or other smooth functions of state -/

open EAlg WJ
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Clock]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def coat : Hy ((State → E) → (V 4 → State) → (V 4 → E)) :=
  fun f y => full (fun x => f (y x))

def Satin (f : State → E) : Prop :=
  ∀ z : State, State.Good z → ContDiffAt ℝ ∞ f z

structure Base (p : Hy ℝ) (y : Hy (V 4 → State)) : Prop where
  ch : Ch p 0 y
  warm [Scale] {x : Hy (V 4)} : InCh x → Warm State.Good (y x)

variable {p a c : Hy ℝ} {x : Hy (V 4)} {y y' : Hy (V 4 → State)} {f : State → E}
  {z : Hy (ℝ → V 4 → State)}

namespace Satin

lemma cd [Scale] (sf : Satin f) (b : Base p y) (hx : InCh x) :
    Ev (ContDiffAt ℝ ∞ (fun x => f (y x)) x) :=
  ((b.warm hx).ev_state.and b.ch.1).mono fun h => (sf _ h.1).comp _ h.2.contDiffAt

variable [ClockOK]

lemma germ [Scale] (sf : Satin f) (b : Base p y) (hx : InCh x) :
    Ev (coat f y =ᶠ[𝓝 x] (fun x => f (y x))) :=
  full_inCh hx fun _ => sf.cd b

lemma eq [Scale] (sf : Satin f) (b : Base p y) (hx : InCh x) :
    Ev (coat f y x = f (y x)) := (sf.germ b hx).mono EventuallyEq.eq_of_nhds

lemma ch (sf : Satin f) (b : Base p y) : Ch p 0 (coat f y) :=
  .full_of (fun _ => sf.cd b) fun _ hx =>
    letI := hx.ok.fact
    ((b.warm hx).typed (.const _) (.of_forall sf)).comp (b.ch.typed hx)

lemma path [Scale] (sf : Satin f) (h : ∀ t : Hy ℝ, Lim t → Base p (z t))
    (hz : ChPath c z) : ChPath c (fun t => coat f (z t)) := by
  intro x hx zn
  let := hx.ok.fact
  exact ((hz x hx zn).comp (.const _) (.of_forall sf) (fun t ht => (h t ht).warm hx)).congr
    fun t ht => (sf.eq (h t ht) hx).mono Eq.symm

lemma change [CompleteSpace E] (sf : Satin f) (b : Base p y) (b' : Base p y')
    (ha : Std YY a) (pa : Ev (0 < a)) (d : Ch p a (y' - y)) :
    Ch p a (coat f y' - coat f y) :=
  Ch.mk (((sf.ch b').1.and (sf.ch b).1).mono fun h => h.1.sub h.2)
    fun _ hx _ sk =>
      letI := hx.ok.fact
      (Taylor.diff ((b.ch.typed hx).jet sk) (b.warm hx) sk ha pa ((d.typed hx).jet sk)
        (.const _) (.of_forall sf)).congr <|
        ((sf.germ b' hx).and (sf.germ b hx)).mono fun h => h.1.sub h.2

end Satin

def row (k : ℕ) (i : Fin k → Cc.JetIx SymIx) (j : SymIx) (s : State) : ℝ :=
  Cc.taylor Reduced.form s k i j

def rows : Hy ((V 4 → State) → Rows SymIx) :=
  fun y k i j => coat (row k i j) y

omit [Clock] in
lemma satin_row (k : ℕ) (i : Fin k → Cc.JetIx SymIx) (j : SymIx) :
    Satin (row k i j) :=
  fun s h =>
    contDiffAt_pi.mp (contDiffAt_pi.mp
      (Cc.taylor_cd (F := Reduced.form) (z := s) (Reduced.form_smoothAt h) k) i) j

def MattePath [Scale] (c : Hy ℝ) (a : Hy (ℝ → Rows I)) : Prop :=
  ∀ (k : ℕ) (i : Fin k → Cc.JetIx I) (j : I),
    ChPath c (fun t x => (a t k i j x : ℂ))

variable [ClockOK]

lemma Base.matte (b : Base b0 y) : Matte (rows y) :=
  fun k i j => ((satin_row k i j).ch b).map Complex.ofRealCLM

lemma Base.eqC [Scale] (b : Base p y) (hx : InCh x)
    (k : ℕ) (i : Fin k → Cc.JetIx SymIx) (j : SymIx) :
    Ev ((rows y).atC x k i j = (Cc.taylor Reduced.form (y x) k i j : ℂ)) :=
  ((satin_row k i j).eq b hx).mono (congrArg _)

lemma rows_path [Scale] (h : ∀ t : Hy ℝ, Lim t → Base p (z t)) (hz : ChPath c z) :
    MattePath c (fun t => rows (z t)) :=
  fun k i j => ((satin_row k i j).path h hz).map Complex.ofRealCLM

lemma base [Drum] [DrumOK] {u : Hy Fld} (b : Buttoned p u) : Base p (state u) :=
  ⟨b.ch_state, fun hx => (b.snug hx).warm⟩

/-! ## Stirring paths -/

variable [Scale]

omit [ClockOK] [NormedSpace ℝ E] in
lemma path_sum {J : Type} {s : Finset J} {v : Hy (ℝ → V 4 → J → E)}
    (h : ∀ i ∈ s, ChPath c (fun t x => v t x i)) :
    ChPath c (fun t x => ∑ i ∈ s, v t x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x hx _
    have := hx.ok.fact
    simp only [sum_empty]
    exact Regular.const (by simp only [norm_zero]; ugrow [])
  | @insert i s hs ih =>
    simp only [sum_insert hs]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

omit [ClockOK] in
lemma path_prod {J : Type} {s : Finset J} {v : Hy (ℝ → V 4 → J → ℂ)}
    (h : ∀ i ∈ s, ChPath c (fun t x => v t x i)) :
    ChPath c (fun t x => ∏ i ∈ s, v t x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x hx _
    have := hx.ok.fact
    simp only [prod_empty]
    exact Regular.const (by simp only [norm_one]; ugrow [])
  | @insert i s hs ih =>
    simp only [prod_insert hs]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

def coord (j : Cc.JetIx I) : Jet2 (I → ℂ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj j).comp Cc.coordsL.toContinuousLinearMap

lemma path_axis {v : Hy (ℝ → V 4 → I → ℂ)}
    (h : ∀ t : Hy ℝ, Lim t → Ch 1 a (v t)) (sa : Std YY a)
    (hv : ChPath c v) (j : Cc.JetIx I) :
    ChPath c (fun t x => diffJet x (v t) j) := by
  refine ((hv.j2 h (.const _) sa (.of_forall zero_le_one)).map (coord j)).congr fun t ht =>
    (h t ht).1.mono fun cd => funext fun x => ?_
  exact congrFun (diffJet_eq (cd.contDiffAt.of_le (by decide))).symm j

omit [ClockOK] in
lemma path_stir {T : Arms} {a : Hy (ℝ → Rows I)} (slow : MattePath c a)
    {v : Hy (ℝ → Arms → V 4 → I → ℂ)}
    (h : ∀ U : Arms, U.Nonempty → U ⊂ T → ∀ j : Cc.JetIx I,
      ChPath c (fun t x => diffJet x (v t U) j)) :
    ChPath c (fun t => stir (a t) (v t) T) := by
  refine .pi fun j => ?_
  simp only [stir, Cc.mix, Pi.one_apply, one_mul]
  refine path_sum fun n hn => path_sum fun p hp => path_sum fun i _ =>
    (slow n i j).mul (path_prod fun k _ => ?_)
  have part := Cc.mem_parts.mp hp
  exact h _ (part.nonempty k) (part.ssubset (mem_Icc.mp hn).1 k) _

end

section

open Ultra Param Finset EAlg _root_.Filter Ledger WJ
open Event (Arms)
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
  FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Construction -/

variable [Clock] [Drum] [GreenOps]

def recipe : Hy (Fld → Recipe SymIx) :=
  fun n => ⟨rows (state (Z n)), elliptic n⟩

class RecipeSpec [Quartic] : Prop where
  root : @Quartic.qRoot _ = (fun n => (recipe n).root : Hy (Fld → Terms → CFld))

@[instance_reducible] def makeQuartic : Quartic := ⟨fun n => (recipe n).root⟩

lemma makeRecipeSpec : @RecipeSpec _ _ _ makeQuartic :=
  letI := makeQuartic
  ⟨rfl⟩

variable [GreenAPI]
  {l : Desk} {T : Arms}
  {n : Hy Fld} {w : Hy Terms} {x : Hy (V 4)} {d : Hy Rates} {c : Hy ℝ}

lemma recipe_real : Ev ((recipe n).Real) :=
  elliptic_law.conj.mono fun h f => (h _ f).symm

lemma clear_elliptic [Scale] (vn : ValidN n) {f : Hy CFld} (h : Clear l T 15 f) :
    Clear l T 10 (elliptic n f) := by
  have sd : Std YY (due T 15 l.d) := due_std l.std
  have win : WindowCh l.c (due T 15 l.d) f :=
    fun x hx ht => ⟨h.typed x ⟨hx, ht⟩, h.smooth x ⟨hx, ht⟩⟩
  have w : WindowCh l.c (due T 10 l.d) (elliptic n f) :=
    (elliptic_law.window vn sd win).mono (by upar)
  refine ⟨fun _ hx => (w _ hx.1 hx.2).1, fun _ hx => (w _ hx.1 hx.2).2, ?_⟩
  intro b a hx p

  have q : Ping Test.bent f b (a + packetFee) :=
    ⟨p.hx, by show_std [p.std],
      (elliptic_narrow vn ((win.waveWindow sd).near hx.2) hx.1 p.std p.box).1⟩
  exact (h.trace hx q).weaken (by upar)

omit [GreenAPI] in
lemma vm_empty : Ev ((recipe n).vm w ∅ = 0) := .of_forall (by
  intro
  rw [Recipe.vm_eq, sprout_other _ (by simp), Recipe.sn_small _ _ (by simp),
      map_zero, add_zero])

lemma smooth_vm (h : ∀ i : Fin 4, Ev (ContDiff ℝ ∞ (w i))) :
    Ev (ContDiff ℝ ∞ ((recipe n).vm w T)) := by
  by_cases he : T.card = 1
  · obtain ⟨i, rfl⟩ := card_eq_one.mp he
    simp only [Recipe.vm_singleton]
    exact h i
  · simp only [Recipe.vm_eq, sprout_other _ he, zero_add]
    exact elliptic_law.smooth.mono fun k => k ..

variable [ClockOK] [DrumOK] [CbLow]
  [BoxChartAPI] [FocusTheory] [NarrowAPI]

lemma clear_vm [Scale] (vn : ValidN n) (e : Entry l) :
    Clear l T 10 ((recipe n).vm l.w T) := by
  rcases eq_empty_or_nonempty T with rfl | ht
  · exact Clear.zero.congr (vm_empty.mono Eq.symm)
  induction T, ht using Cc.slotInduction with
  | leaf i =>
      simp only [Recipe.vm_singleton]
      exact leaf e i
  | step T ht ih =>
      simp only [Recipe.vm_step _ _ ht]
      exact clear_elliptic vn (clear_stir (base vn.buttoned).matte ih)

lemma clear_sn [Scale] (vn : ValidN n) (e : Entry l) :
    Clear l T 15 ((recipe n).sn l.w T) :=
  clear_stir (base vn.buttoned).matte fun _ _ _ => clear_vm vn e

structure RatesOK (d : Hy Rates) (w : Hy Terms) : Prop where
  std : ∀ i, Std YY (d i)
  ch : ∀ i, Ch 1 (d i) (w i)

omit [GreenOps] [GreenAPI] [ClockOK] [DrumOK] [CbLow] [BoxChartAPI] [FocusTheory]
  [NarrowAPI] [Drum] in
lemma RatesOK.entry [Scale] (h : RatesOK d w) (c : Hy ℝ) :
    Entry ⟨@c, @w, @d, h.std⟩ :=
  fun x hx i => (h.ch i).windowCh x hx.1 hx.2

lemma RatesOK.vm (h : RatesOK d w) (vn : ValidN n) :
    Ch 1 (due T 10 d) ((recipe n).vm w T) :=
  .mk (smooth_vm (fun i => (h.ch i).1))
    fun x hx => (clear_vm vn (h.entry (x 0))).typed x ⟨hx, .refl _⟩

lemma RatesOK.sn (h : RatesOK d w) (vn : ValidN n) :
    Ch 1 (due T 15 d) ((recipe n).sn w T) := by
  refine .mk (smooth_stir (base vn.buttoned).matte ?_)
    (fun x hx => (clear_sn vn (h.entry (x 0))).typed x ⟨hx, .refl _⟩)
  exact fun _ _ _ => (h.vm vn).1

section

variable [Scale]
  {N : Hy (ℝ → Fld)} {W : Hy (ℝ → Terms)}

lemma root_path (hc : Alive c) (h : ∀ t : Hy ℝ, Lim t → ValidN (N t))
    (sd : ∀ i, Std YY (d i))
    (cap : ∀ t : Hy ℝ, Lim t → RatesOK d (W t))
    (hn : ChPath c N) (hw : SignalPath c W) :
    ChPath c (fun t => (recipe (N t)).root (W t)) := by
  have button t ht := (h t ht).buttoned
  have mat := rows_path (fun t ht => base (button t ht)) (hn.z.state button)
  let vm : Hy (ℝ → Arms → CFld) := fun t => (recipe (N t)).vm (W t)
  have step {T : Arms}
      (ih : ∀ U : Arms, U.Nonempty → U ⊂ T → ChPath c (fun t => vm t U)) :
      ChPath c (fun t => (recipe (N t)).sn (W t) T) :=
    path_stir mat fun _ hu sub =>
      path_axis (fun t ht => (cap t ht).vm (h t ht)) (due_std sd) (ih _ hu sub)
  suffices ∀ T : Arms, T.Nonempty → ChPath c (fun t => vm t T) from
    step (fun _ ht _ => this _ ht)
  intro T ht
  induction T, ht using Cc.slotInduction with
  | leaf i =>
      simp only [vm, Recipe.vm_singleton]
      exact hw i
  | step T ht ih =>
      simp only [vm, Recipe.vm_step _ _ ht]
      exact elliptic_law.path hc (due_std sd)
        (fun t ht => ⟨h t ht, (cap t ht).sn (h t ht)⟩) hn (step ih)

end

/-! ## Comparison to a local model -/
section
open scoped CArith

variable [Scale] {y : Hy (V 4)} {v : Hy (Arms → CFld)}
  (hx : InCh x) (vn : ValidN n) (h : RatesOK d w) (model : RootModel n w v x)
include hx vn h model

lemma typed_in_patch (m : Mic 0.1 x y) :
    Typed 1 (-rootFee) ((recipe n).vm w T) y := by
  have := hx.ok.fact
  let flat : Hy Rates := fun _ => -1000
  have yy := hx.mic m
  have cap (z : Hy (V 4)) (mz : Mic (1 / 3) y z) (i) :
      ‖w i z‖ ≲[sub] hh ^ flat i := by
    obtain ⟨t, b⟩ := model.leaf i z (m.trans (mz.mono (by upar)))
    have b' := b.trans (hx.ok.rpow_le (show Ev (-1000 ≤ 1.993 * (A : ℝ)) by upar))
    have e : Ev (w i z = (w i z - v {i} z) + v {i} z) :=
      .of_forall (sub_add_cancel ..).symm
    dsimp only [flat]
    vgrow [b', t.val, e]
  have e := h.entry (y 0)
  have cl := clear_vm (T := T) vn e
  refine (cl.tight e ⟨yy, .refl _⟩ (fun _ => .const _) cap).mono_cost ?_
  have cd : (T.card : ℝ) ≤ 4 := by
    exact_mod_cast (show T.card ≤ 4 by simpa using card_le_univ T)
  change Ev (-rootFee ≤ due T (10 - 1) (fun _ => -1000))
  upar [due_const (r := 10 - 1) (T := T) (a := -1000), Ev.of_forall cd]

lemma leaf_close (m : Mic 0.1 x y) (i : Fin 4) :
    Depth 1.993 (j2 (w i) y - j2 (v {i}) y) := by
  have := hx.ok.fact
  have m' {z : Hy (V 4)} (mz : Mic 1 y z) := m.trans (mz.mono (by upar))
  have raw {z : Hy (V 4)} (mz : Mic 1 y z) : Typed 1 (-rootFee) (w i - v {i}) z := by
    have t := typed_in_patch (T := {i}) hx vn h model (m' mz)
    simp only [Recipe.vm_singleton] at t
    exact t.sub ((model.leaf _ _ (m' mz)).1.mono_cost (by upar))
  have typ : Typed 1 (1.993 * (A : ℝ)) (w i - v {i}) y :=
    typed_sharpen (by show_std []) (by show_std []) (by upar) (fun _ => raw)
      fun _ mz => (model.leaf _ _ (m' mz)).2
  have reg := model.reg {i} (singleton_nonempty _) (by simp) y m
  intro s hs
  have t := ((typ.j2 (by upar)).congr (g := j2 (w i) - j2 (v {i}))
    (filter_all _ => (j2_sub_germ ((¡((h.ch i).1)).contDiffAt.of_le (by decide))
      ((¡reg).of_le (by decide))).symm)).val
  exact t.trans (hx.ok.rpow_le (by carith [hs]))

lemma step_close (ht : 2 ≤ T.card) (proper : T.card < 4)
    (ech : ∀ z : Hy (V 4), Mic 0.1 x z →
      Echo ((recipe n).sn w T z) (rootMixed n v T z))
    (m : Mic 0.1 x y) :
    Depth 1.993 (j2 ((recipe n).vm w T) y - j2 (v T) y) := by
  obtain ⟨_, _, _, _, _, pos, sc, sp, sq, range, osc⟩ := model.oscillation T ht proper
  simp only [Recipe.vm_step _ _ ht]
  intro s hs
  obtain ⟨r, lo, hi⟩ := exists_between hs
  have sr : Std YY (r * (A : ℝ)) := by show_std []
  refine (elliptic_local vn ((h.sn vn).waveWindow (due_std h.std)) (hx.mic m)
    pos sc sp sq (.const _) range (fun z mz => osc z (m.trans mz))
    (fun z mz => model.reg T (card_pos.mp (by omega)) proper z (m.trans mz))
    sr ?_).trans (hx.ok.rpow_le (by carith [lo]))
  intro z mz
  have p : ‖linWave n (v T) z - rootMixed n v T z‖ ≲[sub] hh ^ (r * (A : ℝ)) :=
    (model.equation T ht proper z (m.trans mz)).trans (hx.ok.rpow_le (by carith [hi]))
  have e : Ev (linWave n (v T) z - (recipe n).sn w T z =
      (linWave n (v T) z - rootMixed n v T z) - ((recipe n).sn w T z - rootMixed n v T z)) :=
    .of_forall (sub_sub_sub_cancel_right ..).symm
  vgrow [e, p, (ech z (m.trans mz)).close r hi]

lemma root_echo :
    Echo ((recipe n).root w x) (rootMixed n v univ x) := by
  let Claim (T : Arms) := ∀ y : Hy (V 4), Mic 0.1 x y →
    Depth 1.993 (j2 ((recipe n).vm w T) y - j2 (v T) y)
  have step {T : Arms} (ih : ∀ U : Arms, U.Nonempty → U ⊂ T → Claim U)
      (y : Hy (V 4)) (m : Mic 0.1 x y) :
      Echo ((recipe n).sn w T y) (rootMixed n v T y) := by
    have := hx.ok.fact
    have b := base vn.buttoned
    refine echo_stir b.matte (hx.mic m) (b.eqC (hx.mic m)) fun U ne sub j => ?_
    have e : Echo (j2 ((recipe n).vm w U) y) (j2 (v U) y) := by
      refine ⟨fun _ hs => ?_, ih U ne sub y m⟩
      exact ((typed_in_patch hx vn h model m).j2 (by upar)).val.trans
        (hx.ok.rpow_le (by carith [hs]))
    refine (e.map (coord j)).congr ?_ (.of_forall rfl)
    exact (h.vm (T := U) vn).1.mono fun cd =>
      congrFun (diffJet_eq (cd.contDiffAt.of_le (by decide))).symm j

  refine step ?_ x (.refl x)
  intro T ht
  induction T, ht using Cc.slotInduction with
  | leaf i =>
      intro _ y m
      simp only [Recipe.vm_singleton]
      exact leaf_close hx vn h model m i
  | step T ht ih =>
      intro proper y m
      exact step_close hx vn h model ht (by simpa using card_lt_card proper)
        (step (fun U ne sub => ih U ne sub (sub.trans proper))) m

end

lemma makeRootOK [Quartic] [RecipeSpec] : RootOK := by
  have root : @Quartic.qRoot _ = (fun n => (recipe n).root : Hy (Fld → Terms → CFld)) :=
    RecipeSpec.root
  constructor
  · rw [root]
    exact .of_forall (fun n => ⟨(recipe n).root_multi.bundled, rfl⟩)
  · intro n w d vn sd hw
    rw [root]
    have h : RatesOK d w := ⟨sd, hw⟩
    exact (h.sn vn).mono_cost (by upar [due_full (d := @d) (r := 15)])
  · intro _ c d hc sd n w shape hn hw
    rw [root]
    exact root_path (d := fun _ => d) hc (fun t ht => (shape t ht).1)
      (fun _ => sd) (fun t ht => ⟨fun _ => sd, (shape t ht).2⟩) hn hw
  · rintro _ x n w d hx vn ⟨a, sa, win⟩ sd cap
    rw [root]
    have := hx.ok.fact
    let l : Desk := ⟨(x 0), @w, (fun _ => a), fun _ => sa⟩
    have e : Entry l := fun y hy => win y hy.1 hy.2
    have here : Here l x := ⟨hx, .refl _⟩
    have s := clear_sn (T := univ) vn e
    exact ⟨(s.tight e here sd cap).mono_cost (by upar [due_full (d := @d) (r := 15 - 1)]),
      s.smooth x here⟩
  · rintro _ b d n w hx vn ⟨a, sa, win⟩ sd ping
    rw [root] at ping
    let l : Desk := ⟨b.time, @w, (fun _ => a), fun _ => sa⟩
    have e : Entry l := fun y hy => win y hy.1 hy.2
    have here : Here l b.x := ⟨hx, .refl _⟩
    obtain ⟨k, p, eq, pay, h⟩ :=
      (clear_sn vn e).trace (b := @b) here ⟨hx, sd, ping⟩
    exact ⟨k, p, (fun j => (h j (mem_univ _)).std), eq,
      by upar [pay, due_full (d := @p) (r := 15)],
      (fun j => (h j (mem_univ _)).box)⟩
  · intro _ x n w d v hx vn sd signal model
    rw [root]
    have h : RatesOK (fun _ => d) w := ⟨fun _ => sd, signal⟩
    exact (root_echo hx vn h model).close _ (by norm_num)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.CPU.Hard.makeQuartic SmoothBranching.CPU.Hard.makeRecipeSpec SmoothBranching.CPU.Hard.makeRootOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Hard
