module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Symbol.Rack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Symbol.Wicket

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Hard-edge surface probes

Provides `Wicket` after `Rack`.

The reference momentum rank and weight relation are also required
of witnesses for the hard-edge tests. We will extract one type from
the plane reference (`Rack`) and supply an explicit elementary
configuration for the other (TT).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Symbol

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
namespace Crests

open ZoomCalc Place Place.Voltage
open scoped Matrix

variable {k : Kind}

/-- Momentum readback on a stripe. -/
public theorem readback {d : Dim} {R : Type} [Field R]
    (s : Sample (d.Leg k) R) (w : d.Leg k → R) (e : d.Seat k) (u : Fin 4) :
    (d.moment s.x s.z .head *ᵥ w) (.inl (e, u)) =
      ∑ i, Dim.pitch ((s.edge e.val).x i) ((s.edge e.val).z i) u * w (d.hit e.val i) := by
  change _ = d.bill (fun i => Dim.pitch (s.x i) (s.z i) u * w i) e.val
  rw [Dim.bill_eq]
  exact Finset.sum_congr rfl fun i _ => by simp [Dim.moment, Dim.Holds, ite_mul]

variable [Request] [Design] [Zoom]

def push (s : Sample (Leg k) ℝ) : Sample (Leg k) K :=
  (algebraMap ℝ K) ∘ s

theorem push_regular {v : dims.Voice k ℝ} (h : v.Hum) :
    Surface.Regular (push (head v)) := by
  have mat : Surface.mat (push (head v)) = (v.m .head).map K.real := by
    ext (⟨e, u⟩ | r) i
    · change (dims.moment (K.real ∘ v.x) (K.real ∘ v.z) .head) _ _ = _
      simp only [Matrix.map_apply, Dim.Voice.m, Dim.moment, Dim.Holds, ↓reduceIte,
        Matrix.of_apply, Sum.elim_inl, Function.comp_apply, apply_ite K.real, map_zero]
      congr 1
      fin_cases u <;> simp [Dim.pitch, map_ofNat]
    · simp [Surface.mat, Dim.Voice.m, Dim.moment, Dim.Holds, apply_ite K.real]
  refine ⟨fun _ => .real _, ?_, ?_⟩
  · rw [mat]
    funext u
    change (_ *ᵥ K.real ∘ v.w .head) _ = 0
    rw [← RingHom.map_mulVec, h.momentum]
    exact map_zero _
  · obtain ⟨A, hA⟩ := h.full .head
    refine ⟨A.map K.real, ?_, fun _ _ => .real _⟩
    ext i j
    rw [mat, ← RingHom.map_matrix_mul, hA]
    simp [Matrix.one_apply, apply_ite K.real]

theorem push_low [Boards] {s : Sample (Leg k) ℝ}
    (h : MvPolynomial.aeval s (board dims k).fuel ≠ 0) :
    Low 0 (MvPolynomial.aeval (push s) (board dims k).fuel) := by
  have map : (Algebra.ofId ℝ K).comp (MvPolynomial.aeval s) = MvPolynomial.aeval (push s) :=
    MvPolynomial.comp_aeval ..
  rw [← map, AlgHom.comp_apply]
  exact (ExactPrice.real h).low

variable {L : Type} [Fintype L]

def send (s : Sample L K) (w : L → K) (u : Fin 4) : K :=
  ∑ i, Dim.pitch (s.x i) (s.z i) u * w i

structure Clear (s : Sample L K) : Prop where
  price (c) : Price 0 (s c)
  mom (u) : send s s.w u = 0
  reach (v : Fin 4) : ∃ w, (∀ u, send s w u = if u = v then 1 else 0) ∧ ∀ i, Price 0 (w i)

theorem clear_edge {s : Sample (Leg k) K} (h : Surface.Regular s) (e : dims.Seat k) :
    Clear (s.edge e.val) := by
  refine ⟨fun _ => h.size _, fun u => ?_, fun v => ?_⟩
  · exact (readback s s.w e u).symm.trans (congrFun h.law _)
  · obtain ⟨A, hA, pA⟩ := h.rank
    refine ⟨(fun i => A i (.inl (e, v))) ∘ dims.hit e.val, fun u => ?_, fun _ => pA _ _⟩
    refine (readback s (fun i => A i (.inl (e, v))) e u).symm.trans ?_
    change (Surface.mat s * A) (.inl (e, u)) (.inl (e, v)) = _
    rw [hA]
    simp [Matrix.one_apply]

lemma cut_regular (s : Sample (Leg .cut) K) (h : ∀ b : Bool, Clear (s.edge b)) :
    Surface.Regular s := by
  have solve (r : dims.Row .cut) : ∃ w : Leg .cut → K,
      (∀ i, (Surface.mat s *ᵥ w) i = if i = r then 1 else 0) ∧ ∀ j, Price 0 (w j) := by
    rcases r with ⟨e, v⟩ | ⟨_, ⟨⟩⟩
    obtain ⟨w, hw, pw⟩ := (h e.val).reach v
    let z : Leg .cut → K := fun i => if i.1 = e.val then w i.2 else 0
    refine ⟨z, ?_, fun i => ?_⟩
    · rintro (⟨f, u⟩ | ⟨_, ⟨⟩⟩)
      refine (readback s z f u).trans ?_
      change (∑ i, _ * (if f.val = e.val then w i else 0)) = _
      simp only [Subtype.val_inj, Sum.inl.injEq, Prod.mk.injEq]
      by_cases hf : f = e
      · subst f
        simp only [↓reduceIte, true_and]
        exact hw u
      · simp [hf]
    · dsimp only [z]
      split
      · exact pw _
      · exact .zero
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨b, i⟩, u⟩
    exact (h b).price (i, u)
  · funext r
    rcases r with ⟨e, u⟩ | ⟨_, ⟨⟩⟩
    exact (readback s s.w e u).trans ((h e.val).mom u)
  · choose w hw pw using solve
    refine ⟨Matrix.of fun j r => w r j, ?_, fun j r => pw r j⟩
    ext i r
    rw [Matrix.one_apply]
    exact hw r i

theorem fuel [Boards] [Rack] [Boost] (hk : k = .square ∨ k = .cut) :
    ∃ s : Sample (Leg k) K, Surface.Regular s ∧ Low 0 (MvPolynomial.aeval s (board dims k).fuel) := by
  let s := head (Rack.ref dims .square)
  have hrs := Boost.ready (k := .square) (.inl rfl)
  have pr : Surface.Regular (push s) := push_regular hrs.hum
  have hf : MvPolynomial.aeval s (board dims .square).fuel ≠ 0 := by
    rw [MvPolynomial.aeval_eq_eval]
    exact hrs.fuel
  rcases hk with rfl | rfl
  · exact ⟨push s, pr, push_low hf⟩
  · let e : dims.Seat .square := ⟨(false, 0), fun _ h =>
      Bool.false_ne_true (congrArg Prod.fst h)⟩
    let t : Sample (Leg .cut) ℝ := (s.edge e.val).along Prod.snd
    refine ⟨push t, cut_regular _ (fun _ => clear_edge pr e), push_low (Boards.fires t ?_)⟩
    have reg := (Boards.works s hf).regular
    intro g
    cases g with
    | long _ I => exact reg (.long e.val I)
    | square _ I => exact reg (.square e.val I)
    | plus => exact reg (.plus e.val)
    | flatten _ i => exact reg (.flatten e.val i)
    | sep _ i => exact reg (.sep e.val i)
    | four f => cases f

/-! ## A stencil for the TT pair test

Two sets of points at the cardinal and diagonal directions.
Both edges use these points. One uses alternating masses on
the cardinal points, the other on the diagonal; either set
alone would sacrifice momentum rank.
-/

section

omit [Request] [Design]

def center (q : Option (K × K)) := q.getD (0,0)

def knotX : Fin 8 → K := ![1,-1,0,0,1,-1,1,-1]
def knotZ : Fin 8 → K := ![0,0,1,-1,1,-1,-1,1]

def wt (a b c d px pz : K) : Fin 8 → K :=
  ![c+a+px,c+a-px,c-a+pz,c-a-pz,d+b,d+b,d-b,d-b]

def stencil (q : Option (K × K)) (a b : K) : Sample (Fin 8) K :=
  Sample.make (fun i => knotX i + (center q).1) (fun i => knotZ i + (center q).2) (wt a b 0 0 0 0)

theorem price_wt {a b c d px pz : K} (ha : Price 0 a) (hb : Price 0 b)
    (hc : Price 0 c) (hd : Price 0 d) (hx : Price 0 px) (hz : Price 0 pz) (i) :
    Price 0 (wt a b c d px pz i) := by
  have t := hc.add ha
  have s := hc.sub ha
  fin_cases i
  · exact t.add hx
  · exact t.sub hx
  · exact s.add hz
  · exact s.sub hz
  · exact hd.add hb
  · exact hd.add hb
  · exact hd.sub hb
  · exact hd.sub hb

def recover (x z : K) (t : Fin 4 → K) : Fin 4 → K :=
  ![t 0, t 1 - z * t 0, t 2 - x * t 0,
    t 3 + ((x*x+z*z)/2 * t 0 - x * t 2 - z * t 1)]

theorem send_at (x z a b c d px pz : K) :
    (fun u => ∑ i, Dim.pitch (knotX i + x) (knotZ i + z) u * wt a b c d px pz i) =
      recover x z ![4*c+4*d, -(2*pz), -(2*px), 2*c+4*d] := by
  simp [Fin.sum_univ_eight, knotX, knotZ, wt, recover]
  funext u
  fin_cases u <;> simp [Dim.pitch] <;> ring

theorem pm {x y : K} (hx : Price 0 x) (hy : Price 0 y) : Price 0 (x*y) := by
  simpa only [add_zero] using hx.mul hy

theorem half {x : K} (hx : Price 0 x) : Price 0 (x/2) := by
  have h : Low 0 (2:K) := by
    simpa only [map_ofNat] using (ExactPrice.real (show (2:ℝ) ≠ 0 by norm_num)).low
  simpa only [sub_zero] using hx.div h

theorem recover_surj {x z : K} (hx : Price 0 x) (hz : Price 0 z)
    (t : Fin 4 → K) (p : ∀ i, Price 0 (t i)) :
    ∃ y, recover x z y = t ∧ ∀ i, Price 0 (y i) := by
  refine ⟨recover (-x) (-z) t, ?_, fun i => ?_⟩
  · funext u
    fin_cases u <;> simp [recover]
    ring
  · fin_cases i
    · exact p 0
    · exact (p 1).sub (pm hz.neg (p 0))
    · exact (p 2).sub (pm hx.neg (p 0))
    · exact (p 3).add (((pm (half ((pm hx.neg hx.neg).add (pm hz.neg hz.neg))) (p 0)).sub
        (pm hx.neg (p 2))).sub (pm hz.neg (p 1)))

theorem init_surj (t : Fin 4 → K) (p : ∀ i, Price 0 (t i)) :
    ∃ c d px pz, ![4*c+4*d, -(2*pz), -(2*px), 2*c+4*d] = t ∧
      Price 0 c ∧ Price 0 d ∧ Price 0 px ∧ Price 0 pz := by
  refine ⟨(t 0-t 3)/2, (t 3-t 0/2)/2, -t 2/2, -t 1/2,
    ?_, half ((p 0).sub (p 3)), half ((p 3).sub (half (p 0))), half (p 2).neg, half (p 1).neg⟩
  funext i
  fin_cases i <;> simp <;> ring

variable {q : Option (K × K)}

theorem stencil_clear (hq : Supported q) {a b} (ha : Price 0 a) (hb : Price 0 b) :
    Clear (stencil q a b) := by
  have pc : Price 0 (center q).1 ∧ Price 0 (center q).2 := by
    rcases q with _|⟨x,z⟩
    · exact ⟨.zero, .zero⟩
    · exact hq
  refine ⟨?_, fun u => ?_, fun v => ?_⟩
  · rintro ⟨i, k⟩
    have p : Price 0 (knotX i) ∧ Price 0 (knotZ i) := by
      fin_cases i <;> constructor <;> first | exact .one | exact .zero | exact .neg .one
    fin_cases k
    · exact p.1.add pc.1
    · exact p.2.add pc.2
    · exact price_wt ha hb .zero .zero .zero .zero i
  · refine (congrFun (send_at (center q).1 (center q).2 a b 0 0 0 0) u).trans ?_
    fin_cases u <;> simp [recover]
  · let t := fun i => if i = v then (1:K) else 0
    obtain ⟨y, hy, py⟩ := recover_surj pc.1 pc.2 t (fun i => by
      dsimp only [t]
      split
      · exact .one
      · exact .zero)
    obtain ⟨c,d,px,pz,eq,pc,pd,hx,hz⟩ := init_surj y py
    refine ⟨wt 0 0 c d px pz, fun i => ?_, price_wt .zero .zero pc pd hx hz⟩
    refine (congrFun (send_at (center q).1 (center q).2 0 0 c d px pz) i).trans ?_
    rw [eq, hy]

variable (q) (a b : K)

def ratio : K := if q.isSome then 2 else 1

def dues : Fin 8 → K :=
  let d := if q.isSome then -1/2 else -1
  ![d,d,d,d,-1,-1,-1,-1]

theorem dot_stencil (i) :
    receiver q ⬝ᵥ (stencil q a b).k i = dues q i := by
  have dot :
      receiver q ⬝ᵥ (stencil q a b).k i =
        if q.isSome then -((knotZ i)^2 + (knotX i)^2) / 2 else -1 := by
    rcases q with _ | ⟨x,z⟩
    · simp [receiver, Sample.k, dotProduct, Fin.sum_univ_four]
    · simp [receiver, Sample.k, Sample.x, Sample.z, stencil, center, Sample.make,
        Sample.cost, EE.half, dotProduct, Fin.sum_univ_four]
      ring
  rw [dot]
  unfold dues
  split
  · fin_cases i <;> norm_num [knotX,knotZ]
  · fin_cases i <;> rfl

theorem low_dot_stencil (i) :
    Low 0 (receiver q ⬝ᵥ (stencil q a b).k i) := by
  have h : Low 0 ((-1:K)/2) := by
    simpa only [map_div₀, map_neg, map_one, map_ofNat] using
      (ExactPrice.real (show (-1:ℝ)/2 ≠ 0 by norm_num)).low
  have n : Low 0 (-1:K) := ExactPrice.one.low.neg
  rw [dot_stencil]
  have d : Low 0 (if q.isSome then (-1:K)/2 else -1) := by split <;> assumption
  fin_cases i <;> first | exact d | exact n

theorem column_stencil :
    column q (stencil q a b) = ![4*a*ratio q, -8*b] := by
  have pat (i) : pattern q (stencil q a b) i = spin (knotX i) (knotZ i) := by
    simp [pattern,stencil,Sample.x,Sample.z,Sample.make,center]
  simp_rw [column, dot_stencil, pat]
  simp [Fin.sum_univ_eight, stencil, Sample.w, Sample.make, wt, dues, knotX, knotZ]
  funext i
  fin_cases i <;> simp [spin, ratio]
  all_goals first | split <;> ring | ring

/-! Transport to larger edges by giving the excess zero weight. -/

def reindex (e : Fin 8 ↪ L) := Function.invFun e

open Classical in
def pad (e : Fin 8 ↪ L) (w : Fin 8 → K) (i : L) :=
  if i ∈ Set.range e then w (reindex e i) else 0

def extend (e : Fin 8 ↪ L) (s : Sample (Fin 8) K) : Sample L K :=
  Sample.make (s.x ∘ reindex e) (s.z ∘ reindex e) (pad e s.w)

variable (e : Fin 8 ↪ L) (s : Sample (Fin 8) K)

omit [Fintype L] [Zoom] in
theorem reindex_e (i) : reindex e (e i) = i :=
  Function.leftInverse_invFun e.injective i

omit [Fintype L] in
theorem pad_e (w) (i) : pad e w (e i) = w i := by
  rw [pad, ite_eq_left (Set.mem_range_self i), reindex_e]

omit [Fintype L] in
theorem pad_price (w) (p : ∀ i, Price 0 (w i)) (j) :
    Price 0 (pad e w j) := by
  unfold pad
  split
  · exact p _
  · exact .zero

theorem send_extend (w u) :
    send (extend e s) (pad e w) u = send s w u := by
  symm
  refine Fintype.sum_of_injective e e.injective _ _ ?_ (fun i => ?_)
  · intro j h
    rw [pad, ite_eq_right h, mul_zero]
  · rw [pad_e]
    change _ = Dim.pitch (s.x (reindex e (e i))) (s.z (reindex e (e i))) u * _
    rw [reindex_e]

theorem clear_extend (h : Clear s) : Clear (extend e s) := by
  refine ⟨?_, fun u => (send_extend e s s.w u).trans (h.mom u), fun v => ?_⟩
  · rintro ⟨j, l⟩
    fin_cases l
    · exact h.price (reindex e j, 0)
    · exact h.price (reindex e j, 1)
    · exact pad_price e s.w (fun i => h.price (i,2)) j
  · obtain ⟨w, hw, pw⟩ := h.reach v
    exact ⟨pad e w, fun u => (send_extend e s w u).trans (hw u), pad_price e w pw⟩

theorem column_extend :
    column q (extend e s) = column q s := by
  symm
  refine Fintype.sum_of_injective e e.injective _ _ ?_ (fun i => ?_)
  · intro j h
    change (pad e s.w j / _) • _ = _
    rw [pad, ite_eq_right h, zero_div, zero_smul]
  · change _ = (pad e s.w (e i) / (receiver q ⬝ᵥ s.k (reindex e (e i)))) • pattern q s (reindex e (e i))
    rw [pad_e, reindex_e]

end

theorem columns (q : Option (K × K)) (hq : Supported q) :
    ∃ s : Sample (Leg .cut) K, Surface.Regular s ∧
      (∀ i, Low 0 (receiver q ⬝ᵥ s.k i)) ∧ Low 0 (pairCols q s).det := by
  have card : Fintype.card (Fin 8) ≤ Fintype.card Part := by
    change _ ≤ Fintype.card (ZMod dims.order)
    rw [ZMod.card, Fintype.card_fin]
    exact (by decide : 8 ≤ 40000).trans dims.big
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le card
  let a : Bool → K := fun t => if t then 0 else 1
  let z : Bool → K := fun t => if t then 1 else 0
  let s : Sample (Leg .cut) K := fun i =>
    extend e (stencil q (a i.1.1) (z i.1.1)) (i.1.2, i.2)
  refine ⟨s, cut_regular _ (fun t => ?_), fun i => ?_, ?_⟩
  · have p : Price 0 (a t) ∧ Price 0 (z t) := by
      cases t
      · exact ⟨.one, .zero⟩
      · exact ⟨.zero, .one⟩
    exact clear_extend e _ (stencil_clear hq p.1 p.2)
  · exact low_dot_stencil q (a i.1) (z i.1) (reindex e i.2)
  · have col (t : Bool) :
        column q (s.edge t) = ![4*a t*ratio q, -8*z t] :=
      (column_extend q e (stencil q (a t) (z t))).trans (column_stencil q _ _)
    have det : (pairCols q s).det =
        K.real (4 * (if q.isSome then 2 else 1) * (-8)) := by
      simp [Matrix.det_fin_two, pairCols, col, a, z, ratio, apply_ite K.real, map_ofNat]
    rw [det]
    exact (ExactPrice.real (by split <;> norm_num)).low

end Crests
end

open ZoomCalc Place Place.Voltage
open scoped Matrix

namespace Herald
open scoped DesignGate

open MvPolynomial

/-! ## The pair probe

Construct a polynomial probe with the following implication:
if big on a bounded sample, it guarantees all of the
denominators are big **and** the TT determinant is big there.
-/

abbrev A := MvPolynomial (Fin 3) ℝ
abbrev Form (d : Dim) := MvPolynomial (d.Coord .cut) A

section
variable {d : Dim}

def dx (i : d.Leg .cut) : Form d := X (i,0) - C (X 0)
def dz (i : d.Leg .cut) : Form d := X (i,1) - C (X 1)

-- Third parameter = 1 if chord receiver rather than ds.

def dot (i : d.Leg .cut) : Form d :=
  C (X 2) * (1 - C (C (1/2)) * (dz i ^ 2 + dx i ^ 2)) - 1

def den : Form d := ∏ i, dot i

def undo (i : d.Leg .cut) : Form d :=
  ∏ j ∈ Finset.univ.erase i, dot j

def term (i : d.Leg .cut) (u : Fin 2) : Form d :=
  (X (i,2) * undo i) * spin (dx i) (dz i) u

def stack (t : Bool) (u : Fin 2) : Form d :=
  ∑ i : d.Part, term (d:=d) (t, i) u

def testDet : Form d :=
  stack false 0 * stack true 1 - stack true 0 * stack false 1

def test : Form d := den * testDet

lemma cancels (i : d.Leg .cut) : dot i * undo i = den :=
  Finset.mul_prod_erase _ _ (Finset.mem_univ i)

end

section
variable [Zoom] (q : Option (K × K))

def panel : Fin 3 → K := ![(q.getD (0,0)).1, (q.getD (0,0)).2, if q.isSome then 1 else 0]

variable [Request] [Design]

def wing : Form dims →+* MvPolynomial (dims.Coord .cut) K :=
  map (aeval (panel q)).toRingHom

variable (s : Sample (Leg .cut) K)
def act : Form dims →+* K :=
  (eval s).comp (wing q)

lemma act_C (a : A) : act q s (C a) = aeval (panel q) a := by
  rw [act, RingHom.comp_apply, wing, map_C, eval_C]
  rfl

lemma act_X (j) : act q s (X j) = s j := by simp [act, wing]

lemma act_dx (i) : act q s (dx i) = s.x i - (q.getD (0,0)).1 := by
  rw [dx, map_sub, act_X, act_C, aeval_X]
  rfl

lemma act_dz (i) : act q s (dz i) = s.z i - (q.getD (0,0)).2 := by
  rw [dz, map_sub, act_X, act_C, aeval_X]
  rfl

lemma act_dot (i) : act q s (dot i) = receiver q ⬝ᵥ s.k i := by
  simp only [dot, map_mul, map_sub, map_one, map_add, map_pow]
  rw [act_dx, act_dz, act_C, act_C, aeval_X, aeval_C, map_div₀, map_one, map_ofNat]
  rcases q with _ | ⟨x,z⟩
  · simp [panel,receiver,Sample.k,dotProduct,Fin.sum_univ_four]
  · simp [panel,receiver,Sample.k,Sample.cost,dotProduct,Fin.sum_univ_four,EE.half]
    ring

lemma act_stack (h : ∀ i, receiver q ⬝ᵥ s.k i ≠ 0) (t u) :
    act q s (stack t u) = act q s den * column q (s.edge t) u := by
  rw [stack, map_sum, column, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let i : Leg .cut := (t,j)
  change act q s (term i u) =
    _ * ((s.w i / (receiver q ⬝ᵥ s.k i)) * pattern q s i u)
  have pat : act q s (spin (dx i) (dz i) u) = pattern q s i u := by
    fin_cases u <;> simp [pattern, spin, map_ofNat] <;> rw [act_dx, act_dz]
  rw [term, map_mul, pat, map_mul, act_X, ← cancels i, map_mul, act_dot]
  change s.w i * _ * _ = _
  field_simp [h i]

lemma act_test (h : ∀ i, receiver q ⬝ᵥ s.k i ≠ 0) :
    act q s test = (act q s den)^3 * (pairCols q s).det := by
  rw [test, testDet, Matrix.det_fin_two]
  simp only [map_mul, map_sub, act_stack _ _ h, pairCols, Matrix.of_apply,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  ring
end

/-! ## Price and perturbation -/

section

variable [Zoom] {L R : Type}

theorem price_aeval (p : MvPolynomial L ℝ) (x : L → K)
    {r : ℝ} (hr : r ≤ 0) (hx : ∀ i, Price r (x i)) :
    Price (p.totalDegree * r) (aeval x p) := by
  rw [aeval_def, eval₂_eq]
  refine Price.sum fun d hd => ?_
  refine ((Price.real _).mul (Price.prod fun i _ => (hx i).pow _)).mono ?_
  rw [zero_add, ← Finset.sum_mul, ← Nat.cast_sum]
  exact mul_le_mul_of_nonpos_right (Nat.cast_le.mpr (le_totalDegree hd)) hr

theorem price_aeval_zero (p : MvPolynomial L ℝ) (x : L → K) (hx : ∀ i, Price 0 (x i)) :
    Price 0 (aeval x p) := by
  simpa only [mul_zero] using price_aeval p x le_rfl hx

theorem lifts_aeval {Y S : Type} [Reps Y S] {x : Y → L → K} {U : Set Y}
    (hx : ∀ i, LiftsOn (fun y => x y i) U) (p : MvPolynomial L ℝ) :
    LiftsOn (fun y => aeval (x y) p) U := by
  induction p using MvPolynomial.induction_on with
  | C a => simp_rw [aeval_C]; exact .const _
  | add _ _ h h' => simp_rw [map_add]; exact h.add h'
  | mul_X _ i h => simp_rw [map_mul, aeval_X]; exact h.mul (hx i)

structure Close (r : ℝ) (x y : K) : Prop where
  left : Price 0 x
  right : Price 0 y
  distance : Price r (y - x)

variable {x y : K} {r : ℝ}

lemma Close.refl (h : Price 0 x) : Close r x x :=
  ⟨h,h,by rw [sub_self]; exact .zero⟩

lemma Close.opening (h : Price 0 x) (d : Price r (y - x)) (hr : 0 ≤ r) : Close r x y :=
  ⟨h,by simpa only [sub_add_cancel] using (d.mono hr).add h,d⟩

lemma Close.add {u v} (h : Close r x y) (g : Close r u v) :
    Close r (x + u) (y + v) := by
  refine ⟨h.left.add g.left, h.right.add g.right, ?_⟩
  rw [add_sub_add_comm]
  exact h.distance.add g.distance

lemma Close.mul {u v} (h : Close r x y) (g : Close r u v) :
    Close r (x * u) (y * v) := by
  refine ⟨(zero_add (0:ℝ)) ▸ h.left.mul g.left, zero_add (0:ℝ) ▸ h.right.mul g.right, ?_⟩
  rw [show y*v - x*u = (y-x)*v + x*(v-u) by ring]
  exact (add_zero r ▸ h.distance.mul g.right : Price r _).add
    (zero_add r ▸ h.left.mul g.distance)

lemma Close.low {p} (h : Close r x y) (g : Low p x) (hr : p < r) : Low p y := by
  simpa only [add_sub_cancel] using g.add (h.distance.high hr)

lemma close_poly [CommSemiring R] (f g : MvPolynomial L R →+* K)
    (h : ∀ a, Close r (f (C a)) (g (C a))) (i : ∀ i, Close r (f (X i)) (g (X i)))
    (p : MvPolynomial L R) : Close r (f p) (g p) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact h a
  | add _ _ a b => rw [map_add, map_add]; exact a.add b
  | mul_X _ j a => rw [map_mul, map_mul]; exact a.mul (i j)

lemma low_right (h : Low r (x*y)) (p : Price 0 x) : Low r y :=
  fun g => h (zero_add r ▸ p.mul_high g)

lemma low_prod (s : Finset L) (v : L → K) (h : ∀ i, Low r (v i)) :
    Low (s.card*r) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, Finset.prod_empty, Nat.cast_zero, zero_mul]
    exact ExactPrice.one.low
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm]
    exact (h i).mul ih

variable [Request] [Design] {q : Option (K × K)}

lemma close_act {s s' : Sample (Leg .cut) K} (hq : Supported q)
    (h : ∀ i, Close r (s i) (s' i)) (p) :
    Close r (act q s p) (act q s' p) := by
  have bounds (i) : Price 0 (panel q i) := by
    rcases q with _|⟨x,z⟩
    · fin_cases i <;> exact .zero
    · fin_cases i
      · exact hq.1
      · exact hq.2
      · exact .one
  refine close_poly _ _ (fun a => ?_) (fun i => ?_) p
  · rw [act_C, act_C]
    exact .refl (price_aeval_zero a _ bounds)
  · rw [act_X, act_X]
    exact h i

lemma low_test (hq : Supported q) :
    ∃ s, Surface.Regular s ∧ Low 0 (act q s test) := by
  obtain ⟨s,reg,gaps,det⟩ := Crests.columns q hq
  refine ⟨s,reg,?_⟩
  have low : Low 0 (act q s den) := by
    rw [den, map_prod]
    have each (i) : Low 0 (act q s (dot i)) := by rw [act_dot]; exact gaps i
    simpa only [mul_zero] using low_prod Finset.univ _ each
  rw [act_test _ _ (fun i => (gaps i).ne_zero)]
  simpa only [mul_zero, add_zero] using (low.pow 3).mul det

lemma pair [Forecast] {b : Book} {s} (p : ∀ f, Price 0 (act q s f))
    (h : Low (b.i 10) (act q s test)) : Pair b q s := by
  have gaps (i) : Low (b.i 10) (receiver q ⬝ᵥ s.k i) := by
    rw [test, ← cancels i, mul_assoc, mul_comm, map_mul, act_dot] at h
    exact low_right h (p _)
  refine ⟨gaps, ?_⟩
  rw [act_test _ _ (fun i => (gaps i).ne_zero), ← map_pow] at h
  exact low_right h (p _)
end

/-! ## Choosing the cap -/

abbrev Forms (d : Dim) :=
  Option (Σ k, Option (Gap d k ⊕ d.Edge k × Word d))

variable [Boards]

def charge (d : Dim) : Forms d → ℕ
  | none => (test (d := d)).totalDegree
  | some ⟨k, none⟩ => (board d k).fuel.totalDegree
  | some ⟨k, some (.inl g)⟩ => ((board d k).inv g).totalDegree
  | some ⟨k, some (.inr (e,w))⟩ => ((board d k).action e w).totalDegree

public def threshold (d : Dim) : ℕ :=
  Finset.univ.sup (charge d)

variable [Request]

public class Allowance [Design] : Prop where
  limit : threshold dims ≤ Voltage.cap

omit [Boards] in
theorem dim_gate (f : Dim → ℕ) :
    DesignGate (f dims ≤ Voltage.cap) := by
  let g := fun a r n =>
    if h : 40000 ≤ 4*r ∧ 0 < n then f ⟨a, 4*r, n, h.1,h.2⟩ else 0
  refine (DesignGate.earlier (q := 17) (by decide)
    (fun v => g (v 13) (v 14) (v 15))).mono ?_
  intro _ h
  rw [ADS.Slot.before_eq (by decide) (by decide), ADS.Slot.before_eq (by decide) (by decide),
      ADS.Slot.before_eq (by decide) (by decide)] at h
  dsimp only [g] at h
  rw [dite_eq_left (show 40000 ≤ 4 * c 14 ∧ 0 < c 15 from ⟨dims.big, dims.lanes_pos⟩)] at h
  exact h

@[design_gate]
public theorem allowance : DesignGate Allowance :=
  (dim_gate threshold).mono (fun h => ⟨h⟩)

variable [Design]

lemma bound [Allowance] (f : Forms dims) : charge dims f ≤ Voltage.cap :=
  le_trans (Finset.le_sup (f := charge dims) (Finset.mem_univ f)) Allowance.limit

/-! ## Calendar bookkeeping -/

section
omit [Boards]
variable [Forecast] [Zoom] (b : Book)

-- Also accommodates the product over fabrics.

def heat := c 15 * b.i 9

structure Steps : Prop where
  pos : 0 ≤ b.i 9
  one : b.i 9 ≤ heat b
  two : heat b ≤ b.i 10
  three : b.i 10 < b.i 11
  limit : Voltage.cap * heat b ≤ b.i 10

lemma steps : Steps b := by
  constructor <;> try unfold heat
  all_goals eprice [b.yr.pos]
end

/-! ## Surface probes -/

section
variable [Zoom] {k : Kind}

def face (k) : MvPolynomial (dims.Coord k) K :=
  map (algebraMap ℝ K) (board dims k).fuel

def plain : Surface .square 2 := fun _ => face .square

def inset (q : Option (K × K)) : Surface .cut 2 :=
  ![face .cut, wing q test]

lemma eval_face (s : Sample (Leg k) K) :
    eval s (face k) = aeval s (board dims k).fuel :=
  eval_map ..

omit [Boards] [Request] [Design] in
lemma degree_map {L R : Type} [CommSemiring R] (f : R →+* K) (p : MvPolynomial L R) :
    (map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

variable [Allowance]

lemma face_valid : (face k).totalDegree ≤ Voltage.cap :=
  le_trans (degree_map ..) (bound (some ⟨k, none⟩))

lemma inset_valid (q) : (inset q).Valid := by
  intro i
  fin_cases i
  · exact face_valid
  · exact le_trans (degree_map ..) (bound none)

omit [Allowance] in
lemma read : Surface.Readable (inset ∘ some) := by
  intro i v
  fin_cases i
  · exact .const _
  · change Lifts fun a => (wing (some a) test).coeff v
    have cc (q) : (wing q test).coeff v = aeval (panel q) (test.coeff v) := coeff_map ..
    show Lifts (fun a => _)
    rw [show (fun a => (wing (some a) test).coeff v) = _ from funext (fun a => cc (some a))]
    refine lifts_aeval (x := panel ∘ some) (fun i => ?_) _
    fin_cases i
    · exact .fst .id
    · exact .snd .id
    · exact .const _

variable [Forecast] {b : Book}

lemma warm {s : Sample (Leg k) K}
    (p : ∀ i, Price 0 (s i)) (low : Low (heat b) (aeval s (board dims k).fuel))
    (small : k ≠ .loom → Low (b.i 9) (aeval s (board dims k).fuel)) :
    Warm b s := by
  have w := Boards.works s low.ne_zero
  have h := steps b
  have hp : 0 ≤ heat b := h.pos.trans h.one
  have vals (i) : Price (-heat b) ((board dims k).values s i) := by
    cases i with
    | none => exact low.inv
    | some i => exact (p i).mono (neg_nonpos.mpr hp)
  have e (f : MvPolynomial (Slot dims k) ℝ) (d : f.totalDegree ≤ Voltage.cap) :
      Price (-b.i 10) (aeval ((board dims k).values s) f) := by
    refine (price_aeval _ _ (neg_nonpos.mpr hp) vals).mono ?_
    rw [mul_neg, neg_le_neg_iff]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr d) hp).trans h.limit
  refine ⟨p, fun g => ?_, fun l u => ?_, low.mono h.two, small⟩
  · have inv := e _ (bound (some ⟨k, some (.inl g)⟩))
    rw [w.inv] at inv
    simpa only [neg_neg, inv_inv] using inv.inv (inv_ne_zero (w.regular g))
  · rw [← w.action]
    exact e _ (bound (some ⟨k, some (.inr (l,u))⟩))

lemma loom (s : Sample (Leg .loom) K)
    (h : ∀ f, Warm (k := .square) b (s.fiber f)) : Warm b s := by
  refine warm ?_ ?_ (fun h => absurd rfl h)
  · rintro ⟨⟨f,i⟩,j⟩
    exact (h f).price (i,j)
  · rw [Boards.combine]
    have card : (Finset.univ (α := dims.Fiber .loom)).card = c 15 := by
      rw [Finset.card_univ]
      exact Fintype.card_fin _
    rw [heat, ← card]
    exact low_prod _ _ fun f => (h f).small (by decide)

variable [Rack] [Boost]

lemma tuned {p : Surface k 2} (hk : k = .square ∨ k = .cut)
    (hp : p 0 = face k) {s s'} (h : p.Tuned b s)
    (hs : ∀ i, Close (b.i 11) (s i) (s' i)) :
    Warm b s' := by
  have lo : Low (b.i 9) (aeval s (board dims k).fuel) := by
    obtain ⟨y,hy,ly⟩ := Crests.fuel hk
    have step := h 0 y hy 0
    rw [hp, eval_face, eval_face, zero_add] at step
    exact step ly
  have close : Close (b.i 11) (aeval s (board dims k).fuel)
      (aeval s' (board dims k).fuel) := by
    apply close_poly (aeval s).toRingHom (aeval s').toRingHom
    · intro a
      change Close _ (aeval s _) (aeval s' _)
      rw [aeval_C, aeval_C]
      exact .refl (.real a)
    · intro i
      change Close _ (aeval s _) (aeval s' _)
      rw [aeval_X, aeval_X]
      exact hs i
  have g := steps b
  have w := close.low lo (lt_of_le_of_lt (g.one.trans g.two) g.three)
  exact warm (fun i => (hs i).right) (w.mono g.one) (fun _ => w)

lemma taped {q} (hq : Supported q) {s s'} (h : (inset q).Tuned b s)
    (hs : ∀ i, Close (b.i 11) (s i) (s' i)) :
    Warm b s' ∧ Pair b q s' := by
  have g := steps b
  have lo : Low (b.i 9) (act q s test) := by
    obtain ⟨y,hy,ly⟩ := low_test hq
    have step := h 1 y hy 0 ly
    rw [zero_add] at step
    exact step
  exact ⟨tuned (.inr rfl) rfl h hs, pair (fun f => (close_act hq hs f).right)
    ((close_act hq hs test).low (lo.mono (g.one.trans g.two)) g.three)⟩

omit [Boards] [Rack] [Boost] [Allowance] in
lemma high : 0 ≤ b.i 11 :=
  let g := steps b
  ((g.pos.trans g.one).trans g.two).trans g.three.le

end

/-- Surface probes using the regularizer of the plane reference
and, on cut edges, the polynomial TT determinant test. -/
public opaque makeWicket [Rack] [Boost] [Allowance] : Wicket := {
  squareProbe := plain
  cutProbe := inset
  square_valid := fun _ => face_valid
  cut_valid := inset_valid
  cut_read := read
  square h p d :=
    tuned (.inl rfl) rfl h (fun i => .opening (p i) (d i) high)
  cut hq h p d :=
    taped hq h (fun i => .opening (p i) (d i) high)
  loom := loom _
}

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Elastic.Symbol.Herald.makeWicket

end Herald

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Symbol
