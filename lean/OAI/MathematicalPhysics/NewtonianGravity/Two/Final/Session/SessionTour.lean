module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Session
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.ArrReg
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Trip.Cost
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Calls
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Touring a session

The basics of interpreting a session in trips:

* algebra of the session itineraries (dip, substitution, reduced maps,
  links);
* nesting;
* extending elementary predictions to tours: `cruise`, `fast_tour`.
-/

/-!
## Elementary trip algebra

Agreement of Session itineraries with the symbolic substitution scheme.
`dip` (sampling a parent point at the phase embedding) has no physical
word but changes anchors: it is exactly the interface between the depths.
The same interface gives a trip in the opposite direction (`rise`), since
there is still no physical itinerary to reverse.

Key equations:
* `trip_succ` for decomposition by substitution;
* `trip_red` to read off through actions as table entries;
* `link_red` to read off the link action;
* length formulas.

These identities hold literally (we use globally extended maps). Of course,
physical interpretation and estimates have much smaller domains!
-/

public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Session

open Renewal
variable {d : ℕ} {m : Machine d}
variable (D : Session m)

theorem table_zero (p) : D.table 0 p = D.rootTable p := rfl

theorem table_succ (i p) : D.table (i+1) p = D.s.step (D.table i p) :=
  D.s.level_succ ..

theorem chart_zero (a) : D.chart 0 a = D.root a := rfl

theorem chart_succ (i a p) :
    D.chart (i+1) a p = (D.s.emb (D.table i p) a).trans (D.chart i m.cut p) := rfl

theorem tour_nil (i a) :
    D.tour i a [] a = .nil (D.anchor i a) := rfl

theorem tour_cons (i) (e : m.Edge) (l b) :
    D.tour i e.src (e :: l) b = (D.trip i e).append (D.tour i e.tgt l b) := by
  rw [tour, List.flatMap_cons]
  rfl

theorem tour_append (i a l b u c) :
    D.tour i a (l ++ u) c = (D.tour i a l b).append (D.tour i b u c) := by
  rw [tour, List.flatMap_append]
  rfl

theorem go_tour_cons (i) (e : m.Edge) (l b) :
    (D.tour i e.src (e :: l) b).go = (D.tour i e.tgt l b).go * (D.trip i e).go := by
  rw [tour_cons, Trip.go_append rfl]

theorem go_tour_append (i a l b u c) :
    (D.tour i a (l ++ u) c).go = (D.tour i b u c).go * (D.tour i a l b).go := by
  rw [D.tour_append i a l b, Trip.go_append rfl]

/-! ### Anchor changes -/

@[expose] def dip (i : ℕ) (a : m.Phase) : Trip d :=
  ⟨D.anchor (i+1) a, D.anchor i m.cut, []⟩

@[expose] def rise (i : ℕ) (a : m.Phase) : Trip d :=
  ⟨D.anchor i m.cut, D.anchor (i+1) a, []⟩

theorem dip_go (i a) :
    (D.dip i a).go = (D.anchor i m.cut).push⁻¹ * (D.anchor (i+1) a).push := by
  rw [Trip.go]
  change _ * (D.dip i a).pref 0 = _
  rw [Trip.pref_zero]
  rfl

theorem rise_go (i a) :
    (D.rise i a).go = (D.dip i a).go⁻¹ := by
  rw [dip_go, mul_inv_rev, inv_inv, Trip.go]
  change _ * (D.rise i a).pref 0 = _
  rw [Trip.pref_zero]
  rfl

theorem dip_red (i a p) :
    (D.dip i a).go.red p = D.s.emb (D.table i p) a := by
  rw [dip_go]
  change (D.chart i _ p)⁻¹ * (D.chart i m.cut p * (D.s.emb (D.table i p) a)) = _
  exact inv_mul_cancel_left ..

/-! ### Substitution -/

theorem trip_succ (i) (e : m.Edge) :
    D.trip (i+1) e = (D.dip i e.src).append
      ((D.tour i m.cut (D.s.sub e) m.cut).append (D.rise i e.tgt)) := by
  simp only [trip, dip, tour, rise, Trip.append, List.nil_append, List.append_nil]
  rw [word]

theorem go_trip_succ (i) (e : m.Edge) :
    (D.trip (i+1) e).go = (D.dip i e.tgt).go⁻¹ *
      (D.tour i m.cut (D.s.sub e) m.cut).go * (D.dip i e.src).go := by
  rw [trip_succ, Trip.go_append rfl, Trip.go_append rfl, rise_go]

theorem link_false (i) :
    D.link i false = (D.dip i m.gate).append
      (D.tour i m.cut (D.s.linkPath false) m.gate) := rfl

theorem link_true (i) :
    D.link i true = (D.tour i (m.next m.gate) (D.s.linkPath true) m.cut).append
      (D.rise i (m.next m.gate)) := by
  simp only [Trip.append, rise, List.append_nil]
  rfl

theorem map_link_false (i) :
    (D.link i false).map false =
      (D.tour i m.cut (D.s.linkPath false) m.gate).go * (D.dip i m.gate).go := by
  rw [Trip.map_false, link_false, Trip.go_append rfl]

theorem map_link_true (i) :
    (D.link i true).map true = (D.tour i (m.next m.gate) (D.s.linkPath true) m.cut).go⁻¹ *
      (D.dip i (m.next m.gate)).go := by
  rw [Trip.map_true, link_true, Trip.go_append rfl, mul_inv_rev, rise_go, inv_inv]

/-- Prefix of a tour meeting the subtrip at `e`. -/
theorem pref_tour (i a u) (e : m.Edge) (v b) {n : ℕ} (hn : n ≤ (D.trip i e).word.length) :
    (D.tour i a (u ++ e :: v) b).pref ((D.tour i a u e.src).word.length + n) =
      (D.trip i e).pref n * (D.tour i a u e.src).go := by
  rw [D.tour_append i a u e.src, Trip.pref_append_right rfl, tour_cons, Trip.pref_append_left hn]

theorem pref_trip_succ (i) (e : m.Edge) (n) :
    (D.trip (i+1) e).pref n =
      (D.tour i m.cut (D.s.sub e) m.cut).pref n * (D.dip i e.src).go := by
  rw [trip_succ]
  let T := (D.tour i m.cut (D.s.sub e) m.cut)
  let S := T.append (D.rise i e.tgt)
  have hw : S.word = T.word := List.append_nil _
  have hp : S.pref n = T.pref n := by rw [Trip.pref, hw]; rfl
  have hn := Trip.pref_append_right (T := D.dip i e.src) (S := S) rfl n
  have hl : (D.dip i e.src).word.length = 0 := rfl
  rwa [hl, Nat.zero_add, hp] at hn

/-! ### Reading off reduced actions -/

private theorem tour_of_trip (i p)
    (h : ∀ e, (D.trip i e).go.red p = (D.table i p).act e)
    {a l b} (hl : m.Trail a l b) :
    (D.tour i a l b).go.red p = run (D.table i p).act l := by
  induction l generalizing a with
  | nil =>
    rw [Machine.Trail] at hl
    rw [hl, tour_nil, Trip.nil_go]
    rfl
  | cons e l ih =>
    rw [Machine.Trail] at hl
    rw [hl.1, go_tour_cons, Arr.red_mul, Pi.mul_apply, h, ih hl.2, run_cons]
    rfl

private theorem cancel_tail {E : Type} (f g : E ≃ E) : (f.trans g.symm).trans g = f := by
  rw [Equiv.trans_assoc, Equiv.symm_trans_self]
  rfl

variable {D}

namespace Valid

variable (h : D.Valid)
include h

theorem trip_red (i) (e : m.Edge) (p) :
    (D.trip i e).go.red p = (D.table i p).act e := by
  induction i generalizing e with
  | zero =>
    rw [table_zero, Table.act, rootTable, cancel_tail, Trip.go_eq,
      Trip.body_single (show (D.trip 0 e).word = [D.atom e] from rfl)]
    rfl
  | succ i ih =>
    rw [go_trip_succ, Arr.red_mul, Arr.red_mul, Arr.red_inv, Pi.mul_apply, Pi.mul_apply,
      Pi.inv_apply, dip_red, dip_red, D.tour_of_trip i p ih (h.planned.trail e),
      table_succ, Table.act, Scheme.step, cancel_tail]
    rfl

theorem tour_red (i) {a l b} (hl : m.Trail a l b) (p) :
    (D.tour i a l b).go.red p = run (D.table i p).act l :=
  D.tour_of_trip _ _ (fun e => h.trip_red i e p) hl

theorem link_red (i b p) :
    ((D.link i b).map b).red p = D.s.link (D.table i p) b := by
  cases b
  · rw [map_link_false, Arr.red_mul, Pi.mul_apply, h.tour_red i h.planned.send, dip_red]
    rfl
  · rw [map_link_true, Arr.red_mul, Pi.mul_apply, Arr.red_inv, Pi.inv_apply,
      h.tour_red i h.planned.recv, dip_red]
    rfl

end Valid

/-! ### Lengths -/

private theorem length_flat {I E : Type} (f : I → List E) (n) (h : ∀ i, (f i).length = n)
    (l : List I) : (l.flatMap f).length = l.length * n := by
  induction l with
  | nil => exact (Nat.zero_mul _).symm
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, h, ih, List.length_cons, Nat.succ_mul,
      Nat.add_comm]

namespace Valid

variable (h : D.Valid)
include h

theorem word_length (i e) : (D.word i e).length = D.s.len ^ i := by
  induction i generalizing e with
  | zero => rw [pow_zero]; rfl
  | succ i ih => rw [word, length_flat _ _ ih, h.planned.length, pow_succ']

theorem flat_length (i) (l : List m.Edge) :
    (l.flatMap (D.word i)).length = l.length * D.s.len ^ i :=
  length_flat _ _ (h.word_length i) l

theorem trip_length (i e) : (D.trip i e).word.length = D.s.len ^ i :=
  h.word_length i e

theorem tour_length (i a l b) :
    (D.tour i a l b).word.length = l.length * D.s.len ^ i :=
  h.flat_length i l

theorem link_length (i b) :
    (D.link i b).word.length = (D.s.linkPath b).length * D.s.len ^ i := by
  rw [link, Trip.word_oriented]
  exact h.flat_length ..

theorem tour_nonempty (i a) {l} (hl : l ≠ []) (b) : (D.tour i a l b).word ≠ [] := by
  rw [← List.length_pos_iff, h.tour_length]
  exact Nat.mul_pos (List.length_pos_iff.mpr hl) (pow_pos h.len_pos i)

theorem link_nonempty (i b) : (D.link i b).word ≠ [] := by
  rw [← List.length_pos_iff, h.link_length]
  exact Nat.mul_pos (h.planned.link_length b).1 (pow_pos h.len_pos i)

end Valid
end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Session

end
end

/-!
## Nesting proof

At a given depth there is a distinguished phase (`m.cut`) whose disk,
mapped into epoch coordinates, contains all chart images of the next
depth. The embeddings contract by 1/10; so these compact images are
nested, with geometrically shrinking diameters.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Session

open Set Metric Renewal

variable {d : ℕ} {m : Machine d} {D : Session m}

lemma chain {E : Type} [MetricSpace E] {s : Set E} {f g : ℕ → E → E} {L q : NNReal}
    (hs : IsCompact s) (hne : s.Nonempty)
    (h0 : LipschitzOnWith L (f 0) s)
    (step : ∀ i, f (i + 1) = f i ∘ g i) (hm : ∀ i, MapsTo (g i) s s)
    (hg : ∀ i, LipschitzOnWith q (g i) s) :
    ∃ y ∈ f 0 '' s, ∃ C > 0, ∀ i, ∀ x ∈ s, dist (f i x) y ≤ C * (q : ℝ) ^ i := by
  have lip i : LipschitzOnWith (L * q ^ i) (f i) s := by
    induction i with
    | zero => rwa [pow_zero, mul_one]
    | succ i ih =>
      rw [step, pow_succ, ← mul_assoc]
      exact ih.comp (hg i) (hm i)
  have c i := hs.image_of_continuousOn (lip i).continuousOn
  have sub i : f (i + 1) '' s ⊆ f i '' s := by
    rw [step, image_comp]
    exact image_mono (hm i).image_subset
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    _ sub (fun _ => hne.image _) (c 0) (fun i => (c i).isClosed)
  have hd : 0 ≤ diam s := diam_nonneg
  refine ⟨y, mem_iInter.mp hy 0, L * diam s + 1, by positivity, fun i x hx => ?_⟩
  obtain ⟨z, hz, rfl⟩ := mem_iInter.mp hy i
  refine ((lip i).dist_le_mul x hx z hz).trans ?_
  rw [NNReal.coe_mul, NNReal.coe_pow, mul_right_comm]
  gcongr
  exact (mul_le_mul_of_nonneg_left (dist_le_diam_of_mem hs.isBounded hx hz) L.prop).trans
    (le_add_of_nonneg_right zero_le_one)

public theorem Valid.nested (h : D.Valid) (phase : Option Bool → m.Phase) :
    Nested m.disk D.cut D.patch (fun c i => (D.anchor i (phase c)).push) := by
  intro p hp
  let f i := D.chart i m.cut p
  let g i a := D.s.emb (D.table i p) a
  have s i := h.safe i p hp
  have hs : IsCompact m.disk := isCompact_closedBall ..
  have cv : Convex ℝ m.disk := convex_closedBall ..
  have h0 : ContDiffOn ℝ 1 (f 0) m.disk := by
    intro x hx
    have ha := (h.root.nc m.cut (p, x) ⟨hp, hx⟩).analyticAt
    exact ((ha.comp (f := fun z => (p, z)) (analyticAt_const.prod analyticAt_id)
      ).contDiffAt).contDiffWithinAt
  obtain ⟨L, hl⟩ := h0.exists_lipschitzOnWith one_ne_zero cv hs
  let q : NNReal := ⟨1 / 10, by positivity⟩
  have lip i : LipschitzOnWith q (g i m.cut) m.disk :=
    cv.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x hx => ((s i).emb m.cut |>.analytic x hx).differentiableAt)
      (fun x hx => ((s i).emb_contracts m.cut x hx).le)
  have maps i a : MapsTo (g i a) m.disk m.disk :=
    fun _ hx => interior_subset ((s i).emb_in a hx)
  obtain ⟨y, hy, C, hC, bound⟩ :=
    chain (f := fun i => f i) (g := fun i => g i m.cut) hs ⟨0, mem_closedBall_self h.radius_pos.le⟩
      hl (fun i => rfl) (fun i => maps i m.cut) lip
  refine ⟨y, ?_, C, hC, fun i c _ hx => bound i _ (maps i (phase c) hx)⟩
  obtain ⟨z, hz, rfl⟩ := hy
  exact h.root.here m.cut (p, z) ⟨hp, hz⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Session

/-!
## Finite tours: trip estimates and parallel evaluation

From the estimates on individual edges we get the estimates on tours with
inputs that stay inside the edge domains. The power does *not* depend on
the compiled length, thanks to fixed complex radii for the reduced maps
and the lifts in the forward direction.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Session
open Renewal Set Filter

variable {d : ℕ} {m : Machine d} {D : Session m}

private structure Rapid (D : Session m) (t : ℕ → Trip d) (s : ℕ → Set (Loc d)) : Prop where
  slim : Trip.Slim Atom.Legit (fun z => D.τ z.1) 2 (wide ⊤ s)
    (fun z => t z.1) false Prod.snd (fun z => (t z.1).go.eval z.2)
  fast : Trip.FastOn t false s

variable {t u : ℕ → Trip d} {s r : ℕ → Set (Loc d)}

private theorem Rapid.mono (h : Rapid D t s) (hs : ∀ i, r i ⊆ s i) : Rapid D t r :=
  ⟨h.slim.comp (show Tendsto id _ _ from tendsto_wide.mpr
    ⟨tendsto_top, wide_mem.mono fun _ hy => hs _ hy⟩), h.fast.mono hs⟩

private theorem Rapid.append (ht : Rapid D t s) (hu : Rapid D u r)
    (hm : ∀ i, (t i).dst = (u i).src)
    (maps : ∀ i, MapsTo (t i).go.eval (s i) (r i)) :
    Rapid D (fun i => (t i).append (u i)) s := by
  have tend : Tendsto (fun z => (z.1,(t z.1).go.eval z.2)) (wide ⊤ s) (wide ⊤ r) :=
    tendsto_wide.mpr ⟨tendsto_top, wide_mem.mono fun _ hy => maps _ hy⟩
  have h := ht.slim.concat (hu.slim.comp tend) (.of_forall fun _ => hm _)
  refine ⟨h.congr .rfl .rfl (.of_forall fun z => ?_), ht.fast.concat hu.fast hm maps⟩
  dsimp only
  rw [Trip.go_append (hm _), Arr.eval_mul]

/-- Points with forward trajectory staying on the edge domains. -/
@[expose] public def clears (D : Session m) (l : List m.Edge) (i : ℕ) : Set (Loc d) :=
  {x | x.1 ∈ D.patch ∧ ∀ u e, u ++ [e] <+: l → run (D.table i x.1).act u x.2 ∈ e.K}

private theorem rapid (h : D.Valid) (hp : D.Predictive)
    (tripFast : ∀ e, Trip.FastOn (fun i => D.trip i e) false (fun _ => D.patch ×ˢ e.K))
    {a b : m.Phase} {l} (path : m.Trail a l b) (ne : l ≠ []) :
    Rapid D (fun i => D.tour i a l b) (clears D l) := by
  induction l generalizing a with
  | nil => exact (ne rfl).elim
  | cons e l ih =>
    obtain ⟨rfl, tail⟩ := path
    have rt : Rapid D (fun i => D.trip i e) (fun _ => D.patch ×ˢ e.K) :=
      ⟨hp.trip e, tripFast e⟩
    have first : Rapid D (fun i => D.trip i e) (clears D (e::l)) :=
      rt.mono fun i _ hx => ⟨hx.1, hx.2 [] e ⟨l,rfl⟩⟩
    by_cases hempty : l = []
    · subst l
      cases show e.tgt = b from tail
      simpa only [tour, trip, List.flatMap_cons, List.flatMap_nil, List.append_nil] using first
    simp_rw [tour_cons]
    refine first.append (ih tail hempty) (fun _ => rfl) ?_
    intro i x hx
    refine ⟨hx.1, ?_⟩
    rintro u edge ⟨v,hv⟩
    change run (D.table i x.1).act u ((D.trip i e).go.red x.1 x.2) ∈ edge.K
    rw [h.trip_red]
    exact hx.2 (e::u) edge ⟨v,congrArg (e :: ·) hv⟩

/-- Trip costs and parallel evaluation at arbitrary depths. -/
@[expose] public def Cruises (D : Session m) (t : ℕ → Trip d) (rev : Bool)
    (s : ℕ → Set (Loc d)) : Prop :=
  Trip.Safe Atom.Legit (fun z => D.τ z.1) 200 (wide ⊤ s)
    (fun z => t z.1) rev Prod.snd (fun z => ((t z.1).map rev).eval z.2) ∧
  Trip.FastOn t rev s

private theorem Rapid.back (h : Rapid D t s)
    (maps : ∀ i, MapsTo ((t i).map true).eval (r i) (s i)) :
    D.Cruises t true r := by
  constructor
  · have tend : Tendsto (fun z => (z.1,(t z.1).go⁻¹.eval z.2)) (wide ⊤ r) (wide ⊤ s) :=
      tendsto_wide.mpr ⟨tendsto_top, wide_mem.mono fun _ hx => maps _ hx⟩
    exact (h.slim.safe.comp tend).reverse.congr .rfl
      (.of_forall fun _ => Arr.eval_eval_inv _ _) .rfl
  · intro α C i x hi pi hx he
    apply Trip.RunsAt.toDir_rev (x := fun a => ((t (i a)).map true).eval (x a))
    have hm := he.mono fun _ hb => maps _ hb
    have eq := fun a => Arr.eval_eval_inv (t (i a)).go (x a)
    have hh := h.fast hi pi (hx.elim (fun hy => Or.inr (hy.congr (.of_forall fun a =>
      (eq a).symm))) Or.inl) hm
    exact Trip.RunsAt.congr hh .rfl .rfl (.of_forall eq)

public theorem cruise (h : D.Valid) (hp : D.Predictive) (hf : D.Fast)
    {a b : m.Phase} {l} (path : m.Trail a l b) (ne : l ≠ [])
    {rev K} (tight : D.Tight l rev K) :
    D.Cruises (fun i => D.tour i a l b) rev (fun _ => D.patch ×ˢ K) := by
  have ok := rapid h hp hf.trip path ne
  cases rev
  · have sub : ∀ i, D.patch ×ˢ K ⊆ clears D l i :=
      fun i x hx => ⟨hx.1, tight i x hx⟩
    exact ⟨(ok.mono sub).slim.safe, (ok.mono sub).fast⟩
  · apply ok.back
    intro i x hx
    refine ⟨hx.1, fun u e he => ?_⟩
    change run (D.table i x.1).act u (((D.tour i a l b).go.red x.1).symm x.2) ∈ e.K
    rw [h.tour_red i path]
    exact tight i x hx u e he

public theorem fast_tour (h : D.Valid) (hp : D.Predictive)
    (tripFast : ∀ e, Trip.FastOn (fun i => D.trip i e) false (fun _ => D.patch ×ˢ e.K))
    {a b : m.Phase} {l} (path : m.Trail a l b) (ne : l ≠ []) :
    Trip.FastOn (fun i => D.tour i a l b) false (D.clears l) :=
  (rapid h hp tripFast path ne).fast

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Session
