module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.TracksSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.EpochSpec
import OAI.MathematicalPhysics.NewtonianGravity.TriplePass
import OAI.MathematicalPhysics.NewtonianGravity.NC.Bits
import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary
import OAI.MathematicalPhysics.NewtonianGravity.Three.Rates
import OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Tracks.Tools
import OAI.MathematicalPhysics.NewtonianGravity.PackingNC
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Calls
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Trip.Cost

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Tracks

open Triple Two Final Track Set
open scoped FastNormed FastBox FastBoxCLM FastCoord

variable {d : ℕ}

/-! ### Trip recipe -/

section
variable (T : Trip d) (r : Bool)

/-- Mark of a step boundary in direction of use. -/
def ix (i : ℕ) : ℕ :=
  if r then T.word.length - i else i

/-- Arrow from the starting anchor to a mark, indexed in physical order. -/
def toMark (j : ℕ) : Arr d :=
  T.toStop r (.mark j)

def place (j : ℕ) (p : Loc d) : Pt d :=
  rot ((toMark T r j).yaw (epochPrim d) p)
    (atCut (T.cut j) ((toMark T r j).eval p))

def stamp (j : ℕ) : Loc d → ℝ :=
  (toMark T r j).clock (epochPrim d)

/-- Track for a trip in either direction. -/
def chopped : Track d where
  src := T.start r
  dst := T.finish r
  iso := T.map r
  forward := !r
  steps := {
    count := T.word.length
    x i := place T r (ix T r i)
    t i p := stamp T r (ix T r (i + 1)) p - stamp T r (ix T r i) p
  }
  remote _ := false
  σ _ := 1

lemma ix_le {i} (h : i ≤ T.word.length) : ix T r i ≤ T.word.length := by
  unfold ix
  split
  · exact Nat.sub_le ..
  · exact h

lemma mark_begin : toMark T r (ix T r 0) = (T.start r).push :=
  T.toStop_first r

lemma mark_end : toMark T r (ix T r T.word.length) = (T.finish r).push * T.map r := by
  cases r
  · exact (T.toStop_false (.mark _)).trans T.pref_length
  · change T.pref (_ - _) * T.go⁻¹ = T.src.push * T.go⁻¹
    rw [Nat.sub_self, T.pref_zero]

end

/-! ### The pool and mark ranges -/

structure Pool (d : ℕ) where
  stock : Set (Atom d)
  finite : stock.Finite
  legit : ∀ a ∈ stock, a.Legit

/-- Traversal of a nonempty trip in the pool. -/
structure Traversal (P : Pool d) (T : Trip d) (r : Bool) (p : Loc d) : Prop where
  hit : T.Hit r p ((T.map r).eval p)
  length : 0 < T.word.length
  stock : ∀ a ∈ T.word, a ∈ P.stock

/-- Where we use a physical cut in the pool. -/
def Pool.range (P : Pool d) (c : EpochCut) : Set (Loc d) :=
  (⋃ a ∈ {a ∈ P.stock | a.src = c}, a.core) ∪
    (⋃ a ∈ {a ∈ P.stock | a.dst = c}, a.map.eval '' a.core)

namespace Pool
variable (P : Pool d)

lemma compact (c) : IsCompact (P.range c) := by
  refine ((P.finite.sep _).isCompact_biUnion fun a ha => (P.legit a ha.1).valid.1).union
    ((P.finite.sep _).isCompact_biUnion fun a ha => ?_)
  have h := (P.legit a ha.1).valid
  exact h.1.image_of_continuousOn fun x hx =>
    (h.2 x hx).analytic_eval.continuousAt.continuousWithinAt

lemma valid (c) : ∀ p ∈ P.range c, c.At p := by
  intro p hp
  rcases hp with h | h
  · obtain ⟨a, ⟨ha, rfl⟩, hp⟩ := mem_iUnion₂.mp h
    exact ((P.legit a ha).physical _ hp).self_of_nhds.start
  · obtain ⟨a, ⟨ha, rfl⟩, x, hx, rfl⟩ := mem_iUnion₂.mp h
    exact ((P.legit a ha).physical _ hx).self_of_nhds.finish

lemma finite_cuts : {c | (P.range c).Nonempty}.Finite := by
  refine ((P.finite.image Atom.src).union (P.finite.image Atom.dst)).subset ?_
  rintro c ⟨p, h | h⟩
  · obtain ⟨a, ⟨ha, rfl⟩, _⟩ := mem_iUnion₂.mp h
    exact Or.inl ⟨_, ha, rfl⟩
  · obtain ⟨a, ⟨ha, rfl⟩, _⟩ := mem_iUnion₂.mp h
    exact Or.inr ⟨_, ha, rfl⟩

end Pool

variable {P : Pool d} {T : Trip d} {r : Bool} {p : Loc d} {j : ℕ} {a : Atom d}

lemma mark_step (r : Bool) (ha : T.word[j]? = some a) :
    toMark T r (j + 1) = a.map * toMark T r j := by
  change T.pref (j + 1) * _ = _
  rw [Trip.pref_succ ha, mul_assoc]
  rfl

namespace Traversal
variable (h : Traversal P T r p)
include h

lemma stock_of (ha : T.word[j]? = some a) : a ∈ P.stock :=
  h.stock _ (List.mem_of_getElem? ha)

lemma core (ha : T.word[j]? = some a) : (toMark T r j).eval p ∈ a.core := by
  cases r
  · rw [toMark, Trip.toStop_false]
    exact h.hit.forward.core ha
  · rw [toMark, Trip.toStop_true, Arr.eval_mul]
    exact h.hit.forward.core ha

lemma in_range (hj : j ≤ T.word.length) :
    (toMark T r j).eval p ∈ P.range (T.cut j) := by
  rcases hj.lt_or_eq with hj | rfl
  · have ha := List.getElem?_eq_getElem hj
    exact Or.inl (mem_iUnion₂.mpr ⟨_, ⟨h.stock_of ha, (h.hit.forward.chain ha).symm⟩, h.core ha⟩)
  · let i := T.word.length - 1
    have hi : i + 1 = T.word.length := Nat.sub_add_cancel h.length
    have ha := List.getElem?_eq_getElem (show i < T.word.length from hi.le)
    rw [← hi, mark_step _ ha, Arr.eval_mul]
    exact Or.inr (mem_iUnion₂.mpr ⟨_, ⟨h.stock_of ha, (Trip.cut_succ ha).symm⟩, _, h.core ha, rfl⟩)

lemma cut_begin : T.cut (ix T r 0) = (T.start r).cut := by
  cases r
  · rfl
  · exact h.hit.forward.close

lemma cut_end : T.cut (ix T r T.word.length) = (T.finish r).cut := by
  cases r
  · exact h.hit.forward.close
  · change T.cut (_ - _) = _
    rw [Nat.sub_self]
    rfl

lemma mem_begin : (T.start r).push.eval p ∈ P.range (T.start r).cut := by
  have hx := h.in_range (ix_le T r (Nat.zero_le _))
  rwa [mark_begin, h.cut_begin] at hx

lemma mem_end :
    (T.finish r).push.eval ((T.map r).eval p) ∈ P.range (T.finish r).cut := by
  have hx := h.in_range (ix_le T r le_rfl)
  rwa [mark_end, Arr.eval_mul, h.cut_end] at hx

/-! ### Endpoints and elapsed time -/

lemma start : (chopped T r).steps.x 0 p = point (T.start r) p := by
  change place .. = _
  rw [place, mark_begin, h.cut_begin]
  rfl

lemma finish (hd : d = 2 ∨ d = 3) :
    (chopped T r).steps.x T.word.length p = rot ((T.map r).yaw (T.finish r).prim p)
      (point (T.finish r) ((T.map r).eval p)) := by
  change place .. = _
  rw [place, mark_end, h.cut_end, Arr.Reg.yaw_mul h.hit.finish h.hit.reg_map,
    rot_add hd, Arr.eval_mul]
  rfl

lemma duration :
    (chopped T r).steps.duration p + (T.start r).push.clock (epochPrim d) p =
      (T.map r).clock (T.finish r).prim p +
        (T.finish r).push.clock (epochPrim d) ((T.map r).eval p) := by
  have e : (chopped T r).steps.duration p =
      stamp T r (ix T r T.word.length) p - stamp T r (ix T r 0) p :=
    Finset.sum_range_sub (fun i => stamp T r (ix T r i) p) T.word.length
  rw [e, stamp, stamp, mark_begin, mark_end, sub_add_cancel,
    Arr.Reg.clock_mul h.hit.finish h.hit.reg_map]

end Traversal

/-! ### Compact ranges of physical steps -/

open NC

lemma nc_cut (he : EpochCut.API d) {c} (hp : c.At p) : NCAt (atCut c) p :=
  (((NCAt.id (x := p)).fst.param_mass).andThen
    (Split.A.ncAt_change .B hp.param.2 d)).clm_apply (he.ncHere hp)

namespace Pool

/-- Step data, including both states. -/
abbrev Link (d : ℕ) := Triple.M × Pt d × Pt d × ℝ

/-- A sampled link from a pooled atom, rotated. -/
def sample (a : Atom d) (z : Loc d × (Pt d →L[ℝ] Pt d)) : Link d :=
  (z.1.1.mass, z.2 (atCut a.src z.1),
    z.2 (rot (a.yaw z.1) (atCut a.dst (a.map.eval z.1))), a.duration z.1)

/-- Family of links. -/
def links (P : Pool d) : Set (Link d) :=
  ⋃ a ∈ P.stock, sample a '' (a.core ×ˢ Set.range rot)

lemma compact_links (P : Pool d) (he : EpochCut.API d) : IsCompact P.links := by
  refine P.finite.isCompact_biUnion fun a ha => ?_
  have h := P.legit a ha
  refine (h.valid.1.prod (compact_rot d)).image_of_continuousOn fun z hz => ?_
  have hr := h.valid.2 _ hz.1
  have ho := (h.physical _ hz.1).self_of_nhds
  have mx := ((Param.ncAt_mass z.1.1).analyticAt.continuousAt).comp (x := z)
    continuousAt_fst.fst
  have cx := (nc_cut he ho.start).analyticAt.continuousAt
  have cy := ((continuous_rot d).continuousAt.comp hr.analytic_yaw.continuousAt).clm_apply
    ((nc_cut he ho.finish).analyticAt.continuousAt.comp hr.analytic_eval.continuousAt)
  have zx := continuousAt_snd.clm_apply (cx.comp (x := z) continuousAt_fst)
  have zy := continuousAt_snd.clm_apply (cy.comp (x := z) continuousAt_fst)
  have t := hr.analytic_clock.continuousAt.comp (x := z) continuousAt_fst
  exact (mx.prodMk (zx.prodMk (zy.prodMk t))).continuousWithinAt

lemma link_valid (hd : d = 2 ∨ d = 3) :
    ∀ z ∈ P.links, z.1.Pos ∧ 0 < z.2.2.2 ∧ Split.B.Pass z.1 z.2.2.2 z.2.1 z.2.2.1 := by
  intro z hz
  obtain ⟨a, ha, ⟨p, _⟩, ⟨hp, θ, rfl⟩, rfl⟩ := mem_iUnion₂.mp hz
  have h := P.legit a ha
  have ho := (h.physical _ hp).self_of_nhds
  have hm := ho.start.param.2
  have hb := (Split.A.pass_change_iff .B hm).mpr ho.pass
  rw [Split.change_mapPt] at hb
  exact ⟨hm, h.positive _ hp, pass_rot hd hm θ hb⟩

def Allows (P : Pool d) (R : Ranges d) (b : ℝ) : Prop :=
  ∀ {m x y t}, (m, x, y, t) ∈ P.links →
    Step R false 1 m x y t ∧ Step R false 1 m y x (-t) ∧ b ≤ t

lemma ranges (hd : d = 2 ∨ d = 3) (he : EpochCut.API d) (P : Pool d) :
    ∃ R b, 0 < b ∧ P.Allows R b := by
  have hc := compact_links P he
  have hv := link_valid (P := P) hd
  obtain ⟨b, hb, hle⟩ := hc.exists_forall_le' continuous_snd.snd.snd.continuousOn
    (fun _ hx => (hv _ hx).2.1)
  let f := fun z : Link d => (z.1, z.2.1, z.2.2.2)
  let g := fun z : Link d => (z.1, z.2.2.1, -z.2.2.2)
  let K := f '' P.links ∪ g '' P.links
  have ck : IsCompact K := (hc.image (by fun_prop)).union (hc.image (by fun_prop))
  have vk : ∀ z ∈ K, LocalValid z := by
    rintro z (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) <;> obtain ⟨hm, _, hp⟩ := hv z hz
    · exact ⟨hm, _, hp⟩
    · exact ⟨hm, _, hp.symm hm⟩
  refine ⟨⟨K, ck, vk, ∅, isCompact_empty, by simp⟩, b, hb, ?_⟩
  intro m x y t hz
  obtain ⟨hm, _, hp⟩ := hv _ hz
  exact ⟨⟨rfl, Or.inl ⟨_, hz, rfl⟩, hp⟩,
    ⟨rfl, Or.inr ⟨_, hz, rfl⟩, hp.symm hm⟩, hle _ hz⟩

end Pool

namespace Traversal
variable (h : Traversal P T r p)
include h

/-- In physical order the consecutive marks indeed give a link from
the pool. -/
lemma consecutive (hd : d = 2 ∨ d = 3) (hj : j < T.word.length) :
    (p.1.mass, place T r j p, place T r (j + 1) p,
        stamp T r (j + 1) p - stamp T r j p) ∈ P.links := by
  obtain ⟨a, ha⟩ : ∃ a, T.word[j]? = some a := ⟨_, List.getElem?_eq_getElem hj⟩
  have hm := h.stock_of ha
  have hc := h.core ha
  have ra := (P.legit a hm).valid.2 _ hc
  have rp : (toMark T r j).Reg (T.start r).prim (epochPrim d) p :=
    h.hit.reg_toStop (.mark j)
  rw [place, place, stamp, stamp, h.hit.forward.chain ha, Trip.cut_succ ha,
    mark_step _ ha, Arr.eval_mul, ra.yaw_mul rp, rot_add hd, ra.clock_mul rp,
    add_sub_cancel_left]
  let θ := (toMark T r j).yaw (epochPrim d) p
  exact mem_iUnion₂.mpr ⟨a, hm, ((toMark T r j).eval p, rot θ), ⟨hc, θ, rfl⟩, rfl⟩

def orient (r : Bool) (x : ℝ) : ℝ := bif !r then x else -x

lemma step (hd : d = 2 ∨ d = 3) {R b} (hr : P.Allows R b) (hj : j < T.word.length) :
    Step R false 1 p.1.mass
      ((chopped T r).steps.x j p) ((chopped T r).steps.x (j + 1) p) ((chopped T r).steps.t j p) ∧
    b ≤ orient r ((chopped T r).steps.t j p) := by
  cases r
  · obtain ⟨hs, _, hb⟩ := hr (h.consecutive hd hj)
    exact ⟨hs, hb⟩
  · let i := ix T true (j + 1)
    have hi : i < T.word.length := by
      change T.word.length - (j + 1) < _
      omega
    have he : i + 1 = ix T true j := by
      change T.word.length - (j + 1) + 1 = T.word.length - j
      omega
    have c := h.consecutive hd hi
    rw [he] at c
    obtain ⟨_, hs, hb⟩ := hr c
    rw [neg_sub] at hs
    refine ⟨hs, ?_⟩
    change b ≤ -(stamp T true i p - stamp T true (ix T true j) p)
    rwa [neg_sub]

lemma signed (hd : d = 2 ∨ d = 3) {R b} (hr : P.Allows R b) (hb : 0 < b) :
    b ≤ orient r ((chopped T r).steps.duration p) := by
  have e : orient r ((chopped T r).steps.duration p) =
      ∑ i ∈ Finset.range T.word.length, orient r ((chopped T r).steps.t i p) := by
    cases r
    · rfl
    · exact (Finset.sum_neg_distrib _).symm
  rw [e]
  refine (h.step hd hr h.length).2.trans (Finset.single_le_sum
    (f := fun i => orient r ((chopped T r).steps.t i p)) ?_ (Finset.mem_range.mpr h.length))
  exact fun i hi => hb.le.trans (h.step hd hr (Finset.mem_range.mp hi)).2

end Traversal

/-- Compact ranges and a uniform positive lower bound on absolute duration. -/
lemma pool_ranges (hd : d = 2 ∨ d = 3) (he : EpochCut.API d) (P : Pool d) :
    ∃ R, ∃ b > 0, ∀ {T r p}, Traversal P T r p →
      let s := (chopped T r).steps
      b ≤ (bif !r then s.duration p else -s.duration p) ∧
      ∀ i < s.count, Step R false 1 p.1.mass (s.x i p) (s.x (i + 1) p) (s.t i p) := by
  obtain ⟨R, b, hb, hr⟩ := P.ranges hd he
  exact ⟨R, b, hb, fun h => ⟨h.signed hd hr hb, fun _ hi => (h.step hd hr hi).1⟩⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Tracks

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Tracks

open Two Final Track Filter Metric NC
open scoped FastNormed FastBox FastBoxCLM FastCoord

variable {d : ℕ} {r : Bool} {T : Trip d} {p : Loc d} {P : Pool d}
variable {H u v : ℝ} {s : ℕ → Set (Loc d)} {t : ℕ → Trip d}

/-! ### Analytic estimates

We begin on the width given with the routed trip. We pay for fixed
multiplicative constants and for yaw (cost exponent 10 relative to
the budget), then estimate all the data on a thinner width.
-/

structure Funded (H : ℝ) (T : Trip d) (r : Bool) (p : Loc d) : Prop where
  big : Big H
  fee : T.Fee r p (H ^ 11)⁻¹ (H ^ 11) (H ^ 11)
  yaw (i : Trip.Stop) : Ctrl H 11 ((T.toStop r i).yaw (T.prim i)) p

lemma absorb {δ : ℝ} (hδ : 0 < δ) (C : ℝ) (a : ℕ) (ha : a ≤ 10) :
    ∀ᶠ H : ℝ in atTop, (H ^ 11)⁻¹ ≤ δ * H⁻¹ ∧ C * (H⁻¹ ^ a)⁻¹ ≤ H ^ 11 := by
  filter_upwards [big, eventually_ge_atTop δ⁻¹, eventually_ge_atTop C] with H hb h1 h2
  rw [inv_pow, inv_inv]
  constructor
  · rw [show 11 = 10 + 1 from rfl, pow_succ, mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_pos.mpr hb.pos).le
    have h : H ≤ H ^ 10 := (pow_one H).symm.trans_le (hb.up (by decide))
    exact (inv_le_comm₀ (hb.power _) hδ).mpr (h1.trans h)
  · rw [show 11 = 10 + 1 from rfl, pow_succ']
    exact mul_le_mul h2 (hb.up ha) (hb.power _).le hb.pos.le

lemma funded {ι : Type} {l : Filter ι} {T : ι → Trip d} {x y : ι → Loc d} {n : ι → ℕ}
    (hu : 0 < u) (hn : Tendsto n l atTop)
    (h : Trip.Safe Atom.Legit (fun i => budget (-u) (n i)) 1 l T r x y) :
    ∀ᶠ i in l, Funded (budget u (n i)) (T i) r (x i) := by
  obtain ⟨d₁, hd₁, C₁, _, hf⟩ := h.fee
  obtain ⟨d₂, hd₂, C₂, _, hy⟩ := h.yaw
  have b := (budget.tendsto hu).comp hn
  filter_upwards [h.hit, hf, hy, b.eventually big,
    b.eventually (absorb hd₁ C₁ 1 (by decide)), b.eventually (absorb hd₂ C₂ 10 (by decide))]
    with i hit hf hy hb hf' hy'
  rw [budget.neg, pow_one] at hf
  rw [pow_one] at hf'
  refine ⟨hb, hf.mono hf'.1 hf'.2 hf'.2, fun j => ⟨hb, ?_⟩⟩
  specialize hy (Trip.origin r) j
  rw [hit.eval_origin, budget.neg, pow_one] at hy
  exact (hy.shrink hy'.1).mono hy'.2

namespace Funded
variable (h : Funded H T r p)
include h

lemma eval (i) : Ctrl H 11 (T.toStop r i).eval p := ⟨h.big, h.fee.eval i⟩
lemma scalar (i) : Ctrl H 11 (T.toStop r i).K p := ⟨h.big, h.fee.K i⟩

lemma read (i) : Ctrl H 11 (CE.readout (T.prim i) (T.toStop r i)) p :=
  (h.eval i).snd.pair ((h.scalar i).pair (h.yaw i))

lemma small : ‖p‖ ≤ H ^ 11 := by
  have e := h.eval (Trip.origin r)
  rw [Trip.toStop_self] at e
  exact e.norm

lemma anchor : Ctrl H 11 (CE.readout (epochPrim d) (T.start r).push) p := by
  have e := h.read (T.first r)
  rw [Trip.toStop_first] at e
  exact e

lemma stamp_ctrl (j) : Ctrl H 23 (stamp T r j) p :=
  (h.scalar (.mark j)).add ((h.eval (.mark j)).fst.fst.mul (h.yaw (.mark j)))

lemma end_ctrl : Ctrl H 11 (CE.readout (T.finish r).prim (T.map r)) p := by
  have e := h.read (Trip.origin (!r))
  rwa [Trip.prim_end, Trip.toStop_end] at e

end Funded

/-- Prepared data on the outer buffer, also used for NC on a thinner one. -/
lemma prepared (hu : 0 < u) (h : Routed u t r s) :
    ∃ P, ∀ᶠ n in atTop, ∀ p ∈ thick u s n, Traversal P (t n) r p ∧
      Funded (budget u n) (t n) r p ∧
      Funded (budget u n) (t n) (!r) (((t n).map r).eval p) := by
  obtain ⟨S, hs, hl, hm⟩ := h.safe.stock
  refine ⟨⟨S, hs, hl⟩, ?_⟩
  filter_upwards [h.nonempty, eventually_wide.mp h.safe.hit, eventually_wide.mp hm,
    eventually_wide.mp (funded hu wide_fst h.safe),
    eventually_wide.mp (funded hu wide_fst h.safe.reverse)] with n hne hh hm hf hb p hp
  exact ⟨⟨hh p hp, List.length_pos_iff.mpr hne, hm p hp⟩, hf p hp, hb p hp⟩

lemma place_ctrl (he : EpochCut.API d) (P : Pool d) :
    ∀ᶠ H in atTop, ∀ {T r p}, Traversal P T r p → Funded H T r p →
      ∀ j ≤ T.word.length, Ctrl H 49 (place T r j) p := by
  have hc : ∀ᶠ H in atTop, ∀ c ∈ {c | (P.range c).Nonempty},
      ∀ q ∈ P.range c, Ctrl H 1 (atCut c) q :=
    P.finite_cuts.eventually_all.mpr fun c _ =>
      ctrl_compact (P.compact c) (fun x hx => (nc_cut he (P.valid c x hx)).analyticAt)
  filter_upwards [hc, ctrl_rot d] with H hc hr T r p hp hf j hj
  have h := hp.in_range hj
  exact ((hr _).comp (hf.yaw (.mark j))).apply
    ((hc _ ⟨_, h⟩ _ h).comp (hf.eval (.mark j)))

def Pool.ends (P : Pool d) (c : EpochCut) : EndRange d :=
  ⟨c, P.range c, P.compact c, P.valid c⟩

lemma ends (h : Routed u t r s) :
    ∃ c c', ∀ᶠ n in atTop, ((t n).start r).cut = c ∧ ((t n).finish r).cut = c' := by
  obtain ⟨c, hc⟩ := h.src
  obtain ⟨c', hc'⟩ := h.dst
  cases r
  · exact ⟨c, c', hc.and hc'⟩
  · exact ⟨c', c, hc'.and hc⟩

lemma space (hg : Gap u v) (s : ℕ → Set (Loc d)) :
    ∀ᶠ n in atTop, ∀ p ∈ thick v s n, ball p (budget (-v) n) ⊆ thick u s n :=
  (thick_twice hg.lt s).mono fun _ h _ hp _ hq => h (mem_thickening_iff.mpr ⟨_, hp, hq⟩)

lemma chopped_bounds (hd : d = 2 ∨ d = 3) (he : EpochCut.API d)
    (hg : Gap u v) (h : Routed u t r s) :
    ∃ K K' : EndRange d, ∃ R, ∀ᶠ n in atTop,
      ((t n).start r).cut = K.cut ∧ ((t n).finish r).cut = K'.cut ∧
      ∀ p ∈ thick v s n,
        At (budget (-v) n) (budget v n) K K' R (chopped (t n) r) p := by
  obtain ⟨P, hp⟩ := prepared hg.pos h
  obtain ⟨R, b, hb, hr⟩ := pool_ranges hd he P
  obtain ⟨c, c', hc⟩ := ends h
  refine ⟨P.ends c, P.ends c', R, ?_⟩
  have hv := budget.tendsto (hg.pos.trans hg.lt)
  filter_upwards [hp, hc, space hg s, (budget.tendsto hg.pos).eventually (place_ctrl he P),
    hv.eventually (eventually_ge_atTop b⁻¹), hv.eventually (eventually_ge_atTop 1)]
    with n hp hc he pc hb' one
  obtain ⟨rfl, rfl⟩ := hc
  refine ⟨rfl, rfl, fun p hx => ?_⟩
  obtain ⟨ht, hf, hbwd⟩ := hp p (thick_subset hg.lt.le le_rfl hx)
  have small : budget (-v) n ≤ b :=
    (budget.neg ..).trans_le ((inv_le_comm₀ (budget.pos ..) hb).mpr hb')
  have pay := hg.pays n 11 (by decide)
  have buf := hg.buffer n 11 (by decide)
  have hs := hf.fee.scale (Trip.origin r)
  have hi := hf.fee.invScale (Trip.origin r)
  have hw := hf.fee.wt (Trip.origin r)
  rw [Trip.prim_origin] at hs hi hw
  have dst := hbwd.anchor
  rw [Trip.start_not] at dst
  exact {
    read := ⟨hf.small.trans pay,
      fun y hy => (hp y (he p hx hy)).1.hit.reg_map,
      hf.end_ctrl.paid hg (by decide)⟩
    src := ⟨ht.mem_begin, ht.hit.start, hf.anchor.paid hg (by decide)⟩
    dst := ⟨ht.mem_end, ht.hit.finish, dst.paid hg (by decide)⟩
    start := ht.start
    finish := ht.finish hd
    duration := ht.duration
    signed := small.trans (hr ht).1
    step := (hr ht).2
    scale := (hs.shrink buf).mono pay
    invScale := (hi.shrink buf).mono pay
    wt := hw.trans pay
    count_pos := ht.length
    count := hf.fee.length.trans pay
    shrink := fun _ _ => ⟨(budget.neg ..).trans_le (inv_le_one_of_one_le₀ one), one⟩
    bound_x := fun i hi => (pc ht hf _ (ix_le _ _ hi)).paid hg (by decide)
    bound_t := fun i _ =>
      ((hf.stamp_ctrl (ix (t n) r (i + 1))).sub
        (hf.stamp_ctrl (ix (t n) r i))).paid hg (by decide) }

/-! ### NC on the inner buffer

In arbitrary contexts we can use the trip prediction hypothesis for
any NC inputs on the outer buffer. In particular this supports
numerical differentiation on the inner buffer, with the estimates we
have just established.
-/

variable {α : Type} {C : Ctx α} {x : α → Loc d} {j : α → ℕ}

lemma controlled (C : Ctx α) (v : ℝ) :
    Guarded C (fun i => budget (-v) (C.n i)) ∧ Moderate C (fun i => budget v (C.n i)) := by
  have g : Guarded C (fun i => scaleL (C.n i)) :=
    (Guarded.const zero_lt_one).mono (.of_forall fun _ => one_le_pow₀ one_le_two)
  have m : Moderate C (fun i => scaleL (C.n i)) := Moderate.two_pow IsPoly.self
  exact ⟨g.rpow_const m _, m.rpow_const g _⟩

lemma runs_epoch_wt (d : ℕ) : RunsR .nc C (fun _ => (epochPrim d).wt) := by
  change RunsR .nc C (fun _ (i : Fin d) => if i.val = 0 then (2 : ℝ) else 0)
  refine RunsR.pi fun i => ?_
  by_cases h : i.val = 0
  · simp only [ite_eq_left h]; exact RunsR.ofNat 2
  · simp only [ite_eq_right h]; exact RunsR.zero

lemma runs_weight {g : ℕ → Prim d} (hn : Tendsto C.n C.l atTop) (h : FixedWeight g) :
    RunsR .nc C (fun i => (g (C.n i)).wt) := by
  rcases h with h | h
  · exact RunsR.zero.congr ((hn.eventually h).mono fun _ e => e.symm)
  · exact (runs_epoch_wt d).congr ((hn.eventually h).mono fun _ e => e.symm)

/-- Just reduced and scalar outputs for arrows to marks, from the prefix
API. Like the endpoint outputs this works in any context. -/
lemma outputs {w : α → Trip d} (h : Trip.RunsDir C w r x) (hj : Runs .nc C j) :
    RunsR .nc C (fun i => (toMark (w i) r (j i)).f (x i)) ∧
    RunsR .nc C (fun i => (toMark (w i) r (j i)).K (x i)) := by
  cases r
  · have a := Trip.RunsAt.query h hj
    simp only [toMark, Trip.toStop_false]
    exact ⟨a.eval.snd, a.K⟩
  · have a := Trip.RunsAt.query h hj
    refine ⟨a.eval.snd.congr (.of_forall fun i => ?_),
      (h.K.add a.K).congr (.of_forall fun i => ?_)⟩
    · beta_reduce
      rw [toMark, Trip.toStop_true, ← Arr.snd_eval, Arr.eval_mul]
      rfl
    · beta_reduce
      rw [toMark, Trip.toStop_true, Arr.K_mul]
      rfl

lemma letter {w : α → Trip d} (h : Trip.RunsDir C w r x) (hj : Runs .nc C j)
    (a : Atom d) : Runs .nc C (fun i => (w i).word[j i]? = some a) := by
  cases r <;> exact (Trip.RunsAt.query h hj).letter a

lemma cover {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E] [Finite J]
    {p : J → α → Prop} {z : α → E}
    (hp : ∀ j, Runs .nc C (p j)) (hc : ∀ᶠ i in C.l, ∃ j, p j i)
    (hr : ∀ j, RunsR .nc (C.on {i | p j i}) z) :
    RunsR .nc C z := by
  classical
  have aux (s : Finset J) : RunsR .nc (C.on {i | ∃ j ∈ s, p j i}) z := by
    induction s using Finset.induction_on with
    | empty =>
      exact RunsR.of_false (C.mem_on.mono fun _ ⟨_, h, _⟩ => Finset.notMem_empty _ h)
    | insert j s _ ih =>
      refine RunsR.cases ((hp j).on _) ?_ ?_
      · exact (hr j).lift (((Ext.on C _).trans (Ext.on _ _)).of_on (Ctx.mem_on _))
      · refine ih.lift (((Ext.on C _).trans (Ext.on _ _)).of_on ?_)
        refine (Ctx.eventually_on _).mpr (C.mem_on.mono fun _ h hn => ?_)
        exact ((Finset.exists_mem_insert ..).mp h).resolve_left hn
  let := Fintype.ofFinite J
  exact (aux Finset.univ).lift ((Ext.refl C).of_on
    (hc.mono fun _ ⟨j, h⟩ => ⟨j, Finset.mem_univ _, h⟩))

/-- An NC request on the inner buffer. -/
structure Request (C : Ctx α) (u v : ℝ) (t : ℕ → Trip d) (r : Bool)
    (s : ℕ → Set (Loc d)) (x : α → Loc d) : Prop where
  routed : Routed u t r s
  gap : Gap u v
  size : Tendsto C.n C.l atTop
  runs : RunsR .nc C x
  inner : ∀ᶠ i in C.l, x i ∈ thick v s (C.n i)

namespace Request
variable (h : Request C u v t r s x)
include h

lemma outer : ∀ᶠ i in C.l, x i ∈ thick u s (C.n i) :=
  h.inner.mono fun _ hx => thick_subset h.gap.lt.le le_rfl hx

lemma dir : Trip.RunsDir C (fun i => t (C.n i)) r x :=
  h.routed.predict h.size h.runs h.outer

lemma dir_ext {β : Type} {D : Ctx β} {p : β → α} {y : β → Loc d}
    (e : Ext C D p) (hy : RunsR .nc D y)
    (hm : ∀ᶠ i in D.l, y i ∈ thick u s (C.n (p i))) :
    Trip.RunsDir D (fun i => t (C.n (p i))) r y := by
  have hn : Tendsto (fun i => C.n (p i)) D.l atTop := h.size.comp e.tendsto
  simp only [e.n] at hn hm ⊢
  exact h.routed.predict hn hy hm

/-- Upgrade scalar access to full readout access. In particular, recover
yaw (which uses spin derivatives) by numerical differentiation on
the buffer. -/
lemma upgrade {A : α → Arr d} {g : α → Prim d}
    (hw : RunsR .nc C (fun i => (g i).wt))
    (hs : RunsR .nc C (fun i => (g i).scale (x i).1))
    (hb : ∀ i, Funded (budget u (C.n i)) (t (C.n i)) r (x i) →
      Ctrl (budget u (C.n i)) 11 (CE.readout (g i) (A i)) (x i))
    (ha : ∀ {β : Type} {D : Ctx β} {p : β → α} {y : β → Loc d}, Ext C D p →
      Trip.RunsDir D (fun i => t (C.n (p i))) r y →
      RunsR .nc D (fun i => (A (p i)).f (y i)) ∧ RunsR .nc D (fun i => (A (p i)).K (y i))) :
    RunsR .nc C (fun i => CE.readout (g i) (A i) (x i)) := by
  obtain ⟨nf, nk⟩ := ha (.refl C) h.dir
  have ny : RunsR .nc C (fun i => (A i).yaw (g i) (x i)) := by
    obtain ⟨_, hp⟩ := prepared h.gap.pos h.routed
    obtain ⟨hr, hM⟩ := controlled C v
    refine Arr.runs_yaw (s := fun i => thick u s (C.n i)) h.runs hw hs hr hM ?_ ?_ ?_
    · filter_upwards [h.size.eventually hp, h.outer, h.size.eventually (space h.gap s), h.inner]
        with i hp ho he hi
      have hc := (hb i (hp _ ho).2.1).paid h.gap (by decide)
      exact ⟨he _ hi, hc.fst, hc.snd.fst⟩
    · intro _ _ _ e _ hy hm
      exact (ha e (h.dir_ext e hy hm)).1
    · intro _ _ _ e _ hy hm
      exact (ha e (h.dir_ext e hy hm)).2
  exact nf.pair (nk.pair ny)

lemma endpoint : RunsR .nc C (fun i =>
    CE.readout ((t (C.n i)).finish r).prim ((t (C.n i)).map r) (x i)) := by
  have wt := runs_weight h.size h.routed.weight
  refine h.upgrade wt
    (h.routed.scale h.size h.runs h.outer) (fun _ hf => hf.end_ctrl) ?_
  intro _ _ _ _ _ hd
  exact ⟨hd.right.snd, hd.K⟩

lemma mark (hj : Runs .nc C j) :
    RunsR .nc C (fun i => CE.readout (epochPrim d) (toMark (t (C.n i)) r (j i)) (x i)) := by
  refine h.upgrade (runs_epoch_wt d) RunsR.one (fun _ hf => hf.read (.mark _)) ?_
  intro _ _ _ _ e hd
  exact outputs hd (hj.lift e)

lemma pool : ∃ P, ∀ᶠ i in C.l, Traversal P (t (C.n i)) r (x i) := by
  obtain ⟨P, hp⟩ := prepared h.gap.pos h.routed
  exact ⟨P, ((h.size.eventually hp).and h.outer).mono fun _ he => (he.1 _ he.2).1⟩

lemma index (hj : Runs .nc C j) :
    Runs .nc C (fun i => ix (t (C.n i)) r (j i)) := by
  cases r
  · exact hj
  · exact h.dir.length.sub hj

lemma src :
    RunsR .nc C (fun i => CE.readout (epochPrim d) ((t (C.n i)).start r).push (x i)) := by
  simpa only [mark_begin] using h.mark (h.index (Runs.const 0))

/-- On the farther anchor obtain the yaw correction as the difference of the
last marked yaw and total trip yaw; no need for FD at the output. -/
lemma dst :
    RunsR .nc C (fun i => CE.readout (epochPrim d) ((t (C.n i)).finish r).push
      (((t (C.n i)).map r).eval (x i))) := by
  have a := h.dir.finish
  have b := (h.mark (h.index h.dir.length)).snd.snd
  have c := h.endpoint.snd.snd
  have y : RunsR .nc C (fun i => ((t (C.n i)).finish r).push.yaw (epochPrim d)
      (((t (C.n i)).map r).eval (x i))) := by
    obtain ⟨_, hp⟩ := h.pool
    refine (b.sub c).congr (hp.mono fun i ht => ?_)
    dsimp only [CE.readout]
    rw [mark_end, Arr.Reg.yaw_mul ht.hit.finish ht.hit.reg_map, add_sub_cancel_left]
  exact a.eval.snd.pair (a.K.pair y)

lemma time (hj : Runs .nc C j) :
    RunsR .nc C (fun i => stamp (t (C.n i)) r (j i) (x i)) := by
  have a := (h.mark hj).snd
  exact a.fst.add (h.runs.fst.fst.mul a.snd)

/-- At varying marks we need to choose the cut. There are only finitely
many, and we can branch by index and atom. -/
lemma state (he : EpochCut.API d) (hj : Runs .nc C j)
    (hle : ∀ᶠ i in C.l, j i ≤ (t (C.n i)).word.length) :
    RunsR .nc C (fun i => place (t (C.n i)) r (j i) (x i)) := by
  let y i := (toMark (t (C.n i)) r (j i)).eval (x i)
  have a := h.mark hj
  have ny : RunsR .nc C y := h.runs.fst.pair a.fst
  suffices hz : RunsR .nc C (fun i => atCut ((t (C.n i)).cut (j i)) (y i)) from
    runs_rot a.snd.snd hz
  obtain ⟨P, hp⟩ := h.pool
  obtain ⟨last, hl⟩ := h.routed.dst
  let : Fintype P.stock := P.finite.fintype
  let test : Option P.stock → α → Prop
    | none, i => j i = (t (C.n i)).word.length
    | some b, i => (t (C.n i)).word[j i]? = some b.1
  refine cover (p := test) ?_ ?_ ?_
  · rintro (_ | b)
    · exact hj.eq h.dir.length
    · exact letter h.dir hj b.1
  · filter_upwards [hp, hle] with i ht hi
    rcases hi.lt_or_eq with hi | hi
    · have hb := List.getElem?_eq_getElem hi
      exact ⟨some ⟨_, ht.stock_of hb⟩, hb⟩
    · exact ⟨none, hi⟩
  · intro o
    let c := o.elim last (fun b => b.1.src)
    let g i := (t (C.n i)).cut (j i)
    have eqn : ∀ᶠ i in (C.on {i | test o i}).l, g i = c ∧ y i ∈ P.range c := by
      apply C.eventually_on.mpr
      filter_upwards [hp, hle, h.size.eventually hl] with i ht hi hl ho
      have hc : g i = c := by
        cases o with
        | none =>
          change j i = _ at ho
          exact (congrArg _ ho).trans (ht.hit.forward.close.trans hl)
        | some b => exact ht.hit.forward.chain ho
      exact ⟨hc, hc ▸ (show y i ∈ P.range (g i) from ht.in_range hi)⟩
    have ng : NCOn (atCut c) (P.range c) :=
      NCAt.ncOn (P.compact _) (fun z hz => nc_cut he (P.valid _ z hz))
    exact (ng (ny.on _) (eqn.mono fun _ => And.right)).congr
      (eqn.mono fun i e => congrArg (fun c => atCut c (y i)) e.1.symm)

lemma fast (he : EpochCut.API d) :
    Fast C (fun i => chopped (t (C.n i)) r) x where
  read := h.endpoint
  src := h.src
  dst := h.dst
  count := h.dir.length
  step hj hle := {
    remote := Runs.const false
    shrink := RunsR.one
    state := h.state he (h.index hj) (hle.mono fun _ hi => ix_le _ _ hi)
    time := (h.time (h.index (hj.add (Runs.const 1)))).sub (h.time (h.index hj)) }

end Request

/-- A routed trip is supported by good track data. -/
lemma chopped_good (hd : d = 2 ∨ d = 3) (he : EpochCut.API d)
    (hg : Gap u v) (h : Routed u t r s) :
    Good v (fun n => chopped (t n) r) s where
  bounds := chopped_bounds hd he hg h
  predict hn hx hi := (Request.mk h hg hn hx hi).fast he

end OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Tracks

/-!
## Slots: ordinary trips and the parabolic sandwich

Here we use the isolated itineraries as tracks (see `chopped`) and concatenate
with a given parabolic excursion. This concludes the remaining analysis
of the isolated motion needed at a slot; we apply `Perturb` to go to
actual coupled slots.

All costs below are budgeted by L^{lo(rank)}, cheaper at higher rank.
The compact legs give *much* cheaper bounds than the middle.
For example, even for a single horizontal moment order a compact
leg's bound is at a high rank relative to the parabolic scale
itself; it doesn't perturb the dominant moment size coming from the
middle. The cost of concatenating can, on the other hand, be much higher
than the middle's.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Tracks

open Two Final Track Filter NC Metric
open scoped FastNormed FastBox FastBoxCLM FastCoord

variable {d : ℕ} {u v : ℝ} {k : Knobs} {M : ℕ}

/-! ### Translating the middle data -/

def middle (c c' : EpochCut) (m : Middle d) : Track d where
  src := .base d c
  dst := .base d c'
  iso := m.iso
  forward := true
  steps := m.steps
  remote _ := true
  σ := m.σ

lemma point_base (c) (x : Loc d) : point (.base d c) x = atCut c x := by
  change rot ((1 : Arr d).yaw _ _) _ = _
  rw [Arr.yaw_one, rot_zero]
  rfl

lemma unit_read (x : Loc d) : CE.readout (epochPrim d) 1 x = (x.2, 0) := by
  rw [CE.readout, Arr.yaw_one]
  rfl

lemma base_end (K : EndRange d) (hg : Gap u v) :
    ∀ᶠ n in atTop, ∀ x ∈ K.K, ‖x‖ ≤ budget v n ∧
      EndOK (budget (-v) n) (budget v n) K (.base d K.cut) x := by
  obtain ⟨C, hC⟩ := K.compact.exists_bound_of_continuousOn continuousOn_id
  refine ((budget.tendsto hg.pos).eventually (big.and (eventually_ge_atTop C))).mono ?_
  rintro n ⟨hb, hn⟩ x hx
  have hx' := (hC x hx).trans hn
  refine ⟨hx'.trans (budget.up hg.lt.le n), hx, Anchor.reg_base .., ?_⟩
  have c := Ctrl.identity (x := x) (a := 1) hb (by rw [pow_one]; exact hx')
  have z : Ctrl (budget u n) 0 (fun _ => (0 : ℝ × ℝ)) x :=
    Ctrl.const hb (by rw [pow_zero, norm_zero]; exact zero_le_one)
  change ABound _ (CE.readout _ 1) _ _
  rw [funext unit_read]
  exact (c.snd.pair z).paid hg (by decide)

lemma unit_runs {α : Type} {C : Ctx α} {x : α → Loc d} (hx : RunsR .nc C x) :
    RunsR .nc C (fun i => CE.readout (epochPrim d) 1 (x i)) := by
  simp only [unit_read]
  exact hx.snd.pair RunsR.zero

lemma count_pos (s : Steps d) (x : Loc d) (h : 1 ≤ s.duration x) :
    0 < s.count := by
  by_contra! e
  rw [Steps.duration, Nat.eq_zero_of_le_zero e, Finset.range_zero, Finset.sum_empty] at h
  exact not_le_of_gt zero_lt_one h

lemma middle_good (hg : Gap u v) {c c'} {m : ℕ → Middle d}
    (h : Middle.Long k u M c c' m) :
    Good v (fun n => middle c c' (m n)) (fun n => (m n).dom) := by
  constructor
  · obtain ⟨F, fc, fv, hb⟩ := h.bounds
    obtain ⟨K, K', kc, kv, kc', kv', hk⟩ := h.ends
    let I : EndRange d := ⟨c, K, kc, kv⟩
    let J : EndRange d := ⟨c', K', kc', kv'⟩
    refine ⟨I, J, ⟨∅, isCompact_empty, by simp, F, fc, fv⟩, ?_⟩
    have hw := (budget.tendsto (hg.pos.trans hg.lt)).eventually
      (big.and (eventually_ge_atTop ‖(epochPrim d).wt‖))
    filter_upwards [hb, hk, base_end I hg, base_end J hg, hw,
      thick_twice hg.lt (fun n => (m n).dom)] with n hb hk hi hj hw hf
    refine ⟨rfl, rfl, fun x hx => ?_⟩
    have rd := budget.down hg.lt.le n
    have up := budget.up hg.lt.le n
    have hx' := thick_subset hg.lt.le le_rfl hx
    have g := hb.good x hx'
    have kx := hk x hx'
    have est := fun i h => ((hb.est x hx' i h).shrink rd).mono up
    refine {
      read := ⟨(hi x kx.1).1,
        fun y hy => (hb.good y (hf (mem_thickening_iff.mpr ⟨x, hx, hy⟩))).reg,
        (est 0 (Nat.zero_le _)).fst⟩
      src := (hi _ kx.1).2
      dst := (hj _ kx.2).2
      start := g.begin_eq.trans (point_base ..).symm
      finish := g.end_eq.trans (congrArg (rot _) (point_base ..).symm)
      duration := ?_
      signed := ?_
      step := g.step
      scale := ?_
      invScale := ?_
      wt := hw.2
      count_pos := count_pos _ _ g.lower
      count := hb.count.trans up
      shrink := fun i hi => ⟨rd.trans (hb.shrink i hi).1, (hb.shrink i hi).2.trans up⟩
      bound_x := fun i hi => (est i hi).snd.fst
      bound_t := fun i hi => (est i hi).snd.snd }
    · simp only [middle, Anchor.base, Arr.clock_one, g.duration_eq]
    · exact (budget.neg ..).trans_le ((inv_le_one_of_one_le₀ hw.1.one).trans g.lower)
    · exact (ABound.const 1).mono (by rw [norm_one]; exact hw.1.one)
    · exact (ABound.const ((1 : ℝ)⁻¹)).mono (by rw [inv_one, norm_one]; exact hw.1.one)
  · intro α C x hn hx ht
    have hm := ht.mono fun _ e => thick_subset hg.lt.le le_rfl e
    have nz := (h.nc hn hx hm (Runs.const 0) (.of_forall fun _ => Nat.zero_le _)).snd.fst
    refine ⟨nz, unit_runs hx, unit_runs (hx.fst.pair nz.fst), h.nc_count hn, ?_⟩
    intro i hi he
    have n := h.nc hn hx hm hi he
    exact ⟨Runs.const true, n.fst, n.snd.snd.fst, n.snd.snd.snd⟩

/-! ### Ranks -/

lemma gap (k : Knobs) [Knobs.Strong k] (i j : ℕ) (h : j < i) : Gap (k.lo i) (k.lo j) := by
  refine ⟨k.lo_pos _, fun a ha => ?_⟩
  rw [mul_comm]
  refine lt_of_le_of_lt ?_ (Knobs.Strong.gap_lo j i h)
  refine mul_le_mul_of_nonneg_right ?_ (k.lo_pos _).le
  exact_mod_cast Nat.le_trans ha (show 10000 ≤ 1000000000000 by decide)

/-! ### The sandwich -/

section

variable (q : Sandwich d)

def first (n : ℕ) := chopped (q.front n) false
def core (n : ℕ) := middle q.c q.c' (q.mid n)
def last (n : ℕ) := chopped (q.rear n) false
def pair (n : ℕ) := cat (first q n) (core q n)
def whole (n : ℕ) := cat (pair q n) (last q n)

variable [Knobs.Strong k] {q} (hd : d = 2 ∨ d = 3) (he : EpochCut.API d)
  (h : q.Ready k M)
include h

lemma core_good : Good (k.lo 30680) (core q) (fun n => (q.mid n).dom) :=
  middle_good (gap k _ _ (by decide)) h.mid

include hd he

lemma first_good : Good (k.lo 40500) (first q) q.frontIn :=
  chopped_good hd he (gap k _ _ (by decide)) h.front.1

lemma last_good : Good (k.lo 40500) (last q) q.rearIn :=
  chopped_good hd he (gap k _ _ (by decide)) h.rear.1

lemma pair_good : Good (k.lo 30650) (pair q) q.s :=
  good_cat hd
    (good_mono (first_good hd he h) (gap k _ 30680 (by decide)).lt.le) (core_good h)
    (gap k _ _ (by decide)) (fun _ => rfl) (fun _ => rfl) (h.seams.mono fun _ hn => hn.1)
    (h.reaches.mono fun _ hn x hx => ⟨(hn x hx).1, (hn x hx).2.2.1⟩)

lemma whole_good : Good (k.lo 30620) (whole q) q.s := by
  refine good_cat hd (pair_good hd he h)
    (good_mono (last_good hd he h) (gap k _ _ (by decide)).lt.le)
    (gap k _ _ (by decide)) (fun _ => rfl) (fun _ => rfl) (h.seams.mono fun _ hn => hn.2.symm)
    (h.reaches.mono fun n hn x hx => ⟨hx, ?_⟩)
  change ((q.mid n).iso * (q.front n).go).eval x ∈ _
  rw [Arr.eval_mul]
  exact (hn x hx).2.2.2.1

/-! #### Backwards read

Compose on just the required sets, using `read_mul` to take
care of the surrounding buffers.
-/

lemma pair_backward :
    Read (k.lo 30650) (fun _ => epochPrim d) (fun n => (q.src n).prim)
      (fun n => ((q.mid n).iso * (q.front n).go)⁻¹)
      (fun n => ((q.mid n).iso * (q.front n).go).eval '' q.s n) := by
  simp only [mul_inv_rev]
  have hr : Read (k.lo 30700) (fun n => (q.front n).dst.prim) (fun n => (q.src n).prim)
      (fun n => (q.front n).go⁻¹) q.frontOut :=
    good_read (chopped_good hd he (gap k _ _ (by decide)) h.front.2)
  refine read_mul h.mid.backward hr (gap k _ _ (by decide))
    (h.seams.mono fun _ hn => congrArg Anchor.prim hn.1.symm) (h.reaches.mono ?_)
  rintro n hn _ ⟨x, hx, rfl⟩
  rw [Arr.eval_mul, Arr.eval_inv_eval]
  exact ⟨⟨_, (hn x hx).2.2.1, rfl⟩, (hn x hx).2.1⟩

lemma backward :
    Read (k.lo 30600) (fun n => (q.dst n).prim) (fun n => (q.src n).prim)
      (fun n => (q.iso n)⁻¹) (fun n => (q.iso n).eval '' q.s n) := by
  rw [show (fun n => (q.iso n)⁻¹) =
    (fun n => ((q.mid n).iso * (q.front n).go)⁻¹ * (q.rear n).go⁻¹)
    from funext fun _ => mul_inv_rev ..]
  have hr : Read (k.lo 30650) (fun n => (q.dst n).prim) (fun n => (q.rear n).src.prim)
      (fun n => (q.rear n).go⁻¹) q.rearOut :=
    good_read (chopped_good hd he (gap k _ _ (by decide)) h.rear.2)
  refine read_mul hr (pair_backward hd he h) (gap k _ _ (by decide))
    (h.seams.mono fun _ hn => congrArg Anchor.prim hn.2) (h.reaches.mono ?_)
  rintro n hn _ ⟨x, hx, rfl⟩
  refine ⟨(hn x hx).2.2.2.2, x, hx, ?_⟩
  rw [Sandwich.iso, Arr.eval_mul (q.rear n).go, Arr.eval_inv_eval]

end

/-! #### Total clock and horizontal moment comparison -/

lemma clock_data {g g' : ℕ → Prim d} {a s}
    (hg : Gap u v) (h : Read u g g' a s) :
    ∀ᶠ n in atTop, ∀ x ∈ s n, (a n).Reg (g n) (g' n) x ∧
      -budget v n ≤ (a n).clock (g' n) x := by
  filter_upwards [h.bounds, (budget.tendsto hg.pos).eventually big] with n hn hb x hx
  have ha := hn x (subset_thick u s n hx)
  exact ⟨regular ha,
    (abs_le.mp ((clock_small ha hb).trans (hg.pays _ _ (by decide)))).1⟩

lemma clock_add {x y z B : ℝ} (h : -B ≤ x) (h' : 4 * B ≤ y) (h'' : -B ≤ z) :
    2 * B ≤ x + y + z := by
  refine le_trans ?_ (add_le_add (add_le_add h h') h'')
  linarith only

lemma clock [Knobs.Strong k] (hd : d = 2 ∨ d = 3) (he : EpochCut.API d)
    {q : Sandwich d} (h : q.Ready k M) :
    ∀ᶠ n in atTop, ∀ x ∈ q.s n,
      2 * budget k.ρ n ≤ (q.iso n).clock (q.dst n).prim x := by
  have fa : Read (k.lo 40500) (fun n => (q.src n).prim) (fun n => (q.front n).dst.prim)
      (fun n => (q.front n).go) q.frontIn :=
    good_read (first_good hd he h)
  have ra : Read (k.lo 40500) (fun n => (q.rear n).src.prim) (fun n => (q.dst n).prim)
      (fun n => (q.rear n).go) q.rearIn :=
    good_read (last_good hd he h)
  have ca : Read (k.lo 30680) (fun _ => epochPrim d) (fun _ => epochPrim d)
      (fun n => (q.mid n).iso) (fun n => (q.mid n).dom) :=
    good_read (core_good h)
  have hg : Gap (k.lo 40500) k.ρ := gap k _ _ (by decide)
  filter_upwards [h.mid.clock, h.reaches, h.seams, ca.bounds, clock_data hg fa, clock_data hg ra]
    with n bm he hs rc rf rr x hx
  rw [hs.1] at rf
  rw [hs.2] at rr
  dsimp only [Anchor.base] at rr rf
  obtain ⟨hx', _, hy, hz, _⟩ := he x hx
  obtain ⟨f, bf⟩ := rf x hx'
  obtain ⟨r, br⟩ := rr _ hz
  have c := regular (rc _ (subset_thick _ (fun n => (q.mid n).dom) n hy))
  rw [← Arr.eval_mul] at r br
  rw [Sandwich.iso, r.clock_mul (c.mul f), c.clock_mul f]
  exact clock_add bf (bm _ hy) br

open Asymptotics
lemma amplified [Knobs.Strong k] (hd : d = 2 ∨ d = 3) (he : EpochCut.API d)
    {q : Sandwich d} (h : q.Ready k M) :
    Slot.LargeMoments k M q.s (fun n => (whole q n).steps.moment) := by
  intro j hj hm ι l n x hn hx
  have hu : k.lo 40500 < k.ρ * (j + 1.5) := by
    have h1 : (1 : ℝ) ≤ j + 1.5 :=
      le_add_of_nonneg_of_le (Nat.cast_nonneg j) (by norm_num)
    exact (gap k _ 31000 (by decide)).lt.trans_le
      (le_mul_of_one_le_right (k.lo_pos _).le h1)
  have reach := ((hn.eventually h.reaches).and hx).mono fun _ e => e.1 _ e.2
  have hy := reach.mono fun _ e => e.2.2.1
  have hz : ∀ᶠ i in l, (pair q (n i)).iso.eval (x i) ∈ q.rearIn (n i) :=
    reach.mono fun i e => by
      change ((q.mid (n i)).iso * (q.front (n i)).go).eval _ ∈ _
      rw [Arr.eval_mul]
      exact e.2.2.2.1
  have ho : (fun i => scaleL (n i) ^ k.lo 40500) =o[l]
      (fun i => scaleL (n i) ^ (k.ρ * (j + 1.5))) := by
    rates (scaleL.tendsto.comp hn) [hu]
  refine (moment_cat hd (last_good hd he h) (pair q) j hn hz).trans_isTheta
    (IsTheta.add_isLittleO ?_ ((Harmonic.phase_theta ..).trans_isLittleO
      ((small_moment (last_good hd he h) (fun _ _ => rfl) j hn hz).trans_isLittleO ho)))
  exact (moment_cat hd (core_good h) (first q) j hn hy).trans_isTheta
    (((small_moment (first_good hd he h) (fun _ _ => rfl) j hn
      (reach.mono fun _ => And.left)).trans_isLittleO ho).add_isTheta
      ((Harmonic.phase_theta ..).trans (h.mid.moments j hj hm hn hy)))

/-! ### Applying perturbation on a buffer -/

lemma buffered {s s' : ℕ → Set (Loc d)} {t} (h : Good u t s) (hu : u < v)
    (hs : ∀ᶠ n in atTop, s' n ⊆ thick v s n) :
    Good v t s' := by
  refine good_weaken h hu.le ?_
  filter_upwards [thick_twice hu s, hs] with n hn hs
  exact (thick_subset le_rfl hs).trans hn

end OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Tracks

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Compact

open Tracks Filter

/-- From comparison trips (possibly sandwiching a long excursion)
to passage through a coupled slot. -/
public theorem slots : Two.EpochAPI → Perturb → Slots := by
  intro he hp D
  have hd := D.hd
  have api := he.atDim hd
  filter_upwards [Knobs.eventually_strong,
    hp D 40000 40500 (by decide) (by decide), hp D 30500 30600 (by decide) (by decide)]
    with k hk ps pl
  constructor
  · intro t r s h
    have tr := chopped_good hd api (gap k _ 40550 (by decide)) h
    have hg := (gap k 40550 40500 (by decide)).lt
    refine ⟨read_weaken (good_read tr) hg.le, fun I dom hs => ?_⟩
    obtain ⟨f, hf, _⟩ := ps I _ _ (buffered tr hg hs)
    exact ⟨f, hf⟩
  · intro M q h
    have tr := whole_good hd api h
    have hg := (gap k 30620 30600 (by decide)).lt
    refine ⟨read_weaken (good_read tr) hg.le, backward hd api h, clock hd api h, fun I => ?_⟩
    obtain ⟨f, hf, ha⟩ := pl I _ (thick _ q.s)
      (buffered tr hg (.of_forall fun _ => Set.Subset.rfl))
    refine ⟨f, hf, ?_⟩
    intro j hj hm ι l n x hn hx
    simp_rw [ha]
    exact (amplified hd api h j hj hm hn hx).const_mul_left (Harmonic.damp_ne _)

end OAI.MathematicalPhysics.NewtonianGravity.Three.Compact
