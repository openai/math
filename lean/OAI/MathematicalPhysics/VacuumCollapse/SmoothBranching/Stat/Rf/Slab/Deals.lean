module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Ticket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Slab.Coin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickCrossWire

/-!
# Vertex deals

Implementation of `VertexRule` for open field estimates.

We price dyadic pieces of the Q and C interactions using the
mask estimates for the vertices. The estimates propagate to responses
in both modes. For the extra gain option in Q responses we apply
the normal form ticket. The price of a vertex on the **joint pair**
of wired inputs (or their velocities) gives the tests required for
the ticket.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Slab

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped FilterAll MGrow

open Micro Ultra Set
open Freq (N)

/-! ## Quadratic blocks -/

variable {I : Type} {X : Indices}

section

variable {P A B C W : Type} [Fintype W]
variable (s : Sys I X) (N : ℝ) (l r out : Cut)
  (wire : Wire A B C W) (u : Current P A I) (v : Current P B I)

/-- Q interaction with filters on the three ports. -/
def qBlock (p q j : ℝ) : Current P C I :=
  fun t z => wire.run (fun i k => out.part N j
    (s.q N t (l.part N p (u t z i)) (r.part N q (v t z k))))

theorem qLive {T : ℝ} (hs : GenBase N s)
    (hu : Runs N T u) (hv : Runs N T v)
    (p q j : ℝ) :
    Live T (qBlock s N l r out wire u v p q j) := by
  intro z k
  exact continuousOn_finsetSum _ fun _ _ =>
    (out.cont_part ..).comp_continuousOn (hs.q_on continuousOn_id
      ((l.cont_part ..).comp_continuousOn (hu.1 _ _)) ((r.cont_part ..).comp_continuousOn (hv.1 _ _)))

theorem qOn (p q j t : ℝ) (hj : 1 ≤ j) :
    On (zone j) (qBlock s N l r out wire u v p q j t) := by
  intro z k i hi
  simp only [qBlock, Wire.run, Finset.sum_apply]
  exact Finset.sum_eq_zero fun _ _ => Cut.part_zone hj out N _ i hi

private theorem swap {M : Type} [AddCommMonoid M] (f : ℝ → W → M) :
    ∑ p ∈ dyads N, ∑ i, f p i = ∑ i, ∑ p ∈ dyads N, f p i :=
  Finset.sum_comm

theorem qExpand {T t : ℝ} (hn : 1 ≤ N) (ht : t ∈ Icc 0 T)
    (hu : Runs N T u) (hv : Runs N T v) :
    (∑ p ∈ dyads N, ∑ q ∈ dyads N, ∑ j ∈ dyads N,
      qBlock s N l r out wire u v p q j) t =
    out.trim N (qLine s N wire (l.trim N u) (r.trim N v)) t := by
  funext z k
  simp only [qBlock, Wire.run, Finset.sum_apply, swap, Cut.trim, send, push, qLine, joinWire]
  simp only [← LinearMap.sum_apply, ← map_sum, out.sum hn (s.capped_q hn _ _ _),
    r.sum hn (hv.2 t ht _ _), l.sum hn (hu.2 t ht _ _)]

theorem qDead (p q j t : ℝ)
    (h : l.part N p = (0 : FOp 3 I I) ∨ r.part N q = (0 : FOp 3 I I) ∨
      out.part N j = (0 : FOp 3 I I)) :
    qBlock s N l r out wire u v p q j t = 0 := by
  funext z k
  apply Finset.sum_eq_zero
  rcases h with e | e | e <;> simp [e]

theorem qWire [Fintype I] (p q j t : ℝ) (hn : 1 ≤ N) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    joinWire wire
      (fun x y => fire (s.vertex N t (l.part N p) (r.part N q) (out.part N j)) x y)
      (look p (u t)) (look q (v t)) =
      qBlock s N l r out wire u v p q j t := by
  funext z
  simp only [joinWire, s.fire_vertex hn, look, send, push, Cut.part_spy hp,
    Cut.part_spy hq, qBlock]

end

/-! ## Using a ticket: joint motion and tests -/

section

variable {P A B C W : Type} [Fintype W] (wire : Wire A B C W)

/-- Joint pair, already wired. -/
def duo (u : Table P A I) (v : Table P B I) : Tray P C (Port I × Port I) :=
  joinWire wire (fun x y => outer x y) u v

variable {s : Sys I X} {N T : ℝ}

theorem duo_vertex [Fintype I] (hn : 1 ≤ N)
    (l r out : Cut) (u : Current P A I) (v : Current P B I)
    (p q j t : ℝ) (z k) :
    s.vertex N t (l.part N p) (r.part N q) (out.part N j)
      (duo wire (u t) (v t) z k) =
      qBlock s N l r out wire u v p q j t z k := by
  simp only [duo, joinWire, Wire.run, map_sum, s.vertex_outer hn, qBlock]

theorem duo_test {p q j : ℝ} {w : FVertex I I I}
    (h : VertexAnn 2048 p q j w) (u : Table P A I) (v : Table P B I) :
    joinWire wire (fun x y => fire w x y) (look p u) (look q v) =
      send w (duo wire u v) := by
  funext z k
  simp only [duo, joinWire, Wire.run, look, send, push, map_sum, fire_def]
  refine Finset.sum_congr rfl fun _ _ => h.inp.read fun i hi => ?_
  rw [outer_apply, projOp_eqOn hi.1, projOp_eqOn hi.2]

theorem duo_motion {u u' : Current P A I} {v v' : Current P B I}
    (hu : Tempo s N T u u') (hv : Tempo s N T v v') (z k) :
    PairMotion s N T
      (fun t => duo wire (u t) (v t) z k)
      (fun t => duo wire (u' t) (v t) z k + duo wire (u t) (v' t) z k) := by
  intro i t ht
  simp only [duo, joinWire, Wire.run, map_sum, onFst_outer, onSnd_outer, Pi.add_apply,
    Finset.sum_apply, outer_apply, ← Finset.sum_add_distrib]
  refine HasDerivWithinAt.fun_sum fun j _ => ?_
  convert! (hu z (wire.leftLabel k j) i.1 t ht).mul (hv z (wire.rightLabel k j) i.2 t ht)
    using 1
  simp only [Pi.add_apply]
  ring

end

section

variable [Freq] [Later] [MaskTheory] {P C : Hy Type} [Fintype I]
    [∀ [UIdx], Nonempty P] [Light C] {m : Mode} {c : Face C}

theorem paidAccount (m : Mode) (c : Face C) (f : Hy ℝ) :
    Account (fun x : Family (P × C → FSeq 3 I) => Paid m c (fun z k => x (z,k)) True f) where
  add hx hy := hx.add hy
  congr hx e := hx.congr (e.mono fun k => congrArg Function.curry k)
  free h k := Paid.free slim_cap (h.mono fun h _ _ => h _) fun _ _ => k _
  map hx hA := hx.map (hA.mono m.ge_sharp)
  clock {b d r x y} hb he hr hd hv hz hy := by
    have clock : Ev (ClockOn 0 b r) :=
      filter_all _i => ⟨¡hb, ¡hr, d, le_trans (le_abs_self _) ¡he, ¡hd⟩
    exact (Paid.mvt (x := fun t z k => x t (z,k)) clock
      (hv.mono fun h _ _ => h _) hy).congr (hz.mono fun e => by rw [e]; exact sub_zero _)

/-! ## From local corrections to responses -/

variable [Engine] [RawAPI] [OpenEnergyAPI] {σ : Stage I X P} {f : Hy ℝ} {j : Tone}

omit [Light C] in
theorem payGap {w : Family (Table P C I)}
    (g : Track) {t : Hy ℝ} (ht : σ.During t)
    (hw : Paid m c (m.factor N • w) True f)
    (hs : Ev (On (ann 256 j.p) w)) (hu : j.Upper) :
    Paid m c (push (fun z => σ.G g z t - σ.s.localGen N j.p t) w) True f := by
  have h : Paid m c w True f :=
    (hw.smul_unit (show (m.factor N)⁻¹ ≲[m.budget] 1 from
      .of_le (m.one_le.mono fun h => inv_nonneg_of_nonneg (zero_le_one.trans h))
        (m.one_le.mono inv_le_one_of_one_le₀))).congr
      (m.tame.nz.mono fun e => inv_smul_smul₀ e w)
  have k := σ.good.raw.leak t j.one 0 0
  simp only [vsob_zero, Real.rpow_zero] at k
  have lin : Paid m c (send (σ.s.lin N t - σ.s.localGen N j.p t) w) True f :=
    (h.map (k.mono m.ge_sharp)).congr (hs.mono fun hw =>
      congrArg (send (σ.s.lin N t - σ.s.localGen N j.p t)) hw.proj)
  cases g with
  | lin => exact lin
  | pert flavor =>
    have zone : Ev (On (zone j.p) w) :=
      filter_all _i => (¡hs).mono (ann_mono (by norm_num) (by norm_num) (¡j.pos).le)
    exact (lin.add (Stage.pay_ins ht flavor zone hw hu)).congr
      (.of_forall <| funext₂ fun _ _ => by
        simp only [Pi.add_apply, send, push, Stage.G, Track.gen, Sys.gen, Stage.ins,
          LinearMap.add_apply, LinearMap.sub_apply]
        exact sub_add_eq_add_sub _ _ _)

theorem correctWin [EnergyAPI] (ha : σ.Active m)
    {x w e : Family (Current P C I)} {o : Tone} (g : Track)
    (hx : Ev (Live σ.T x))
    (hc : Ev (∀ z k, Correction σ.s N j.p σ.T
      (fun t => x t z k) (fun t => w t z k) (fun t => e t z k)))
    (h : ∀ t : Hy ℝ, σ.During t →
      Paid m c (m.factor N • w t) True f ∧ Paid m c (e t) True f)
    (hu : j.Upper) (ho : o.Upper) :
    Won σ m (.response g) c x o True f := by
  let error : Family (Current P C I) :=
    fun t => e t + push (fun z => σ.G g z t - σ.s.localGen N j.p t) (w t)
  have fix : Ev (Fix (σ.G g) σ.T x w error) := by
    filter_upwards [hc] with _ hc z k
    convert! (hc z k).deriv using 1
    funext t
    simp only [error, push, LinearMap.sub_apply, Pi.add_apply]
    abel
  refine ha.advance hx fix (fun t ht => (h t ht).1) ?_ ho
  intro t ht
  exact (h t ht).2.add (payGap g ht (h t ht).1
    (filter_all _i => fun _ _ => ((¡hc) _ _).supp ¡ht) hu)

end

/-! ## Quadratic prices: paying the raw source

We will first pay the sources with localization including the triangle
and all the cut conditions. Thus any failure of a desired estimate
forces all these conditions, isolating the case where we need the normal form gain.
-/

section Quadratic

variable [Freq] {P A B C W : Hy Type} [Fintype I]

structure QScene (l r out : Cut) (α β : RateCard) (p q j : Tone) : Prop where
  tri : p.Tri q j
  cuts : l.Live p ∧ r.Live q ∧ out.Live j
  band : α.onBand p ∧ β.onBand q

theorem qCost_mod (p q : Tone) : qCost p.p q.p ≲[poly] 1 := by
  mgrow [p.tame.1, p.tame.2, q.tame.1, q.tame.2, p.pos, q.pos] unfolding [qCost]

omit [Fintype I] in
theorem cuts_forced {l r out : Cut} {p q j : Tone}
    (h : ¬Ev (l.part N p.p = (0 : FOp 3 I I) ∨ r.part N q.p = (0 : FOp 3 I I) ∨
      out.part N j.p = (0 : FOp 3 I I))) :
    l.Live p ∧ r.Live q ∧ out.Live j :=
  ⟨by_contra fun k => h ((l.dead k).mono Or.inl),
    by_contra fun k => h ((r.dead k).mono fun r => .inr (.inl r)),
    by_contra fun k => h ((out.dead k).mono fun s => .inr (.inr s))⟩

variable [Engine] {σ : Stage I X P} {m : Mode} {a : Face A} {b : Face B} {c : Face C}
  {wire : Family (Wire A B C W)} [∀ [UIdx], Fintype W] {s : Seat} {gain : Bool}
  {α β γ : RateCard} {u : Family (Current P A I)} {v : Family (Current P B I)}
  [Later]

omit [Engine] in
theorem QScene.upper {l r out : Cut} {p q j : Tone} (h : QScene l r out α β p q j) :
    j.Upper :=
  h.tri.upper (α.upper h.band.1) (β.upper h.band.2)

omit [Engine] in
theorem QScene.region {l r out : Cut} {p q j : Tone} (h : QScene l r out α β p q j)
    (hp : p.High) (hq : q.High) : DivRegion p.p q.p j.p :=
  ⟨p.one, q.one, j.one, hp, hq, α.upper h.band.1, β.upper h.band.2, h.upper⟩

theorem duoPrice [MaskTheory] {p q j : Tone} {t : Hy ℝ} (ht : σ.During t)
    (hz : Plug s a b c wire) {w : Hy (FVertex I I I)}
    (hw : Ev (VertexAnn 2048 p.p q.p j.p w))
    (hf : Fee sharp p.p q.p j.p w (divCost p.p q.p j.p))
    (hu : Rated σ m a u α) (hv : Rated σ m b v β) :
    Paid m c (send w (duo wire (u t) (v t))) True
      (qPay s α β p q j (divCost p.p q.p j.p)) := by
  have hm : divCost p.p q.p j.p ≲[poly] 1 := by
    mgrow [qCost_mod p q, p.one, q.one, j.one] unfolding [divCost]
  exact (((hu.read p ht).wire (hv.read q ht) hz p.scale q.scale j.scale hf.mask hm).loc
    (fun _ => trivial)).congr (hw.mono fun h => duo_test _ h _ _)

variable [MaskTheory] [RawAPI] [∀ [UIdx], Nonempty P] [Light W] [Light C]
variable (hu : Feed σ m gain a u α) (hv : Feed σ m gain b v β) (hz : Plug s a b c wire)

include hu hv hz

theorem qPrice (l r out : Cut) (p q j : Tone) (t : Hy ℝ) (ht : σ.During t) :
    Paid m c (qBlock σ.s N l r out wire u v p.p q.p j.p t)
      (QScene l r out α β p q j) (qPay s α β p q j (qCost p.p q.p)) := by
  by_contra h
  have cuts : l.Live p ∧ r.Live q ∧ out.Live j :=
    cuts_forced (I := I) fun k => h (Paid.zero.congr (k.mono fun e => (qDead _ _ _ _ _
      _ _ _ _ _ _ _ e).symm))
  have tri : p.Tri q j := by
    by_contra k
    refine h (Paid.free j.slim (j.one.mono fun hj => qOn _ _ _ _ _ _ _ _ _ _ _ _ hj)
      fun _ _ => Light.tinySum fun _ =>
        σ.good.raw.q_tiny t (l.band p) (r.band q) (out.band j) k
          (hu.mod ht _ _) (hv.mod ht _ _))
  have hp := (hu.scored.read p ht).wire (hv.scored.read q ht)
    hz p.scale q.scale j.scale
    (σ.good.raw.mask t (l.band p) (r.band q) (out.band j).output) (qCost_mod p q)
  exact h ((hp.loc fun b => ⟨tri, cuts, b⟩).congr (filter_all _i =>
    qWire _ _ _ _ _ _ _ _ _ _ _ _ (¡Freq.huge.one_lt).le ¡p.one ¡q.one))

variable [Ticket] [EnergyAPI] [OpenEnergyAPI] {l r out : Cut}

/-! ## Quadratic prices: gain on responses

At the vertex we pay for the wired pair and its velocity at the same target fee,
which includes both the improved vertex cost and a multiplier (1 in the loose case).
The multiplier lets us pay the same for:
* the wired pair with multiplier;
* both terms of its velocity, without multiplier.

These are the two tests for a ticket. This yields the win via `correctWin`.
-/

/-- Win a response at the improved price (in the division region). -/
theorem qGain (ha : σ.Active m) (hg : gain = true) (g : Track)
    {p q j o : Tone} (hr : DivRegion p.p q.p j.p) (ho : o.Upper) :
    Won σ m (.response g) c (qBlock σ.s N l r out wire u v p.p q.p j.p) o True
      (qPay s α β p q j (m.factor N * divCost p.p q.p j.p)) := by
  let Vec : Hy Type := ℝ → P × C → Arr (Port I × Port I)
  let f : Hy ℝ := qPay s α β p q j (m.factor N * divCost p.p q.p j.p)
  obtain ⟨u', hdu, hu'⟩ := hu.velocity hg
  obtain ⟨v', hdv, hv'⟩ := hv.velocity hg
  let x : Family Vec := fun t k => duo wire (u t) (v t) k.1 k.2
  let dx : Family Vec := fun t k =>
    duo wire (u' t) (v t) k.1 k.2 + duo wire (u t) (v' t) k.1 k.2
  have hx : Ev (∀ i, PairMotion σ.s N σ.T (x · i) (dx · i)) :=
    filter_all _i => fun _ => duo_motion _ ¡hdu ¡hdv _ _
  have mx : ∀ t : Hy ℝ, σ.During t → ∀ k : Family (P × C), ModArr (x t k) :=
    fun _ ht _ => Light.modSum fun _ => (hu.mod ht _ _).outer (hv.mod ht _ _)
  obtain ⟨w, e, hc, h⟩ := σ.good.ticket hr (l.band p) (r.band q) (out.band j)
    σ.time hx mx m.one_le (paidAccount m c f) (by
      intro t ht vtx hw hf
      have h₀ := duoPrice ht hz hw hf hu.scored hv.scored
      have h₁ := duoPrice ht hz hw hf hu' hv.scored
      have h₂ := duoPrice ht hz hw hf hu.scored hv'
      refine ⟨(h₀.smul m.tame.1).pay ?_,
        ((h₁.pay (g := f) ?_).add (h₂.pay ?_)).congr
          (.of_forall <| funext₂ fun _ _ => (map_add vtx ..).symm)⟩
      all_goals
        refine .of_ev_eq (.of_forall ?_)
        intro
        simp only [f, qPay, RateCard.fee, vertexPay, RateCard.velocity]
        ac_rfl)
  refine correctWin (w := fun t z k => w t (z,k)) (e := fun t z k => e t (z,k))
    ha g (filter_all _i => qLive _ _ _ _ _ _ _ _ ¡σ.base ¡hu.runs ¡hv.runs _ _ _)
    ?_ h hr.up_o ho
  filter_upwards [hc, Freq.huge.one_lt] with _ hc hn z k
  simpa only [x, duo_vertex _ hn.le] using hc (z,k)

variable (ha : σ.Active m)
  {probe : Probe} (deal : QDeal m gain l r out s α β γ)
  (hg : gain = true → probe.isResponse = true)

include ha deal hg

theorem qWon (p q j o : Tone) :
    Won σ m probe c (qBlock σ.s N l r out wire u v p.p q.p j.p) o (γ.onBand o)
      (pay3 m p q j (γ.fee o)) := by
  have k := ha.win (q := probe) (o := o) (p := j)
    (filter_all _i => qLive _ _ _ _ _ _ _ _ ¡σ.base ¡hu.runs ¡hv.runs _ _ _)
    (j.one.mono fun hj _ _ => qOn _ _ _ _ _ _ _ _ _ _ _ _ hj)
    (qPrice hu hv hz l r out p q j) QScene.upper
  by_contra h
  obtain ⟨s, near⟩ := k.force h
  obtain ⟨band, price⟩ := deal s.tri near s.band.1 s.band.2 s.cuts.1 s.cuts.2.1 s.cuts.2.2
  rcases price with price | ⟨e, hp, hq, _, price⟩
  · exact h (k.trans fun _ => ⟨band, price⟩)
  · cases probe with
    | raw => cases hg e
    | response g =>
      exact h ((qGain hu hv hz ha e g (s.region hp hq) (γ.upper band)).trans
        fun _ => ⟨band, price⟩)

theorem qTally :
    Tally σ m probe out c (qLine σ.s N wire (l.trim N u) (r.trim N v)) γ := by
  intro o
  refine Won.congr ?_ (filter_all _i => fun _ ht =>
    qExpand σ.s N l r out wire u v (¡Freq.huge.one_lt).le ht ¡hu.runs ¡hv.runs)
  exact Won.sum_dyads (fun p => Won.sum_dyads fun q => Won.sum_dyads fun j =>
    qWon hu hv hz ha deal hg p q j o)

end Quadratic

/-! ## Cubic blocks -/

section

variable {P A B C D W : Type} [Fintype W]
  (s : Sys I X) (N : ℝ) (out : Cut) (wire : Wire (A × B) C D W)
  (u : Current P A I) (v : Current P B I) (w : Current P C I)

/-- C interaction on dyads. -/
def cBlock (p q r j : ℝ) : Current P D I :=
  fun t z => wire.run (fun i k => out.part N j
    (s.c N t (lpBand p (u t z i.1)) (lpBand q (v t z i.2)) (lpBand r (w t z k))))

private theorem band_cont (p : ℝ) : Continuous (lpBand (n := 3) (I := I) p) :=
  Cut.full.cont_part 1 p

theorem cLive {T : ℝ} (hs : GenBase N s)
    (hu : Runs N T u) (hv : Runs N T v) (hw : Runs N T w)
    (p q r j : ℝ) :
    Live T (cBlock s N out wire u v w p q r j) := by
  intro z k
  exact continuousOn_finsetSum _ fun _ _ =>
    (out.cont_part ..).comp_continuousOn (hs.c_on continuousOn_id
      ((band_cont p).comp_continuousOn (hu.1 _ _))
      ((band_cont q).comp_continuousOn (hv.1 _ _))
      ((band_cont r).comp_continuousOn (hw.1 _ _)))

theorem cOn (p q r j t : ℝ) (hj : 1 ≤ j) :
    On (zone j) (cBlock s N out wire u v w p q r j t) := by
  intro z k i hi
  simp only [cBlock, Wire.run, Finset.sum_apply]
  exact Finset.sum_eq_zero fun _ _ => Cut.part_zone hj out N _ i hi

theorem cExpand {T t : ℝ} (hn : 1 ≤ N) (ht : t ∈ Icc 0 T)
    (hu : Runs N T u) (hv : Runs N T v) (hw : Runs N T w) :
    (∑ p ∈ dyads N, ∑ q ∈ dyads N, ∑ r ∈ dyads N, ∑ j ∈ dyads N,
      cBlock s N out wire u v w p q r j) t =
    out.trim N (cLine s N wire u v w) t := by
  funext z k
  simp only [cBlock, Wire.run, Finset.sum_apply, swap, Cut.trim, send, push, cLine]
  simp only [← LinearMap.sum_apply, ← map_sum, out.sum hn (s.capped_c hn _ _ _ _),
    sum_dyads_lpBand hn (hu.2 t ht _ _), sum_dyads_lpBand hn (hv.2 t ht _ _),
    sum_dyads_lpBand hn (hw.2 t ht _ _)]

theorem cDead (p q r j t : ℝ) (e : out.part N j = (0 : FOp 3 I I)) :
    cBlock s N out wire u v w p q r j t = 0 := by
  funext z k
  apply Finset.sum_eq_zero
  simp [e]

theorem cWire (p q r j t : ℝ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    {Y : Type} {F : Vertex (Port I) (Port I) Y} {G : Vertex Y (Port I) (Port I)}
    (h : ∀ x y z, fire G (fire F x y) z =
      out.part N j (s.c N t (lpBand p x) (lpBand q y) (lpBand r z))) :
    joinWire wire (fun x y => fire G x y)
      (joinWire .zip (fun x y => fire F x y) (look p (u t)) (look q (v t)))
      (look r (w t)) =
    cBlock s N out wire u v w p q r j t := by
  funext z
  simp only [joinWire, Wire.zip_run, h, look, send, push,
    lpBand_spy hp, lpBand_spy hq, lpBand_spy hr, cBlock]

end

/-! ## Cubic prices -/

section Cubic

variable [Freq]

theorem cCost_mod (p q r : Tone) : cCost p.p q.p r.p ≲[poly] 1 := by
  mgrow [p.tame.1, q.tame.1, r.tame.1, p.one, q.one, r.one] unfolding [cCost]

theorem fork_scale (p q r j : Tone) : Scale (fork p.p q.p r.p j.p) :=
  (p.scale.max' q.scale).max' (r.scale.max' j.scale)

structure Meets (out : Cut) (α β γ : RateCard) (p q r j : Tone) : Prop where
  shape : p.Join q r j
  cut : out.Live j
  bands : (α.onBand p ∧ β.onBand q) ∧ γ.onBand r

variable [Engine] [Later] [Fintype I] {P A B C D W : Hy Type} {σ : Stage I X P}
  [∀ [UIdx], Fintype W]
  {m : Mode} {a : Face A} {b : Face B} {c : Face C} {d : Face D}
  {α β γ δ : RateCard} {out : Cut} {wire : Family (Wire (A × B) C D W)}
  {u : Family (Current P A I)} {v : Family (Current P B I)} {w : Family (Current P C I)}
  {s t : Seat} {y : Bool}

omit [Engine] in
theorem Meets.upper {p q r j : Tone} (h : Meets out α β γ p q r j) :
    j.Upper :=
  h.shape.upper (α.upper h.bands.1.1) (β.upper h.bands.1.2) (γ.upper h.bands.2)

variable [MaskTheory] [RawAPI] [∀ [UIdx], Nonempty P] [Light D] [Light W]
  (hu : Feed σ m false a u α) (hv : Feed σ m false b v β) (hw : Feed σ m false c w γ)
  (hy : s.Valid (!a.spatial) (!b.spatial) y) (hz : Plug t (a.mid b y) c d wire)

include hu hv hw hy hz

theorem cPrice (out : Cut) (p q r j : Tone) (τ : Hy ℝ) (ht : σ.During τ) :
    Paid m d (cBlock σ.s N out wire u v w p.p q.p r.p j.p τ)
      (Meets out α β γ p q r j) (cPay s t α β γ p q r j) := by
  by_contra h
  have cut : out.Live j := by
    by_contra k
    exact h (Paid.zero.congr ((out.dead k).mono fun e =>
      (cDead _ _ _ _ _ _ _ _ _ _ _ _ e).symm))
  have shape : p.Join q r j := by
    by_contra k
    exact h (Paid.free j.slim (j.one.mono fun hj => cOn _ _ _ _ _ _ _ _ _ _ _ _ hj)
      fun _ _ => Light.tinySum fun _ =>
        σ.good.raw.c_tiny τ (.lp p.one) (.lp q.one) (.lp r.one) (out.band j) k
          (hu.mod ht _ _) (hv.mod ht _ _) (hw.mod ht _ _))
  obtain ⟨Y, F, G, hf, hg, he⟩ :=
    σ.good.raw.split τ (.lp p.one) (.lp q.one) (.lp r.one) (out.band j).output
  have plug : Plug s a b (a.mid b y) Wire.zip :=
    ⟨.of_forall (Wire.zip_oriented ..), hy⟩
  have hp := ((hu.scored.read p ht).wire (hv.scored.read q ht)
    plug p.scale q.scale (fork_scale p q r j) hf .rfl).wire
    (hw.scored.read r ht) hz (fork_scale p q r j) r.scale j.scale hg (cCost_mod p q r)
  exact h ((hp.loc fun b => ⟨shape, cut, b⟩).congr (filter_all _i =>
    cWire _ _ _ _ _ _ _ _ _ _ _ _ ¡p.one ¡q.one ¡r.one ¡he))

variable [EnergyAPI] [OpenEnergyAPI]

theorem cTally (ha : σ.Active m) (probe : Probe)
    (deal : CDeal m out s t α β γ δ) :
    Tally σ m probe out d (cLine σ.s N wire u v w) δ := by
  intro o
  refine Won.congr ?_ (filter_all _i => fun _ ht =>
    cExpand σ.s N out wire u v w (¡Freq.huge.one_lt).le ht ¡hu.runs ¡hv.runs ¡hw.runs)
  refine Won.sum_dyads fun p => Won.sum_dyads fun q => Won.sum_dyads fun r =>
    Won.sum_dyads fun j => ?_
  have k := ha.win (q := probe) (o := o) (p := j)
    (filter_all _i => cLive _ _ _ _ _ _ _ ¡σ.base ¡hu.runs ¡hv.runs ¡hw.runs _ _ _ _)
    (j.one.mono fun hj _ _ => cOn _ _ _ _ _ _ _ _ _ _ _ _ hj)
    (cPrice hu hv hw hy hz out p q r j) Meets.upper
  exact k.trans fun ⟨h, near⟩ =>
    deal h.shape near h.bands.1.1 h.bands.1.2 h.bands.2 h.cut

end Cubic

public theorem vertexRule [Engine] [Ticket] [MaskTheory] [RawAPI] [EnergyAPI] [OpenEnergyAPI] :
    VertexRule where
  quadratic ha _ := fun deal hg => fun hu hv _ _ hz => qTally hu hv hz ha deal hg
  cubic ha _ := fun deal => fun hu hv hw _ hy _ _ hz => cTally hu hv hw hy hz ha _ deal

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Rf.Slab.vertexRule

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Slab
