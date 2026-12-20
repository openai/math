module

public import OAI.NumberTheory.BSD.C11.F.Opt.Bonus
public import OAI.NumberTheory.BSD.C11.F.Opt.Mass
public import OAI.NumberTheory.BSD.C05.Energy.Grad.Grade
public import OAI.NumberTheory.BSD.C11.F.Built.Basic
import OAI.NumberTheory.BSD.C11.F.Built.Grading
import OAI.NumberTheory.BSD.Prob.Energy.Closed
import OAI.NumberTheory.RankCircuits.Cash

set_option autoImplicit false

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness MeasureTheory Filter Topology Set

namespace OAI.NumberTheory.BSD.Degree
variable {L M : Type*} [RankLat L] [RankLat M]

def cutPrice (d e : Degree L) (s : ℝ) (k : L) :=
  e.spread (d.bonus s k).probe - s * e.d k

/-- Cut price nonnegativity for all regular charges. -/
def PaysCut (d e : Degree L) : Prop :=
  ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ {k}, d.reg k → 0 ≤ d.cutPrice e s k

/-- An everywhere regular embedded system getting all one-cut
charged calls right. -/
structure SeenAt (f : L → M) (d : Degree L) (D : Degree M) : Prop where
  embed : Embed 1 f
  easy (x) : d.reg x
  reg (x) : D.reg (f x)
  eq (x) : D.d (f x) = d.d x
  bonus_call (s k) : (D.bonus s (f k)).call = (d.bonus s k).call

variable {d e : Degree L} {D E : Degree M}

@[simp] lemma bonus_bot (d : Degree L) (s : ℝ) : d.bonus s ⊥ = d :=
  extd_ext _ _ fun x => by simp [extd_bonus]

lemma bonus_eq_tilt (d : Degree L) (s : ℝ) (k : L) :
    d.bonus s k = d.tilt (dil (max s 0) (indic k)) :=
  ext _ _ (fun _ => .rfl) (fun x hx => by
    change d.reg x at hx
    rw [d_bonus _ _ _ hx, d_tilt _ hx, pair_dil_right (le_max_right _ _),
      indic, indic, pair_ind])

lemma Finite.bonus (h : d.Finite) (s : ℝ) (k : L) : (d.bonus s k).Finite := by
  rw [bonus_eq_tilt]
  exact h.tilt _

namespace SeenAt

variable {f : L → M} (h : SeenAt f d D)
include h

lemma rank (x) : len (f x) = len x := (h.embed.len_eq x).trans (one_mul _)

lemma mass : total M = total L :=
  (congrArg HeckeWeil.AR.len h.embed.top.symm).trans (h.rank _)

lemma gradeMap : d.GradeMap D f where
  toGrade := h.embed.toGrade
  reg _ := h.reg _
  d_le _ := (h.eq _).ge
  d_top := by rw [← h.embed.top, h.eq]

lemma bonus_eq (s k x) :
    (D.bonus s (f k)).d (f x) = (d.bonus s k).d x := by
  rw [d_bonus _ _ _ (h.reg x), d_bonus _ _ _ (h.easy x), h.eq, ← h.embed.inf, h.rank]

lemma bonus_gradeMap (s k) :
    (d.bonus s k).GradeMap (D.bonus s (f k)) f where
  toGrade := h.embed.toGrade
  reg _ := h.reg _
  d_le _ := (h.bonus_eq _ _ _).ge
  d_top := by rw [← h.embed.top, h.bonus_eq]

lemma bonus_put (s k) : (D.bonus s (f k)).put = (d.bonus s k).put := by
  funext t
  rw [put_eq, put_eq, h.bonus_call, (h.bonus_gradeMap _ _).d_top, h.mass]

lemma call : D.call = d.call := by
  simpa only [bonus_zero] using h.bonus_call 0 ⊥

lemma put : D.put = d.put := by
  simpa only [bonus_zero] using h.bonus_put 0 ⊥

lemma finite (hd : d.Finite) : D.Finite :=
  (finite_iff_of_call_eq h.call h.put).mpr hd

lemma probe (hd : d.Finite) (s k) :
    (D.bonus s (f k)).probe = pushF f (d.bonus s k).probe :=
  (h.bonus_gradeMap s k).probe_eq ((h.finite hd).bonus ..)
    ((hd.bonus ..).energy_eq (h.bonus_call ..) (h.bonus_put ..)).le

lemma regular {x} (hx : d.Regular x) : D.Regular (pushF f x) := by
  constructor
  · filter_upwards with t
    rw [h.embed.toPush.cut_pushF]
    exact h.reg _
  · exact hx.int.congr (.of_forall fun _ => (h.gradeMap.layer_eq (h.eq _)).symm)

lemma cutPrice_eq (h' : SeenAt f e E) (hd : d.Finite) (s k) :
    D.cutPrice E s (f k) = d.cutPrice e s k := by
  rw [cutPrice, h.probe hd, h'.eq, h'.gradeMap.spread_eq (.of_forall fun _ => h'.eq _)]
  rfl

end SeenAt

section Pi

variable {ι : Type*} [Fintype ι] {N : ι → Type*} [∀ i, RankLat (N i)]

lemma bonus_pi (D : ∀ i, Degree (N i)) (s : ℝ) (k : LatPi N) :
    (pi D).bonus s k = pi (fun i => (D i).bonus s (k i)) := by
  refine ext _ _ (fun _ => .rfl) fun x hx => ?_
  change (pi D).reg x at hx
  rw [d_bonus _ _ _ hx, d_pi _ hx, d_pi (fun i => (D i).bonus s (k i)) hx]
  simp [fun i => d_bonus (D i) s (k i) (hx i), WProd.len_eq,
    Finset.sum_add_distrib, Finset.mul_sum]

variable {D' E' : ∀ i, Degree (N i)}

set_option backward.isDefEq.respectTransparency false in
lemma cutPrice_pi
    (hd : ∀ i, (D' i).Finite) (s : ℝ) {k : LatPi N} (hk : (pi E').reg k)
    (hr : ∀ i, (E' i).Regular ((D' i).bonus s (k i)).probe) :
    (pi D').cutPrice (pi E') s k = ∑ i, (D' i).cutPrice (E' i) s (k i) := by
  rw [cutPrice, bonus_pi, probe_pi _ (fun i => (hd i).bonus ..), spread_pi,
      d_pi _ hk, WProd.get_join, Finset.mul_sum, ← Finset.sum_sub_distrib]
  · rfl
  · rwa [WProd.get_join]

lemma PaysCut.sum_seenAt (h : (pi D').PaysCut (pi E')) {d e : ι → Degree L}
    (hd : ∀ i, (d i).Finite)
    (he : ∀ i, ∃ f, SeenAt f (d i) (D' i) ∧ SeenAt f (e i) (E' i))
    {s : ℝ} (hs : 0 ≤ s) (k : ι → L)
    (hr : ∀ i, (e i).Regular ((d i).bonus s (k i)).probe) :
    0 ≤ ∑ i, (d i).cutPrice (e i) s (k i) := by
  choose f hf hg using he
  let u : LatPi N := WProd.mk (fun i => f i (k i))
  have ht i : (E' i).Regular ((D' i).bonus s (u i)).probe := by
    change (E' i).Regular ((D' i).bonus s (f i (k i))).probe
    rw [(hf i).probe (hd i)]
    exact (hg i).regular (hr i)
  apply (h hs (k := u) (fun i => (hf i).reg _)).trans
  rw [cutPrice_pi (k := u) (fun i => (hf i).finite (hd i)) s (fun i => (hg i).reg _) ht]
  exact (Finset.sum_congr rfl fun i _ => (hf i).cutPrice_eq (hg i) (hd i) s (k i)).le

end Pi

/-! ### Response to charging -/

lemma le_pair_indic {x : F L} {t : ℝ} {k : L} (h : k ≤ cut x t) :
    t * len k ≤ pair x (indic k) := by
  have h0 : 0 ≤ pair (HeckeWeil.AR.shift x (-t)) (indic k) := by
    rw [← integral_layer_pair]
    apply integral_nonneg
    intro s
    rw [layer, indic, pair_ind, pair_ind, top_inf_eq, cut_shift]
    split
    · next hs =>
        rw [inf_eq_right.mpr (h.trans (antitone_cut x (by cash only [hs]))), sub_self]
        exact le_rfl
    · rw [sub_zero]
      exact len_nonneg _
  rw [pair_shift_left, indic, len_ind] at h0
  unfold indic
  cash only [h0]

/-- Spread's first-order lower response to a tilt at the optimizer. -/
lemma spread_add_pair_le {P Q T : F L}
    (h : d.Maximizer P) (h' : (d.tilt T).Maximizer Q) :
    d.spread P + pair P T ≤ d.spread Q + size T ^ 2 / 4 := by
  have hk := h'.supports.spread_le (h.regular.tilt T)
  rw [d.spread_tilt h.regular, pair_eq Q P] at hk
  have he := h'.spread_eq
  rw [d.spread_tilt ((d.regular_tilt).mp h'.regular)] at he
  cash only [hk, he, h.spread_eq, (abs_le.mp (abs_pair_sub_left Q P T)).2,
    sq_nonneg (dist Q P - size T / 2)]

lemma le_d_of_cut_response (hc : d.Closed) (hd : d.Finite) {k : L}
    (hr : ∀ s, 0 ≤ s → d.spread (d.bonus s k).probe ≤ d.spread d.probe + s * d.d k)
    {t : ℝ} (hk : k ≤ d.weak t) : t * len k ≤ d.d k := by
  rw [← hc.cut_probe hd] at hk
  apply (le_pair_indic hk).trans
  have h : Tendsto (fun s => d.d k + s * (size (indic k) ^ 2 / 4)) (𝓝[>] 0) (𝓝 (d.d k)) := by
    simpa only [id_eq, zero_mul, add_zero] using
      ((tendsto_id.mono_left (@nhdsWithin_le_nhds ℝ _ 0 (Ioi 0))).mul_const
        (size (indic k) ^ 2 / 4)).const_add (d.d k)
  apply ge_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  have hq := (hc.bonus s k).maximizer_probe (hd.bonus ..)
  nth_rw 1 [bonus_eq_tilt] at hq
  rw [max_eq_left hs.le] at hq
  have hb := spread_add_pair_le (hc.maximizer_probe hd) hq
  rw [pair_dil_right hs.le, size_dil hs.le] at hb
  apply le_of_mul_le_mul_left _ hs
  cash only [hb, hr s hs.le]

section Four

def pencilSquare : List (Bool × Bool) :=
  [(false,false), (false,true), (true,false), (true,true)]

/-- Price inequality on the four pencil grades, single charge size. -/
def PaysSquare (d : Bool → Degree L) : Prop :=
  ∀ ⦃s⦄, 0 ≤ s → ∀ k : Bool × Bool → L,
    0 ≤ (pencilSquare.map (fun i => (d i.1).cutPrice (d i.2) s (k i))).sum

@[simp] lemma cutPrice_bot (d e : Degree L) (s : ℝ) :
    d.cutPrice e s ⊥ = e.spread d.probe := by simp [cutPrice]

lemma layer_eq_neg_of_neg (he : ∀ x, e.d x = -d.d x) (y : F L) :
    layer e.d y = fun t => -layer d.d y t := by
  funext t
  simp only [layer, he]
  split <;> cash only

lemma spread_eq_neg_of_neg (he : ∀ x, e.d x = -d.d x) (y : F L) :
    e.spread y = -d.spread y := by
  simp only [Degree.spread, ShaFiniteness.spread, layer_eq_neg_of_neg he, integral_neg]

variable {d : Bool → Degree L}

lemma PaysSquare.response (h : PaysSquare d)
    (neg : ∀ (σ : Bool) x, (d (!σ)).d x = -(d σ).d x)
    (σ : Bool) (k : L) (s : ℝ) (hs : 0 ≤ s) :
    (d σ).spread ((d σ).bonus s k).probe ≤ (d σ).spread (d σ).probe + s * (d σ).d k := by
  suffices 0 ≤ (d σ).spread (d σ).probe + (d σ).cutPrice (d (!σ)) s k by
    rw [cutPrice, spread_eq_neg_of_neg (neg σ), neg σ] at this
    cash only [this]
  have p := h hs (fun i => if i = (σ,!σ) then k else ⊥)
  have e (y : F L) : (d true).spread y = -(d false).spread y :=
    spread_eq_neg_of_neg (neg false) y
  cases σ <;> simpa [pencilSquare, e, add_assoc, add_left_comm, add_comm] using p

lemma regular_bonus_adjacent
    (neg : ∀ (σ : Bool) x, (d (!σ)).d x = -(d σ).d x)
    (hc : ∀ σ, (d σ).Closed) (hd : ∀ σ, (d σ).Finite)
    (easy : ∀ σ x, (d σ).reg x)
    (σ τ : Bool) (s : ℝ) (k : L) :
    (d τ).Regular ((d σ).bonus s k).probe := by
  have h0 : (d σ).Regular ((d σ).bonus s k).probe := by
    have h := (((hc σ).bonus s k).maximizer_probe ((hd σ).bonus ..)).regular
    nth_rw 1 [bonus_eq_tilt] at h
    exact (regular_tilt _).mp h
  rcases show τ = σ ∨ τ = !σ from by cases σ <;> cases τ <;> simp with e|e
  · rw [e]
    exact h0
  · rw [e]
    refine ⟨.of_forall (fun _ => easy _ _), ?_⟩
    rw [layer_eq_neg_of_neg (neg σ)]
    exact h0.int.neg

end Four

lemma finite_of_tails_zero {r : ℝ} (hc : d.call r ≤ 0) (hp : d.put (-r) ≤ 0) :
    d.Finite := by
  apply finite_iff_area.mpr
  have sub : Ioi 0 ⊆ Icc 0 r ∪ Ioi r := fun t ht => by
    rcases le_or_gt t r with h | h
    · exact Or.inl ⟨le_of_lt ht, h⟩
    · exact Or.inr h
  refine IntegrableOn.mono_set (IntegrableOn.union ?_ ?_) sub
  · exact (d.continuous_call.add (d.continuous_put.comp continuous_neg)).integrableOn_Icc
  · refine (integrable_zero _ _ _).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hr : r ≤ t := le_of_lt ht
    rw [((d.antitone_call hr).trans hc).antisymm (d.call_nonneg t),
      ((d.monotone_put (neg_le_neg hr)).trans hp).antisymm (d.put_nonneg _), zero_add]
    rfl

end OAI.NumberTheory.BSD.Degree

namespace OAI.NumberTheory.BSD.C11.MassTest
open Degree

variable {L : Type*} [RankLat L] (M : MassTest L)

def relative (a c : L) [Fact (a ≤ c)] (σ : Bool) : Degree (Icc a c) :=
  (M.deg σ).interval (M.reg σ a) (M.reg σ c)

variable {a c : L} [Fact (a ≤ c)]

lemma relative_easy (σ) (x : Icc a c) : (M.relative a c σ).reg x := trivial

lemma relative_d (σ) (x : Icc a c) :
    (M.relative a c σ).d x = (M.deg σ).d x - (M.deg σ).d a :=
  d_interval _ (M.relative_easy σ x)

lemma relative_neg (σ) (x : Icc a c) :
    (M.relative a c (!σ)).d x = -(M.relative a c σ).d x := by
  simp only [relative_d, d_deg, sign_not, neg_mul, neg_sub_neg, neg_sub]

lemma relative_closed (σ) : (M.relative a c σ).Closed :=
  (M.closed σ).interval ..

variable {M} {r : ℝ}

lemma Bounded.finite (h : M.Bounded a c r) (σ) :
    (M.relative a c σ).Finite := by
  refine finite_of_tails_zero (r := r) (call_le _ fun x _ => ?_) (put_le _ fun x _ => ?_)
  · rcases x with ⟨x,hx,hx'⟩
    rw [relative_d]
    change (M.deg σ).d x - (M.deg σ).d a - r * (len x - len a) ≤ 0
    cases σ
    · rw [d_false, d_false]
      cash only [M.mono hx, len_mono hx, h.nonneg]
    · rw [d_true, d_true]
      exact sub_nonpos.mpr (h.sub _ hx hx')
  · rcases x with ⟨x,hx,hx'⟩
    rw [relative_d, relative_d, sub_sub_sub_cancel_right]
    change (M.deg σ).d x - (M.deg σ).d c +
      -r * (len c - len a - (len x - len a)) ≤ 0
    cases σ
    · rw [d_false, d_false]
      cash only [h.quo _ hx hx']
    · rw [d_true, d_true]
      cash only [M.mono hx', len_mono hx', h.nonneg]

/-- Four-grade splitting criterion. -/
theorem checked_of_paysSquare
    (h : ∀ (a c : L) [Fact (a ≤ c)] (r : ℝ), M.Bounded a c r →
      PaysSquare (M.relative a c)) :
    M.Checked := by
  intro a c r hb σ t x k hx ha hk
  let : Fact (a ≤ c) := ⟨hb.le⟩
  let x' : Icc a c := ⟨x,hx.lo,hx.hi⟩
  let k' : Icc a c := ⟨k,ha,hk.trans hx.hi⟩
  have ho : (M.relative a c σ).Opt t x' := (opt_interval ..).mpr hx
  have hle : k' ≤ x' := hk
  rw [← M.relative_d σ k']
  exact le_d_of_cut_response (M.relative_closed σ) (hb.finite σ)
    ((h a c r hb).response (M.relative_neg) σ k') (hle.trans ho.le_weak)

end OAI.NumberTheory.BSD.C11.MassTest

namespace OAI.NumberTheory.BSD.Degree

variable {L M N : Type*} [RankLat L] [RankLat M] [RankLat N]

/-- Price inequality after grading if both graded scalar energies are finite. -/
def PaysGraded (d e : Degree L) : Prop :=
  ∀ (g : Grading L) (hd : d.GradingRegular g) (he : e.GradingRegular g),
    (d.graded hd).Finite → (e.graded he).Finite →
    (d.graded hd).PaysCut (e.graded he)

lemma call_congr_ri {d : Degree L} {e : Degree M} (r : RIso L M)
    (hr : ∀ x, e.reg (r x) ↔ d.reg x) (he : ∀ x, d.reg x → e.d (r x) = d.d x) :
    e.call = d.call := by
  funext t
  apply le_antisymm
  · apply call_le
    intro y hy
    obtain ⟨x, rfl⟩ := r.toOrderIso.surjective y
    have hx := (hr x).mp hy
    rw [he x hx, r.len_eq]
    exact d.le_call hx t
  · apply call_le
    intro x hx
    have z := e.le_call ((hr x).mpr hx) t
    rwa [he x hx, r.len_eq] at z

lemma bonus_call_congr_ri {d : Degree L} {e : Degree M} (r : RIso L M)
    (hr : ∀ x, e.reg (r x) ↔ d.reg x) (he : ∀ x, d.reg x → e.d (r x) = d.d x) (s k) :
    (e.bonus s (r k)).call = (d.bonus s k).call := by
  refine call_congr_ri r hr fun x hx => ?_
  rw [d_bonus d _ _ hx, d_bonus _ _ _ ((hr x).mpr hx), he x hx, ← r.toOrderIso.map_inf, r.len_eq]

lemma SeenAt.ri {d : Degree L} {D : Degree M} {f : L → M} (h : SeenAt f d D)
    {E : Degree N} (r : RIso M N)
    (hr : ∀ x, E.reg (r x) ↔ D.reg x) (he : ∀ x, D.reg x → E.d (r x) = D.d x) :
    SeenAt (r.toOrderIso ∘ f) d E where
  embed := {
    nonneg := zero_le_one
    top := by rw [Function.comp_apply, h.embed.top, r.toOrderIso.map_top]
    mono := r.toOrderIso.monotone.comp h.embed.mono
    len_eq := fun _ => (r.len_eq _).trans (h.embed.len_eq _)
    inf := fun x y => by rw [Function.comp_apply, h.embed.inf, r.toOrderIso.map_inf]; rfl
  }
  easy := h.easy
  reg x := (hr _).mpr (h.reg x)
  eq x := (he _ (h.reg x)).trans (h.eq x)
  bonus_call s k := (bonus_call_congr_ri r hr he s _).trans (h.bonus_call s k)

private lemma SeenAt.pull {d : Degree L} {D : Degree M} {f : L → M} (h : SeenAt f d D)
    {E : Degree N} (r : RIso M N) (he : D = E.pullIso r.toOrderIso) :
    SeenAt (r.toOrderIso ∘ f) d E := by
  subst D
  exact h.ri r (fun _ => .rfl) (fun _ _ => rfl)

open C11

/-- Obtain four-grade price criterion from a common grading, specified by
the profiles of the four grades, assuming optimized call transfer from
the bounded mass system to each of them. -/
theorem PaysGraded.paysSquare
    {ι : Type*} {D : ι → Degree M} {X Y : ι} (pay : PaysGraded (D X) (D Y))
    {m : MassTest L} {a c : L} [Fact (a ≤ c)] {r : ℝ} (h : m.Bounded a c r)
    (w : Bool × Bool → Profile ι) (hb : BuiltFrom D (pencilSquare.map w))
    (hc : ∀ i, ∃ f, SeenAt f (m.relative a c i.1) ((w i).d X) ∧
      SeenAt f (m.relative a c i.2) ((w i).d Y)) :
    PaysSquare (m.relative a c) := by
  have : Nonempty ι := ⟨X⟩
  obtain ⟨g,hg,t,-,ht,hsum⟩ := hb.grading
  have he (j) : ∃ f,
      SeenAt f (m.relative a c (t j).1) ((D X).cell (hg X) j) ∧
      SeenAt f (m.relative a c (t j).2) ((D Y).cell (hg Y) j) := by
    obtain ⟨e, he⟩ := ht j
    obtain ⟨f,hx,hy⟩ := hc (t j)
    exact ⟨_,hx.pull e (he X), hy.pull e (he Y)⟩
  have p := pay g (hg X) (hg Y)
    ((finite_pi _).mpr fun j => (he j).elim fun _ h' => h'.1.finite (h.finite _))
    ((finite_pi _).mpr fun j => (he j).elim fun _ h' => h'.2.finite (h.finite _))
  intro s hs k
  rw [← hsum]
  exact p.sum_seenAt (fun _ => h.finite _) he hs _ fun _ =>
    regular_bonus_adjacent m.relative_neg m.relative_closed h.finite m.relative_easy _ _ _ _

end OAI.NumberTheory.BSD.Degree
