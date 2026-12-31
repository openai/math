module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysIgnition
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysDigits
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Tune.SysChordsPitch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.StampCalc

/-!
# Pricing activation and echo

ADS jbelt. Applying the listening formulas to probe activations at a digit.
Here we complete the ignition theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped DPrice Stamp

/-!
## Prices at activation

ADS jbelt. Consider terms charged to a probe. The price to get
is very high: through all of those waves we have to earn the
corresponding digit price.

* Use a `Log` to describe the ink as a pure probe orientation
  up to edits.
* At surviving letters, use the true nominal amplitude and (for
  the cold solve) the wavefront saving for marked letters.
* Erased letters get paid for by expensive Tanner node letters.
* Count using **excess length**, not total length.
* Wet terms can afford even diets much more expensive per letter.
-/

section
namespace Tune.Fires
open ZoomCalc Pod
open scoped ZoomCalc.Tablet

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {b : Book} {j : ℕ} {m : Ink b.Wave}

/-! ## Accounting for the probe and the edits -/

section
variable (s b j m)

/-- Notes about what happened to the probe letters.
`i` survived; `e` didn't; `t` are other letters. -/
structure Log (p : b.Probe) (u : ℤˣ) (i e t : Ink b.Wave) : Prop where
  book : b.Valid s
  layer : b.layer p = j
  ink : m = i + t
  path : b.path p u = i + e
  edits : 10*e.card ≤ b.amount t .tanNode

def Logged : Prop := ∃ p u i e t, Log s b j m p u i e t

end

variable {σ : Type} [Finite σ] {k : ℕ}

theorem logged [BookTheory] (hb : b.Valid s) (hk : k ≤ s.shelves)
    {f : Degree σ → Ink b.Wave → KC} (hf : Flash b k j f)
    {d : Degree σ} (hd : d.size ≤ k) (hm : m.card ≤ k) (nz : f d m ≠ 0) :
    Logged s b j m := by
  obtain ⟨p, hp, n⟩ := hf.layer d m hd hm nz
  obtain ⟨u,i,e,t,g,h,a⟩ := hb.decoding.read_probe ((hm.trans hk).trans (by eprice [])) n
  exact ⟨p,u,i,e,t,hb,hp,h,g,a⟩

theorem card_path (hb : b.Valid s) (p) (u : ℤˣ) :
    (b.path p u).card = s.probeLen (b.layer p) := by
  rw [Book.path, ← hb.probe_len p]
  rcases Int.units_eq_one_or u with rfl|rfl <;> simp [Word.len]

namespace Log

variable {p u i e t} (h : Log s b j m p u i e t)
include h

theorem size : s.probeLen j = i.card + e.card := by
  rw [← h.layer, ← card_path h.book p u, h.path, Multiset.card_add]

theorem ink_size : m.card = i.card + t.card := by
  rw [h.ink, Multiset.card_add]

theorem erased : 10*e.card ≤ t.card := h.edits.trans (Multiset.countP_le_card ..)

theorem lower : s.probeLen j ≤ m.card := by
  rw [h.size, h.ink_size]
  have := h.erased
  omega

theorem pure (le : m.card ≤ s.probeLen j) : m = b.path p u := by
  rw [h.path, h.ink]
  rw [h.size, h.ink_size] at le
  have := h.erased
  rw [Multiset.card_eq_zero.mp (show e.card = 0 by omega),
    Multiset.card_eq_zero.mp (show t.card = 0 by omega)]

theorem support {x} (hx : x ∈ i) : x.2 ∈ (b.probe p).support := by
  have ha : x ∈ b.path p u := h.path.symm ▸ Multiset.mem_add.mpr (.inl hx)
  have hs := Finsupp.mem_support_iff.mp (Word.mem_support_iff.mpr ⟨x.1,ha⟩)
  exact Finsupp.mem_support_iff.mpr (fun g => hs (by simp [g]))

theorem tan : ∃ x ∈ m, b.side x.2 = 1 := by
  rw [h.ink]
  by_cases hz : i = 0
  · have n := h.size
    rw [hz, Multiset.card_zero, zero_add] at n
    have pos : 0 < b.amount t .tanNode := lt_of_lt_of_le
      (Nat.mul_pos (by decide) (n ▸ s.probeLen_pos j)) h.edits
    obtain ⟨x,hx,a⟩ := Multiset.countP_pos.mp pos
    exact ⟨x,Multiset.mem_add.mpr (.inr hx), by rw [Book.side, a]; rfl⟩
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero hz
  exact ⟨x, Multiset.mem_add.mpr (.inl hx),
    by rw [Book.side, h.book.probe_support p _ (h.support hx)]; rfl⟩

theorem marks : ∃ S, Prim.Marked b m S ∧ S.card = i.card := by
  have hn : (b.path p u).Nodup := Word.clean fun a => by
    rcases Int.units_eq_one_or u with rfl|rfl <;> simpa using h.book.probe_simple p a
  rw [h.path, Multiset.nodup_add] at hn
  refine ⟨⟨i,hn.1⟩, ⟨?_, p, u, ?_⟩, rfl⟩
  · rw [h.ink]; exact fun _ hx => Multiset.mem_add.mpr (.inl hx)
  · rw [h.path]; exact fun _ hx => Multiset.mem_add.mpr (.inl hx)

end Log

/-! ## Choosing wages -/

variable {a : Album} {g : ℝ}

abbrev allowance (s : Stage) := 0.9 * s.rCost

structure Offer (a : Album) (s : Stage) (g : ℝ) (v : a.Wave → ℝ) : Prop where
  stage : s.Valid
  album : a.Valid s
  value (x) : ExactPrice (v x) (a.amp x)
  rate : ExactPrice (-g) s.scale

theorem offer (hs : s.Valid) (ha : a.Valid s) : ∃ g v, Offer a s g v := by
  obtain ⟨g, hg⟩ := between hs.scale_price hs.scale_low
  have hv (x : a.Wave) : ∃ p, ExactPrice p (a.amp x) := by
    by_cases t : a.weight x = .tanPort
    · exact between (ha.port_price x t) (ha.port_low x t)
    exact ⟨_, ha.amp_price x t⟩
  choose v h using hv
  exact ⟨-g, v, hs, ha, h, by simpa⟩

def purse (s : Stage) (b : Book) (v : b.Wave → ℝ) : Wage b where
  strike x := v x.2
  pace _ := allowance s
  reset := allowance s
  thru := allowance s
  needle := allowance s

namespace Offer
variable {v : a.Wave → ℝ} (h : Offer a s g v) {r : Row a.toBook}

include h

theorem strike_le (x : Atom a.toBook) (i) {p : ℝ}
    (hp : Price p (r.strike x i / a.amp x.2)) :
    Price (p + v x.2) (r.strike x i) := by
  have nz : (a.amp x.2 : KC) ≠ 0 := by exact_mod_cast (h.album.amp_pos _).ne'
  have := hp.mul (h.value x.2).price.ofK
  rwa [div_mul_cancel₀ _ nz] at this

theorem pays (f : Fuel a s r) : (purse s a.toBook v).Pays r where
  strike x i := by rw [add_comm]; exact h.strike_le x i (f.strike x i)
  pace x := by rw [add_zero]; exact f.pace x
  reset X _ := by rw [add_zero]; exact f.reset X
  thru := by rw [add_zero]; exact f.thru
  needle := by rw [add_zero]; exact f.needle

theorem sharp (f : Fuel a s r) : Prim.Sharp s (purse s a.toBook v) r := by
  intro x i hi
  rw [add_comm]
  exact h.strike_le x i (f.bonus x i hi)

theorem bounded : g ≤ s.fy (s.v 210) := by
  have := h.stage.scale_price.le h.rate.low
  exact (le_neg.mp this).trans (by eprice [s.weight_pos])

theorem base (x : a.Wave) :
    allowance s + (if a.weight x = .tanNode then s.tCost / 2 else 0) ≤ v x := by
  have low := (h.value x).low
  by_cases t : a.weight x = .tanPort
  · rw [t, ite_eq_right (by decide)]
    exact ((h.album.port_price x t).le low).trans' (by eprice [s.weight_pos])
  refine ((h.album.amp_price x t).price.le low).trans' ?_
  cases a.weight x <;> simp [Params.amplitude] <;> eprice [s.weight_pos]

theorem marked {p : a.Probe} {x} (hx : x ∈ (a.probe p).support) :
    s.leaf (a.layer p) - g ≤ v x := by
  have := ((h.album.probe_price p x hx).price.mul h.rate.price)
  rw [div_mul_cancel₀ _ h.stage.scale_pos.ne'] at this
  exact this.le (h.value x).low

theorem purse_sum (t : Ink a.Wave) :
    t.card * allowance s + a.amount t .tanNode * (s.tCost / 2) ≤
      (t.map (purse s a.toBook v).strike).sum := by
  induction t using Multiset.induction with
  | empty => simp [Book.amount]
  | cons x t ih =>
    unfold Book.amount at *
    rw [Multiset.countP_cons, Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    have add := add_le_add (h.base x.2) ih
    refine add.trans' ?_
    split <;> push_cast <;> exact le_of_eq (by ring)

variable {m : Ink a.Wave} {p u i e t} (l : Log s a.toBook j m p u i e t)
include l

/-- Full digit price, plus an income for the excess. The scale
cost is counted on surviving letters only. -/
theorem intake :
    s.digit j - i.card * g + (m.card - (s.probeLen j : ℝ)) * allowance s ≤
      (m.map (purse s a.toBook v).strike).sum := by
  have surviving (k : Ink a.Wave) (hk : ∀ x ∈ k, x ∈ i) :
      k.card * (s.leaf j - g) ≤ (k.map (purse s a.toBook v).strike).sum := by
    induction k using Multiset.induction with
    | empty => simp
    | cons x t ih =>
      rw [Multiset.card_cons, Nat.cast_add_one, add_comm, add_mul, one_mul,
        Multiset.map_cons, Multiset.sum_cons]
      refine add_le_add ?_ (ih (fun _ hx => hk _ (by simp [hx])))
      rw [← l.layer]
      exact h.marked (l.support (hk x (by simp)))
  rw [← s.probeLen_leaf, l.size, l.ink, Multiset.card_add, Multiset.map_add,
    Multiset.sum_add, Nat.cast_add, Nat.cast_add]
  refine (add_le_add (surviving i (fun _ => id)) (h.purse_sum t)).trans' ?_
  have q : s.leaf j - allowance s ≤ 10 * (s.tCost / 2) :=
    sub_le_iff_le_add.mpr ((s.leaf_le j).trans (by eprice [s.weight_pos]))
  have n : 10 * (e.card : ℝ) ≤ a.amount t .tanNode := by exact_mod_cast l.edits
  linarith only [mul_le_mul_of_nonneg_left q (Nat.cast_nonneg e.card),
    mul_le_mul_of_nonneg_right n (div_nonneg s.tCost_pos.le (by norm_num : (0 : ℝ) ≤ 2))]

end Offer

/-! ## Cold receipts -/

theorem token (s : Stage) (v : b.Wave → ℝ) (t : Token)
    (nw : ∀ k, t ≠ .wave k) (nv : t ≠ .venue) :
    allowance s ≤ (purse s b v).token s t := by
  cases t with
  | wave => exact (nw _ rfl).elim
  | shift =>
    change _ ≤ shiftWage s
    eprice [s.weight_pos]
  | venue => exact (nv rfl).elim
  | _ => exact le_rfl

theorem earnings (s : Stage) (v : b.Wave → ℝ) {d : Degree Empty}
    (h : Count b d m) (nv : d.grade .venue = 0) :
    (m.map (purse s b v).strike).sum + (d.size - (m.card : ℝ)) * allowance s ≤
      (purse s b v).sum s d m := by
  induction d, m, h using Count.induction with
  | zero => simp [Wage.sum_zero]
  | token d m _ t ht ih =>
    rw [Degree.grade_add, Degree.grade_ofToken, Pi.add_apply, Nat.add_eq_zero_iff] at nv
    have ne : t ≠ .venue := by rintro rfl; simpa using nv.2
    rw [Wage.sum_add_token, MI.size_add]
    simp only [Degree.ofToken, MI.size_basis, Nat.cast_add_one]
    linarith only [ih nv.1, token s v t ht ne]
  | stamp _ _ _ k => exact k.elim
  | strike d m _ x ih =>
    rw [Degree.grade_add, Pi.add_apply, Nat.add_eq_zero_iff] at nv
    rw [Wage.sum_add, Wage.sum_strike, MI.size_add, Multiset.card_add, Multiset.map_add,
      Multiset.sum_add]
    simp only [Multiset.card_singleton, Multiset.map_singleton, Multiset.sum_singleton,
      toll, Degree.ofToken, MI.size_basis, Nat.cast_add_one]
    linarith only [ih nv.1]

abbrev coldProfit (s : Stage) (j n : ℕ) :=
  s.digit j - Pod.overhead s + (n : ℝ) * (0.7 * s.rCost)

theorem cold_cell
    {π : Prism s a.toBook} {r} (fuel : Fuel a s r) (long : Prim.Long π r)
    {v} (h : Offer a s g v) {m} (l : Logged s a.toBook j m)
    {d u w} (fr : Fruit s r w d m u) (hd : d.size ≤ s.shelves)
    {x} (hx : x.Allowed s) :
    Price (coldProfit s j (d.size - s.probeLen j)) ((π.brew r).read d m u x) := by
  obtain ⟨_,_,i,e,t,l⟩ := l
  obtain ⟨S, marks, card⟩ := l.marks
  refine (long _ (h.pays fuel) (h.sharp fuel) g h.rate d m u x hd hx S marks).mono ?_
  rw [card, coldProfit, Nat.cast_sub (l.lower.trans fr.count.card_le)]
  have size : (d.size - (i.card : ℝ)) ≤ 2 * (d.size - (s.probeLen j : ℝ)) := by
    have q : 2 * s.probeLen j ≤ d.size + i.card := by
      have := fr.count.card_le
      rw [l.ink_size] at this
      rw [l.size]
      have := l.erased
      omega
    have q' : 2 * (s.probeLen j : ℝ) ≤ d.size + (i.card : ℝ) := by exact_mod_cast q
    linarith only [q']
  have n : 0 ≤ d.size - (s.probeLen j : ℝ) :=
    sub_nonneg.mpr (Nat.cast_le.mpr (l.lower.trans fr.count.card_le))
  have slack : 0.7 * s.rCost ≤ allowance s - 2 * Pod.overhead s := by eprice [s.weight_pos]
  linarith only [h.intake l, mul_le_mul_of_nonneg_left slack n,
    mul_le_mul_of_nonneg_left size (show 0 ≤ Pod.overhead s by eprice [s.weight_pos]),
    earnings s v fr.count (fr.venue (Degree.dry_empty d))]

/-! ## Counting by edits -/

theorem count [GenericTheory] [BookTheory] (hb : b.Valid s)
    (j k d : ℕ) :
    let n := d - s.probeLen j
    ∃ U : Set (Ink b.Wave), (∀ m ∈ U, m.card ≤ k) ∧
      (∀ m, m.card ≤ k → m.card ≤ d → Logged s b j m → m ∈ U) ∧
      ∃ c, TabBound U c ∧ Price (-s.volume - (4 * s.volume) * n) c := by
  intro n
  classical
  let I := {m : Ink b.Wave // m.card ≤ 2*n}
  let D := (b.Probe × ℤˣ) × I × I
  let q (x : D) := b.path x.1.1 x.1.2 - x.2.1.val + x.2.2.val
  let f x := if (q x).card ≤ k then q x else 0
  have ql : Lifts q :=
    ((LiftsOn.id.fst.post hb.decoding.lifts_path).ms_sub LiftsOn.id.snd.fst.val).ms_add
      LiftsOn.id.snd.snd.val
  have fl : Lifts f :=
    (ql.ms_card.standard (· ≤ k)).if_then_else ql (.const 0)
  refine ⟨Set.range f, ?_, ?_, _, (TabBound.exact D).of_surj
    (fl.subtype_mk (fun _ => Set.mem_range_self _)) (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩), ?_⟩
  · rintro _ ⟨x, rfl⟩
    dsimp only [f]
    split
    · assumption
    · simp
  · rintro m km dm ⟨p,u,i,e,t,l⟩
    have := l.erased
    have := l.size
    have := l.ink_size
    let x : D := ((p,u), ⟨e,by omega⟩, ⟨t,by omega⟩)

    have e' : q x = m := by
      dsimp only [q,x]
      rw [l.path, add_tsub_cancel_right, ← l.ink]
    exact ⟨x, by dsimp only [f]; rw [e', ite_eq_left km]⟩
  · have pi : Price (-((2*n : ℕ) * s.volume)) (tabCard I) := by
      have := Ink.price_mass (n := 2*n) (by eprice [s.weight_pos]) hb.wave_card
      rwa [Ink.countZ_mass] at this
    have u : Price 0 (tabCard ℤˣ) := by rw [tabCard_fintype]; exact .natCast _
    rw [tabCard_prod, tabCard_prod, tabCard_prod]
    exact ((hb.probe_card.mul u).mul (pi.mul pi)).mono (by push_cast; exact le_of_eq (by ring))

section
variable [GenericTheory] [BookTheory] [ColdTheory] [PrimTheory]
variable {π : Prism s a.toBook} {r : Row a.toBook} {w : ℝ}
variable (ha : a.Valid s) (tan : a.TannerWF s)
variable (pv : π.Valid) (hr : r.Valid s w) (fuel : Fuel a s r) (hk : k ≤ s.shelves)
variable {f : Degree Empty → Ink a.Wave → KC} (hf : Flash a.toBook k j f)
include ha tan pv hr fuel hk hf

private theorem price
    {q : ℝ}
    (earns : ∀ d, d.size ≤ k → ∀ m, m.card ≤ d.size → s.probeLen j ≤ m.card →
      f d m ≠ 0 →
      let n := d.size - s.probeLen j
      q ≤ -s.volume - (4 * s.volume) * n + coldProfit s j n) :
    Bill.At s q ((π.brew r).tally k f) := by
  intro u x hx
  obtain ⟨g,v,h⟩ := offer pv.stage ha
  have t := pv.ticket hr hk
  refine Price.sum fun d hd => ?_
  have dk := MI.mem_cap.mp hd
  let F m := f d m * (π.brew r).read d m (u - a.cue m) x
  let n := d.size - s.probeLen j
  let cost := -s.volume - (4 * s.volume) * n
  obtain ⟨U,sub,cover,c,hc,pc⟩ := count ha.toValid j k d.size
  have term (m) (km : m.card ≤ k) (ne : F m ≠ 0) :
      m ∈ U ∧ Price (q - cost) (F m) := by
    obtain ⟨fn,gn⟩ := mul_ne_zero_iff.mp ne
    have fr := (t.harvest d dk).support _ _ _ hx gn
    have l := logged pv.book hk hf dk km fn
    have fee := cold_cell fuel (PrimTheory.long pv tan hr) h l fr (dk.trans hk) hx
    refine ⟨cover m km fr.count.card_le l, ((hf.price _ _ dk km).mul fee).mono ?_⟩
    rw [zero_add, sub_le_iff_le_add']
    obtain ⟨_,_,_,_,_,L⟩ := l
    exact earns d dk m fr.count.card_le L.lower fn
  have hs : U ⊆ (Ink.countZ a.Wave k).set := fun _ => sub _
  refine (Ink.counts_countZ.price_restrict hs
    ((t.cellwise hf.cellwise u hx d dk).mono hs)
    (fun m km hu => not_not.mp fun ne => hu (term m km ne).1)
    hc pc (q := q - cost) ?_).mono ?_
  · intro m hm
    change Price _ (F m)
    by_cases g : F m = 0
    · rw [g]; exact .zero
    exact (term m (sub _ hm) g).2
  · dsimp only [cost,n]
    exact le_of_eq (by ring)

theorem cold : ColdPrice s a.toBook (π.brew r) k j f := by
  have pos : 0 ≤ 0.7 * s.rCost - (4 * s.volume) := by eprice [s.weight_pos]
  constructor
  · apply price ha tan pv hr fuel hk hf
    intro _ _ _ _ _ _ n
    have v : -s.fy (s.v 218) ≤ -s.volume - Pod.overhead s := by eprice [s.weight_pos]
    unfold coldProfit
    linarith only [v, mul_nonneg pos (Nat.cast_nonneg n)]
  · intro extra
    apply price ha tan pv hr fuel hk hf
    intro d dk m le lo ne n
    have dn : (1 : ℝ) ≤ n := by
      exact_mod_cast show 1 ≤ n by
        by_contra! small
        exact ne (extra _ _ dk (le.trans dk) (by omega) (by omega))
    have v : 0.3 * s.rCost ≤
        -s.volume - Pod.overhead s + (0.7 * s.rCost - (4 * s.volume)) := by
      eprice [s.weight_pos]
    unfold coldProfit
    linarith only [v, mul_le_mul_of_nonneg_left dn pos]
  · intro i x na
    by_contra nz
    have t := pv.ticket hr hk
    obtain ⟨d,dk,m,ne,gn,fr⟩ := t.nonzero (p := .pay x) trivial nz
    obtain ⟨_,_,_,_,_,l⟩ := logged pv.book hk hf dk (fr.count.card_le.trans dk) ne
    obtain ⟨e,hp⟩ := fr.private_side (Degree.dry_empty _)
    obtain ⟨y,hy,sy⟩ := l.tan
    have hx := ((t.harvest d dk).pay _ _ _ gn).1
    exact na ((hp.atom x hx).trans ((hp.atom y hy).symm.trans sy))

end

/-! ## Wet earnings -/

abbrev grant (s : Stage) := 0.8 * s.goal / 10 ^ 14

open Classical in
def bonus (s : Stage) {ρ : Type} (d : Degree ρ) : ℝ :=
  if d.Dry then 0 else grant s

variable {c : Chamber}

theorem hot (money : Funds s c) (v : b.Wave → ℝ)
    {d : Degree (Stamp c)} (h : Count b d m) :
    (m.map (purse s b v).strike).sum - m.card * hotFee s + bonus s d ≤
      (purse s b v).net s c d m := by
  have e (d : Degree (Stamp c)) (t : Token) :
      bonus s (d + Degree.ofToken t) = bonus s d := by
    have : Degree.Dry (Degree.ofToken t : Degree (Stamp c)) :=
      fun _ => MI.basis_ne (by simp)
    have hg : (d + Degree.ofToken t).Dry ↔ d.Dry :=
      Degree.dry_add_iff.trans (and_iff_left this)
    unfold bonus
    classical
    exact if_congr hg rfl rfl
  induction d, m, h using Count.induction with
  | zero =>
    have : Degree.Dry (0 : Degree (Stamp c)) := fun _ => rfl
    simp [Wage.net_zero, bonus, this]
  | token d m _ t ht ih =>
    rw [Wage.net_add_token, e]
    refine ih.trans (le_add_of_nonneg_right (sub_nonneg.mpr ?_))
    rw [Wage.bill]
    split
    · subst t
      change _ ≤ 0 + _
      rw [zero_add]
      exact le_trans (by eprice [s.weight_pos]) money.hot
    · rw [add_zero]
      exact le_trans (by eprice [s.weight_pos]) (token s v t ht ‹_›)

  | stamp d m _ x ih =>
    have pos : 0 ≤ grant s := by eprice [s.weight_pos]
    have lo : 0 ≤ bonus s d := by unfold bonus; split <;> [exact le_rfl; exact pos]
    have hi : bonus s (d + Degree.ofStamp x) ≤ grant s := by
      unfold bonus; split <;> [exact pos; exact le_rfl]
    rw [Wage.net_add_stamp]
    exact add_le_add ((le_add_of_nonneg_right lo).trans ih)
      (hi.trans (le_sub_iff_add_le.mpr (le_trans (by eprice [s.weight_pos]) (money.stamp x))))
  | strike d m _ x ih =>
    rw [Wage.net_add, Wage.net_strike, toll, e, Multiset.card_add, Multiset.map_add,
      Multiset.sum_add]
    rw [Multiset.card_singleton, Multiset.map_singleton, Multiset.sum_singleton, Nat.cast_add_one]
    linarith only [ih]

/-- Even the whole probe can pay per letter from the wet bonus. -/
theorem grant_pays (hj : j ≤ s.finale) :
    s.fy (s.v 231.51) + s.probeLen j * (2 * hotFee s + s.volume) ≤ grant s := by
  have r : 2 * hotFee s + s.volume ≤ (1 / 10 ^ 18) * s.leaf j := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (s.leaf_lo j).le (by norm_num))
    eprice [s.weight_pos]
  have d := s.le_finale_iff.mp hj
  calc
    _ ≤ s.fy (s.v 231.51) + s.probeLen j * ((1 / 10 ^ 18) * s.leaf j) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left r (by positivity))
    _ ≤ s.fy (s.v 231.51) + (1 / 10 ^ 18) * (500 * s.goal) := by
        linarith only [d, s.probeLen_leaf j]
    _ ≤ _ := by eprice [s.weight_pos]

theorem Offer.fee (money : Funds s c) (hj : j ≤ s.finale)
    {v} (h : Offer a s g v)
    {m} (logged : Logged s a.toBook j m)
    {d : Degree (Stamp c)} (hc : Count a.toBook d m) (wet : ¬d.Dry) :
    s.digit j + s.fy (s.v 231.51) + m.card * s.volume ≤
      (purse s a.toBook v).net s c d m := by
  obtain ⟨_,_,i,e,t,l⟩ := logged
  have n : 0 ≤ m.card - (s.probeLen j : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr l.lower)
  have dfee : i.card * g ≤ s.probeLen j * hotFee s :=
    (mul_le_mul_of_nonneg_left h.bounded (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by rw [l.size]; exact_mod_cast Nat.le_add_right ..)
        (by eprice [s.weight_pos]))
  have rate : hotFee s + s.volume ≤ allowance s := by eprice [s.weight_pos]
  refine le_trans ?_ (hot money v hc)
  rw [bonus, ite_eq_right wet]
  linarith only [mul_le_mul_of_nonneg_left rate n, dfee, grant_pays hj, h.intake l]

theorem warm [PodTheory] [GenericTheory] [BookTheory]
    (hs : s.Valid) (ha : a.Valid s)
    {R : Drive s a.toBook} {w} (h : R.Warm c w)
    (fuel : Fuel a s R.row)
    (hj : j ≤ s.finale) {f : Degree (Stamp c) → Ink a.Wave → KC}
    (hf : Flash a.toBook (cap c) j f)
    (zero : ∀ d m, d.size ≤ cap c → m.card ≤ cap c → d.Dry → f d m = 0) :
    Bill.At s (s.digit j + s.fy (s.v 231.51)) ((R.tree c).tally (cap c) f) := by
  intro i x hx
  have t : (R.tree c).Ticket s R.row w (cap c) :=
    ⟨hs,ha.toValid,fun _ hd => h.warrant.harvest hd⟩
  obtain ⟨g,v,o⟩ := offer hs ha
  apply t.price hf.cellwise i hx
  intro d hd m ne _ fr
  have hm := fr.count.card_le.trans hd
  have l := logged t.book h.funds.cap_hi hf hd hm ne
  have tr := h.warrant.tree_paid (o.pays fuel) d m hd
  have cst := tr.read (i - a.cue m) x hx
  have wet : ¬d.Dry := fun e => ne (zero d m hd hm e)
  exact ((hf.price _ _ hd hm).mul cst).mono (by rw [zero_add]; exact o.fee h.funds hj l fr.count wet)

end Tune.Fires
end

/-!
## Pure activations

At pure wave order a charged term in an activation comes
exactly from the ink of an oriented probe. The bill therefore
has a formula over probes. We will apply this under tests.
-/

section
namespace Tune
open ZoomCalc Soft Pod Fires
open scoped ZoomCalc.Tablet ComplexConjugate

variable [Zoom]

abbrev Orient (b : Book) := b.Probe × ℤˣ
abbrev route (b : Book) := Function.uncurry b.path

/-- Product of amplitudes on a probe. -/
def payload (b : Book) (A : b.Wave → K) (p : b.Probe) :=
  ((b.probe p).ink.map (fun a => A a.2)).prod

/-- Orientation phase factor. -/
def chirp (b : Book) (d : b.Probe → Fin 4) (o : Orient b) : KC :=
  if o.2 = 1 then KC.I ^ (d o.1).val else conj (KC.I ^ (d o.1).val)

/-- Activation coefficient at one beat. -/
def flash (b : Book) (A : b.Wave → K) (j : ℕ) (d : b.Probe → Fin 4)
    (i : Beat) (o : Orient b) : KC :=
  if b.layer o.1 = j ∧ b.cue (route b o) = i then
    chirp b d o * payload b A o.1
  else 0

theorem route_one (b : Book) (p) : route b (p,1) = (b.probe p).ink :=
  show b.path p 1 = _ by simp [Book.path]

theorem route_neg (b : Book) (p) : route b (p,-1) = (b.probe p).ink.flip :=
  show b.path p (-1) = _ by simp [Book.path]

theorem payload_eq (b : Book) (A : b.Wave → K) (o : Orient b) :
    ((route b o).map (fun x => (A x.2 : KC))).prod = (payload b A o.1 : KC) := by
  rcases o with ⟨p,u⟩
  unfold payload
  change _ = algebraMap K KC _
  rw [map_multiset_prod, Multiset.map_map]
  rcases Int.units_eq_one_or u with rfl|rfl
  · rw [route_one]; rfl
  · rw [route_neg, Ink.flip, Multiset.map_map]; rfl

variable [Request] [Design] [Forecast]

variable {b : Book} {s : Stage}

theorem card_route (hb : b.Valid s) (o : Orient b) :
    (route b o).card ≤ s.m.v 241 := by
  rw [route,Function.uncurry,card_path hb]
  exact s.probeLen_hi (hb.need o.1).1

theorem shelves_route (hb : b.Valid s) (o : Orient b) :
    (route b o).card ≤ s.shelves :=
  (card_route hb o).trans (by eprice [])

theorem lifts_payload (hb : b.Valid s) {A} (ha : Lifts A) :
    Lifts (payload b A) :=
  hb.lifts_probe.word_ink.ms_prod (LiftsOn.id.snd.snd.post ha)

theorem lifts_flash [BookTheory] (hb : b.Valid s) (hs : s.Valid)
    {A d} (ha : Lifts A) (hd : Lifts d) (j) (i) :
    Lifts (flash b A j d i) := by
  have a := hb.lifts_cue hs
  have p : Lifts (route b) := hb.decoding.lifts_path
  have v : Lifts (fun o : Orient b => KC.I ^ (d o.1).val) :=
    (LiftsOn.id.fst.post hd).standard (fun z => KC.I ^ z.val)
  have x : Lifts (chirp b d) := (LiftsOn.id.snd.eq (.const 1)).if_then_else v v.conj
  have l := lifts_payload hb ha
  exact (((LiftsOn.id.fst.post hb.lifts_layer).eq (.const _)).and
    ((p.post a).eq (.const _))).if_then_else (x.mul (LiftsOn.id.fst.post l).ofK) (.const 0)

abbrev glow (π : Prism s b) (o : Orient b) (x : Path b) : KC :=
  (π.brew (sandbox b)).read (waves b (route b o)) (route b o) 0 x

structure Beacon (π : Prism s b) (A : b.Wave → K) (j : ℕ)
    (d : b.Probe → Fin 4) (P : Bill b) : Prop where
  scene : π.Valid
  lifts (i) : Lifts (flash b A j d i)
  smooth : Bill.Smooth s P
  expand (i x) : x.Allowed s →
    P i x = ∫ᶻ o, flash b A j d i o * glow π o x ∂tabZ _
  price : Bill.At s (s.digit j - s.fy (s.v 218)) P

section
variable [BookTheory] [ColdTheory] [GenericTheory]

theorem beacon [PrimTheory] {S : Seats} {G : Rest}
    (ha : S.toAlbum.Valid s) (hv : (S.scene s G).Valid) (wf : S.TannerWF s)
    {A j d P} (la : Lifts A) (ld : Lifts d) (pulse : Pulse S s G A j d P) :
    Beacon (S.scene s G) A j d P := by
  obtain ⟨r,w,hr,fuel,str,k,big,small,f,rfl,hf,size,cell⟩ := pulse
  have t := hv.ticket hr small
  refine ⟨hv,lifts_flash hv.book hv.stage la ld j,t.smooth hf.cellwise,?_,
    (cold ha wf hv hr fuel small hf).price⟩
  intro i x hx
  let B := S.toBook
  let π := S.scene s G
  have path : Lifts (route B) := hv.book.decoding.lifts_path
  have wv : Lifts (waves (σ := Empty) B) := lifts_waves hv.book.lifts_weight

  have inj : Function.Injective (route B) := fun _ _ e =>
    Prod.ext (hv.book.decoding.path_inj e).1 (hv.book.decoding.path_inj e).2
  have len (o) : (route B o).card ≤ k := (card_route hv.book o).trans big
  have wz (o) : (waves (σ := Empty) B (route B o)).size ≤ k :=
    (waves_size ..).trans_le (len o)
  have support e (he : e.size ≤ k) m (hm : m.card ≤ k)
      (ne : f e m * (π.brew r).read e m (i - B.cue m) x ≠ 0) :
      ∃ o, B.layer o.1 = j ∧ waves B (route B o) = e ∧ route B o = m := by
    obtain ⟨fn,gn⟩ := mul_ne_zero_iff.mp ne
    obtain ⟨p,u,_,_,_,l⟩ := logged hv.book small hf he hm fn
    have ct := ((t.harvest e he).support _ _ _ hx gn).count
    have z := size e m he hm fn
    have eq := le_antisymm ct.card_le (z.trans_le l.lower)
    have path' : route B (p,u) = m := (l.pure (eq.trans z).le).symm
    exact ⟨(p,u),l.layer,path'.symm ▸ (ct.eq_waves eq).symm,path'⟩
  refine (settle_rows counts_tabZ (t.cellwise hf.cellwise i hx)
    (path.post wv) (fun o _ => wz o) path (fun o _ => len o)
    (fun _ _ _ _ g => inj (congrArg Prod.snd g)) ?_).trans ?_
  · intro e he m hm ne
    obtain ⟨o,_,q⟩ := support e he m hm ne
    exact ⟨o, Set.mem_univ _, q⟩
  · refine integralZ_congr fun o _ => ?_
    unfold flash
    by_cases layer : B.layer o.1 = j
    · have sz := (len o).trans small
      have dc a u (na : r.strike a u ≠ 0) : u = 0 :=
        not_not.mp fun n => na ((str a u).trans (ite_eq_right n))
      have cq : f (waves B (route B o)) (route B o) = chirp B d o := cell _ _ layer
      rw [(hv.pure_strikes hr dc sz _).read _ hx, cq]
      simp only [str, ↓reduceIte]
      rw [payload_eq B A o, ← mul_assoc]
      by_cases cue : S.cue (route B o) = i
      · rw [ite_eq_left ⟨layer,cue⟩, cue, sub_self]
      · rw [ite_eq_right (fun g => cue g.2),zero_mul]
        refine mul_eq_zero_of_right _ (not_not.mp fun nz => cue (sub_eq_zero.mp ?_).symm)
        exact ((hv.standard_harvest sz).support _ _ _ hx nz).dc
          (Degree.dry_empty _) (sandbox_dc ..)
    · rw [ite_eq_right (fun g => layer g.1), zero_mul]
      by_contra nz
      obtain ⟨o',l,_,e⟩ := support _ (wz o) _ (len o) nz
      exact layer (inj e ▸ l)

end

namespace Beacon
variable {π : Prism s b} {A j d P} (h : Beacon π A j d P)
include h

theorem band : Bill.Band s (s.width (j+1)) P := by
  intro i x hx nz
  by_contra na
  refine nz ((h.expand i x hx).trans ((integralZ_congr
    (fun o _ => mul_eq_zero_of_left ?_ _)).trans (integralZ_zero _)))
  unfold flash
  apply ite_eq_right
  rintro ⟨layer, rfl⟩
  rcases o with ⟨p,u⟩
  subst j
  have hb := h.scene.book
  have g := (hb.need p).allows
  apply na
  rcases Int.units_eq_one_or u with rfl|rfl
  · rw [route_one, hb.cue_probe h.scene.stage]; exact g
  · rw [route_neg, hb.cue_flip h.scene.stage, hb.cue_probe h.scene.stage]; exact g.neg

def wave (_ : Beacon π A j d P) (i : Beat) (o : Orient b) : Ribbon :=
  flash b A j d i o • π.splash (route b o)

def fee (_ : Beacon π A j d P) (i : Beat) (o : Orient b) : Atom b → KC :=
  flash b A j d i o • π.payment (route b o)

theorem jump (i) : P.jump i = (fun a => ∫ᶻ o, h.wave i o a ∂tabZ _) :=
  funext fun a => h.expand i (.jump a) trivial

theorem pay (i) : P.pay i = (fun a => ∫ᶻ o, h.fee i o a ∂tabZ _) :=
  funext fun a => h.expand i (.pay a) trivial

variable [ColdTheory]

theorem splash_pad (o) : Pad s.bandN (π.splash (route b o)) :=
  h.scene.splash_pad (shelves_route h.scene.book _)

theorem pad (i o) : Pad s.bandN (h.wave i o) := (h.splash_pad o).smul _

variable [BookTheory]

theorem rows_wave (i) : Rows (h.wave i) Set.univ :=
  (LiftsOn.id.fst.post (h.lifts i)).mul (h.scene.liftsOn_standard_jump
    h.scene.book.decoding.lifts_path (fun _ _ => shelves_route h.scene.book _))

theorem rows_fee (i) : Rows (h.fee i) Set.univ :=
  (LiftsOn.id.fst.post (h.lifts i)).mul (h.scene.liftsOn_payment
    h.scene.book.decoding.lifts_path (fun _ _ => shelves_route h.scene.book _))

def toll (h : Beacon π A j d P) (i : Beat) (v : Ribbon) (o : Orient b) :=
  b.tested s π.G i (h.wave i o) (h.fee i o) v

variable [RoundKit] [GenericTheory]

omit [BookTheory] in
theorem toll_eq (i) {v} (hv : Padded v) (o) :
    h.toll i v o = flash b A j d i o * π.tested (route b o) v := by
  rw [toll,wave,fee,b.tested_smul s π.G i _ (h.splash_pad o).padded hv]
  rw [Prism.Valid.tested_eq]
  unfold flash
  split
  · rename_i g; rw [g.2]
  · rw [zero_mul,zero_mul]

variable [ModeTheory] [Test]

theorem tested {i v} (hv : Padded v) (tv : i.1 = 0 → TestIn s 0 v) :
    b.tested s π.G i (P.jump i) (P.pay i) v = ∫ᶻ o, h.toll i v o ∂tabZ _ := by
  rw [h.jump,h.pay]
  exact (Book.rules h.scene.stage h.scene.book).tested_integral h.scene.pilot
    (h.rows_wave i) (h.rows_fee i) (fun _ _ => h.pad _ _) hv tv

theorem lifts_toll [IntegrationTheory] {i v}
    (hv : Padded v) (tv : i.1 = 0 → TestIn s 0 v) :
    Lifts (h.toll i v) :=
  (Book.rules h.scene.stage h.scene.book).liftsOn_tested h.scene.pilot (.const _)
    (h.rows_wave i) (h.rows_fee i) (LiftsOn.id.snd.post hv.lifts)
    (fun _ _ => h.pad _ _) (fun _ _ => hv) (fun _ _ => tv)

end Beacon

end Tune
end

/-!
## Actual versus nominal signal

Project the unit-fee calculation onto the Tanner detector.
The power term has the small ringing error; the phase
term is exact. The payload (product of actual amplitudes)
can also be replaced with the nominal payload.
-/

section
namespace Tune

open ZoomCalc Soft Pod
open scoped ZoomCalc.Tablet ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {a : Album}

omit [Request] [Design] [Forecast] in
theorem probe_leg {b : Book} {p} {x} (hx : x ∈ (b.probe p).ink) :
    x.2 ∈ (b.probe p).support := by
  apply Finsupp.mem_support_iff.mpr
  have h := Word.mem_ink.mp (show (x.1,x.2) ∈ (b.probe p).ink from hx)
  intro n; simp [n] at h

theorem Polar.payload (ha : a.Valid s) {A} (h : Polar a s A) (p) :
    ∃ r : K, Price 0 r ∧ Price (0.09 * s.pole .tanPort) (r - 1) ∧
      payload a.toBook A p = r * a.nominal (a.probe p) := by
  unfold Tune.payload Album.nominal
  suffices ∀ m : Ink a.Wave, (∀ x ∈ m, a.team x.2 = .tanner) →
      ∃ r : K, Price 0 r ∧ Price (0.09 * s.pole .tanPort) (r - 1) ∧
        (m.map (fun i => A i.2)).prod = r * (m.map (fun i => a.amp i.2)).prod by
    apply this
    intro x hx
    rw [Book.team, ha.probe_support p _ (probe_leg hx)]; rfl
  intro m
  induction m using Multiset.induction with
  | empty =>
    intro _
    exact ⟨1,.one,by rw [sub_self]; exact .zero, by simp⟩
  | cons i m ih =>
    intro g
    obtain ⟨r,h₀,h₁,e⟩ := ih (fun x hx => g x (Multiset.mem_cons_of_mem hx))
    let z := A i.2 / a.amp i.2
    have z₁ := h.tanner _ (g i (Multiset.mem_cons_self ..))
    refine ⟨z*r, by simpa only [add_zero] using (h.price i.2).price.mul h₀, ?_, ?_⟩
    · rw [show z*r-1 = (z-1)*r+(r-1) by ring]
      exact Price.add (by simpa only [add_zero] using z₁.mul h₀) h₁
    · simp only [Multiset.map_cons,Multiset.prod_cons,e]
      rw [show A i.2 = z * a.amp i.2 from Polar.eq ha i.2]
      ring

variable (S : Seats) (s : Stage) (G : Rest) (k : S.Net)
variable (g : S.Wave → S.Wave → K) (A : S.Wave → K)

def hum (p : S.Probe) (v : Ribbon) : KC :=
  (∑ i ∈ (S.probe p).support, ringing S s G g A (S.tone p) v i) / 2 +
    Det.Tanner.phase S.toAlbum k (S.instrument s G) p v

def solo (p : S.Probe) (v : Ribbon) : KC :=
  let M := S.instrument s G
  if (S.tone p).1 = 0 then M.tP p v - M.jP p * hum S s G k g A p v
  else M.tP p v

abbrev signal := Det.Tanner.signal S.toAlbum k s G (S.instrument s G)

variable {S s G k g A}

namespace Venue

variable [Det.Temper] [Casting]
variable (h : Venue S s G k g)
include h

variable (ha : Polar S.toAlbum s A)

include ha in
theorem charge (p) :
    Price (s.digit (S.layer p) - s.ny (s.v 230.20))
      (payload S.toBook A p • (S.instrument s G).jP p) := by
  obtain ⟨r,r₀,_,e⟩ := ha.payload h.stock.valid p
  rw [e,mul_smul]
  simpa only [zero_add] using r₀.smul (h.fees.probe p)

variable [GenericTheory] [Test] [ColdTheory] [BookTheory] [ModeTheory] [RoundKit]
variable {v : Ribbon}

include ha in
theorem price_hum (p) (hv : Det.Eligible s 0 v) (sz : Det.Sized s G 0 v) :
    Price (-s.ny (s.v 230.477)) (hum S s G k g A p v) := by
  apply Price.add
  · have low : Low 0 (2 : KC) := by dprice []
    simpa only [sub_zero] using (Price.sum (fun i hi =>
      h.price_ringing ha hv sz i (h.book.probe_support p i hi) (S.tone p))).div low
  · have ln : Lifts (k.link p) := (LiftsOn.pair (.const p) .id).post h.net.lifts_link
    exact (price_tabInt h.book.lock_card (ln.smul (h.lifts_pitch hv))
      (fun l => (h.net.price_coeff p _).smul (h.price_pitch hv sz l))).mono
      (by stamp_price s.weight_pos)

include ha

theorem solo_fee (p) (hv : Panel s G (S.tone p) v) :
    Price (s.digit (S.layer p) - s.ny (s.v 230.479))
      (S.nominal (S.probe p) • solo S s G k g A p v) := by
  have e : Price (s.digit (S.layer p) - s.ny (s.v 230.479))
      (S.nominal (S.probe p) • (S.instrument s G).tP p v) :=
    (h.fees.probe_test p v hv.eligible hv.sized).mono (by stamp_price s.weight_pos)
  simp only [solo]
  split
  · rename_i l
    have he := (Det.ear_zero_iff _).mpr l
    have fee := h.price_hum ha p (he ▸ hv.eligible) (he ▸ hv.sized)
    rw [smul_sub, ← smul_mul_assoc]
    exact e.sub (((h.fees.probe p).mul fee).mono (by stamp_price s.weight_pos))
  exact e

theorem solo_error (p) (hv : Panel s G (S.tone p) v) :
    Price (s.digit (S.layer p) + s.ny (s.v 230.49)) (
      payload S.toBook A p • solo S s G k g A p v -
      S.nominal (S.probe p) • signal S s G k p v) := by
  rw [← sub_add_sub_cancel _ (S.nominal (S.probe p) • solo S s G k g A p v)]
  apply Price.add
  · obtain ⟨r,_,r₁,e⟩ := ha.payload h.stock.valid p
    rw [e,mul_smul,show ∀ x : KC, r • x - x = (r-1) • x by simp [sub_smul]]
    exact (r₁.smul (h.solo_fee ha p hv)).mono (by
      simp [Params.pole]; stamp_price s.weight_pos)
  · rw [← smul_sub]
    simp only [solo,signal,Det.Tanner.signal]
    split
    · rename_i l
      have he := (Det.ear_zero_iff _).mpr l
      have fee := h.echo_power ha (he ▸ hv.eligible) (he ▸ hv.sized)
        p (S.instrument s G) rfl
      rw [show ∀ x y z : KC, x-y-(x-z) = -(y-z) by intros; ring]
      rw [← mul_sub,hum, add_comm (_/_),add_sub_add_left_eq_sub, smul_neg,
        ← smul_mul_assoc]
      exact ((h.fees.probe p).mul fee).neg.mono (by stamp_price s.weight_pos)
    · rw [sub_self, smul_zero]; exact .zero

end Venue

end Tune
end

/-!
## Probe earnings

For a pure activation at one layer, the tested reading less
the levy is exactly a signal formula (with actual amplitudes
and actual power response). We prove this first for one
probe, then give liftability and aggregation.
-/

section
namespace Tune

open ZoomCalc Soft Pod
open scoped ZoomCalc.Tablet ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast] [Det.Temper] [Casting]

structure Concert (S : Seats) (s : Stage) (G : Rest) (k : S.Net)
    (g : S.Wave → S.Wave → K) (A : S.Wave → K) (j : ℕ)
    (d : S.Probe → Fin 4) (P : Bill S.toBook) : Prop extends Venue S s G k g where
  polar : Polar S.toAlbum s A
  lifts_d : Lifts d
  beacon : Beacon (S.scene s G) A j d P

namespace Concert

variable {S : Seats} {s : Stage} {G : Rest} {k : S.Net}
variable {g : S.Wave → S.Wave → K} {A : S.Wave → K} {j : ℕ}
variable {d : S.Probe → Fin 4} {P : Bill S.toBook}
variable (h : Concert S s G k g A j d P)
include h

theorem short_probe (p) : (S.probe p).ink.card ≤ s.shelves := by
  rw [← route_one S.toBook p]
  exact shelves_route h.book _

/-- The fee for the negative orientation follows by flipping. -/
theorem flash_flip (u p) :
    flash S.toBook A j d u (p,-1) = conj (flash S.toBook A j d (-u) (p,1)) := by
  simp only [flash, route_neg, route_one, h.book.cue_flip h.stage, neg_eq_iff_eq_neg]
  split <;> simp [chirp]

variable [ColdTheory]

theorem fee_flip (u p x) :
    h.beacon.fee u (p,-1) x = conj (h.beacon.fee (-u) (p,1) (-x.1,x.2)) := by
  simp only [Beacon.fee, Pi.smul_apply, smul_eq_mul, h.flash_flip, route_one,route_neg,map_mul]
  rw [h.beacon.scene.payment_flip (h.short_probe p)]

open Classical in
theorem fee_pos [PrimTheory] (u p x) :
    h.beacon.fee u (p,1) x = if x ∈ (S.probe p).ink then
      flash S.toBook A j d u (p,1) * (S.instrument s G).jP p else 0 := by
  simp only [Beacon.fee, route_one,Pi.smul_apply,smul_eq_mul]
  split
  · rename_i hx
    rw [((PrimTheory.responses h.beacon.scene).probe h.benefits.noSlow p).1 x hx]
    rfl
  · rename_i hx
    exact mul_eq_zero_of_right _ (not_not.mp fun nx =>
      hx ((h.beacon.scene.standard_harvest (h.short_probe p)).pay _ _ _ nx).1)

def tax (_ : Concert S s G k g A j d P)
    (u : Beat) (v : Ribbon) (z : Atom S.toBook → KC) :=
  if u.1 = 0 then Levy.bill k (ringing S s G g A u v) (pitch S s G v) z else 0

def earn (h : Concert S s G k g A j d P)
    (u : Beat) (v : Ribbon) (o) :=
  h.beacon.toll u v o - h.tax u v (h.beacon.fee u o)

variable [GenericTheory] [RoundKit] {v : Ribbon}

theorem earn_pos [PrimTheory] (hv : Padded v) (u p) :
    h.earn u v (p,1) = if S.layer p = j ∧ S.tone p = u then
      KC.I ^ (d p).val * (payload S.toBook A p • solo S s G k g A p v)
    else 0 := by
  rw [earn,h.beacon.toll_eq _ hv,tax,route_one]
  change _ * (S.instrument s G).tP p v - _ = _
  have e := Levy.on_probe k (ringing S s G g A u v) (pitch S s G v)
    p (h.book.probe_simple p) (h.fee_pos u p)
  rw [e]
  simp only [flash,route_one,h.book.cue_probe h.stage,chirp,↓reduceIte]
  split
  · rename_i y
    rw [← y.2]
    simp only [solo,KC.smul_def]
    split
    · rw [mul_assoc _ ((S.instrument s G).jP p), ← mul_sub, mul_assoc]
      simp only [hum,Det.Tanner.phase,pitch,KC.smul_def]
    · rw [sub_zero,mul_assoc]
  · simp

variable [Test] [ModeTheory] [BookTheory]

theorem earn_neg {u : Beat} (hu : u.Up) (hv : Panel s G u v) (p) :
    h.earn u v (p,-1) = if u = 0 then conj (h.earn u v (p,1)) else 0 := by
  have pad := hv.eligible.pad.padded
  rw [earn,h.beacon.toll_eq _ pad,tax]
  by_cases z : u = 0
  · subst u
    have rv := hv.reality rfl
    have el := Det.ear_zero ▸ hv.eligible
    have s0 : (0 : Beat).1 = 0 := rfl
    rw [ite_eq_left rfl,ite_eq_left s0,earn,h.beacon.toll_eq _ pad,tax,ite_eq_left s0,
      h.flash_flip,neg_zero,map_sub,map_mul,route_one,route_neg]
    have g := h.beacon.scene.tested_flip (h.short_probe p) pad (fun _ => Prim.testIn el)
    rw [rv] at g
    rw [g, Levy.flip (p := h.beacon.fee 0 (p,1)) (h.real el A rv 0) (h.imag el rv)
      (fun x => by rw [h.fee_flip,neg_zero])]
  · have no : S.tone p ≠ -u := fun e =>
      z (hu.eq_zero (e ▸ (h.book.need p).2.1))
    have off : flash S.toBook A j d u (p,-1) = 0 := by
      rw [h.flash_flip]
      rw [flash,route_one,h.book.cue_probe h.stage,ite_eq_right (fun b => no b.2),map_zero]
    simp [Beacon.fee,off,z,Levy.zero]

variable {u : Beat}

omit [GenericTheory] [RoundKit] [Test] [ModeTheory] in
theorem lifts_fee : Lifts (Function.uncurry (h.beacon.fee u)) :=
  (h.beacon.rows_fee u).mono (fun _ _ => ⟨Set.mem_univ _, Set.mem_univ _⟩)

theorem lifts_earn [IntegrationTheory] (hv : Panel s G u v) : Lifts (h.earn u v) := by
  have el (e : u.1 = 0) : Det.Eligible s 0 v := (Det.ear_zero_iff _).mpr e ▸ hv.eligible
  refine (h.beacon.lifts_toll hv.eligible.pad.padded (fun e => Prim.testIn (el e))).sub ?_
  by_cases e : u.1 = 0
  · simp only [tax,ite_eq_left e]
    exact Levy.lifts h.toVenue.valid.lifts_dual (h.lifts_ringing h.polar (el e) u)
      (h.lifts_pitch (el e)) h.lifts_fee
  · simp only [tax,ite_eq_right e]
    exact .const _

theorem sum_earn (hv : Panel s G u v) :
    S.tested s G u (P.jump u) (P.pay u) v - h.tax u v (P.pay u) =
      ∫ᶻ o, h.earn u v o ∂tabZ _ := by
  have el (e : u.1 = 0) : Det.Eligible s 0 v := (Det.ear_zero_iff _).mpr e ▸ hv.eligible
  simp only [earn,integralZ_sub]
  congr 1
  · exact h.beacon.tested hv.eligible.pad.padded (fun e => Prim.testIn (el e))

  · rw [h.beacon.pay]
    by_cases e : u.1 = 0
    · simp only [tax,ite_eq_left e]
      exact Levy.integrate h.toVenue.valid.lifts_dual (h.lifts_ringing h.polar (el e) u)
        (h.lifts_pitch (el e)) h.lifts_fee
    · simp only [tax,ite_eq_right e,integralZ_zero]

theorem return_fee [IntegrationTheory] [PrimTheory]
    (hu : u.Up) (hv : Panel s G u v) :
    Price (s.digit j + s.ny (s.v 230.481))
      (S.tested s G u (P.jump u) (P.pay u) v - h.tax u v (P.pay u) -
        S.payoff s G k j d u v) := by
  have earn := h.lifts_earn hv
  rw [h.sum_earn hv, tabInt_prod earn]
  have pair p : (∫ᶻ b, h.earn u v (p,b) ∂tabZ ℤˣ) =
      h.earn u v (p,1) + if u = 0 then conj (h.earn u v (p,1)) else 0 := by
    rw [tabInt_finset {1,-1}]
    · simp [h.earn_neg hu hv]
    · intro b g; exact (g (by simpa using Int.units_eq_one_or b)).elim
  simp only [pair, integralZ_add]
  let f : S.Probe → KC := fun p => if S.layer p = j ∧ S.tone p = u then
    KC.I ^ (d p).val * (S.nominal (S.probe p) • signal S s G k p v) else 0
  have lf : Lifts f := by
    have x := h.benefits.lifts_signal rfl h.chair h.toVenue.valid hv.eligible
    apply ((h.book.lifts_layer.eq (.const j)).and (h.book.lifts_tone.eq (.const u))).split
    · exact (((h.lifts_d.standard (fun d => KC.I ^ d.val)).restrict _).mul
        (((lifts_payload h.book h.stock.valid.lifts_amp).restrict _).smul
          (x.mono (fun _ t => t.2.2)))).congr (fun _ t => (ite_eq_left t.2).symm)
    · exact (LiftsOn.const 0).congr (fun _ t => (ite_eq_right t.2).symm)

  let z := integralZ (tabZ S.Probe) f
  have err : Price (s.digit j + s.ny (s.v 230.481))
      ((∫ᶻ p, h.earn u v (p,1) ∂tabZ _) - z) := by
    unfold z
    rw [← integralZ_sub]
    refine (price_tabInt (q := s.digit j + s.ny (s.v 230.49))
      h.book.probe_card (((LiftsOn.pair .id (.const 1)).post earn).sub lf) ?_).mono
        (by stamp_price s.weight_pos)
    intro p
    rw [h.earn_pos hv.eligible.pad.padded]
    unfold f
    split
    · rename_i hp
      rw [← mul_sub, ← hp.1]
      simpa using (Price.I.pow (d p).val).mul (h.solo_error h.polar p (hp.2 ▸ hv))
    · rw [sub_self]; exact .zero
  change Price _ (_ - if u = 0 then 2 * (z.re : KC) else z)
  by_cases e : u = 0
  · simp only [ite_eq_left e]
    rw [← conj_integralZ, show 2 * (z.re : KC) = z + conj z by
      rw [two_mul]; apply KC.ext <;> simp]
    rw [add_sub_add_comm, ← map_sub]
    exact err.add err.conj
  · simpa only [ite_eq_right e,integralZ_zero,add_zero]

end Concert

end Tune
end

/-!
## Pricing the chorus

Verify the ball hypotheses on the equations needed in the
correction argument. This completes the echo argument.
-/

section
namespace Tune
open ZoomCalc Soft Pod
open scoped ZoomCalc.Tablet

variable [Zoom] [Request] [Design] [Forecast] [Det.Temper] [Casting]
variable {S : Seats} {s : Stage} {G : Rest} {k : S.Net}
variable {g : S.Wave → S.Wave → K}

namespace Concert

variable {A : S.Wave → K} {j : ℕ} {d : S.Probe → Fin 4} {P : Bill S.toBook}
variable (h : Concert S s G k g A j d P)
include h

variable [PrimTheory] [ColdTheory]

theorem fee_zero (u x) (hx : S.weight x.2 ≠ .tanPort) :
    P.pay u x = 0 := by
  have plus u p (e : ℤˣ) : h.beacon.fee u (p,1) (e,x.2) = 0 := by
    rw [h.fee_pos,ite_eq_right]
    exact fun n => hx (h.book.probe_support p _ (probe_leg (x := (e,x.2)) n))
  rw [h.beacon.pay]
  refine (integralZ_congr ?_).trans (integralZ_zero _)
  rintro ⟨p,e⟩ _
  rcases Int.units_eq_one_or e with rfl|rfl
  · exact plus u p x.1
  · dsimp only; rw [h.fee_flip,plus,map_zero]

variable [GenericTheory] [BookTheory]

theorem price_pay (u x) :
    Price (s.digit j - s.ny (s.v 230.40)) (P.pay u x) := by
  have plus u p x : Price (s.digit j - s.ny (s.v 230.20)) (h.beacon.fee u (p,1) x) := by
    rw [h.fee_pos]
    split
    · simp only [flash,chirp,↓reduceIte]
      split
      · rename_i t
        rw [mul_assoc,← KC.smul_def,← t.1]
        simpa using (Price.I.pow (d p).val).mul (h.charge h.polar p)
      · rw [zero_mul]; exact .zero
    · exact .zero
  have card : Price (-s.volume) (tabCard (Orient S.toBook)) := by
    rw [tabCard_prod, tabCard_fintype (A := ℤˣ)]
    simpa only [add_zero] using h.book.probe_card.mul (Price.natCast _)
  rw [h.beacon.pay]
  refine (price_tabInt (q := s.digit j - s.ny (s.v 230.20)) card
    ((LiftsOn.pair .id (.const x)).post h.lifts_fee) ?_).mono (by stamp_price s.weight_pos)
  rintro ⟨p,e⟩
  rcases Int.units_eq_one_or e with rfl|rfl
  · exact plus u p x
  · dsimp only [Function.uncurry]
    rw [h.fee_flip]
    exact (plus ..).conj

omit [PrimTheory] [ColdTheory] [BookTheory] in
theorem small (u i) :
    Price ((s.digit j + s.ny (s.v 230.482)) + yCost s (.W i)) ((rows s k A P).vel u i) := by
  rw [Halves.vel,rows,row]
  split
  · exact .zero
  · exact (price_tabInt h.book.wave_card
      (((LiftsOn.pair (.const i) .id).post h.net.lifts_N).smul
        ((LiftsOn.pair (.const u) .id).post
          (h.beacon.smooth.lifts_wws k.N h.net.lifts_N (rot_N h.net))))
      (fun l => (h.net.price_N i l).smul (h.beacon.price _ (.ww _) (rot_N h.net _)))).mono (by
        simp only [yCost, Params.reward, Params.pole, ↓reduceIte]
        split <;> stamp_price s.weight_pos)

theorem ball : BallY s (s.digit j - s.ny (s.v 230.47)) (rows s k A P) := by
  have two : Low 0 (2 : KC) := by dprice []
  intro u c
  cases c with
  | E i =>
    rw [rows,row]
    by_cases hi : S.weight i = .tanPort
    · rw [← KC.ofK_pow]
      exact (((h.price_pay u (1,i)).add (h.price_pay u (-1,i))).div
          (two.mul (h.polar.port_low h.stock.valid i hi).ofK)).mono (by
        rw [yCost, Book.side, hi]
        change _ + -(2 * s.tCost) ≤ _
        stamp_price s.weight_pos)
    · have off (e) : P u (.pay (e,i)) = 0 := h.fee_zero _ _ hi
      simp [off]
  | W i => exact (h.small u i).mono (by stamp_price s.weight_pos)
  | L l =>
    have lift e : Lifts (fun i => P.pay u (e,i)) :=
      (LiftsOn.pair (.const u) (.pair (.const e) .id)).post h.beacon.smooth.lifts_pay
    exact (price_tabInt h.book.wave_card
      (((LiftsOn.pair (.const (.inl l)) .id).post h.toVenue.valid.lifts_dual).smul
        (((lift 1).sub (lift (-1))).div (.const 2) (fun _ _ => two.ne_zero)))
      (fun i => (h.toVenue.valid.price_dual _ i).smul
        (((h.price_pay u (1,i)).sub (h.price_pay u (-1,i))).div two))).mono (by
          rw [yCost]; stamp_price s.weight_pos)
  | Z a =>
    rw [rows,row]
    split
    · exact .zero
    · exact (h.beacon.price u (.jump a) trivial).mono (by rw [yCost]; stamp_price s.weight_pos)

end Concert

variable [GenericTheory] [IntegrationTheory] [RoundKit] [Test] [ModeTheory]
variable [BookTheory] [ColdTheory] [PrimTheory]

theorem Venue.echo (h : Venue S s G k g) : Echo S s G k := by
  intro A pol j d P _ ld pulse real R y ball
  have c : Concert S s G k g A j d P :=
    ⟨h, pol, ld, beacon h.stock.valid h.benefits.valid h.stock.tannerWF pol.lifts ld pulse⟩
  have ok := rows_valid h.net h.valid.toFrameOK pol.lifts pol.ne
    c.beacon.smooth real c.beacon.band
  obtain ⟨x,vx,bx,zero,talk⟩ := h.correct y ball ok c.ball c.small
  refine ⟨x,vx,bx, ?_, ?_⟩
  · rw [zero]
    exact fun _ _ => .zero
  intro u v hu hv
  have ret := c.return_fee hu hv
  by_cases fast : u.1 = 0
  · have e := (Det.ear_zero_iff _).mpr fast
    rw [Concert.tax,ite_eq_left fast, ← h.levy (e ▸ hv.eligible)] at ret
    have audition := talk (h.mic pol (e ▸ hv.eligible) (e ▸ hv.sized)) u
    rw [add_sub_assoc]
    convert audition.add ret using 1
    rw [D,Inverse.listen]
    abel
  · have f i : x u (.E i) = 0 := vx.fast_E u i fast
    have l a : x u (.L a) = 0 := vx.fast_L u a fast
    rw [Concert.tax, ite_eq_right fast, sub_zero] at ret
    simpa [D, f, l, integralZ_zero]

end Tune
end

section

open ZoomCalc Soft Pod J.Tune

theorem makeIgnitionTheory
    [Request] [Design] [Forecast] [Det.Temper] [Casting]
    [GenericTheory] [IntegrationTheory] [RoundKit] [Test] [ModeTheory]
    [BookTheory] [ColdTheory] [PrimTheory] [PodTheory]
    [BrokerTheory] [MintTheory] : IgnitionTheory where
  ignition ready hs calm := by
    have a := ready.stock hs calm
    have b := ready.benefit hs calm
    refine ⟨fun hr fuel cap _ => Fires.cold a.valid a.tannerWF b.valid hr fuel cap,
      fun hw fuel hj hf => Fires.warm hs a.valid hw fuel hj hf, ?_⟩
    intro k chair valid
    have laws := a.valid.toValid.laws hs
    obtain ⟨g,hg⟩ := valid.inverse _ a.mass
    intro _
    exact Venue.echo
      ⟨⟨a.valid.toValid,laws.net valid.toFrameOK,a.mass,hg⟩,
        hs, calm, chair, ready, a, b, valid⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.makeIgnitionTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
