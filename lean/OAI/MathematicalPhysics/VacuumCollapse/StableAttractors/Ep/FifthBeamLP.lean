module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOK
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamRow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BP.FifthBeamPriceBare -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamRowAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamRun

-- internal

/-!
# The price theorem (Beam.5)

Applies to every new slot: link, printing or free.
Apply the bare and relay bounds together, on a monochromatic
signal, to bound the discrepancy between bare and relay operations.

Proof by price-witness method.
A witness for a launch into an output socket (at a gate)
must use the inputs of at least one row. With leaf-price feasibility
this suffices for the coarse price, and the loss paid on the disk
is easily absorbed because we're only adding up to four prices.
Finer statements:
* Modulo bare operations there must be an **extra** witness leaf;
otherwise the projection/word forces a unique bare row and exact
frequencies throughout. Thus the error pays an extra leaf price.
* At a relay, if we replace the signal by the correct single-tone
input and leave other slots alone, the error needs an extra leaf
**from the signal slot itself**. We also compare to raw solution
here, using agreement of actual and comparison inputs at other slots.
* We pass the resulting statements through outgoing legs. The leg
approximation needs two leaves to err.

See `lp` below. We also include a printing consequence of the
same price-witness method.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
noncomputable section

open Fifth
open Far (Row)
variable [Epoch]

@[expose] public section

def legGain (g : ℋ Gate) (ep : ℋ ℤ) (i : ℋ Addr) : ℝ :=
  Cell.duration (Cell.flight (g.port i) ep)

/-- LP constraint at output slot i. m is the target cost at receipt,
A are (variable) input costs. -/
structure Feasible (g : ℋ Gate) (ep : ℋ ℤ) (i : ℋ Addr)
    (A : ℋ (Addr → ℝ)) (m : ℝ) : Prop where
  slot : Ev (i ∈ g.outs)
  finite (j : ℋ Addr) (_ : Ev (j ∈ g.ins)) : ordinary.Dom (A j) 1
  floor (j : ℋ Addr) (_ : Ev (j ∈ g.ins)) : 2000 ≤ stdPart (A j)
  target : 2000 ≤ m
  rows (r : ℋ Row) (_ : Ev (g.HasRow r ∧ r.out = i)) :
    m + legGain g ep i ≤ stdPart (∑ j, A (r.leaf j))

def PricedIn (g : ℋ Gate) (A : ℋ (Addr → ℝ)) (e : ℝ) (u : ℋ Feed) : Prop :=
  ∀ j : ℋ Addr, Ev (j ∈ g.ins) → Safe (e-a) (stdPart (A j)) (u j)

/-- Price bounds at launch and receipt. Includes launch of *comparison*
(same prices), to invoke the leg disk estimates. -/
structure LP (g : ℋ Gate) (ep : ℋ ℤ) (i : ℋ Addr)
    (A : ℋ (Addr → ℝ)) (m e : ℝ) (f : ℋ LF) (u : ℋ Feed) : Prop where
  launch_safe : Safe (e-a) (m + legGain g ep i - 200) (launch f g ep u i)
  cmp_safe : Safe (e-a) (m + legGain g ep i - 200)
    ((Cell.flight (g.port i) ep).useCmp f u i)
  step_safe : Safe (e-a) (m - 500) (step f g ep u i)
  launch_bare {n : ℋ ℤ} (_ : Tone n)
      {b : ℝ} (_ : ∀ j : ℋ Addr, Ev (j ∈ g.ins) → b ≤ stdPart (A j)) :
    K.Pays (m + legGain g ep i - 500 + b)
      (launch f g ep u i n -
        ∑ k ∈ g.recipe.keys.filter (fun k => (g.recipe.row k).out = i),
          rowOp f g ep (g.recipe.row k) n ((g.recipe.row k).read n u))
  step_bare {n : ℋ ℤ} (_ : Tone n)
      {b : ℝ} (_ : ∀ j : ℋ Addr, Ev (j ∈ g.ins) → b ≤ stdPart (A j)) :
    K.Pays (m - 500 + min m b)
      (step f g ep u i n -
        ∑ k ∈ g.recipe.keys.filter (fun k => (g.recipe.row k).out = i),
          rowStep f g ep (g.recipe.row k) n ((g.recipe.row k).read n u))
  launch_relay {n : ℋ ℤ} (_ : Tone n)
      {r : ℋ Row} {j : ℋ Addr} (_ : Ev (g.IsRelay r j ∧ r.out = i)) :
    K.Pays (m + legGain g ep i - 500 + stdPart (A j))
      (launch f g ep u i n - relayOp f g ep r j n u (r.read n u j))
  step_relay {n : ℋ ℤ} (_ : Tone n)
      {r : ℋ Row} {j : ℋ Addr} (_ : Ev (g.IsRelay r j ∧ r.out = i)) :
    K.Pays (m - 500 + min m (stdPart (A j)))
      (step f g ep u i n - relayStep f g ep r j n u (r.read n u j))

end

-- begin internal

namespace BP
open scoped Price
open Cell Far Scale

/-! ## If a leaf witness is too cheap -/

section Finite

open Finset

def keys (g : Gate) (i : Addr) : Finset Addr :=
  g.recipe.keys.filter (fun k => (g.recipe.row k).out = i)

/-- A list matching `n` at the new slot, targeting price `t` plus bonus `b`.
The price conditions are internal weakenings of the LP constraints;
`spent` will come from witness cheapness. -/
structure Cheap (g : Gate) (i : Addr) (A : Addr → ℝ) (t : ℝ) (n : ℤ) (b : ℝ)
    {l : ℕ} (w : Fin l → Spot) : Prop where
  slot : i ∈ g.outs
  floor : ∀ j ∈ g.ins, 20 ≤ A j
  ask : ∀ r : Row, g.HasRow r → r.out = i → t-1 ≤ ∑ j, A (r.leaf j)
  ne : n ≠ 0
  mem (j) : (w j).1 ∈ g.ins
  aim : g.recipe.proj (letters w) = g.recipe.proj (single i n)
  spent : ∑ j, (A (w j).1 - 20) ≤ t - 200 + b

namespace Cheap

variable [Cur] {g : Gate} {i : Addr} {A : Addr → ℝ} {t : ℝ} {n : ℤ} {b : ℝ}
    {l : ℕ} {w : Fin l → Spot} {r : Row}

/-- Once all slots of a row must occur, paying for one leaf for each already
forces positive bonus `b`. Moreover that's all you get at the expensive slots:
any leaf at price ≥ b−1 must be among the selected ones, hence alone on its slot. -/
lemma select (h : Cheap g i A t n b w) (hg : AtGate g)
    (hr : g.HasRow r) (ho : r.out = i)
    (hall : r.inputs ⊆ (letters w).support) :
    0 < b ∧ ∀ j, b-1 ≤ A (w j).1 →
      (w j).1 ∈ r.inputs ∧ letters w (w j).1 = (w j).2 := by
  have wf := hg.row hr
  have hit j := occ_nonempty (Finsupp.mem_support_iff.mp (hall (r.leaf_mem j)))
  choose f hf using hit
  simp only [mem_occ] at hf
  have inj : Function.Injective f := fun j j' hj => wf.inj (by rw [← hf, ← hf, hj])
  have low : t - 81 ≤ ∑ j ∈ univ.image f, (A (w j).1 - 20) := by
    rw [sum_image inj.injOn]
    simp only [hf, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs : (r.n : ℝ) ≤ 4 := by exact_mod_cast wf.le_four
    linarith only [hs, h.ask r hr ho]
  have high (s : Finset (Fin l)) : ∑ j ∈ s, (A (w j).1 - 20) ≤ t - 200 + b :=
    le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun j _ _ => sub_nonneg.mpr (h.floor _ (h.mem j)))) h.spent
  have picked (j) (ha : b-1 ≤ A (w j).1) : j ∈ univ.image f := by
    by_contra hn
    have hh := high (insert j (univ.image f))
    rw [sum_insert hn] at hh
    linarith only [low, ha, hh]
  refine ⟨by linarith only [low, high (univ.image f)], ?_⟩
  intro j ha
  obtain ⟨k, _, rfl⟩ := mem_image.mp (picked j ha)
  refine ⟨by rw [hf]; exact r.leaf_mem k, ?_⟩
  rw [letters_at, sum_eq_single_of_mem (f k) (mem_occ.mpr rfl)]
  intro j hj hne
  have he := mem_occ.mp hj
  obtain ⟨k', _, rfl⟩ := mem_image.mp (picked j (he.symm ▸ ha))
  rw [hf, hf] at he
  exact (hne (congrArg _ (wf.inj he))).elim

-- Charge requires all slots of some row.

lemma paid (h : Cheap g i A t n b w) (hg : AtGate g) :
    0 < b ∧ ∃ k ∈ keys g i,
      (g.recipe.row k).inputs ⊆ (letters w).support ∧
      ∀ j, b-1 ≤ A (w j).1 →
        (w j).1 ∈ (g.recipe.row k).inputs ∧ letters w (w j).1 = (w j).2 := by
  obtain ⟨k, hk, ho, hall⟩ :=
    hg.wf.requires_row (letters_support h.mem) h.slot h.ne h.aim
  obtain ⟨hb, hs⟩ := h.select hg ⟨k, hk, rfl⟩ ho hall
  exact ⟨hb, k, mem_filter.mpr ⟨hk, ho⟩, hall, hs⟩

-- If all prices are high, the witness fits exactly one row mask.

lemma split (h : Cheap g i A t n b w) (hg : AtGate g)
    (ha : ∀ j ∈ g.ins, b-1 ≤ A j) :
    ∃! k, k ∈ keys g i ∧ ∀ j, w j ∈ (Mask.row (g.recipe.row k) n).spots := by
  obtain ⟨_, k, hk, hall, hs⟩ := h.paid hg
  obtain ⟨hr, ho⟩ := mem_filter.mp hk
  have hw (j) := hs j (ha _ (h.mem j))
  have he : letters w = n • (g.recipe.row k).leaves :=
    hg.wf.aim_row hr (letters_support fun j => (hw j).1) (ho.symm ▸ h.aim)
  simp only [Mask.spots, Mask.passive, Mask.row, Set.mem_union, Set.mem_ofPred,
    notMem_empty, or_false]
  refine ⟨k, ⟨hk, fun j => ⟨(hw j).1, ?_⟩⟩, ?_⟩
  · rw [← (hw j).2, he, row_tone]
  · rintro k' ⟨hk', hs'⟩
    refine (hg.wf.row_unique hg.uniform hr (mem_filter.mp hk').1 ?_).symm
    exact hall.trans (letters_support fun j => (hs' j).1)

-- For a relay, if the signal price is high, the witness fits its mask.

lemma relay (h : Cheap g i A t n b w) (hg : AtGate g) {j}
    (hr : g.IsRelay r j) (ho : r.out = i) (ha : b-1 ≤ A j) :
    ∀ d, w d ∈ (Mask.relay g r j n).spots := by
  have he : letters w = n • r.leaves := hg.relay_aim hr (letters_support h.mem) (ho.symm ▸ h.aim)
  obtain ⟨_, _, _, _, hs⟩ := h.paid hg
  intro d
  by_cases hd : (w d).1 = j
  · refine Or.inl ⟨mem_singleton.mpr hd, ?_⟩
    rw [← (hs d (hd.symm ▸ ha)).2, he, row_tone]
    rfl
  · exact Or.inr (mem_erase.mpr ⟨hd, h.mem d⟩)

end Cheap
end Finite

/-! ## Applying the witness method at a cut -/

def Gap (b : ℝ) (x y : ℋ Profile) : Prop := K.Pays b (x - y)

section
omit [Epoch]

variable {x y z : ℋ Profile} {b : ℝ}

lemma Gap.trans (h : Gap b x y) (h' : Gap b y z) : Gap b x z := by
  simpa [Gap] using Pays.add h h'

lemma Gap.close (h : K.Similar x y) : Gap b x y := h.vanish.pays _

lemma Gap.after (h : Gap b x y) (h' : K.Similar y z) : Gap b x z :=
  h.trans (.close h')

lemma Gap.mono {b' : ℝ} (h : Gap b x y) (he : b' ≤ b) : Gap b' x y :=
  Pays.mono h he

end

variable [BeamOK]

section
variable {c : ℋ Cell} {x : ℋ Pair} {e b : ℝ} {f : ℋ LF} {i : ℋ Addr}

lemma report_test (hc : Ev c.Ok) (hf : BeamLF e f)
    (hi : Ev (i ∈ c.slots)) (n : ℋ ℤ) (y : ℋ (X 3)) :
    Test c c.inputs e (p c) (c.note i n) (fun x => report c f i n x y) := by
  simpa only [report, cut_apply] using (Obs.slot (n := n) hi (Ev.all rfl) y).solve hc hf .act

lemma savings (hc : Ev c.Ok) (hf : BeamLF e f)
    (hi : Ev (i ∈ c.slots)) (n : ℋ ℤ) (hx : Disk c e x) (S : ℋ (Set Spot))
    {v : ℋ Profile} (he : K.Similar (report c f i n (keep x S)) v)
    (kill : ∀ {l : ℕ} {w : ℋ (Fin l → Spot)}, Bill c (c.note i n) x b w → Ev (∀ j, w j ∈ S)) :
    Gap b (report c f i n x) v :=
  Gap.after (fun y => (report_test hc hf hi n y).strip hx S kill) he

lemma savings_many (hc : Ev c.Ok) (hf : BeamLF e f)
    (hi : Ev (i ∈ c.slots)) (n : ℋ ℤ) (hx : Disk c e x)
    {s : ℋ (Finset Addr)} (hs : K.Bd 0 (s.card : ℋ ℝ)) (S : ℋ (Addr → Set Spot))
    {v : ℋ (Addr → Profile)}
    (he : ∀ k : ℋ Addr, Ev (k ∈ s) → K.Similar (report c f i n (keep x (S k))) (v k))
    (kill : ∀ {l : ℕ} {w : ℋ (Fin l → Spot)}, Bill c (c.note i n) x b w →
      Ev (∃! k, k ∈ s ∧ ∀ j, w j ∈ S k)) :
    Gap b (report c f i n x) (∑ k ∈ s, v k) := by
  refine Gap.after ?_ (Similar.hsum (u := fun k => report c f i n (keep x (S k))) hs.modt he)
  intro y; simp only [Pi.sub_apply, Finset.sum_apply]
  exact (report_test hc hf hi n y).split hx hs S kill

end

/-! ## Leg: carrying one slot -/

/-- Disk hypotheses for approximating by `pass`. -/
structure One (c : ℋ Cell) (f : ℋ LF) (e : ℝ) (i : ℋ Addr) (x : ℋ Pair) (m : ℝ) : Prop where
  ok : Ev c.Ok
  low : BeamLF e f
  mem : Ev (i ∈ c.inputs)
  target : 2000 ≤ m
  price : D c.inputs e (m-200 + duration c) x

namespace One
variable {c : ℋ Cell} {f : ℋ LF} {e : ℝ} {i : ℋ Addr} {x : ℋ Pair} {m : ℝ} {n : ℋ ℤ}
variable (h : One c f e i x m)
include h

omit [BeamOK] in
lemma data : Disk c e x := fun d => (h.price d).mono le_rfl (by linarith only [h.target])

omit [BeamOK] in
lemma slot : Ev (i ∈ c.slots) := by evt [h.mem]; exact c.inputs_sub h.mem

lemma law (hn : Tone n) : PassLaw c i n e := passLaw h.ok h.mem hn e

lemma safe : Safe (e-a) (m-500) (fun n => report c f i n x) :=
  let sol := solve_cost h.ok h.low (by linarith only [h.target]) (h.price true) (h.price false)
  (sol.act.finish _ h.slot).mono le_rfl (by price)

lemma bare (hn : Tone n) :
    Gap (m-500+m) (report c f i n x) (c.pass f i n (x true i n)) := by
  have hg := good_one h.ok h.mem hn
  refine savings h.ok h.low h.slot n h.data _ (report_one hg h.low h.data) ?_
  intro l w hw
  have ha := hw.cost (fun _ => m-200 + duration c)
    (fun j d => (h.price d _ (hw.mem j)).pays _)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ha
  have hl : l = 1 := by
    by_contra hn'
    have h2 : (2 : ℝ) ≤ l := by exact_mod_cast (by have := hw.pos; omega : 2 ≤ l)
    nlinarith only [ha, h2, h.target]
  subst l
  -- One leaf alone forces right slot and frequency, so survives mask.
  evt [cellNet, h.ok, hn.nonzero, hw.word] with hnet hok hn he
  simp only [letters, Fin.sum_univ_one, note] at he
  obtain ⟨ht, hi⟩ := (hnet.book_ok.recipe hok.vertex).single_unique he.symm
  intro j
  rw [Subsingleton.elim j 0]
  exact Or.inl ⟨Finset.mem_singleton.mpr (hi hn).symm, ht.symm⟩

lemma pass_gap (hn : Tone n) {v w : ℋ Profile} {q q' b : ℝ}
    (hv : K.Rapid (e-a) q v) (hw : K.Rapid (e-a) q' w) (hg : Gap b v w) :
    Gap (b - duration c - 5) (c.pass f i n v) (c.pass f i n w) := by
  have hr := ((hv.mono le_rfl (min_le_left q q')).sub (hw.mono le_rfl (min_le_right q q'))).renew hg
  have hs := ((h.law hn).linear h.low).add hr hw
  simp only [sub_add_cancel] at hs
  refine ((h.law hn).rapid h.low hr).pays.of_similar ?_
  simpa using (hs.sub (Similar.refl (f := c.pass f i n w))).symm

lemma carry (hn : Tone n) {v : ℋ Profile} {q b : ℝ}
    (hv : K.Rapid (e-a) q v)
    (hg : Gap (m + duration c - 200 + b) (x true i n) v) :
    Gap (m - 500 + min m b) (report c f i n x) (c.pass f i n v) :=
  ((h.bare hn).mono (by price)).trans
    ((h.pass_gap hn ((h.price true i h.mem).rapid n) hv hg).mono (by price))

end One

/-! ## Putting it together -/

abbrev leg (g : Gate) (ep : ℤ) (i : Addr) := flight (g.port i) ep

def source [Cur] (g : Gate) (ep : ℤ) (u : Feed) : Pair := pair u ((gate g ep).pumps u)

def send [Cur] (g : Gate) (ep : ℤ) (f : LF) (u : Feed) : Pair :=
  let c := gate g ep
  pair (c.give (c.start f u .act)) (c.give (c.start f u .cmp))

structure Offer (g : ℋ Gate) (ep : ℋ ℤ) (i : ℋ Addr) (A : ℋ (Addr → ℝ)) (m e : ℝ)
    (f : ℋ LF) (u : ℋ Feed) : Prop where
  board : OnBoard g
  plan : Feasible g ep i A m
  low : BeamLF e f
  fed : PricedIn g A e u

section
omit [BeamOK]
variable [Cur] (g : Gate) (ep : ℤ) (f : LF) (u : Feed) (i : Addr)

lemma launch_send : launch f g ep u = send g ep f u true := rfl

lemma send_report (n : ℤ) :
    send g ep f u true i n = report (gate g ep) f i n (source g ep u) := rfl

lemma cmp_send : (Cell.flight (g.port i) ep).useCmp f u = send g ep f u false := rfl

lemma step_report :
    step f g ep u i = fun n => report (leg g ep i) f i n (send g ep f u) := rfl

end

namespace Offer

variable {g : ℋ Gate} {ep : ℋ ℤ} {i : ℋ Addr} {A : ℋ (Addr → ℝ)} {m e : ℝ}
    {f : ℋ LF} {u : ℋ Feed} (h : Offer g ep i A m e f u)
    {j : ℋ Addr} {r : ℋ Row} {n : ℋ ℤ} {b : ℝ}
include h

lemma here : Ev (AtGate g) := at_gate h.board

lemma ok : Ev (gate g ep).Ok := by evt [h.here]; exact h.here.ok _

lemma slot : Ev (i ∈ (gate g ep).slots) := by
  evt [h.here, h.plan.slot]; rw [h.here.slots]; exact Finset.mem_union_right _ h.plan.slot

lemma ins : Ev ((gate g ep).inputs = g.ins) := by evt [h.here]; exact h.here.inputs _

lemma leg_ok : Ev (leg g ep i).Ok := by
  evt [cellNet, h.here, h.plan.slot]
  exact flight_ok ((CellNet.wired.hasOut h.here.mem).mpr h.plan.slot) _

lemma count : K.Bd 0 ((keys g i).card : ℋ ℝ) := by
  apply h.board.valid.keys.mono_left
  evt []
  simpa [keys] using Finset.card_filter_le _ _

lemma row_mem (hr : Ev (g.HasRow r)) (hj : Ev (j ∈ r.inputs)) : Ev (j ∈ g.ins) := by
  evt [h.here, hr, hj]
  exact (h.here.row hr).inputs_subset hj

omit [BeamOK] in
lemma price (hj : Ev (j ∈ g.ins)) (d : Bool) :
    Safe (e-a) (stdPart (A j)) (source g ep u d j) := by
  cases d
  case true => exact h.fed j hj
  by_cases hs : Ev ((gate g ep).strong j = true)
  · exact (h.fed j hj).congr (by evt [hs]; simp [source, pair, pumps, hs])
  · rw [← Ev.not_iff] at hs
    exact Safe.zero.congr (by evt [hs]; simp [source, pair, pumps, hs])

omit [BeamOK] in
lemma base : D g.ins e 20 (source g ep u) :=
  fun d j hj => (h.price hj d).mono le_rfl (by linarith only [h.plan.floor j hj])

lemma data : Disk (gate g ep) e (source g ep u) :=
  fun d => ((h.base d).subset (by evt [h.ins]; rw [h.ins])).mono le_rfl (p_gate g ep).le

omit [BeamOK] in
lemma cv (hj : Ev (j ∈ g.ins)) : Cv (A j) (stdPart (A j)) :=
  (h.plan.finite j hj).cv_stdPart

omit [BeamOK] in
lemma lower (hb : ∀ j : ℋ Addr, Ev (j ∈ g.ins) → b ≤ stdPart (A j)) :
    Ev (∀ j ∈ g.ins, b - 1 ≤ A j) :=
  Ev.forall_iff.mpr fun j => Ev.imp_iff.mpr fun hj => (h.cv hj).eventually
    (le_mem_nhds (by linarith only [hb j hj]))

omit [BeamOK] in
lemma floor : Ev (∀ j ∈ g.ins, 20 ≤ A j) := by
  evt [h.lower h.plan.floor] with h
  exact fun j hj => le_trans (by norm_num) (h j hj)

lemma ask : Ev (∀ r : Row, g.HasRow r → r.out = i →
    m + legGain g ep i - 1 ≤ ∑ j, A (r.leaf j)) := by
  refine Ev.forall_iff.mpr fun r => Ev.imp_iff.mpr fun hr => Ev.imp_iff.mpr fun ho => ?_
  by_contra hx
  rw [← Ev.not_iff] at hx
  have he : Ev (0 ≤ ∑ j, A (r.leaf j) ∧ ∑ j, A (r.leaf j) ≤ m + legGain g ep i - 1) := by
    evt [hx, h.floor, h.here, hr]
    exact ⟨Finset.sum_nonneg fun j _ => le_trans (by norm_num)
      (h.floor _ ((h.here.row hr).in_mem j)), (lt_of_not_ge hx).le⟩
  linarith only [(stdPart_mem he).2, h.plan.rows r (hr.and ho)]

/-- Apply feasibility: any failure witness at launch is cheap. -/
lemma cheap (hn : Tone n) {l : ℕ} {w : ℋ (Fin l → Spot)}
    (hw : Bill (gate g ep) ((gate g ep).note i n) (source g ep u)
      (m + legGain g ep i - 200 + b) w) :
    Ev (Cheap g i A (m + legGain g ep i) n b w) := by
  have hm (j) : Ev ((w j).1 ∈ g.ins) := by
    evt [h.ins, hw.mem j] with he hm
    rwa [← he]
  have cost := hw.cost (fun j => stdPart (A (w j).1)) (fun j d => (h.price (hm j) d).pays _)
  rw [show 20 + duration (gate g ep) = 20 from p_gate ..] at cost
  have cv : Cv (∑ j, (A (w j).1 - 20)) (∑ j, (stdPart (A (w j).1) - 20)) :=
    tendsto_finsetSum _ fun j _ => (h.cv (hm j)).sub tendsto_const_nhds
  have hs : Ev (∑ j, (A (w j).1 - 20) ≤ m + legGain g ep i - 200 + b) :=
    cv.eventually (ge_mem_nhds cost)
  have hh : Ev (∀ j, (w j).1 ∈ g.ins) := Ev.forall_finite.mpr hm
  evt [h.plan.slot, h.floor, h.ask, hn.nonzero, hh, hw.word, h.here, hs]
  refine ⟨h.plan.slot, h.floor, h.ask, hn.nonzero, hh, ?_, hs⟩
  rw [← h.here.recipe ep]
  exact hw.word

-- First application (`b=0`): bounds at launch for both fields.

lemma fresh (z : FieldTag) :
    Safe (e-a) (m + legGain g ep i - 200)
      ((gate g ep).give
        ((gate g ep).solve f (source g ep u true) (source g ep u false) z) i) := by
  have sol := solve_solution h.ok h.low (h.data true) (h.data false)
  have hs := give_safe h.ok h.low.cap (sol.bounds.at_field z).env _ h.slot
  refine hs.renew fun n => ?_
  by_cases hn : Tone n
  · intro y
    have T := (Obs.slot (n := n) h.slot (Ev.all rfl) y).solve h.ok h.low z
    simp only [cut_apply] at T
    refine T.plain h.data ?_
    intro _ _ hw
    have hh := h.cheap hn (b := 0) (by simpa using hw)
    have hf : Ev False := by
      evt [hh, h.here]
      exact lt_irrefl _ (hh.paid h.here).1
    simp at hf
  · exact (hs.tight n hn).pays _

lemma sent (d : Bool) :
    Safe (e-a) (m + legGain g ep i - 200) (send g ep f u d i) := by
  cases d
  · exact h.fresh .cmp
  · exact h.fresh .act

lemma leg_one : One (leg g ep i) f e i (send g ep f u) m := by
  have hi : Ev ((leg g ep i).inputs = {i}) := Ev.all (inputs_flight ..)
  refine ⟨h.leg_ok, h.low, (by evt [hi]; simp [hi]), h.plan.target, ?_⟩
  intro d j hj
  rw [show m-200 + duration (leg g ep i) = m + legGain g ep i - 200 by unfold legGain leg; ring]
  refine (h.sent d).congr ?_
  evt [hi, hj]
  rw [hi, Finset.mem_singleton] at hj
  rw [hj]

/-! ### Bare approximation -/

lemma row_ripe (hr : Ev (g.HasRow r)) :
    Ripe r e 20 (r.read n u) :=
  fun _ hj => (h.base true _ (h.row_mem hr hj)).rapid _

lemma row_rapid (hr : Ev (g.HasRow r)) (hn : Tone n) :
    K.Rapid (e-a) (-100) (rowOp f g ep r n (r.read n u)) := by
  refine ((rowLaw h.board ep hr hn e).rapid h.low (h.row_ripe hr)).mono le_rfl ?_
  linarith only [(row_size h.board hr).2.1]

def part [Cur] (g : Gate) (ep : ℤ) (f : LF) (u : Feed) (n : ℤ) (k : Addr) :=
  rowOp f g ep (g.recipe.row k) n ((g.recipe.row k).read n u)

omit [Epoch] [BeamOK] h in
lemma row_spec {k : ℋ Addr} (hk : Ev (k ∈ keys g i)) :
    Ev (g.HasRow (g.recipe.row k)) ∧ Ev ((g.recipe.row k).out = i) := by
  rw [← Ev.and_iff]
  evt [hk]
  obtain ⟨hm, ho⟩ := Finset.mem_filter.mp hk
  exact ⟨⟨k, hm, rfl⟩, ho⟩

omit [BeamOK] h in
lemma source_true [Cur] (g : Gate) (ep : ℤ) (u : Feed) : source g ep u true = u := rfl

lemma open_rows (hn : Tone n) (hb : ∀ j : ℋ Addr, Ev (j ∈ g.ins) → b ≤ stdPart (A j)) :
    Gap (m + legGain g ep i - 200 + b) (send g ep f u true i n)
      (∑ k ∈ keys g i, part g ep f u n k) := by
  simp only [send_report]
  refine savings_many h.ok h.low h.slot n h.data h.count
    (fun k => (Mask.row (g.recipe.row k) n).spots) ?_ ?_
  · intro k hk
    obtain ⟨hr, ho⟩ := row_spec hk
    have H := report_row (good_row h.board ep hr hn) h.low h.data
    simp only [source_true] at H
    unfold part
    refine Similar.trans (.of_eq ?_) H
    evt [ho]; rw [ho]
  · intro _ _ hw
    evt [h.cheap hn hw, h.lower hb, h.here] with hc ha hg
    exact hc.split hg ha

lemma send_rows (hn : Tone n) (hb : ∀ j : ℋ Addr, Ev (j ∈ g.ins) → b ≤ stdPart (A j)) :
    Gap (m - 500 + min m b) (step f g ep u i n)
      (∑ k ∈ keys g i,
        rowStep f g ep (g.recipe.row k) n ((g.recipe.row k).read n u)) := by
  have hr (k : ℋ Addr) (hk : Ev (k ∈ keys g i)) :
      K.Rapid (e-a) (-100) (part g ep f u n k) := h.row_rapid (row_spec hk).1 hn
  simp only [step_report]
  refine (h.leg_one.carry hn (Rapid.hsum_zero h.count hr) (h.open_rows hn hb)).after ?_
  refine (ProfileLinear.sum ((h.leg_one.law hn).linear h.low) h.count hr).trans (.of_eq ?_)
  evt []
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨_, ho⟩ := Finset.mem_filter.mp hk
  rw [rowStep, ho]
  rfl

/-! ### Relay approximation -/

section
variable (hr : Ev (g.IsRelay r j)) (ho : Ev (r.out = i))
include hr

lemma signal_mem : Ev (j ∈ g.ins) :=
  h.row_mem (by evt [hr]; exact hr.row) (by evt [hr]; exact hr.signal)

lemma passive :
    FedEq (g.ins.erase j) (source g ep u true) (source g ep u false) := by
  intro k hk
  refine TrSimilar.of_eq ?_
  evt [hk, hr, h.here]
  obtain ⟨hne, hk'⟩ := Finset.mem_erase.mp hk
  have hs : (gate g ep).strong k = true := by
    change ((layout.get g.addr).consumes k).strong = true
    rw [h.here.get]
    exact hr.strong _ hk' hne
  simp [source, pair, pumps, hs]

lemma relay_rapid (hn : Tone n) :
    K.Rapid (e-a) (20-10) (relayOp f g ep r j n u (r.read n u j)) :=
  (relayLaw h.board ep hr hn e).rapid h.low
    ((h.base true).subset (by evt []; exact Finset.erase_subset _ _))
    ((h.base true j (h.signal_mem hr)).rapid _)

include ho

lemma open_relay (hn : Tone n) :
    Gap (m + legGain g ep i - 200 + stdPart (A j)) (send g ep f u true i n)
      (relayOp f g ep r j n u (r.read n u j)) := by
  simp only [send_report]
  refine savings h.ok h.low h.slot n h.data (Mask.relay g r j n).spots ?_ ?_
  · have H := report_relay h.board (good_relay h.board ep hr hn) h.low h.data (h.passive hr)
    simp only [source_true] at H
    refine Similar.trans (.of_eq ?_) H
    evt [ho]; rw [ho]
  · intro _ _ hw
    have ha : Ev (stdPart (A j) - 1 ≤ A j) := (h.cv (h.signal_mem hr)).eventually
      (le_mem_nhds (by price))
    evt [h.cheap hn hw, h.here, hr, ho, ha] with hc hg hr ho ha
    exact hc.relay hg hr ho ha

lemma send_relay (hn : Tone n) :
    Gap (m - 500 + min m (stdPart (A j))) (step f g ep u i n)
      (relayStep f g ep r j n u (r.read n u j)) := by
  simp only [step_report]
  refine (h.leg_one.carry hn (h.relay_rapid hr hn) (h.open_relay hr ho hn)).after (.of_eq ?_)
  evt [ho]; rw [relayStep, ho]; rfl

end

lemma lp : LP g ep i A m e f u := by
  constructor
  · simpa only [launch_send] using h.sent true
  · simpa only [cmp_send] using h.sent false
  · simpa only [step_report] using h.leg_one.safe
  · intro n hn b hb; simp only [launch_send]
    exact (h.open_rows hn hb).mono (by price)
  · intro n hn b hb; exact h.send_rows hn hb
  · intro n hn r j hr
    obtain ⟨hr, ho⟩ := Ev.and_iff.mp hr
    simp only [launch_send]
    exact (h.open_relay hr ho hn).mono (by price)
  · intro n hn r j hr
    obtain ⟨hr, ho⟩ := Ev.and_iff.mp hr
    exact h.send_relay hr ho hn

end Offer
end BP

-- end internal

/-! ## The price theorem -/

/-- Price propagation with bare approximation. -/
public theorem lp [BeamOK] {g : ℋ Gate} {ep : ℋ ℤ} {i : ℋ Addr}
    {A : ℋ (Addr → ℝ)} {m e : ℝ} {f : ℋ LF} {u : ℋ Feed}
    (hg : OnBoard g) (h : Feasible g ep i A m)
    (hf : BeamLF e f) (hu : PricedIn g A e u) :
    LP g ep i A m e f u := /-impl-/
  BP.Offer.lp ⟨hg, h, hf, hu⟩

/-! ## No term linear on separate slots through print vertices

Also include leg cells of such vertices. We make a price test
on root cell data at disk price 30. Then a low-frequency output
can only be generated by a word projecting to zero; in fact
the recipe there is empty, so the letters sum to zero at
each slot separately. This excludes first degree in any
collection of whole slots.
-/

-- begin internal

namespace BP
open Cell Scale Far
variable [BeamOK] {c : ℋ Cell} {e : ℝ} {f : ℋ LF} {u : ℋ Feed}

lemma run_at (hc : Ev c.Ok) (hf : BeamLF e f) (hd : duration c = 0)
    (hu : Fed c.root.inputs e 30 u) : Running c e f u :=
  (rich_short hc hf hd le_rfl (hu.mono le_rfl (by norm_num))).running

lemma run_test (hc : Ev c.Ok) (hf : BeamLF e f) (hd : duration c = 0)
    {x : ℋ (X 4)} (hx : (view c).has x) (r : FieldTag) :
    Test c c.root.inputs e 30 0 (fun y => (c.run f (y true) r).low x) := by
  have z := run_at hc hf hd (u := 0) .zero
  have hm := run_mixes hc hf r
  rw [hd, add_zero] at hm
  refine (lf_obs hx).test hc hm (inputs_small z.ok_root) hf.cap (z.null .refl r) ?_ ?_ ?_
  · exact fun _ hu => (run_at hc hf hd (hu true)).solution.bounds.at_field r
  · exact fun _ _ hu hv he => (run_at hc hf hd (hu true)).eq (run_at hc hf hd (hv true)) (he true) r
  · intro u v hu hv
    refine run_plots hc (fun t ht => run_at hc hf hd ?_) ?_ (hu.plot hv true) r
    · exact D.disk.add hu (D.disk.smul ht hv) true
    · exact fun x hx => Plot.const ((View.bd_bare (d := lfView)).mp hf.good.bd x hx).modt

section
omit [Epoch] [BeamOK]

-- Need an internal set picking the slots on which to detect absence of
-- linear terms. Use an internal comparison on each slot: which input has
-- smaller size (thus negligible on this slot)?

def Under (u v : HTrace) : Prop := ∀ n x, ∃ m y, ‖u n x‖ ≤ ‖v m y‖

lemma under_total (u v : HTrace) : Under u v ∨ Under v u := by
  unfold Under
  refine or_iff_not_imp_left.mpr ?_
  intro h
  push Not at h
  obtain ⟨m, y, h⟩ := h
  exact fun n x => ⟨m, y, (h n x).le⟩

lemma van_under {u v : ℋ HTrace} (he : Ev (Under u v)) (hor : K.TrVanish u ∨ K.TrVanish v) :
    K.TrVanish u := by
  rcases hor with h|h
  · exact h
  · intro n x b
    have hh : Ev (∃ m y, ‖u n x‖ ≤ ‖v m y‖) := by evt [he]; exact he n x
    obtain ⟨m, hm⟩ := Ev.exists_iff.mp hh
    obtain ⟨y, hy⟩ := Ev.exists_iff.mp hm
    exact (h m y b).mono_left hy

def chosen (u v : Feed) : Set Spot := {w | Under (u w.1) (v w.1)}

lemma paint_cong {s : ℋ (Finset Addr)} {u v : ℋ Feed}
    (hor : ∀ i : ℋ Addr, Ev (i ∈ s) → K.TrVanish (u i) ∨ K.TrVanish (v i))
    {t : ℋ ℝ} (ht : K.Bd 0 t) (b : Bool) :
    FedEq s (u + t • v) (Paint (fun _ => u + v) (tint (chosen u v) t) b) := by
  intro i hi
  by_cases he : Ev (Under (u i) (v i))
  · have hv := van_under he (hor i hi)
    refine (hv.sub (hv.smul ht.modt)).congr ?_
    evt [he]; funext n
    simp [Paint, tint, chosen, he, smul_add]
  · rw [← Ev.not_iff] at he
    have hv := van_under (by evt [he]; exact (under_total _ _).resolve_left he) (hor i hi).symm
    refine ((hv.smul ht.modt).sub hv).congr ?_
    evt [he]; funext n
    simp [Paint, tint, chosen, he]

lemma kill {n : ℕ} {w : Fin n → Spot} (hw : letters w = 0) (hne : ∀ i, (w i).2 ≠ 0)
    (u v : Feed) : ¬ ∃! i, w i ∈ chosen u v := by
  rintro ⟨i, hi, hu⟩
  apply hne i
  have he : letters w (w i).1 = 0 := by rw [hw]; rfl
  rw [letters_at, Finset.sum_eq_single_of_mem i (mem_occ.mpr rfl)] at he
  · exact he
  · intro j hj hj'
    exact (hj' (hu j (by change Under (u (w j).1) (v (w j).1); rw [mem_occ.mp hj]; exact hi))).elim

end

end BP

-- end internal

namespace Cell

variable [BeamOK] {c : ℋ Cell} {e : ℝ} {f : ℋ LF}

open BP Scale Far -- internal

/-- No term linear in the input on separate slots can land in a low
field, at a print vertex (also through its exit legs). -/
public theorem print_no_linear (hc : Ev c.Ok) (hp : Ev (∃ i, c.vertex = .print i))
    (hf : BeamLF e f) {u v : ℋ Feed}
    (hu : Fed c.root.inputs e 30 u) (hv : Fed c.root.inputs e 30 v)
    (h : ∀ j : ℋ Addr, Ev (j ∈ c.root.inputs) → K.TrVanish (u j) ∨ K.TrVanish (v j))
    (r : FieldTag) :
    (view c).Null (K.pcoeff .arc (fun t => (c.run f (u + t • v) r).low) 1) := /-impl-/ by
  have hd : duration c = 0 := by
    refine duration_short hc ?_
    evt [hp]; obtain ⟨_, hk⟩ := hp
    rintro ⟨_, he, _⟩; rw [he] at hk; cases hk
  apply null_of hf.cap
  · refine View.Band.cap (View.Band.pcoeff (n := 0) (b := 5-20) ?_ _)
    intro t ht
    exact ((run_at hc hf hd (hu.add (hv.smul_zero ht))).solution.bounds.at_field r).env.low
  intro x hx
  simp only [pcoeff_apply]
  have T := run_test hc hf hd hx r
  have H : D c.root.inputs e 30 (fun _ => u + v) := fun _ => hu.add hv
  refine Like.vanish ?_ (T.noFirst H (chosen u v) ?_)
  · apply like_pcoeff
    intro t ht
    exact T.cong (x := fun _ => u + t • v)
      (fun _ => hu.add (hv.smul_zero ht)) (H.paint (tint_bd _ ht)) (paint_cong h ht)
  · intro b n w hw
    have hn : Ev (∀ i, (w i).2 ≠ 0) := Ev.forall_finite.mpr fun i => (hw.tone i).1
    evt [hn, hw.word, hp] with hn he hp
    obtain ⟨_, hk⟩ := hp
    rw [hk, Book.recipe, Recipe.empty_proj] at he
    exact kill he hn _ _

end Cell

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
