module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOK
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamRow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BP.FifthBeamPriceBare -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamRowAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamResponseAPI

-- internal

/-!
# One-sided propagation; linearized response

For sending (in particular damping estimates), we propagate pure positive
data without the elliptic corrections. In the charged solution only sums
of positive loads occur; in particular the low vanishes. We also record the
exact first coefficient in a test with just one load.

Results below; proofs use the price-witness method.
`Heard` lets us estimate a wave after subtracting one component,
using uniqueness of charge at a given component key (on allowed
support). `first_response` computes the linearized wave for one
incoming harmonic, using that the first variation selects leaf lists
of length one.

For propagation, put only positive tones on one slot, or only
tones of corresponding sign on the several input slots of a row.
Thus witness words are `Forward`. The low then vanishes, and
we know exactly which slots/signs can have nonzero outputs.
At the chosen output slot, all inputs are needed, more precisely
the sum of signed frequencies at **each** input slot is the requested
output overtone number. Thus the fundamental is exact (modulo negligible)
from monochrome bare operation; any higher tone pays for either
extra leaves or a higher input tone. See `Sun`, `Forward.out`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
noncomputable section

open Fifth

namespace Cell
@[expose] public section

/-- One-sided harmonics, `s` an orientation ±1. -/
def Positive (s : ℋ ℤ) (v : ℋ HTrace) : Prop :=
  ∀ n : ℋ ℤ, Ev (s * n ≤ 0) → K.Vanish (v n)

/-- Better price on higher harmonics. -/
def Bonus (s : ℋ ℤ) (d : ℝ) (v : ℋ HTrace) : Prop :=
  ∀ n : ℋ ℤ, Ev (n ≠ s) → K.Pays d (v n)

end
end Cell

-- begin internal

namespace BP
open Cell Fifth Far Scale
open scoped Fifth.Like

/-! ## One-component wave readout -/

variable [Epoch] {c : ℋ Cell} {M : ℋ Mask} {e : ℝ}

def lonely (q : Charge) (F : CTenF) : Entry := fun r => if r = q then F else 0

/-- Minus F at the designated charge, control every component up to exponent b.
It suffices to check others with different key (`Heard.diff`). -/
structure Heard (c : ℋ Cell) (M : ℋ Mask) (z : ℋ Entry) (F : ℋ CTenF) (b : ℝ) : Prop where
  match_key (x : ℋ (X 4)) (hx : (view c).has x) : K.Bd b (z (M.charge c) x - F x)
  other (q : ℋ Charge) (hq : Ev (q ∈ carrier.charges)) (hne : Ev (c.key q ≠ M.goal c))
    (x : ℋ (X 4)) (hx : (view c).has x) : K.Bd b (z q x)

section
variable [BeamOK] {a' b : ℝ} {z : ℋ Entry} {F : ℋ CTenF}

lemma lonely_wave (h : Good c M) :
    Ev ((lonely (M.charge c) F).wave = fun x => carrier.wave (M.charge c) x • F x) := by
  evt [h.charge]
  funext x
  rw [Entry.wave, Carrier.realize, Finset.sum_eq_single_of_mem (M.charge c) h.charge]
  · simp [Entry.high, lonely, Mask.charge]
  · intro q _ hq; simp [Entry.high, lonely, hq]

lemma Heard.diff (h : Heard c M z F b) (hg : Good c M) (hz : (view c).Env carrier e a' z)
    (q : ℋ Charge) (hq : Ev (q ∈ carrier.charges)) (x : ℋ (X 4)) (hx : (view c).has x) :
    K.Bd b ((z - lonely (M.charge c) F) q x) := by
  by_cases he : Ev (q = M.charge c)
  · exact (h.match_key x hx).congr (by evt [he]; simp [he, lonely])
  rw [← Ev.not_iff] at he
  suffices K.Bd b (z q x) from this.congr (by evt [he]; simp [lonely, he])
  by_cases ha : K.Allowed carrier q x
  · refine h.other q hq ?_ x hx
    have hv := (SceneOK.charges hg.ok x hx).atVertex ha
    evt [cellNet, he, hq, hv, hg.ok, hg.charge, hg.slot, hg.key]
    intro hh
    exact he (CellNet.book_ok.word_unique hg.ok.vertex (mem_charges.mp hq).1 hv
      (mem_charges.mp hg.charge).1 (hg.ok.has hg.slot).1 (hh.trans hg.key.symm))
  · let d := (view c).restrict (fun y => ¬ K.Allowed carrier q y)
    exact (View.bd_bare (d := d)).mp ((hz.support q hq).bd b) _ ⟨hx, ha⟩

lemma Heard.wave (h : Heard c M z F b) (hg : Good c M) (hz : (view c).Env carrier e a' z)
    (x : ℋ (X 4)) (hx : (view c).has x) :
    K.Bd b (z.wave x - carrier.wave (M.charge c) x • F x) := by
  suffices K.Bd b ((z - lonely (M.charge c) F).wave x) from
    this.congr (by evt [lonely_wave hg (F := F)] with he; rw [Entry.wave_sub, he]; rfl)
  unfold Entry.wave Carrier.realize
  refine Bd.hsum_zero (view_carrier c).count fun q hq => ?_
  refine (h.diff hg hz q hq x hx).mono_left ?_
  evt []
  rw [norm_smul, Carrier.norm_wave, one_mul, Entry.high]
  split
  · simp
  · exact le_rfl

lemma Heard.null (h : ∀ b, Heard c M z F b) (hg : Good c M)
    (he : BeamCap e) (hz : (view c).Env carrier e a' z) (hf : (view c).Cap e F) :
    (view c).Null (z.wave - fun x => carrier.wave (M.charge c) x • F x) := by
  suffices (view c).EnvNull carrier (z - lonely (M.charge c) F) from
    this.wave.congr (by evt [lonely_wave hg (F := F)] with hh; rw [Entry.wave_sub, hh])
  intro q hq
  refine null_of he ((hz.band q hq).cap.sub ?_)
    (fun x hx b => (h b).diff hg hz q hq x hx)
  by_cases hq : Ev (q = M.charge c)
  · exact hf.congr (by evt [hq]; simp [lonely, hq])
  · rw [← Ev.not_iff] at hq
    exact View.Cap.zero.congr (by evt [hq]; rw [lonely, ite_eq_right hq]; rfl)

end

/-! ## Linearized response -/

section

def firstEntry [Cur] (c : Cell) (f : LF) (i : Addr) (s : ℤ) (v : Profile) (r : FieldTag) : Entry :=
  K.pcoeff .arc (fun t => c.solve f (t • pingFeed i s v) 0 r) 1

omit [Epoch] in
lemma scale_ping (i : Addr) (s : ℤ) (v : Profile) (t : ℝ) :
    t • pingFeed i s v = pingFeed i s (t • v) := by
  funext j n; simp only [Pi.smul_apply, pingFeed]; split <;> simp [pulse]

variable {f : ℋ LF} {i : ℋ Addr} {s : ℋ ℤ} {v : ℋ Profile}

lemma fit_ping : Fit c.inputs (.one i s) (pair (pingFeed i s v) 0) := by
  rintro w _ ⟨(_|_), hne⟩
  · exact (hne Vanish.zero).elim
  by_contra h
  refine hne (Vanish.zero.congr ?_)
  evt [Ev.not_iff.mpr h] with h
  simp only [Mask.one, Mask.spots, Mask.passive] at h
  by_cases hi : i = w.1
  · have hs : w.2 ≠ s := fun he => h (Or.inl ⟨Finset.mem_singleton.mpr hi.symm, he⟩)
    simp [pair, pingFeed, pulse, hi, hs]
  · simp [pair, pingFeed, hi]

variable [BeamOK] (h : Good c (.one i s)) (hf : BeamLF e f)
    (hv : K.Rapid (e-a) (p c) v)
include h hf hv

lemma first_bounds (r : FieldTag) : Bounds c e 20 (firstEntry c f i s v r) :=
  Bounds.pcoeff (m := .arc) (fun _ ht => (solve_solution h.ok hf
    ((ping_disk h hv).smul_zero ht) Fed.zero).bounds.at_field r) _

-- On any other key there is no list of length one.

lemma first_other (r : FieldTag)
    (q : ℋ Charge) (hq : Ev (q ∈ carrier.charges))
    (hne : Ev (c.key q ≠ (Mask.one i s).goal c))
    (x : ℋ (X 4)) (hx : (view c).has x) :
    K.Negl (firstEntry c f i s v r q x) := by
  have T := (Obs.space hq hx (Ev.all rfl)).solve h.ok hf r
  simp only [field, LinearMap.coe_mk, AddHom.coe_mk] at T
  simp only [firstEntry, pcoeff_apply]
  refine Negl.congr (T.noFirst (D.of (ping_disk h hv) Fed.zero) Set.univ ?_) ?_
  · intro b l w hw
    evt [hw.fit fit_ping, hw.word, hne] with hs he hne
    rintro ⟨j, _, hj⟩
    apply hne
    obtain ⟨hi, hs⟩ : (w j).1 = i ∧ (w j).2 = s := by
      simpa [Mask.spots, Mask.one, Mask.passive] using hs j
    rw [← he, letters, Finset.sum_eq_single_of_mem j (Finset.mem_univ _), hi, hs]; rfl
    exact fun k _ hk => (hk (hj k (Set.mem_univ _))).elim
  · evt []
    have hp (t : ℝ) : Paint (pair (pingFeed i s v) 0) (tint Set.univ t) =
        pair (t • pingFeed i s v) 0 := by
      funext d j n; cases d <;> simp [Paint, tint, pair]
    simp only [hp]; rfl

omit [Epoch] [BeamOK] h hf hv in
lemma first_value {T : ℋ (ℝ → Val)} {y : ℋ Val} {b : ℝ}
    (h : ∀ t : ℋ ℝ, K.PlotDom .arc t → T t ≈ₖ t • y) :
    K.Bd b (K.pcoeff .arc T 1 - y) := by
  have h' := like_pcoeff (g := fun t => t • y) h 1
  simp only [pcoeff_arc_smul, ↓reduceIte] at h'
  exact h' b

-- On goal key: for goal charge recover response by monochrome law.
-- Other allowed charges there impossible, as per Heard.

lemma first_heard (b : ℝ) :
    Heard c (.one i s) (firstEntry c f i s v .act) (c.response f i s v) b := by
  refine ⟨?_, fun q hq hne x hx => first_other h hf hv .act q hq hne x hx b⟩
  intro x hx
  simp only [firstEntry, pcoeff_apply, scale_ping, response_apply]
  apply first_value
  intro t ht
  have ht' : K.Bd 0 t := ht
  have ho := h.space hx
  have H := h.passive hf (D.of (ping_disk h (hv.smul_zero ht')) Fed.zero) fit_ping
    (by intro _ he; simp [Mask.one] at he)
  have H₁ := ho.cong h.ok H
  simp only [pair, Bool.false_eq_true, ↓reduceIte, field, LinearMap.coe_mk, AddHom.coe_mk] at H₁
  refine H₁.trans ?_
  have H₂ := h.unscale hf ho .zero (.const hv) (.const (hv.smul_zero ht'))
    (z := fun _ => t) (fun _ _ => (real_bd ht').modt) (by evt []; simp)
  simp only [Mask.test, one_feed, field, LinearMap.coe_mk, AddHom.coe_mk] at H₂
  simpa only [Mask.one, Finset.prod_singleton, Complex.coe_smul] using! H₂

lemma first_low (r : FieldTag) :
    (view c).Null (firstEntry c f i s v r).low := by
  refine null_of hf.cap ((first_bounds h hf hv r).env.low.cap)
    (first_other h hf hv r .lf lf_mem ?_)
  evt [cellNet, h.ok, h.out.nonzero] with hnet hok hn
  intro he
  exact hn ((hnet.book_ok.recipe hok.vertex).single_eq_zero
    (he.symm.trans (Far.Recipe.proj_zero _)))

lemma first_response :
    (view c).Null
      (K.pcoeff .arc (fun t =>
        let z := c.solve f (t • pingFeed i s v) 0
        (z .bound).low + (z .act).wave) 1
       - (fun x => carrier.wave (.harm (c.port i) s) x • c.response f i s v x)) := by
  have he := Heard.null (first_heard h hf hv) h hf.cap (first_bounds h hf hv .act).env
    (cap_response h hf hv)
  refine ((first_low h hf hv .bound).add he).congr ?_
  evt []
  rw [pcoeff_add, ← Entry.low_pcoeff, ← Entry.wave_pcoeff, add_sub_assoc]
  rfl

end

/-! ## One-sided propagation -/

section Oriented
open Finset

/-- Orientation: a monochrome mask for fundamental output.
`N` lower bounds active slot count.
Besides the `Rules`, if active slots can yield a side output diagonal,
it must be in an active slot with total frequency matching there (`cross`). -/
structure Face [Cur] (c : Cell) (M : Mask) (N : ℕ) : Prop extends M.Rules c where
  unit : M.m * M.m = 1
  sign i : i ∈ M.A → M.tone i * M.tone i = 1
  amin : N ≤ M.A.card
  cross {w : Word} {i : Addr} {n : ℤ} (hw : w.support ⊆ M.A)
      (he : (book.recipe c.vertex).proj w = c.note i n)
      (hn : n ≠ 0) (hi : i ≠ M.out) : i ∈ M.A ∧ w i = n

structure Forward {l : ℕ} (M : Mask) (w : Fin l → Spot) : Prop where
  pos : 0 < l
  slot j : (w j).1 ∈ M.A
  frequency j : 1 ≤ M.tone (w j).1 * (w j).2

namespace Forward
variable [Cur] {c : Cell} {M : Mask} {l N : ℕ} {w : Fin l → Spot}

omit [Epoch] [Cur] in
lemma sum_occ (i : Addr) :
    ∑ j ∈ occ w i, M.tone (w j).1 * (w j).2 = M.tone i * letters w i := by
  rw [letters_at, mul_sum]
  exact sum_congr rfl fun j hj => by rw [mem_occ.mp hj]

/-- Output must be positive, using all active slots. Fundamental iff
exactly as many leaves as slots, each at corresponding fundamental. -/
lemma out (h : Forward M w) (hf : Face c M N)
    {n : ℤ} (he : (book.recipe c.vertex).proj (letters w) = c.note M.out n) :
    0 < M.m * n ∧ M.A.card ≤ l ∧
    (n = M.m ↔ l = M.A.card ∧ (∀ j, (w j).2 = M.tone (w j).1)) := by
  have he' := hf.aim (k := M.m * n) ((letters_support h.slot).trans subset_union_left)
    (by rw [mul_right_comm, hf.unit, one_mul]; exact he)
  -- Sum the overtone numbers. Equality case gives exact criterion.
  have low := sum_le_sum (s := univ) (fun j _ => h.frequency j)
  have total : ∑ j, M.tone (w j).1 * (w j).2 = M.A.card * (M.m * n) := by
    rw [← sum_fiberwise_of_maps_to (fun j _ => h.slot j), ← nsmul_eq_mul]
    refine sum_eq_card_nsmul fun i hi => ?_
    rw [show univ.filter (fun j => (w j).1 = i) = occ w i by rfl,
      sum_occ, he' i hi, mul_left_comm, hf.sign i hi, mul_one]
  have sharp := sum_eq_sum_iff_of_le (s := univ) (fun j _ => h.frequency j)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, total] at low sharp
  have hp : 0 < (M.A.card : ℤ) * (M.m * n) := lt_of_lt_of_le (by exact_mod_cast h.pos) low
  have hk := pos_of_mul_pos_right hp (by positivity)
  have hc := pos_of_mul_pos_left hp hk.le
  have many : M.A.card ≤ l := by
    suffices M.A.card ≤ (univ : Finset (Fin l)).card by simpa
    refine card_le_card_of_surjOn (fun j => (w j).1) fun i hi => ?_
    obtain ⟨j, hj⟩ := occ_nonempty (w := w) (j := i)
      (by rw [he' i hi]; exact mul_ne_zero hk.ne' (hf.nonzero i hi))
    exact ⟨j, mem_univ _, mem_occ.mp hj⟩
  refine ⟨hk, many, ?_, ?_⟩
  · rintro rfl
    rw [hf.unit, mul_one] at low sharp
    have hh : l = M.A.card := (show l ≤ _ by exact_mod_cast low).antisymm many
    refine ⟨hh, fun j => mul_left_cancel₀ (hf.nonzero _ (h.slot j)) ?_⟩
    rw [← sharp.mp (by rw [hh]) j (mem_univ _), hf.sign _ (h.slot j)]
  · rintro ⟨hl, hx⟩
    have ha := sharp.mpr (fun j _ => by rw [hx, hf.sign _ (h.slot j)])
    have unit : 1 = M.m * n := mul_left_cancel₀ hc.ne' (by simpa [hl] using ha)
    calc
      n = M.m * (M.m * n) := by rw [← mul_assoc, hf.unit, one_mul]
      _ = M.m := by rw [← unit, mul_one]

lemma low (h : Forward M w) (hf : Face c M N)
    (he : (book.recipe c.vertex).proj (letters w) = 0) : False := by
  have hh := (h.out hf (n := 0) (by simpa [note] using he)).1
  simp at hh

lemma else_pos (h : Forward M w) (hf : Face c M N)
    {i : Addr} {n : ℤ} (he : (book.recipe c.vertex).proj (letters w) = c.note i n)
    (hi : i ≠ M.out) : i ∈ M.A ∧ 0 < M.tone i * n := by
  have hn : n ≠ 0 := by rintro rfl; exact h.low hf (by simpa [note] using he)
  obtain ⟨ha, hn'⟩ := hf.cross (letters_support h.slot) he hn hi
  subst n
  refine ⟨ha, ?_⟩
  rw [← sum_occ]
  exact sum_pos (fun j _ => lt_of_lt_of_le zero_lt_one (h.frequency j)) (occ_nonempty hn)

end Forward

variable [Cur]

lemma face_row {g : Gate} {r : Row} (h : AtGate g) (hr : g.HasRow r) (ep : ℤ) :
    Face (gate g ep) (.row r 1) 3 where
  toRules := Mask.rules_row h hr ep one_ne_zero
  unit := one_mul _
  sign i hi := by
    change r.tone 1 i * _ = 1
    rcases (h.row hr).tone_cases hi 1 with he|he <;> simp [Mask.row, he]
  amin := by
    change 3 ≤ r.inputs.card
    rw [(h.row hr).card_inputs]
    exact (h.row hr).three_le
  cross {w i n} hw he hn hi := by
    rw [note, h.recipe] at he
    obtain ⟨k, hk, rfl⟩ := hr
    rcases h.wf.row_single h.uniform hk hw hn he with ⟨ha, rfl⟩|⟨hi', _⟩
    · exact ⟨ha, by simp⟩
    · exact (hi hi').elim

lemma face_one [CellNet] {c : Cell} (hc : c.Ok) {i : Addr} (hi : i ∈ c.inputs)
    {s : ℤ} (hs : s = 1 ∨ s = -1) :
    Face c (.one i s) 1 where
  toRules := Mask.rules_one hc hi (by omega)
  unit := by rcases hs with rfl|rfl <;> rfl
  sign _ _ := by rcases hs with rfl|rfl <;> rfl
  amin := by simp [Mask.one]
  cross {w j n} hw he hn hj := by
    have hw' := Finsupp.support_subset_singleton.mp hw
    rw [hw', note] at he
    exact (hj (((CellNet.book_ok.recipe hc.vertex).single_unique he.symm).2 hn)).elim

end Oriented

/-- Disk hypotheses with one-sided inputs on active slots only. -/
structure Sun (c : ℋ Cell) (M : ℋ Mask) (N : ℕ) (e q b : ℝ) (f : ℋ LF) (u : ℋ Feed) : Prop where
  face : Ev (Face c M N)
  lf : BeamLF e f
  data : Fed c.inputs e (q + duration c) u
  pos (i : ℋ Addr) : Ev (i ∈ M.A) → Positive (M.tone i) (u i)
  extra (i : ℋ Addr) : Ev (i ∈ M.A) → Bonus (M.tone i) (q + duration c + b) (u i)
  off (i : ℋ Addr) : Ev (i ∈ c.inputs) → Ev (i ∉ M.A) → K.TrVanish (u i)
  floor : 20 ≤ q
  bonus : b ≤ q

abbrev cut_raw [Cur] (c : Cell) (f : LF) (u : Feed) : Feed := c.give (c.raw f u)

namespace Sun
variable {N : ℕ} {q b : ℝ} {f : ℋ LF} {u : ℋ Feed}
    (h : Sun c M N e q b f u)
    {ω : ℋ Word} {l : ℕ} {w : ℋ (Fin l → Spot)} {a' : ℝ}
include h

omit h in
lemma tone {n : ℋ ℤ} (hs : Ev (n*n = 1)) : Tone n := by
  have he := hs.mono fun h => mul_self_eq_one_iff.mp h
  rcases Ev.or_iff.mp he with he|he
  · exact Tone.one.congr (he.mono fun he => he.symm)
  · exact Tone.one.neg.congr (he.mono fun he => he.symm)

lemma good : Good c M :=
  ⟨h.face.mono fun hf => hf.toRules,
    tone (h.face.mono fun hf => hf.unit),
    fun i hi => tone (by evt [h.face, hi]; exact h.face.sign i hi)⟩

lemma many : (N : ℝ) ≤ 4 := by
  apply Ev.const_iff.mp
  evt [h.face]
  exact_mod_cast h.face.amin.trans h.face.few

lemma disk : disk c e u := h.data.mono le_rfl (by linarith only [h.floor])

lemma disk₂ : Disk c e (fun _ => u) := fun _ => h.disk

lemma forward (hw : Bill c ω (fun _ => u) a' w) : Ev (Forward M w) := by
  have hp (j) : Ev ((w j).1 ∈ M.A) := by
    by_contra hn
    obtain ⟨_, hh⟩ := hw.on j
    exact hh (h.off _ (hw.mem j) (Ev.not_iff.mpr hn) _)
  have hs (j) : Ev (1 ≤ M.tone (w j).1 * (w j).2) := by
    by_contra hn
    obtain ⟨_, hh⟩ := hw.on j
    exact hh (h.pos _ (hp j) _ (by evt [Ev.not_iff.mpr hn] with hn; omega))
  have hp' : Ev (∀ j, (w j).1 ∈ M.A) := Ev.forall_finite.mpr hp
  have hs' : Ev (∀ j, 1 ≤ M.tone (w j).1 * (w j).2) := Ev.forall_finite.mpr hs
  have hl := hw.pos
  evt [hp', hs']; exact ⟨hl, hp', hs'⟩

lemma cost (hw : Bill c ω (fun _ => u) a' w) : l * (q-20) < a' := by
  have hc := hw.cost (fun _ => q + duration c) (fun j _ => (h.data _ (hw.mem j)).pays _)
  simpa [mul_sub] using hc

lemma paid (hw : Bill c ω (fun _ => u) a' w) (hl : N ≤ l) : N*q-80 < a' := by
  have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (sub_nonneg.mpr h.floor)
  linarith only [h1, h.many, h.cost hw]

/-- Paying for N at witness threshold: can't afford extra leaves,
nor higher harmonics (already one input would pay extra b). -/
lemma exact_list (hw : Bill c ω (fun _ => u) (N*q+b-1000) w) (hl : N ≤ l) :
    l = N ∧ Ev (∀ j, (w j).2 = M.tone (w j).1) := by
  have he : l = N := by
    by_contra hh
    have hm : N + (1 : ℝ) ≤ l := by exact_mod_cast (by omega : N+1 ≤ l)
    linarith only [h.many, h.cost hw, h.bonus,
      mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr h.floor)]
  refine ⟨he, Ev.forall_finite.mpr fun i => ?_⟩
  by_contra hi
  have hm : Ev ((w i).1 ∈ M.A) := by evt [h.forward hw] with hw; exact hw.slot i
  have hc := hw.cost (fun j => q + duration c + if j = i then b else 0)
    (by
      intro j _
      by_cases hj : j = i
      · subst j
        simpa using h.extra _ hm _ (Ev.not_iff.mpr hi)
      · simpa [hj] using (h.data _ (hw.mem j)).pays (w j).2)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin] at hc
  subst l
  linarith only [hc, h.many]

lemma length {n : ℋ ℤ} (hw : Bill c (c.note M.out n) (fun _ => u) a' w) : N ≤ l := by
  apply Ev.const_iff.mp
  evt [h.forward hw, h.face, hw.word] with hf hg he
  exact hg.amin.trans (hf.out hg he).2.1

variable [BeamOK]

lemma low : (view c).Null (c.raw f u).low := by
  refine null_of h.lf.cap ((raw_solution h.good.ok h.lf h.disk).bounds.env.low.cap) ?_
  intro x hx a'
  rw [← neg_neg a']
  unfold Entry.low
  have T := (lf_obs hx).raw h.good.ok h.lf
  simp only [field, LinearMap.coe_mk, AddHom.coe_mk] at T
  refine T.plain (x := fun _ => u) h.disk₂ ?_
  intro l w hw
  apply Ev.const_iff.mp
  evt [h.forward hw, h.face, hw.word] with hf hg he
  exact hf.low hg he

lemma pay {i : ℋ Addr} (hi : Ev (i ∈ c.slots)) {n : ℋ ℤ}
    (kill : ∀ {l : ℕ} {w : ℋ (Fin l → Spot)}, Bill c (c.note i n) (fun _ => u) a' w → False) :
    K.Pays a' (cut_raw c f u i n) := by
  intro x
  have T := (Obs.slot (n := n) hi (Ev.all rfl) x).raw h.good.ok h.lf
  simp only [cut_apply] at T
  unfold cut_raw
  exact T.plain (x := fun _ => u) h.disk₂ kill

lemma vanish {i : ℋ Addr} (hi : Ev (i ∈ c.slots)) {n : ℋ ℤ}
    (kill : ∀ {a' : ℝ} {l : ℕ} {w : ℋ (Fin l → Spot)},
      Bill c (c.note i n) (fun _ => u) a' w → False) :
    K.Vanish (cut_raw c f u i n) := by
  intro x a'; rw [← neg_neg a']
  exact h.pay hi kill x

lemma safe : Safe (e-a) (N*q-1000) (cut_raw c f u M.out) := by
  have hh := (raw_solution h.good.ok h.lf h.disk).ends.finish _ h.good.slot
  refine hh.renew fun _ => h.pay h.good.slot ?_
  intro l w hw
  linarith only [h.paid hw (h.length hw)]

lemma high : Bonus M.m (N*q+b-1000) (cut_raw c f u M.out) := by
  intro n hn
  refine h.pay h.good.slot ?_
  intro l w hw
  obtain ⟨he, hs⟩ := h.exact_list hw (h.length hw)
  apply Ev.const_iff.mp
  evt [h.forward hw, h.face, hw.word, hn, hs] with hf hg hw hn hs
  obtain ⟨_, many, sharp⟩ := hf.out hg hw
  exact hn (sharp.mpr ⟨(he.le.trans hg.amin).antisymm many, hs⟩)

lemma out_positive : Positive M.m (cut_raw c f u M.out) := by
  intro n hn
  refine h.vanish h.good.slot ?_
  intro a' l w hw; apply Ev.const_iff.mp
  evt [h.forward hw, h.face, hw.word, hn] with hf hg hw hn
  exact (hf.out hg hw).1.not_ge hn

lemma side_positive {i : ℋ Addr} (hi : Ev (i ∈ M.A)) (hne : Ev (i ≠ M.out)) :
    Positive (M.tone i) (cut_raw c f u i) := by
  intro n hn
  have hs : Ev (i ∈ c.slots) := by
    evt [h.good.inputs hi] with hi
    exact c.inputs_sub hi
  refine h.vanish hs ?_
  intro a' l w hw; apply Ev.const_iff.mp
  evt [h.forward hw, h.face, hw.word, hne, hn] with hf hg hw hne hn
  exact (hf.else_pos hg hw hne).2.not_ge hn

lemma dark {i : ℋ Addr} (hi : Ev (i ∈ c.slots)) (hne : Ev (i ≠ M.out)) (ha : Ev (i ∉ M.A)) :
    K.TrVanish (cut_raw c f u i) := by
  intro n
  refine h.vanish hi ?_
  intro a' l w hw; apply Ev.const_iff.mp
  evt [h.forward hw, h.face, hw.word, hne, ha] with hf hg hw hne ha
  exact ha (hf.else_pos hg hw hne).1

omit [BeamOK] in
lemma exact_spots (hw : Bill c (M.goal c) (fun _ => u) a' w) :
    Ev (∀ j, w j ∈ M.spots) := by
  evt [h.forward hw, h.face, hw.word] with hf hg hw
  exact fun j => Or.inl ⟨hf.slot j, ((hf.out hg hw).2.2.mp rfl).2 j⟩

lemma clip {L : ℋ (Entry →ₗ[ℂ] Val)} (hl : Obs c (M.goal c) @L) :
    L (c.raw f u) ≈ₖ L (c.raw f (keep (fun _ => u) M.spots true)) := by
  intro a'
  rw [← neg_neg a']
  exact (hl.raw h.good.ok h.lf).strip (x := fun _ => u) h.disk₂ _ (fun hw => h.exact_spots hw)

lemma fund :
    K.Similar (cut_raw c f u M.out M.m)
      (cut_raw c f (keep (fun _ => u) M.spots true) M.out M.m) := by
  refine similar_of fun y => ?_
  simpa only [cut_apply, cut_raw] using h.clip (h.good.cut y)

end Sun

variable [BeamOK] {q b : ℝ} {f : ℋ LF} {u : ℋ Feed} {i : ℋ Addr} {s : ℋ ℤ}

lemma one_heard (h : Sun c (.one i s) 1 e q b f u) (hi : Ev (i ∈ c.inputs)) :
    Heard c (.one i s) (c.raw f u) (c.response f i s (u i s)) (-(q+b-1000)) := by
  constructor
  · intro x hx
    have hc := h.clip (h.good.space hx)
    simp only [field, LinearMap.coe_mk, AddHom.coe_mk, keep_one] at hc
    simp only [Mask.charge, Mask.one] at hc
    have hn := (responseLaw h.good.ok (i := i) (n := s) hi h.good.out e).small h.lf
      ((h.disk _ hi).rapid s)
    have ho := of_null hn hx
    simp only [Pi.sub_apply] at ho
    simp only [Mask.charge, Mask.one]
    exact hc.trans ho _
  · intro r hr hne x hx
    have T := (Obs.space hr hx (Ev.all rfl)).raw h.good.ok h.lf
    simp only [field, LinearMap.coe_mk, AddHom.coe_mk] at T
    refine T.plain (x := fun _ => u) h.disk₂ ?_
    intro l w hw
    obtain ⟨he, hs⟩ := h.exact_list (ω := c.key r) (w := w) (by simpa using hw) hw.pos
    subst l
    apply Ev.const_iff.mp
    evt [h.forward hw, hw.word, hne, hs] with hf hw hne hs
    have hi : (w 0).1 = i := Finset.mem_singleton.mp (hf.slot 0)
    have hs : (w 0).2 = s := hs 0
    apply hne
    rw [← hw]
    simp [letters, Mask.goal, Mask.one, note, hi, hs]

lemma fund_one (h : Sun c (.one i s) 1 e q b f u)
    (hi : Ev (i ∈ c.inputs)) :
    K.Similar (c.give (c.raw f u) i s) (c.pass f i s (u i s)) := by
  have hc := h.fund
  simp only [keep_one, cut_raw] at hc
  simp only [Mask.one] at hc
  exact hc.trans ((passLaw h.good.ok hi (n := s) h.good.out e).small h.lf ((h.disk i hi).rapid s))

variable {g : ℋ Gate} {ep : ℋ ℤ} {r : ℋ Row}

lemma fund_row (h : Sun (gate g ep) (.row r 1) 3 e q b f u) :
    K.Similar (cut_raw (gate g ep) f u r.out 1) (rowOp f g ep r 1 (r.read 1 u)) := by
  have hc := h.fund
  simp only [keep_row, cut_raw] at hc
  simp only [Mask.row] at hc
  exact hc.trans (h.good.send_small h.lf .zero (v := r.read 1 u) fun i hi =>
    (h.disk i (h.good.inputs hi)).rapid _)

lemma row_ne (hg : OnBoard g) (hr : Ev (g.HasRow r)) (hi : Ev (i ∈ r.inputs)) : Ev (i ≠ r.out) := by
  evt [at_gate hg, hr, hi] with hg hr hi
  exact hg.wf.in_ne_out ((hg.row hr).inputs_subset hi) (hg.row hr).out_mem

end BP

-- end internal

/-! ## Results -/

public section

variable [Epoch]

namespace Cell

open Far (Row)
variable [BeamOK] {c : ℋ Cell} {i : ℋ Addr} {s : ℋ ℤ} {e q b : ℝ} {f : ℋ LF} {u : ℋ Feed}

/-- Exact first variation in powers, for a single harmonic load. -/
theorem response_pcoeff (hc : Ev c.Ok) (hf : BeamLF e f)
    (hi : Ev (i ∈ c.inputs)) (hs : Tone s) {v : ℋ Profile}
    (hv : K.Rapid (e-a) (20 + duration c) v) :
    (view c).Null
      (K.pcoeff .arc (fun t =>
        let z := c.solve f (t • pingFeed i s v) 0
        (z .bound).low + (z .act).wave) 1
       - (fun x => carrier.wave (.harm (c.port i) s) x • c.response f i s v x)) := /-impl-/
  BP.first_response (BP.good_one hc hi hs) hf hv

/-- One-sided propagation on a slot. In particular the wave agrees
with the linear response up to the bonus price. -/
theorem positive_one (hc : Ev c.Ok) (hf : BeamLF e f)
    (hi : Ev (i ∈ c.inputs)) (hs : Ev (s = 1 ∨ s = -1))
    (hq : 20 ≤ q) (hb : b ≤ q) (hu : Fed c.inputs e (q + duration c) u)
    (hp : Positive s (u i)) (hB : Bonus s (q + duration c + b) (u i))
    (hz : ∀ j : ℋ Addr, Ev (j ∈ c.inputs) → Ev (j ≠ i) → K.TrVanish (u j)) :
    (view c).Null (c.raw f u).low ∧
    Positive s (c.give (c.raw f u) i) ∧
    Bonus s (q+b-1000) (c.give (c.raw f u) i) ∧
    K.Similar (c.give (c.raw f u) i s) (c.pass f i s (u i s)) ∧
    (∀ j : ℋ Addr, Ev (j ∈ c.slots) → Ev (j ≠ i) → K.TrVanish (c.give (c.raw f u) j)) ∧
    ∀ x : ℋ (X 4), (view c).has x →
      K.Bd (-(q+b-1000)) ((c.raw f u).wave x -
        carrier.wave (.harm (c.port i) s) x • c.response f i s (u i s) x) := /-impl-/ by
  have h : BP.Sun c (.one i s) 1 e q b f u := {
    face := by evt [cellNet, hc, hi, hs]; exact BP.face_one hc hi hs
    lf := hf
    data := hu
    pos := fun _ hj n hn => (hp n hn).congr (by evt [hj]; rw [Finset.mem_singleton.mp hj])
    extra := fun _ hj n hn => (hB n hn).congr (by evt [hj]; rw [Finset.mem_singleton.mp hj])
    off := fun j hj hn => hz j hj (by simpa [BP.Mask.one] using hn)
    floor := hq
    bonus := hb
  }
  refine ⟨h.low, h.out_positive, ?_, BP.fund_one h hi, ?_, ?_⟩
  · simpa [BP.Mask.one, BP.cut_raw] using h.high
  · exact fun _ hj hn => h.dark hj hn (by simpa [BP.Mask.one] using hn)
  · exact (BP.one_heard h hi).wave h.good (raw_solution hc hf h.disk).bounds.env

/-- One-sided propagation through a bare row load (also allowing
higher harmonics). Here the output price takes an arity factor 3. -/
theorem positive_row {g : ℋ Gate} (hg : OnBoard g) (ep : ℋ ℤ) (hf : BeamLF e f)
    {r : ℋ Row} (hr : Ev (g.HasRow r))
    (hq : 20 ≤ q) (hb : b ≤ q) (hu : Fed g.ins e q u)
    (hp : ∀ j : ℋ Addr, Ev (j ∈ r.inputs) → Positive (r.tone 1 j) (u j))
    (hB : ∀ j : ℋ Addr, Ev (j ∈ r.inputs) → Bonus (r.tone 1 j) (q+b) (u j))
    (hz : ∀ j : ℋ Addr, Ev (j ∈ g.ins) → Ev (j ∉ r.inputs) → K.TrVanish (u j)) :
    let c : ℋ Cell := gate g ep
    let G : ℋ Feed := c.give (c.raw f u)
    (view c).Null (c.raw f u).low ∧
    Positive 1 (G r.out) ∧ Safe (e-a) (3*q-1000) (G r.out) ∧
    Bonus 1 (3*q+b-1000) (G r.out) ∧
    K.Similar (G r.out 1) (rowOp f g ep r 1 (r.read 1 u)) ∧
    (∀ j : ℋ Addr, Ev (j ∈ r.inputs) → Positive (r.tone 1 j) (G j)) ∧
    (∀ j : ℋ Addr, Ev (j ∈ c.slots) → Ev (j ≠ r.out) → Ev (j ∉ r.inputs) →
      K.TrVanish (G j)) := /-impl-/ by
  dsimp only
  have he : Ev ((gate g ep).inputs ⊆ g.ins) := by
    evt [BP.at_gate hg] with h
    rw [h.inputs]
  have hd : duration (gate g ep) = 0 := duration_none (Ev.all rfl)
  have h : BP.Sun (gate g ep) (.row r 1) 3 e q b f u := {
    face := by evt [BP.at_gate hg, hr] with h hr; exact BP.face_row h hr _
    lf := hf
    data := by rw [hd, add_zero]; exact hu.subset he
    pos := hp
    extra := by rw [hd, add_zero]; exact hB
    off := fun j hj => hz j (by evt [he, hj]; exact he hj)
    floor := hq
    bonus := hb
  }
  refine ⟨h.low, h.out_positive, ?_, ?_, BP.fund_row h,
    fun _ hj => h.side_positive hj (BP.row_ne hg hr hj), fun _ => h.dark⟩
  · simpa [BP.Mask.row, BP.cut_raw] using h.safe
  · simpa [BP.Mask.row, BP.cut_raw] using h.high

end Cell

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
