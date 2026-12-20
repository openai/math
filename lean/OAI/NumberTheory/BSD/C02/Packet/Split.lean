module

public import OAI.NumberTheory.BSD.C02.Packet.Paint
public import OAI.NumberTheory.RankCircuits.DeskTheory.Core
public import OAI.NumberTheory.RankCircuits.WAPI

/-!
# Physical splitting with sector pads

To physically split the half-plane batch, spend a pad per sector (from
chamber desks). Their total entropy is full box size by the sector mass sum.
Then reveal the noisy sum (still bounded in a modestly enlarged box).
After this, sector confinement ensures the paint condition holds on
each shielded cell for the corresponding packet.

We can now reveal pads separately as packets; nothing remains at the end.
The desk grading rules account for both entropy and height.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Packet

open RankCircuits Spectrum DeskTheory
open scoped NumberField

variable {K : NF} {P : Press K} {L : Slot} {α β γ : Type}
variable {r : Request K} {j : Job K}
variable {x : Desk P α} {y : Desk P β}

/-! ## Preserving hue -/

section

variable [WAPI]

lemma Mark.carry {f : α → 𝓞 r.F} {g : β → 𝓞 r.F} {U}
    (h : Mark r U x f) (hu : InCell r U) (c : x.Carries f y g) : Mark r U y g :=
  fun v => World.TagRules.carries_tag (c v) hu.cell hu.span.hBd (h v)

lemma Dyed.carry {f : α → 𝓞 r.F} {g : β → 𝓞 r.F}
    (h : Dyed r x f) (c : x.Carries f y g) : Dyed r y g :=
  fun hu => (h hu).carry hu c

omit [WAPI] in
lemma Fenced.carry {s : Sector} {f : α → γ} {g : β → γ}
    (h : Fenced s x f) (c : x.Carries f y g) : Fenced s y g :=
  fun n hn => (h n hn).carry c

lemma Hue.carry {i : j.I} {f : α → 𝓞 j.req.F} {g : β → 𝓞 j.req.F}
    (h : Hue j i x f) (c : x.Carries f y g) : Hue j i y g :=
  ⟨h.fence.carry c, fun hu hs => (h.mark hu hs).carry hu c⟩

end

lemma Fenced.comp {s : Sector} {f : α → β} (h : Fenced s x f) (g : β → γ) :
    Fenced s x (g ∘ f) :=
  fun n hn => (h n hn).comp g

def Silent (U : Set Plane) (x : Desk P α) (f : α → β) :=
  ∀ (v : K.Pl) (g : β → Ainf v.1), (x.world v).proj flat U (g ∘ f) = 0

lemma Fenced.silent {s : Sector} {f : α → β} (h : Fenced s x f)
    {U : Set Plane} (hu : IsCell U) (hp : PosBand U) (hs : s.Shield U) :
    Silent U x f := by
  obtain ⟨n, hn, t⟩ := hs
  exact fun v g => h n hn v U hu hp t g

lemma Silent.off {F : NF} {U} {f : α → 𝓞 F} (h : Silent U x f) (v : K.Pl) :
    (x.world v).M.oe flat U ((x.world v).signal f) = 0 := by
  let b := NumberField.RingOfIntegers.basis F
  apply Over.ext b
  intro i
  rw [Model.coord_oe, World.coord_signal, map_zero]
  exact h v (fun a => b.repr a i)

lemma Silent.mark {U} {f : α → 𝓞 r.F} (h : Silent U x f) :
    Mark r U x f := by
  intro v
  rw [World.Tag, h.off]
  exact zero_mem _

/-- If the total signal vanishes forward, a band mark on the dye input
passes to each fenced pad. -/
lemma separate {f : α → 𝓞 j.req.F} {g : j.I → α → 𝓞 j.req.F}
    (hf : Dyed j.req x f) (hg : ∀ i, Fenced (j.sector i) x (g i))
    (hz : x.Vanish (f + ∑ i, g i)) (i : j.I) : Hue j i x (g i) := by
  refine ⟨hg i, ?_⟩
  intro U hu hs v
  have h : Silent U x (f + ∑ i, g i) := fun _ => hz _ flat _ hu.cell hu.span
  have z := h.off v
  rw [map_add, map_sum, map_add, map_sum, Fintype.sum_eq_single i] at z
  · rw [World.Tag, eq_neg_of_add_eq_zero_right z]
    exact neg_mem (hf hu v)
  · intro k nk
    exact ((hg k).silent hu.cell hu.span (hs k nk)).off v


/-! ## Extracting wafers by grading -/

/-- Lane set not yet synchronized. -/
structure Spool (P : Press K) (r : Request K) where
  L : Slot
  w : Wafer P r L

def Hued (j : Job K) (i : j.I) (w : Wafer P j.req L) :=
  ∀ l, Hue j i w.desk (w.lane l)

namespace Print

variable [WAPI]

lemma pour {i : j.I} {f : α → L → 𝓞 j.req.F}
    (hm : ∀ a l, f a l ∈ j.req.brick)
    (hf : ∀ l, Hue j i x (fun a => f a l))
    {r ε : ℝ} (b : Block x f r ε) :
    ∃ a : Spool P j.req,
      Hued j i a.w ∧
      Fintype.card L * a.w.rate = x.H f ∧
      Fintype.card L * a.w.weight ≤ r + ε := by
  let w : Wafer P j.req (Slot.of b.I * L) := {
    α := b.I → Set.range f
    desk := b.y
    read := fun z p => (z p.1).val p.2
    inj := fun _ _ h =>
      funext fun u => Subtype.ext (funext fun l => congrFun h (u, l))
    mem := fun z p => by
      obtain ⟨a, ha⟩ := (z p.1).prop
      rw [← ha]
      exact hm _ _ }
  refine ⟨⟨_, w⟩, fun p => (hf p.2).carry ((b.carry p.1).comp (fun y => y p.2)), ?_, ?_⟩
  · change _ * w.rate = _
    rw [Wafer.rate, Slot.card_mul, Nat.cast_mul, ← div_div,
      mul_div_cancel₀ _ (by positivity)]
    exact (div_eq_iff (by positivity)).mpr (b.e.trans (mul_comm ..))
  · change _ * w.weight ≤ _
    rw [Wafer.weight, Slot.card_mul, Nat.cast_mul, ← div_div,
      mul_div_cancel₀ _ (by positivity)]
    exact b.ht_div


variable [Laws P]

/-- Drain all remaining signals in turn. The zero-entropy junk together
with them determines the desk symbol. -/
lemma drain (dummy : Spool P j.req)
    (g : j.I → α → L → 𝓞 j.req.F)
    (gm : ∀ i a l, g i a l ∈ j.req.brick)
    (s : Finset j.I)
    (gg : ∀ i l, Hue j i x (fun a => g i a l))
    (z : α → β) (hz : x.H z = 0)
    (inj : ∀ a b, z a = z b → (∀ i ∈ s, g i a = g i b) → a = b)
    {B : ℝ} (hB : x.ht < B) :
    ∃ w : j.I → Spool P j.req,
      (∀ i ∈ s, Hued j i (w i).w) ∧
      (∑ i ∈ s, Fintype.card L * (w i).w.rate) = x.e ∧
      (∑ i ∈ s, Fintype.card L * (w i).w.weight) < B := by
  classical
  induction s using Finset.induction_on generalizing x β B with
  | empty =>
    have iz : Function.Injective z := fun a b h => inj a b h (by simp)
    exact ⟨fun _ => dummy, by simp, by rw [Finset.sum_empty, ← x.H_inj iz, hz],
      by rw [Finset.sum_empty]; exact x.ht_nonneg.trans_lt hB⟩
  | @insert i s hi ih =>
    obtain ⟨k, r, ker, stock⟩ := Grading.reveal x (g i)
    obtain ⟨u, hu, ub⟩ := exists_between hB
    have cost : k.ht < u - r := lt_sub_iff_add_lt.mpr (ker.ht'.trans_lt hu)
    have ne : k.H (fun a => (z a, g i a)) = 0 := by
      refine le_antisymm ((k.ctx.ent_pair_le z (g i)).trans ?_) (k.H_nonneg _)
      have d : k.H z ≤ x.H z := (ker.dom.comp z).le_ent
      exact add_nonpos (d.trans hz.le) ker.trivial.le
    obtain ⟨w, tag, e, h⟩ := ih
      (fun i' l => (gg i' l).carry (ker.carry.comp (fun a => g i' a l)))
      _ ne (by
        intro a b h h'
        apply inj a b (congrArg Prod.fst h)
        intro i' hi'
        rcases Finset.mem_insert.mp hi' with rfl|m
        · exact congrArg Prod.snd h
        · exact h' i' m) cost
    obtain ⟨b⟩ := stock _ (sub_pos.mpr ub)
    obtain ⟨p, pt, pe, ph⟩ := pour (gm i) (gg i) b
    let W j := if j = i then p else w j
    have si : W i = p := ite_eq_left rfl
    have sj (j) (m : j ∈ s) : W j = w j := ite_eq_right (ne_of_mem_of_not_mem m hi)
    have sum (f : Spool P j.req → ℝ) :
        (∑ j ∈ insert i s, f (W j)) = f p + ∑ j ∈ s, f (w j) := by
      rw [Finset.sum_insert hi, si]
      exact congrArg _ (Finset.sum_congr rfl (fun _ m => congrArg f (sj _ m)))
    refine ⟨W, ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|m
      · rw [si]; exact pt
      · rw [sj j m]; exact tag j m
    · rw [sum (fun y => _ * y.w.rate), e, pe, ker.e, add_sub_cancel]
    · rw [sum (fun y => _ * y.w.weight)]
      exact (add_lt_add_of_le_of_lt ph h).trans_eq (by ring)

end Print


/-! ## Range charge -/

namespace Print

def bulk (j : Job K) (L : Slot) (N : ℕ+) : ℝ :=
  Fintype.card L * (j.req.F.deg * Real.log N)

def ample (j : Job K) : ℕ+ :=
  ⟨Fintype.card j.I + 1, Nat.succ_pos _⟩ * j.req.side

set_option backward.isDefEq.respectTransparency false in
lemma bulk_diff (j : Job K) (L : Slot) :
    Fintype.card L * j.req.yield (Fintype.card j.I) j.g =
      Fintype.card L * j.req.yield 0 j.g + bulk j L j.req.side - bulk j L (ample j) := by
  simp [Request.yield, bulk, ample]
  rw [Real.log_mul (by positivity) (by positivity)]
  ring

lemma log_card (j : Job K) (L : Slot) (N : ℕ+) :
    Real.log (Nat.card (L → j.req.basis.cube N)) = bulk j L N := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, Nat.cast_pow,
    Real.log_pow, j.req.basis.log_card_cube]
  rfl

lemma range_price [Laws P] (x : Desk P α)
    (z : α → L → 𝓞 j.req.F) {N : ℕ+} (hz : ∀ a l, z a l ∈ j.req.basis.cube N) :
    x.H z ≤ bulk j L N := by
  have := x.finite
  have := x.nonempty
  refine (x.H_le z).trans ?_
  rw [Config.rangeLog, ← log_card]
  refine Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr ?_)
  let enc (x : Set.range z) (l : L) : j.req.basis.cube N :=
    ⟨x.val l, by obtain ⟨_, a, rfl⟩ := x; exact hz a l⟩
  exact Nat.card_le_card_of_injective enc fun _ _ h =>
    Subtype.ext (funext fun l => congrArg Subtype.val (congrFun h l))


/-! ## Reveal after merge -/

def Lots (P : Press K) (c : Constants) (j : Job K) :=
  ∃ a : j.I → Spool P j.req,
    (∀ i, Hued j i (a i).w) ∧
    j.req.yield (Fintype.card j.I) j.g ≤ (∑ i, (a i).w.rate) ∧
    (∑ i, (a i).w.weight) < j.req.fee c j.g

variable {c : Constants}

lemma burst [WAPI] [Laws P] (dummy : Spool P j.req) (x : Desk P α)
    (f : α → L → 𝓞 j.req.F) (g : j.I → α → L → 𝓞 j.req.F)
    (fm : ∀ a l, f a l ∈ j.req.brick) (gm : ∀ i a l, g i a l ∈ j.req.brick)
    (inj : ∀ a b, f a = f b → (∀ i, g i a = g i b) → a = b)
    (dye : ∀ l, Dyed j.req x (fun a => f a l))
    (fence : ∀ i l, Fenced (j.sector i) x (fun a => g i a l))
    (he : Fintype.card L * j.req.yield 0 j.g + bulk j L j.req.side ≤ x.e)
    (ht : x.ht < Fintype.card L * j.req.fee c j.g) :
    Lots P c j := by
  let z a := f a + ∑ i, g i a
  have price : x.H z ≤ bulk j L (ample j) := by
    apply range_price
    intro a l
    simp only [z, Pi.add_apply, Finset.sum_apply]
    exact j.req.basis.cushion (fm _ _) (fun i => gm i a l)
  obtain ⟨k, r, ker, _⟩ := Grading.reveal x z
  have stain (i : j.I) (l : L) : Hue j i k (fun a => g i a l) := by
    refine separate (Dyed.carry (dye l) (ker.carry.comp (fun a => f a l)))
      (g := fun i a => g i a l)
      (fun i => (fence i l).carry (ker.carry.comp (fun a => g i a l))) ?_ i
    have be : (fun a => f a l) + ∑ i, (fun a => g i a l) = (fun u => u l) ∘ z := by
      ext a : 1
      simp [z]
    change k.Vanish ((fun a => f a l) + _)
    rw [be]
    exact ker.vanish.comp _
  obtain ⟨w, tag, e, h⟩ := drain dummy g gm Finset.univ stain z ker.trivial (by
    intro a b eq hu
    have gg := fun i => hu i (Finset.mem_univ i)
    exact inj a b (by simpa [z, gg] using eq) gg)
    ((le_add_of_nonneg_right ker.nonneg).trans_lt (ker.ht'.trans_lt ht))
  have pos : (0 : ℝ) < Fintype.card L := by positivity
  refine ⟨w, fun i => tag i (Finset.mem_univ i),
    (mul_le_mul_iff_right₀ pos).mp ?_,
    (mul_lt_mul_iff_right₀ pos).mp ((Finset.mul_sum ..).trans_lt h)⟩
  rw [bulk_diff, Finset.mul_sum, e, ker.e]
  exact sub_le_sub he price

/-! ## Making the merged input -/

open Flow (Ctx)

lemma join [Laws P] {I : Type} [Fintype I] {β : I → Type}
    (y : ∀ i, Desk P (β i)) :
    ∃ z : Desk P (∀ i, β i),
      (∀ i, (y i).Carries id z (fun a => a i)) ∧
      z.e = ∑ i, (y i).e ∧
      z.ht ≤ ∑ i, (y i).ht := by
  let c : Ctx P.flow := .ofFamily (fun i => (y i).bundle)
  obtain ⟨z, h⟩ := Grading.merge c
  exact ⟨z, h.carry, (h.H id).trans c.ent_id, h.ht⟩

lemma juxtapose [Laws P] (x : Desk P α) (y : Desk P β) :
    ∃ z : Desk P (α × β),
      x.Carries id z Prod.fst ∧ y.Carries id z Prod.snd ∧
      z.e = x.e + y.e ∧ z.ht ≤ x.ht + y.ht := by
  obtain ⟨z, h⟩ := Grading.merge (x.ctx.prod y.ctx)
  refine ⟨z, h.carry (.inl ()), h.carry (.inr ()),
    (h.H id).trans (x.ctx.ent_prod y.ctx id id), h.ht.trans_eq ?_⟩
  change (∑ i : Unit ⊕ Unit, _) = _
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
  rfl

lemma lots [WAPI] [Laws P] (start : Starting P c) (j : Job K) :
    Lots P c j := by
  obtain ⟨L, w, dye, we, wh⟩ := start j.req j.g j.precision
  have pos : (0 : ℝ) < Fintype.card L := by positivity
  let Y := L → j.req.brick
  have : Nonempty j.req.brick := by
    obtain ⟨a, ha⟩ := j.req.basis.nonempty_cube j.req.side
    exact ⟨a,ha⟩
  choose y pad using fun i : j.I =>
    Angular.chamber (P := P) Y flat (j.sector i).normals (j.sector i).nz
  obtain ⟨p, ribs, pe, ph⟩ := join y
  have pe' : p.e = bulk j L j.req.side := by
    rw [pe]
    simp_rw [fun i => (pad i).e]
    change (∑ i, (j.sector i).mass * Real.log (Nat.card (L → j.req.basis.cube _))) = _
    rw [← Finset.sum_mul, j.partition.mass, one_mul, log_card]
  have ph' : p.ht ≤ 0 := by simpa [fun i => (pad i).ht] using ph
  obtain ⟨z, left, right, ze, zh⟩ := juxtapose w.desk p
  refine burst ⟨_,w⟩ z (fun a => w.read a.1) (fun i a l => a.2 i l)
    (fun _ => w.mem _) (fun i a l => (a.2 i l).prop)
    (fun _ _ eq ep => Prod.ext (w.inj eq)
      (funext fun i => funext fun l => Subtype.ext (congrFun (ep i) l)))
    (fun l => Dyed.carry (dye l) (left.comp (w.lane l))) ?_ ?_ ?_
  · intro i l
    have h : Fenced (j.sector i) (y i) id := (pad i).wall
    exact (h.carry ((ribs i).trans (right.comp (fun a => a i)))).comp
      (fun a : Y => (a l).val)
  · rw [ze, pe']
    exact add_le_add ((le_div_iff₀' pos).mp we) le_rfl
  · exact zh.trans_lt ((add_le_of_nonpos_right ph').trans_lt ((div_lt_iff₀' pos).mp wh))


/-! ## Synchronizing lanes -/

lemma widen [WAPI] [Laws P] {i : j.I} {w : Wafer P j.req L} (h : Hued j i w)
    {L' M : Slot} (e : L' ≃ L × M) :
    ∃ v : Wafer P j.req L',
      Hued j i v ∧ v.rate = w.rate ∧ v.weight ≤ w.weight := by
  obtain ⟨x, carry, xe, xh⟩ := join fun _ : M => w.desk
  let v : Wafer P j.req L' := {
    α := M → w.α
    desk := x
    read := fun a l => w.read (a (e l).2) (e l).1
    inj := by
      intro a b eq
      funext m
      apply w.inj
      funext l
      simpa using congrFun eq (e.symm (l,m))
    mem := fun _ _ => w.mem _ _ }
  have pos : (0 : ℝ) < Fintype.card M := by positivity
  have len : (Fintype.card L' : ℝ) = (Fintype.card M : ℝ) * Fintype.card L := by
    rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, mul_comm]
  refine ⟨v, fun l =>
    (h (e l).1).carry ((carry (e l).2).comp (w.lane (e l).1)), ?_, ?_⟩
  · change x.e / _ = w.desk.e / _
    rw [xe, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, len, mul_div_mul_left _ _ pos.ne']
  · change x.ht / _ ≤ w.desk.ht / _
    refine (div_le_div_of_nonneg_right xh (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, len, mul_div_mul_left _ _ pos.ne']

end Print

theorem all_wafers [WAPI] [Laws P] {c : Constants} (start : Starting P c)
    {I : Type} [Finite I] (j : I → Job K) :
    ∃ L : Slot, ∀ i,
      ∃ w : (j i).I → Wafer P (j i).req L,
        (∀ k, Hued (j i) k (w k)) ∧
        (j i).req.yield (Fintype.card (j i).I) (j i).g ≤ (∑ k, (w k).rate) ∧
        (∑ k, (w k).weight) < (j i).req.fee c (j i).g := by
  classical
  let := Fintype.ofFinite I
  choose a tag e h using fun i => Print.lots start (j i)
  let B (z : (i : I) × (j i).I) := (a z.1 z.2).L
  let L := Slot.of (∀ z, B z)
  refine ⟨L, ?_⟩
  intro i
  choose w hw we wh using fun k =>
    Print.widen (tag i k) (L' := L)
      (M := Slot.of (∀ z : {z : (i : I) × (j i).I // z ≠ ⟨i,k⟩}, B z))
      (Equiv.piSplitAt ⟨i,k⟩ (fun z => (B z).carrier))
  exact ⟨w, hw,
    (e i).trans_eq (Finset.sum_congr rfl fun k _ => (we k).symm),
    (Finset.sum_le_sum (fun k _ => wh k)).trans_lt (h i)⟩

end OAI.NumberTheory.BSD.C02.Packet
