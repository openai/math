module
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.LeafLaw
import OAI.NumberTheory.HeckeWeil.Money

/-! The search budget inequality for deterministic transcripts. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Search

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.M.Gauss MeasureTheory Set

/-- No separation on the whole family via a common event. -/
def Unsplit {K U : Type*} (keys : U → Set K) (event : U → Set (Sample K)) : Prop :=
  ∀ {p : U → Prop} {a}, MeasurableSet[fields (⋂ u, keys u)] a →
    (∀ u, ∀ ω ∈ event u, p u ↔ ω ∈ a) → ∀ u v, p u → p v

lemma separates_of_unsplit {K U : Type*} {keys : U → Set K} {event : U → Set (Sample K)}
    (h : ∀ s : Finset U,
      Unsplit (fun u : s => keys u) (fun u => event u) → ∀ x y : s, x.val = y.val) :
    Separates keys event := by
  intro s card
  obtain ⟨x, hx, y, hy, ne⟩ := Finset.one_lt_card.mp card
  have ns := mt (fun p => h s p ⟨x, hx⟩ ⟨y, hy⟩) ne
  unfold Unsplit at ns
  push Not at ns
  obtain ⟨p, a, m, e, u, v, hu, hv⟩ := ns
  refine ⟨fun i => ∀ hi : i ∈ s, p ⟨i, hi⟩, a, ⟨u, u.prop, fun _ => hu⟩,
    ⟨v, v.prop, fun hp => hv (hp v.prop)⟩, ?_, ?_⟩
  · refine fields_mono ?_ _ m
    exact fun _ hx => mem_iInter₂.mpr fun i hi => mem_iInter.mp hx ⟨i, hi⟩
  · intro i hi ω he
    exact ⟨fun hp => (e _ ω he).mp (hp hi), fun ha _ => (e _ ω he).mpr ha⟩

variable {g n k : ℕ}

section
variable {C : Type} (time : C → Duration g n)

lemma outcome_pos (d) : 0 < outcome time d := by
  cases d with
  | inl => exact Nat.succ_pos _
  | inr c => exact tick_pos (time c).prop

lemma outcome_le (d) : outcome time d ≤ horizon g n + 1 := by
  cases d with
  | inl => exact le_rfl
  | inr c => exact Nat.le_succ_of_le (tick_le (time c).prop)

lemma span_eq_min (d) : span time d = min (outcome time d) (horizon g n) := by
  cases d with
  | inl => simp [span, outcome]
  | inr c => exact (min_eq_left (tick_le (time c).prop)).symm

lemma Packet.ok_iff {ι : Type*} [Fintype C] (P : Packet g n ι C)
    {ω} (h : ω ∈ P.win k) (d) {q} (hq : q ∈ ticks (span P.time d)) :
    q < outcome P.time d ↔ ω ∈ (P.route d).ok k q := by
  cases d with
  | inl i =>
    exact iff_of_true (Nat.lt_succ_of_le (tick_le hq)) (P.win_pass h i q hq)
  | inr c =>
    have fail := P.win_fail h c
    rcases (tick_le hq : q ≤ (P.time c).val).eq_or_lt with eq | lt
    · subst q
      exact iff_of_false (lt_irrefl _) ((P.route _).miss fail)
    · exact iff_of_true lt (fail.2 q (ticks_mono (tick_le (P.time c).prop) hq) lt)

end

variable [FlagTheory.{1}] {j : Scale g} {L R : Type 1} [RankLat L] [RankLat R]
  {S : Stage L R n k j} {U : Type} {C : U → Type} [∀ u, Fintype (C u)]
  {r : (u : U) → Leaf L g n k (C u)} {D : U → Decoder L (Factor g n)}

lemma Unsplit.consensus
    (h : Unsplit (fun u => (D u).keys) (fun u => ((r u).scene S (D u)).event))
    (ready : ∀ u, (r u).Ready j S.f (D u)) :
    Consensus r := by
  let P (u : U) := (r u).packet S (D u)
  constructor
  · intro same u v
    have le (x y) : (r y).bin ≤ (r x).bin := by
      let b := (r x).bin
      have m : MeasurableSet[fields (⋂ z, (D z).keys)] ((P x).lit b) :=
        measurableSet_le measurable_const
          (Sensor.marked_inter (s := (r x).marker b) fun z => by
            rw [same x z]; exact ((ready z).markers b).marked).meas
      refine h (p := fun z => (r z).bin ≤ b) m ?_ x y le_rfl
      intro z ω he
      have e : (P x).lit b = (P z).lit b := by
        simp only [Beacon.lit, P, Leaf.packet, same x z]
      rw [e]
      exact (P z).win_bin he b
    exact (le v u).antisymm (le u v)
  · intro d hi same u v
    let out z := outcome (r z).time (d z)
    have : Nonempty U := ⟨u⟩
    obtain ⟨x, low⟩ : ∃ x, ∀ z, out x ≤ out z := by
      obtain ⟨x, e⟩ := Nat.sInf_mem (range_nonempty out)
      exact ⟨x, fun z => e.trans_le (Nat.sInf_le ⟨z, rfl⟩)⟩
    suffices e : ∀ y, out y = out x from (e u).trans (e v).symm
    intro y
    apply (low y).antisymm'
    by_contra! gt
    let q := out x
    have ql : q ≤ horizon g n := Nat.lt_succ_iff.mp (gt.trans_le (outcome_le ..))
    have len z : q ≤ span (r z).time (d z) := by
      rw [span_eq_min]
      exact le_min (low z) ql
    have test z t (ht : t ∈ ticks q) :=
      same x z t (ticks_mono (len x) ht) (ticks_mono (len z) ht)
    have qm z : q ∈ (r z).steps (d z) := Finset.mem_Icc.mpr ⟨outcome_pos .., len z⟩
    have m := ((P x).route (d x)).ok_meas k (a := q)
      (m := fields (⋂ z, (D z).keys)) (fun t ht =>
        measurable_const.mul (Sensor.marked_inter (s := (r x).probe (d x) t) fun z => by
          rw [test z t ht]
          exact ((ready z).probes _ t (ticks_mono (len z) ht)).marked).meas)
    refine lt_irrefl q (h (p := fun z => q < out z) m ?_ y x gt)
    intro z ω he
    rw [Route.ok_eq _ ((P z).route (d z)) _ _ (hi x z)]
    · exact (P z).ok_iff he _ (qm z)
    · intro t ht
      simp only [P, Leaf.packet, test z t ht]

lemma Tree.sep (h : Tree r) (ready : ∀ u, (r u).Ready j S.f (D u)) :
    Separates (fun u => ((r u).scene S (D u)).keys) (fun u => ((r u).scene S (D u)).event) :=
  separates_of_unsplit fun s us => h (fun u : s => u.val)
    (us.consensus (C := fun u : s => C u.val)
      (D := fun u => D u.val) (r := fun u => r u.val) (S := S)
      (fun u => ready u.val))

omit [FlagTheory] in
lemma Fine.fee_nonneg (h : Fine g k) {price} (nn : 0 ≤ price) : 0 ≤ fee g k price := by
  unfold fee
  have : 0 ≤ pay k := by money only [h.big]
  exact mul_nonneg (pow_nonneg this _) (mul_nonneg (sub_nonneg.mpr h.ηlt.le) nn)

variable (S)

lemma Leaf.charge_nonneg {C : Type} [Fintype C] (l : Leaf L g n k C) :
    0 ≤ l.charge S.price :=
  mul_nonneg (Load.mass_nonneg ..) (S.env.fee_nonneg S.price_nonneg)

lemma Stage.budget [Fintype U] (tree : Tree r) (good : ∀ u, (r u).Good j S.f) :
    ∑ u, (r u).charge S.price * ((r u).earn j S.rent - η k) ≤ S.value + η k * S.W := by
  choose D ready using good
  let q u := S.b - (r u).earn j S.rent
  have fl u : S.a ≤ q u + η k := by
    dsimp [q]
    linarith only [(ready u).earn_le, S.env.ηpos]
  have h := S.intent.two (S := fun u => (r u).scene S (D u)) (q := q)
    (tree.sep ready) (fun u => (ready u).scene_win) (fun u => (ready u).weight)
    (fun u => (ready u).cap le_sup_left) (fun u => (ready u).cap le_sup_right)
    (S.var S.cap₁) (S.var S.cap₂) S.at_le S.tb fl
  rw [S.diag, S.diag] at h
  refine le_trans ?_ (h.trans (add_le_add le_rfl S.exception_cost))
  exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
    (le_max_of_le_left (by unfold q; linarith)) ((r u).charge_nonneg S)

end OAI.NumberTheory.BSD.RADCOM.Find.Search
