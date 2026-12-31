module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Receipt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Chart
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Corner.CornerPair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits

/-!
# Cell rectangles suffice to compute triangle values
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup
open scoped Topology

namespace Station

open scoped ENNReal

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [LinearOrder ι]
  {K : WordKit}

variable {f : Profile G}

omit [LinearOrder ι] in
theorem Bid.Small.fair {b : Bid G ι} (h : b.Small f) : b.Fair f := by
  obtain ⟨s, t, e, r, h⟩ := h
  have (s : Strip G) (z) :
      s.profile z ≤ (closure s.cell.set).indicator (fun _ => s.age) z := by
    rw [Strip.profile_apply]
    by_cases hz : z ∈ s.cell.set
    · rw [indicator_of_mem hz, indicator_of_mem (subset_closure hz)]
    · rw [indicator_of_notMem hz]
      exact indicator_nonneg (fun _ _ => s.pos.le) z
  exact ⟨_, _, s.pos, t.pos, _, _, s.cell.isCompact, t.cell.isCompact,
    by rw [e]; exact this s, by rw [r]; exact this t, h⟩

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
theorem testAt_iff (hf : LowerSemicontinuous f) (a b : ℝ) (z : TimeGroup G) :
    TestAt f a b z ↔ b + a / scale z < f z := by
  constructor
  · rintro ⟨_, hc, he⟩
    exact hc.trans_le he.self_of_nhds
  · intro h
    obtain ⟨_, hc, hd⟩ := exists_between h
    exact ⟨_, hc, (hf z _ hd).mono (fun _ hx => hx.le)⟩

private theorem cover [T2Space G]
    {s u : Set (TimeGroup G)} {a : ℝ} (ha : 0 < a)
    (hs : IsCompact s) (hu : IsOpen u) (hsu : s ⊆ u)
    (h : ∀ z, f z ≤ s.indicator (fun _ => a) z) :
    ∃ t : Finset (Strip G), f ≤ t.sup Strip.profile ∧
      ∀ b ∈ t, b.age = a ∧ closure b.cell.set ⊆ u := by
  classical
  let B := {b : Strip G // b.age = a ∧ closure b.cell.set ⊆ u}
  obtain ⟨r, hr⟩ := hs.elim_finite_subcover (fun b : B => b.val.cell.set)
    (fun b => b.val.cell.isOpen) (by
      intro z hz
      obtain ⟨c, hc, hcu⟩ := Cell.exists_mem (hu.mem_nhds (hsu hz))
      exact mem_iUnion.mpr ⟨⟨⟨c, a, ha⟩, rfl, hcu⟩, hc⟩)
  let t := r.image Subtype.val
  refine ⟨t, ?_, by simp only [t, Finset.forall_mem_image]; exact fun b _ => b.property⟩
  intro z
  refine (h z).trans ?_
  by_cases hz : z ∈ s
  · rw [indicator_of_mem hz]
    obtain ⟨b, hb, hbz⟩ := mem_iUnion₂.mp (hr hz)
    have : b.val.profile ≤ t.sup Strip.profile := Finset.le_sup (Finset.mem_image_of_mem _ hb)
    specialize this z
    rwa [Strip.profile_apply, indicator_of_mem hbz, b.property.1] at this
  · rw [indicator_of_notMem hz]
    exact Profile.nonneg _ _

omit [LinearOrder ι] in
theorem Bid.Fair.grid [T2Space G] {b : Bid G ι} (h : b.Fair f) :
    ∃ s t : Finset (Strip G),
      b.left ≤ s.sup Strip.profile ∧
      b.right ≤ t.sup Strip.profile ∧
      ∀ c ∈ s, ∀ d ∈ t, Test f c d := by
  obtain ⟨x, y, hx, hy, s, t, hs, ht, hL, hR, h⟩ := h
  have ho : IsOpen {z : TimeGroup G | TestAt f x y z} := by
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨c, hc, he⟩
    obtain ⟨v, hv, hvo, hz⟩ := mem_nhds_iff.mp he
    have hu : IsOpen {w : TimeGroup G | y + x / scale w < c} :=
      isOpen_lt (continuous_const.add (continuous_const.div continuous_scale
        (fun z => (scale_pos z).ne'))) continuous_const
    refine ⟨_, ?_, hu.inter hvo, hc, hz⟩
    intro w hw
    exact ⟨c, hw.1, mem_of_superset (hvo.mem_nhds hw.2) hv⟩
  obtain ⟨u, v, hu, hv, hsu, htv, huv⟩ := generalized_tube_lemma hs ht
    (ho.preimage (continuous_snd.mul continuous_fst.inv)) (fun _ hr => h _ hr.1 _ hr.2)
  obtain ⟨_, hl, hc⟩ := cover hx hs hu hsu hL
  obtain ⟨_, hr, hd⟩ := cover hy ht hv htv hR
  refine ⟨_, _, hl, hr, ?_⟩
  intro c h d g r hr z hz
  rw [(hc c h).1, (hd d g).1]
  exact huv (show (r, z) ∈ u ×ˢ v from ⟨(hc c h).2 hr, (hd d g).2 hz⟩)

variable (A : Station G ι K) (p q : Slice G ι)

theorem ask_sup (m : A.MDS) (i : ι) (f g : Profile G) :
    A.ask p i (f ⊔ g) = A.ask p i f ⊔ A.ask p i g := by
  simp only [ask, ← m.sup]
  congr 1
  ext j x
  by_cases h : i = j <;> simp [h, add_sup]

theorem ask_bot (i : ι) : A.ask p i ⊥ = A.rootSlot p := by
  change A.ask p i 0 = _
  simp [ask, rootSlot]

private theorem via_grid {L : Type} [SemilatticeSup L]
    (g : Profile G → L) (sup : ∀ x y, g (x ⊔ y) = g x ⊔ g y)
    {x s} (hx : x ≤ Finset.sup s Strip.profile)
    {Z} (bot : g ⊥ ≤ Z) (pieces : ∀ c ∈ s, g c.profile ≤ Z) :
    g x ≤ Z := by
  classical
  have hm : Monotone g := fun _ _ h => by rw [←sup_eq_right, ← sup, sup_of_le_right h]
  refine (hm hx).trans ?_
  clear hx
  induction s using Finset.induction_on with
  | empty => exact bot
  | @insert c s _ ih =>
    rw [Finset.sup_insert, sup]
    exact sup_le (pieces _ (Finset.mem_insert_self ..))
      (ih fun _ h => pieces _ (Finset.mem_insert_of_mem h))

private theorem box_reduce (m : A.MDS) (i : ι)
    {x y : Profile G} {s t : Finset (Strip G)}
    (hx : x ≤ s.sup Strip.profile) (hy : y ≤ t.sup Strip.profile)
    {Z : Corner.P K (p.w.pair q.w)} (lo : A.vault p q ≤ Z)
    (grid : ∀ c ∈ s, ∀ d ∈ t, A.box p q ⟨i, c.profile, d.profile⟩ ≤ Z) :
    A.box p q ⟨i, x, y⟩ ≤ Z := by
  refine via_grid (fun x => Corner.pair (A.ask p i x) (A.ask q i y))
    (by intros; rw [A.ask_sup _ m, Corner.sup_pair]) hx ?_ ?_
  · rw [ask_bot]
    exact le_trans inf_le_left (le_sup_left.trans lo)
  intro c hc
  refine via_grid (fun y => Corner.pair (A.ask p i c.profile) (A.ask q i y))
    (by intros; rw [A.ask_sup _ m, Corner.pair_sup]) hy ?_ (grid c hc)
  rw [ask_bot]
  exact le_trans inf_le_right (le_sup_right.trans lo)

theorem fair_boxes [T2Space G] (m : A.MDS) {b : Bid G ι} (h : b.Fair f) :
    ∃ r : Finset (Bid G ι), (∀ d ∈ r, d.Small f) ∧ A.box p q b ≤ A.pot p q r := by
  classical
  obtain ⟨s, t, hx, hy, hs⟩ := h.grid
  let mk : Strip G × Strip G → Bid G ι :=
    fun x => ⟨b.epoch, x.1.profile, x.2.profile⟩
  refine ⟨(s ×ˢ t).image mk, ?_, A.box_reduce p q m b.epoch hx hy le_sup_left ?_⟩
  · simp only [Finset.forall_mem_image]
    rintro ⟨c, d⟩ h
    obtain ⟨hc, hd⟩ := Finset.mem_product.mp h
    exact ⟨_, _, rfl, rfl, hs c hc d hd⟩
  · intro c hc d hd
    exact le_sup_of_le_right (Finset.le_sup (show mk (c, d) ∈ _ from
      Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hc, hd⟩)))

theorem pot_mono : Monotone (A.pot p q) := by
  intro s t h
  exact sup_le_sup le_rfl (Finset.sup_mono h)

theorem payout_mono {s t} (h : A.pot p q s ≤ A.pot p q t) :
    A.payout p q s ≤ A.payout p q t :=
  mul_le_mul_of_nonneg_left
    (sub_le_sub_right (by
      rcases h.eq_or_lt with e | e
      · exact e ▸ le_rfl
      · exact ((K.sys _).strict e).le) _)
    (mul_nonneg (stationSize_pos _).le (stationSize_pos _).le)

theorem fair_pot [T2Space G] (m : A.MDS)
    {s : Finset (Bid G ι)} (h : ∀ b ∈ s, b.Fair f) :
    ∃ t : Finset (Bid G ι), (∀ b ∈ t, b.Small f) ∧ A.pot p q s ≤ A.pot p q t := by
  classical
  choose! r hr er using fun b hb => A.fair_boxes p q m (h b hb)
  refine ⟨s.biUnion r, ?_, sup_le le_sup_left (Finset.sup_le ?_)⟩
  · intro d hd
    obtain ⟨b, hb, hd⟩ := Finset.mem_biUnion.mp hd
    exact hr b hb d hd
  · intro b hb
    refine (er b hb).trans (A.pot_mono p q ?_)
    intro d hd
    exact Finset.mem_biUnion.mpr ⟨b, hb, hd⟩

theorem fair_isLUB [T2Space G] (m : A.MDS) {u}
    (h : IsLUB (A.payouts p q (Bid.Small f)) u) :
    IsLUB (A.payouts p q (Bid.Fair f)) u := by
  constructor
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨t, ht, hst⟩ := A.fair_pot p q m hs
    exact (A.payout_mono p q hst).trans (h.1 ⟨t, ht, rfl⟩)
  · intro v hv
    refine h.2 ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hv ⟨s, fun _ hb => (hs _ hb).fair, rfl⟩

end Station
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
