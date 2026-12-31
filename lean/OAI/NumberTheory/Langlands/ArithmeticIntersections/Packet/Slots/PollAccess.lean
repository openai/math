module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.PollLace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.MenuGeneration
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.AccessStrip

/-!
# Access extends to all epochs and cuts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}

namespace Slots

open Langlands

variable {A : Slots G ι S} {p q : Pack}

namespace MenuIndisc

/-- Moving a final epoch against finitely many earlier votes. -/
private theorem shift (d : A.MenuIndisc) (w : Finset (Vote G ι))
    {i j} (hi : ∀ v ∈ w, v.i < i) (hj : ∀ v ∈ w, v.i < j)
    (s t : Strip G) :
    (A.tile p.chart q.chart i s t).gap (A.draw p.chart q.chart w) =
    (A.tile p.chart q.chart j s t).gap (A.draw p.chart q.chart w) := by
  let u := w.image Vote.i
  let e (i : ι) : WithTop u → ι := WithTop.recTopCoe i (↑)
  have mono {i} (hi : ∀ v ∈ w, v.i < i) : StrictMono (e i) := by
    intro x y hxy
    cases x with
    | top => exact absurd hxy not_top_lt
    | coe x =>
      cases y with
      | top =>
        rcases x with ⟨x, hx⟩
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        exact hi v hv
      | coe y => exact show x < y from WithTop.coe_lt_coe.mp hxy
  let k : Option w → WithTop u
    | none => ⊤
    | some v => ↑(⟨v.val.i, Finset.mem_image_of_mem Vote.i v.prop⟩ : u)
  let S₀ := fun z => Option.elim z s (fun v : w => v.val.s)
  let T₀ := fun z => Option.elim z t (fun v : w => v.val.t)
  have eq (i) :
      A.sampler p.chart q.chart (e i ∘ k) S₀ T₀ =
      A.tile p.chart q.chart i s t ⊔ A.draw p.chart q.chart w := by
    apply le_antisymm
    · refine (A.menu_le ..).mpr ⟨(A.has_draw ..).1.trans le_sup_right, ?_⟩
      rintro (_|v)
      · exact le_sup_left
      · exact (A.piece_le_draw _ _ v.prop).trans le_sup_right
    · have r := A.rect_le_menu p.chart q.chart
        (fun v => .single ((e i ∘ k) v) (S₀ v).profile)
        (fun v => .single ((e i ∘ k) v) (T₀ v).profile)
      exact sup_le (r none) (A.draw_le _ _ (A.has_menu ..).1 fun v hv => r (some ⟨v, hv⟩))
  have : Finite (WithTop u) := inferInstanceAs (Finite (Option u))
  have h := d.sampler_reindex_eq (mono hi) (mono hj) p.chart q.chart k S₀ T₀
  simp only [Chart.reindex_chart, Ivl.size_def, eq, sub_left_inj] at h
  rw [Cut.gap_eq, Cut.gap_eq, h]

variable [NoMinOrder ι] [DenselyOrdered ι]

private theorem extend (d : A.MenuIndisc) {u : Set (Vote G ι)}
    {σ : ι} (early : ∀ v ∈ u, v.i < σ) {s t : Strip G} {r}
    (h : ∀ i < σ, (A.tile p.chart q.chart i s t).gap (A.draw p.chart q.chart u) ≤ r)
    (i) :
    (A.tile p.chart q.chart i s t).gap (A.draw p.chart q.chart u) ≤ r := by
  rcases lt_or_ge i σ with hi | hi
  · exact h i hi
  let E := A.draw p.chart q.chart u
  have l : Tendsto (fun w : Finset u =>
      r + E.gap (A.draw p.chart q.chart (w.map (Function.Embedding.subtype _)))) atTop (𝓝 r) := by
    have := ((Cut.continuous_gap.tendsto (E, E)).comp
      (tendsto_const_nhds.prodMk_nhds (A.tendsto_draw p.chart q.chart u))).const_add r
    simpa only [Cut.gap_self, add_zero] using! this
  refine ge_of_tendsto' l fun z => ?_
  let w := z.map (Function.Embedding.subtype _)
  have sub : (↑w : Set (Vote G ι)) ⊆ u := by
    intro v hv
    obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp hv
    exact v.prop
  have : ∃ j < σ, ∀ v ∈ w, v.i < j := by
    rcases w.eq_empty_or_nonempty with hem | non
    · obtain ⟨j, hj⟩ := exists_lt σ
      exact ⟨j, hj, by simp [hem]⟩
    · obtain ⟨v, hv, max⟩ := w.exists_max_image Vote.i non
      obtain ⟨j, hj, hj'⟩ := exists_between (early v (sub hv))
      exact ⟨j, hj', fun _ ha => (max _ ha).trans_lt hj⟩
  obtain ⟨j, hj, hj'⟩ := this
  refine (Cut.gap_mono le_rfl (A.draw_mono _ _ sub)).trans ?_
  rw [d.shift w (fun v hv => (early v (sub hv)).trans_le hi) hj']
  exact (Cut.gap_triangle _ E _).trans (add_le_add (h j hj) le_rfl)

end MenuIndisc

variable [NoMaxOrder ι]

private theorem gap_cut {P Q : Chart G ι} (h : A.Pair P Q) (c : A.Covariant)
    {u : Set (Vote G ι)} {σ : ι} (early : ∀ v ∈ u, v.i < σ)
    (v : Vote G ι) (X Y) :
    (A.piece (P.cut X) (Q.cut Y) v).gap (A.draw (P.cut X) (Q.cut Y) u) ≤
      (A.piece P Q v).gap (A.draw P Q u) := by
  obtain ⟨j, hj⟩ := exists_gt (max σ v.i)
  have hv := (le_max_right ..).trans_lt hj
  have hu (w) (hw : w ∈ u) := (early w hw).trans ((le_max_left ..).trans_lt hj)
  have move (X : MP G ι) :
      ∃ X' : MP G ι, X.mass = X'.mass ∧ ∀ i < j, X' i = 0 := by
    obtain ⟨g, mg⟩ := exists_profile_mass (G := G) (MP.mass_nonneg X)
    exact ⟨.single j g, by rw [MP.mass_single, mg],
      fun i hi => Finsupp.single_eq_of_ne hi.ne⟩
  obtain ⟨X', mx, sx⟩ := move X
  obtain ⟨Y', my, sy⟩ := move Y
  have sep (X Y) : (P.cut X).wire ≠ (Q.cut Y).wire := h.sep
  rw [c.gap_piece_draw (sep X Y) (sep X' Y') (by simp [mx]) (by simp [my]),
    h.mds.piece_cut h.mobile h.sep (sx _ hv) (sy _ hv),
    h.mds.draw_cut h.mobile h.sep (fun w hw => ⟨sx _ (hu w hw), sy _ (hu w hw)⟩)]
  exact (Cut.gap_sup ..).trans (by simp)

variable [Nonempty ι] [NoMinOrder ι] [DenselyOrdered ι]
    [T2Space G] [SecondCountableTopology G]

variable {α : Type} {l : Filter α} {z : TimeGroup G} {f : α → Profile G} {m : α → ℝ}
private theorem Poll.ballot [l.NeBot]
    {b : Band l z f m} {σ : α → ι}
    (s : A.Poll p.chart q.chart b (fun a => Iio (σ a))) (h : A.Pair p.chart q.chart)
    (c : A.Covariant) (d : A.MenuIndisc)
    (e : Tendsto σ l atBot) (U V) :
    Nonempty (A.Ballot (p.chart.cut U) (q.chart.cut V) b σ) := by
  have esc (i) : ∀ᶠ a in l, i ∉ Iio (σ a) :=
    (e.eventually (eventually_le_atBot i)).mono fun _ hi => not_lt.mpr hi
  refine ⟨⟨e, s.votes, s.early, s.cut h.mds h.mobile h.sep esc c U V,
    s.tax, s.nonneg, s.small, ?_⟩⟩
  filter_upwards [s.access] with a ha X Y i u t test g gs
  rw [Chart.cut_cut, Chart.cut_cut, mul_comm]
  have h' : A.Pair (p.chart.cut (U+X)) (q.chart.cut (V+Y)) :=
    ⟨h.mds, h.mobile, h.sep⟩
  refine h'.access_subprofile (s.nonneg a) (A.has_draw ..).1 (fun v hv => ?_) test gs
  refine (gap_cut h c (s.early a) ⟨i, v, t⟩ (U+X) (V+Y)).trans ?_
  exact d.extend (p := p) (q := q) (s := v) (t := t) (s.early a)
    (fun j hj => ha ⟨j, v, t⟩ hj hv) i

theorem CanPoll.survey (h : A.CanPoll) (c : A.Covariant) (d : A.MenuIndisc) :
    A.Survey where
  mds := h.mds
  mobile := h.mobile
  covariant := c
  ballot {P Q} sep {_ _ _ _ _ _} b {σ} esc := by
    obtain ⟨s⟩ := h.poll (p := P.pack) (q := Q.pack) sep b (fun a => Iio (σ a)) (fun _ => Iio_infinite _)
    have t := s.ballot ⟨h.mds, h.mobile, sep⟩ c d esc P.base Q.base
    have e (R : Chart G ι) : R.pack.chart.cut R.base = R := by
      ext1 <;> simp
    rwa [e, e] at t

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
