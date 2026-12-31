module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Survey
public import OAI.NumberTheory.Langlands.SlotPeriod
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rent
public import OAI.NumberTheory.Langlands.CutLimit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.LaceBasic
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutNominal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.FlatSpan

/-!
# Drawing samples: basic API
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι α : Type} {S : Space}

theorem Forum.period [LinearOrder ι] (T : Forum G ι S) (j) :
    T.slots.Period (T.gauge j) j := ⟨T.mds, T.mobile, fun p f => T.fresh p f⟩

namespace Slots

variable (A : Slots G ι S) (P Q : Chart G ι) {u : Set (Vote G ι)}

theorem has_piece (v) : (A.box P Q).Has (A.piece P Q v) := A.has_tile ..

theorem piece_bdd (u : Set (Vote G ι)) :
    BddAbove (range fun v : u => A.piece P Q v) :=
  ⟨_, forall_mem_range.mpr fun _ => (A.has_piece ..).2⟩

theorem draw_le {D} (l : (A.box P Q).lo ≤ D)
    (h : ∀ v ∈ u, A.piece P Q v ≤ D) :
    A.draw P Q u ≤ D :=
  sup_le l (Cut.span_le fun v => h v v.prop)

theorem has_draw (u) : (A.box P Q).Has (A.draw P Q u) :=
  ⟨le_sup_left, A.draw_le P Q (A.box P Q).le fun _ _ => (A.has_piece ..).2⟩

theorem piece_le_draw {v} (hv : v ∈ u) : A.piece P Q v ≤ A.draw P Q u :=
  (Cut.le_span (A.piece_bdd P Q u) ⟨v, hv⟩).trans le_sup_right

theorem draw_mono {u'} (h : u ⊆ u') :
    A.draw P Q u ≤ A.draw P Q u' :=
  A.draw_le P Q (A.has_draw ..).1 fun _ hv => A.piece_le_draw P Q (h hv)

theorem draw_menu (s : Finset (Vote G ι)) :
    A.draw P Q s = A.menu P Q
      (fun v : s => .single v.val.i v.val.s.profile)
      (fun v : s => .single v.val.i v.val.t.profile) := by
  apply le_antisymm
  · exact A.draw_le P Q (A.has_menu ..).1 fun v hv =>
      A.rect_le_menu P Q
        (fun v : s => .single v.val.i v.val.s.profile)
        (fun v : s => .single v.val.i v.val.t.profile) ⟨v, hv⟩
  · exact (A.menu_le P Q).mpr ⟨(A.has_draw ..).1, fun v => A.piece_le_draw P Q v.prop⟩

theorem tendsto_draw (u : Set (Vote G ι)) :
    Tendsto (fun s : Finset u => A.draw P Q (s.map (Function.Embedding.subtype _))) atTop
      (𝓝 (A.draw P Q u)) := by
  refine ((tendsto_const_nhds (x := (A.box P Q).lo)).sup_nhds (Cut.tendsto_span (A.piece_bdd P Q u))).congr'
    (.of_forall fun s => ?_)
  apply le_antisymm
  · exact sup_le (A.has_draw ..).1 (Finset.sup_le fun v hv =>
      A.piece_le_draw P Q (Finset.mem_map.mpr ⟨v, hv, rfl⟩))
  · refine A.draw_le P Q le_sup_left fun v hv => ?_
    obtain ⟨v, hv', rfl⟩ := Finset.mem_map.mp hv
    exact le_sup_of_le_right (Finset.le_sup (f := fun v : u => A.piece P Q v) hv')

variable {A}

namespace Mobile
variable (h : A.Mobile)
include h

theorem smul_piece (g : Sym) (v) :
    g • A.piece P Q v = A.piece (g • P) (g • Q) v := h.smul_tile ..

private theorem draw_le_smul (g : Sym) (u) :
    A.draw (g • P) (g • Q) u ≤ g • A.draw P Q u := by
  refine A.draw_le _ _ ?_ ?_
  · rw [← h.smul_box, Ivl.smul_lo, Cut.smul_le_smul]
    exact (A.has_draw ..).1
  · intro v hv
    rw [← h.smul_piece, Cut.smul_le_smul]
    exact A.piece_le_draw P Q hv

theorem smul_draw (g : Sym) (u) :
    g • A.draw P Q u = A.draw (g • P) (g • Q) u := by
  refine le_antisymm ?_ (h.draw_le_smul ..)
  rw [← Cut.smul_le_smul g⁻¹, inv_smul_smul]
  simpa only [inv_smul_smul] using h.draw_le_smul (g • P) (g • Q) g⁻¹ u

theorem supports_draw (u) : Supports {P.wire, Q.wire} (A.draw P Q u) := by
  intro g k
  rw [h.smul_draw, P.supports g (fun _ hx => k _ (by simp at hx; simp [hx])),
    Q.supports g (fun _ hx => k _ (by simp at hx; simp [hx]))]

end Mobile

variable {P Q}

theorem MDS.piece_cut (h : A.MDS) (m : A.Mobile) (sep : P.wire ≠ Q.wire)
    {X Y : MP G ι} {v : Vote G ι} (x : X v.i = 0) (y : Y v.i = 0) :
    A.piece (P.cut X) (Q.cut Y) v =
      A.piece P Q v ⊔ (A.box (P.cut X) (Q.cut Y)).lo :=
  h.rect_cut m sep (MP.add_single_sup x) (MP.add_single_sup y)

theorem MDS.draw_cut (h : A.MDS) (m : A.Mobile) (sep : P.wire ≠ Q.wire)
    {X Y : MP G ι} (d : ∀ v ∈ u, X v.i = 0 ∧ Y v.i = 0) :
    A.draw (P.cut X) (Q.cut Y) u =
      A.draw P Q u ⊔ (A.box (P.cut X) (Q.cut Y)).lo := by
  refine le_antisymm (A.draw_le _ _ le_sup_right ?_) (sup_le
    (A.draw_le P Q ((h.box_cut X Y).lo_le.trans (A.has_draw ..).1) ?_) (A.has_draw ..).1)
  · intro v hv
    rw [h.piece_cut m sep (d v hv).1 (d v hv).2]
    exact sup_le_sup (A.piece_le_draw P Q hv) le_rfl
  · intro v hv
    refine le_trans ?_ (A.piece_le_draw _ _ hv)
    rw [h.piece_cut m sep (d v hv).1 (d v hv).2]
    exact le_sup_left

variable [LinearOrder ι]

theorem Period.flat_draw {h : S.Gauge} {j} (k : A.Period h j)
    (hp : P.Fresh j) (hq : Q.Fresh j) (d : ∀ v ∈ u, v.i < j) :
    h.Flat (A.draw P Q u) :=
  (k.flat_box hp hq).1.sup (h.flat_span (A.piece_bdd P Q u)
    fun v => k.flat_rect hp hq
      (Finsupp.fresh_single (d v v.prop) _) (Finsupp.fresh_single (d v v.prop) _))

namespace Ballot

variable {l : Filter α} {z : TimeGroup G} {f m} {b : Band l z f m} {σ : α → ι}
    (s : A.Ballot P Q b σ)

theorem flat {h : S.Gauge} {j} (k : A.Period h j)
    (hp : P.Fresh j) (hq : Q.Fresh j) :
    ∀ᶠ a in l, h.Flat (A.draw P Q (s.votes a)) :=
  (s.escape.eventually (eventually_le_atBot j)).mono fun a ha =>
    k.flat_draw hp hq fun v hv => (s.early a v hv).trans_le ha

theorem draw_cut (h : A.Survey) (sep : P.wire ≠ Q.wire) (X Y : MP G ι) :
    ∀ᶠ a in l, A.draw (P.cut X) (Q.cut Y) (s.votes a) =
      A.draw P Q (s.votes a) ⊔ (A.box (P.cut X) (Q.cut Y)).lo := by
  have a (X : MP G ι) : ∀ᶠ a in l, ∀ i < σ a, X i = 0 := by
    have k : ∀ᶠ a in l, ∀ i ∈ X.support, σ a ≤ i :=
      (eventually_all_finset _).mpr fun i _ => s.escape.eventually (eventually_le_atBot i)
    exact k.mono fun a ha i hi => Finsupp.notMem_support_iff.mp fun hi' => hi.not_ge (ha i hi')
  filter_upwards [a X, a Y] with a ax ay
  exact h.mds.draw_cut h.mobile sep fun v hv => ⟨ax _ (s.early a v hv), ay _ (s.early a v hv)⟩

end Ballot
end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
