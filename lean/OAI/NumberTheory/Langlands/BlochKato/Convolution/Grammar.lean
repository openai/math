module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seams
public import OAI.NumberTheory.Langlands.BlochKato.Convolution.Track
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cylinder
import OAI.NumberTheory.Langlands.CutLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutPocket
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylSize

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Convolution

open ArithmeticIntersections.Packet TimeGroup Set _root_.Filter _root_.MeasureTheory
open scoped Pointwise Topology NNReal ENNReal

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] {S : Space}

/-!
## Induction for generated packet constraints
-/

section

variable {A : Slots G ℝ S} {P Q : Chart G ℝ} {u v : Set Wire}
  {x x' y y' : Cut S} {α : Type}

/-- Membership with support control. -/
structure Member (A : Slots G ℝ S) (u : Set Wire) (P : Chart G ℝ) (x : Cut S) : Prop where
  has : (A.obj P).Has x
  supports : Supports (insert P.wire u) x

namespace Member

section
omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

theorem mono (h : Member A u P x) (hu : u ⊆ v) : Member A v P x :=
  ⟨h.has, h.supports.mono (insert_subset_insert hu)⟩

theorem inf (h : Member A u P x) (h' : Member A u P y) : Member A u P (x ⊓ y) :=
  ⟨h.has.inf h'.has, h.supports.infK h'.supports⟩

theorem sup (h : Member A u P x) (h' : Member A u P y) : Member A u P (x ⊔ y) :=
  ⟨h.has.sup h'.has, h.supports.supK h'.supports⟩

end

theorem slot (a : A.Seams) (f) : Member A u P (A.slot P f) :=
  ⟨a.mds.has_slot _ _, (a.mobile.supports_slot _ _).mono (by simp)⟩

theorem div (D : A.Divisor) : Member A u P (D P) :=
  ⟨D.has _, (D.supports _).mono (by simp)⟩

theorem floor (a : A.Seams) : Member A u P (A.obj P).lo :=
  ⟨(A.obj P).has_lo, (a.mobile.supports_obj _).loK.mono (by simp)⟩

theorem mark (h : Member A u P x) (a : A.Seams) (he : y ≤ Cut.unit) (heu : Supports u y) :
    Member A u P (x ⊗ᵤ y ⊔ (A.obj P).lo) :=
  ⟨⟨le_sup_right, sup_le ((Cut.tensor_le_of_le_unit he _).trans h.has.2)
    (A.obj P).has_lo.2⟩,
    (h.supports.tensorK (heu.mono (subset_insert _ _))).supK (floor a).supports⟩

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
theorem bdd {f : α → Cut S} (h : ∀ i, Member A u P (f i)) : BddAbove (range f) :=
  ⟨_, by rintro _ ⟨i, rfl⟩; exact (h i).has.2⟩

private theorem supports_span {f : α → Cut S} (b : BddAbove (range f))
    (h : ∀ i, Supports u (f i)) : Supports u (Cut.span f) := by
  intro g hg
  apply le_antisymm
  · rw [← Cut.smul_le_smul (g := g⁻¹), inv_smul_smul]
    exact Cut.span_le fun i => (Cut.smul_le_smul (g := g)).mp (by
      rw [smul_inv_smul, h i g hg]; exact Cut.le_span b i)
  exact Cut.span_le fun i => (h i g hg).ge.trans ((Cut.smul_le_smul g).mpr (Cut.le_span b i))

theorem span (a : A.Seams) {f : α → Cut S} (h : ∀ i, Member A u P (f i)) :
    Member A u P (Cut.span f ⊔ (A.obj P).lo) :=
  ⟨⟨le_sup_right, sup_le (Cut.span_le fun i => (h i).has.2) (A.obj P).has_lo.2⟩,
    (supports_span (bdd h) fun i => (h i).supports).supK (floor a).supports⟩

end Member

theorem Generated.fst (H : Generated A u P Q x y) (a : A.Seams) : Member A u P x := by
  induction H with
  | atom D _ h h' => exact (Member.div D).mark a h h'
  | slot f _ h h' => exact (Member.slot a f).mark a h h'
  | bot => exact Member.floor a
  | sup _ _ hx hy => exact hx.sup hy
  | inf _ _ hx hy => exact hx.inf hy
  | span _ h => exact Member.span a h

theorem Generated.symm (H : Generated A u P Q x y) : Generated A u Q P y x := by
  induction H with
  | atom D _ h h' => exact .atom D _ h h'
  | slot f _ h h' => exact .slot f _ h h'
  | bot => exact .bot
  | sup _ _ hx hy => exact hx.sup hy
  | inf _ _ hx hy => exact hx.inf hy
  | span _ h => exact .span h

theorem Generated.snd (H : Generated A u P Q x y) (a : A.Seams) : Member A u Q y :=
  H.symm.fst a

theorem Track.Valid.member {L : Track G S} {i} (h : L.Valid A i v) (a : A.Seams)
    (hp : Good i v P) (w : L.d₀ < P.width) : Member A L.u P (L.X P) :=
  (h.gen hp hp w w).fst a

/-- Closed lower class of constraints in a fixed chart. -/
structure Lower (A : Slots G ℝ S) (u : Set Wire) (P : Chart G ℝ)
    (C : Cut S → Prop) : Prop where
  floor : C (A.obj P).lo
  sup {x y : Cut S} : Member A u P x → Member A u P y → C x → C y → C (x ⊔ y)
  approx {x : Cut S} : Member A u P x →
    (∀ ε > 0, ∃ y, Member A u P y ∧ C y ∧ x.gap y ≤ ε) → C x

namespace Lower

variable {C : Cut S → Prop}

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
theorem mono (h : Lower A u P C) (hx : Member A u P x) (hy : Member A u P y)
    (le : x ≤ y) (hc : C y) : C x :=
  h.approx hx fun _ hε => ⟨y, hy, hc, (Cut.gap_eq_zero.mpr le).le.trans hε.le⟩

theorem span (h : Lower A u P C) (a : A.Seams) {f : α → Cut S}
    (m : ∀ i, Member A u P (f i)) (c : ∀ i, C (f i)) :
    C (Cut.span f ⊔ (A.obj P).lo) := by
  classical
  have fin (s : Finset α) :
      Member A u P (s.sup f ⊔ (A.obj P).lo) ∧ C (s.sup f ⊔ (A.obj P).lo) := by
    induction s using Finset.induction with
    | empty => simpa using And.intro (Member.floor (u := u) (P := P) a) h.floor
    | @insert i s _ ih =>
      rw [Finset.sup_insert, sup_assoc]
      exact ⟨(m i).sup ih.1, h.sup (m i) ih.1 (c i) ih.2⟩
  apply h.approx (Member.span a m)
  intro ε hε
  obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.mp (Cut.tendsto_span (Member.bdd m)) ε hε).exists
  rw [dist_comm] at hs
  refine ⟨_, (fin s).1, (fin s).2, ?_⟩
  refine (Cut.gap_sup ..).trans ?_
  simpa using (Cut.gap_le_dist ..).trans hs.le

/-- Closed classes are principal. -/
theorem greatest (h : Lower A u P C) (a : A.Seams) :
    ∃ B, Member A u P B ∧ C B ∧ ∀ x, Member A u P x → C x → x ≤ B := by
  let f : {x // Member A u P x ∧ C x} → Cut S := Subtype.val
  have m : ∀ i, Member A u P (f i) := fun i => i.2.1
  exact ⟨_, Member.span a m, h.span a m (fun i => i.2.2),
    fun x hx cx => (Cut.le_span (Member.bdd m) ⟨x, hx, cx⟩).trans le_sup_left⟩

end Lower

theorem Generated.mono (H : Generated A u P Q x y) (hu : u ⊆ v) : Generated A v P Q x y := by
  induction H with
  | atom D _ h h' => exact .atom D _ h (h'.mono hu)
  | slot f _ h h' => exact .slot f _ h (h'.mono hu)
  | bot => exact .bot
  | sup _ _ hx hy => exact hx.sup hy
  | inf _ _ hx hy => exact hx.inf hy
  | span _ h => exact .span h

/-- Lift through the grammar of allowed constraints. C compares the
source prescription (first argument) against the target. For fixed
target it must define a closed lower class; for fixed source, an upper
set closed under binary meets. Thus only atoms need checking. -/
theorem Generated.lift (H : Generated A u P Q x y) (a : A.Seams)
    (C : Cut S → Cut S → Prop)
    (lo : ∀ y, Member A u Q y → Lower A u P (C · y))
    (up : ∀ x y z, Member A u P x → Member A u Q y → Member A u Q z →
      y ≤ z → C x y → C x z)
    (inf : ∀ x y z, Member A u P x → Member A u Q y → Member A u Q z →
      C x y → C x z → C x (y ⊓ z))
    (atom : ∀ D : A.Divisor, ∀ E : Cut S, E ≤ Cut.unit → Supports u E →
      C (D P ⊗ᵤ E ⊔ (A.obj P).lo) (D Q ⊗ᵤ E ⊔ (A.obj Q).lo))
    (slot : ∀ f, ∀ E : Cut S, E ≤ Cut.unit → Supports u E →
      C (A.slot P f ⊗ᵤ E ⊔ (A.obj P).lo) (A.slot Q f ⊗ᵤ E ⊔ (A.obj Q).lo)) :
    C x y := by
  induction H with
  | atom D E h h' => exact atom D E h h'
  | slot f E h h' => exact slot f E h h'
  | bot => exact (lo _ (Member.floor a)).floor
  | sup h k ih ik =>
    have m := (h.snd a).sup (k.snd a)
    exact (lo _ m).sup (h.fst a) (k.fst a)
      (up _ _ _ (h.fst a) (h.snd a) m le_sup_left ih)
      (up _ _ _ (k.fst a) (k.snd a) m le_sup_right ik)
  | inf h k ih ik =>
    have m := (h.fst a).inf (k.fst a)
    exact inf _ _ _ m (h.snd a) (k.snd a)
      ((lo _ (h.snd a)).mono m (h.fst a) inf_le_left ih)
      ((lo _ (k.snd a)).mono m (k.fst a) inf_le_right ik)
  | span h ih =>
    have mh := fun i => (h i).snd a
    have m := Member.span a mh
    exact (lo _ m).span a (fun i => (h i).fst a) fun i =>
      up _ _ _ ((h i).fst a) (mh i) m ((Cut.le_span (Member.bdd mh) i).trans le_sup_left) (ih i)

end

/-!
## A separated pair of packets

Membership, cylinder identities, marking (tensor restriction by
an independent condition).
-/

section

/-- A chart pair away from markers. -/
structure Spread (A : Slots G ℝ S) (u : Set Wire) (P Q : Chart G ℝ) : Prop where
  a : A.Seams
  loc : Local u
  left : P.wire ∉ u
  right : Q.wire ∉ u
  ne : P.wire ≠ Q.wire

abbrev cyl (A : Slots G ℝ S) (P Q : Chart G ℝ) := (A.obj P).cyl (A.obj Q)

variable {A : Slots G ℝ S} {u v : Set Wire} {P Q : Chart G ℝ}
  {x y : Cut S}

section
omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

theorem cyl_mono (A : Slots G ℝ S) (P Q : Chart G ℝ) : Monotone (cyl A P Q) :=
  Ivl.cyl_mono _ _

theorem Member.cyl (h : Member A u P x) (Q) : (A.box P Q).Has (cyl A P Q x) :=
  h.has.cyl _

theorem Member.bare (h : Member A u P x) : x.Bare :=
  (A.bare_obj _).hi.of_le h.has.2

end
namespace Spread

variable (s : Spread A u P Q)
include s

theorem symm : Spread A u Q P := ⟨s.a, s.loc, s.right, s.left, s.ne.symm⟩

theorem subset (h : v ⊆ u) : Spread A v P Q :=
  ⟨s.a, s.loc.subset h, mt (@h _) s.left, mt (@h _) s.right, s.ne⟩

theorem cut (f) : Spread A u P (Q.cut f) := ⟨s.a, s.loc, s.left, s.right, s.ne⟩

theorem away : Apart u P :=
  Chart.apart_right.mpr (s.loc.apart_wire_iff.mpr s.left)

theorem obj : Apart u (A.obj P) := s.a.mobile.apart_obj s.away

theorem box : Apart u (A.box P Q) := s.obj.tensorI s.symm.obj

theorem slot (f) : Apart u (A.slot P f) := s.a.mobile.apart_slot s.away f

theorem div (D : A.Divisor) : Apart u (D P) :=
  (apart_singleton.mpr (s.loc.apart_wire_iff.mpr s.left)).of_support (.singleton _) (D.supports _)

theorem cyl_apart (hx : Apart u x) : Apart u (cyl A P Q x) :=
  (hx.tensorK s.symm.obj.hiK).supK s.box.loK

theorem apart : Apart P Q := Chart.apart_iff.mpr s.ne

theorem separate : Apart (A.obj P) (A.obj Q) :=
  s.a.mobile.apart_obj (s.a.mobile.apart_obj s.apart.symm).symm

theorem chart (h : Member A u P x) : Apart x Q :=
  Chart.apart_right.mpr (apart_wire.mpr ⟨_, s.loc.insert _, h.supports, by simp [s.ne.symm, s.right]⟩)

theorem sep (h : Member A u P x) : Apart (A.obj Q) x :=
  (s.a.mobile.apart_obj (s.chart h)).symm

theorem cyl_size (h : Member A u P x) :
    (A.box P Q).size (cyl A P Q x) = (A.obj P).size x * (A.obj Q).rk :=
  Ivl.size_cyl h.has (A.bare_obj _) s.separate.symm (s.sep h)

theorem cyl_gap (hx : Member A u P x) (hy : Member A u P y) :
    (cyl A P Q x).gap (cyl A P Q y) = x.gap y * (A.obj Q).rk :=
  Ivl.gap_cyl hx.has hy.has (A.bare_obj _) s.separate.symm (s.sep hx) (s.sep hy)

theorem cyl_inf (hx : Member A u P x) (hy : Member A u P y) :
    cyl A P Q (x ⊓ y) = cyl A P Q x ⊓ cyl A P Q y :=
  Ivl.cyl_inf hx.has hy.has (A.bare_obj _) s.separate.symm (s.sep hx) (s.sep hy)

theorem cyl_sup (hx : Member A u P x) (hy : Member A u P y) :
    cyl A P Q (x ⊔ y) = cyl A P Q x ⊔ cyl A P Q y :=
  Ivl.cyl_sup _ (A.bare_obj _) (s.sep hx) (s.sep hy)

end Spread

structure Marker (u : Set Wire) (E : Cut S) : Prop where
  loc : Local u
  unit : E ≤ Cut.unit
  supports : Supports u E

namespace Marker

variable {E : Cut S} (m : Marker u E)
include m

theorem le (x) : x ⊗ᵤ E ≤ x := Cut.tensor_le_of_le_unit m.unit _

theorem has {I : Ivl S} (hx : I.Has x) : I.Has (x ⊗ᵤ E ⊔ I.lo) :=
  ⟨le_sup_right, sup_le ((m.le x).trans hx.2) I.has_lo.2⟩

theorem bare : E.Bare := Cut.bare_unit.of_le m.unit

theorem away {α : Type} [SMul Sym α] {x : α} (h : Apart u x) : Apart E x :=
  (h.symm.of_support m.loc m.supports).symm

theorem sup (hx : Apart u x) (hy : Apart u y) :
    (x ⊔ y) ⊗ᵤ E = x ⊗ᵤ E ⊔ y ⊗ᵤ E :=
  Cut.sup_tensor m.bare (m.away hx) (m.away hy)

theorem gap (hx : Apart u x) (hy : Apart u y) :
    (x ⊗ᵤ E).gap (y ⊗ᵤ E) = x.gap y * E.rk :=
  Cut.gap_tensor m.bare (m.away hx) (m.away hy)

/-- A containment witnessed by a morphism survives marking. -/
theorem maps {F : Cut S} {I J : Ivl S} (hom : F.Hom I J) (d : Apart u F)
    (hx : I.Has x) (hy : J.Has y) (dy : Apart u y) (h : F.image x ≤ y) :
    F.image (x ⊗ᵤ E ⊔ I.lo) ≤ y ⊗ᵤ E ⊔ J.lo := by
  rw [hom.image_le_iff hx hy] at h
  rw [hom.image_le_iff (m.has hx) (m.has hy)]
  refine sup_le ?_ (hom.rel.rev.has_image _).1
  refine (Cut.tensor_mono h le_rfl).trans ?_
  rw [Cut.image_tensor m.bare (m.away d.revK) (m.away dy)]
  exact Cut.image_mono (m.le _) le_sup_left

theorem cyl_mark (s : Spread A u P Q) (hx : Member A u P x) (dx : Apart u x) :
    cyl A P Q (x ⊗ᵤ E ⊔ (A.obj P).lo) = cyl A P Q x ⊗ᵤ E ⊔ (A.box P Q).lo := by
  unfold cyl Ivl.cyl
  have b := A.bare_obj Q
  have d := s.sep hx
  have e := m.away s.symm.obj
  rw [Ivl.rect_lo_sup_left (A.obj Q).has_hi b s.separate.hiK.symm
    (d.tensorK e.symm).symm.hiK.symm]
  unfold Ivl.rect
  have join := m.sup (dx.tensorK s.symm.obj.hiK) s.box.loK
  unfold Slots.box at join ⊢
  rw [join, sup_assoc, sup_eq_right.mpr (m.le _),
    Cut.tensor_right_comm m.bare b.hi (m.away dx).symm d.symm.hiK e.hiK]

end Marker

end

end OAI.NumberTheory.Langlands.BlochKato.Convolution
