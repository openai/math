module
public import OAI.NumberTheory.BSD.RADCOM.C04.Age.Defs
import OAI.NumberTheory.HeckeWeil.AR.Gap

/-!
# Chart extension by central splittings
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

/-! Adjoin to an event chart a family of pairs of complementary cuts:
* new complementary cuts opposite some existing cuts;
* also new cuts with prescribed local intersection numbers (forming a chain),
  with complements.

Assume the pairs split all existing cuts as well as each other.

Used to incorporate band prefixes (chain case) and suffixes, and reverse labels
on the axes as complements of existing prefixes.
-/

section Split

variable {L : Type*} [Lattice L] {a b x y z : L}

/-- Split as join of parts inside a pair. -/
def Split (a b x : L) : Prop :=
  x ≤ (x ⊓ a) ⊔ (x ⊓ b)

namespace Split

lemma eq (h : Split a b x) : x = (x ⊓ a) ⊔ (x ⊓ b) :=
  le_antisymm h (sup_le inf_le_left inf_le_left)

lemma le (h : Split a b x) : x ≤ a ⊔ b :=
  h.eq.le.trans (sup_le_sup inf_le_right inf_le_right)

lemma symm (h : Split a b x) : Split b a x := by
  rw [Split, sup_comm]
  exact h

lemma left (h : x ≤ a) : Split a b x :=
  (le_inf le_rfl h).trans le_sup_left

lemma right (h : x ≤ b) : Split a b x :=
  (le_inf le_rfl h).trans le_sup_right

lemma sup (hx : Split a b x) (hy : Split a b y) : Split a b (x ⊔ y) :=
  sup_le
    (hx.eq.le.trans (by gcongr <;> exact le_sup_left))
    (hy.eq.le.trans (by gcongr <;> exact le_sup_right))


variable [IsModularLattice L]

lemma of_le_sup (h : x ≤ (x ⊓ a) ⊔ b) : Split a b x := by
  rw [Split, inf_comm x b, ← sup_inf_assoc_of_le b inf_le_left]
  exact le_inf h le_rfl

lemma of_sub (h : Split a b x) (hle : y ≤ x) (inc : x ⊓ a ≤ y) :
    Split a b y :=
  of_le_sup <| hle.trans <| h.eq.le.trans <|
    sup_le_sup (le_inf inc inf_le_right) inf_le_right

lemma above (h : a ≤ x) (hle : x ≤ a ⊔ b) : Split a b x :=
  of_le_sup <| hle.trans <| sup_le_sup (le_inf h le_rfl) le_rfl

/-- Helper for splitting an arbitrary downset by its threshold trace. -/
lemma trace (hy : Split a b y) (hay : y ⊓ a ≤ x)
    (hx : x = (x ⊓ a) ⊔ (x ⊓ y)) : Split a b x := by
  rw [hx]
  exact (left inf_le_right).sup (of_sub hy inf_le_right (le_inf hay inf_le_left))

lemma of_proj (h : x ≤ a ⊔ b) (p : (x ⊔ b) ⊓ a ≤ x) :
    Split a b x := by
  refine of_le_sup <| calc
    x ≤ (x ⊔ b) ⊓ (a ⊔ b) := le_inf le_sup_left h
    _ ≤ _ := by
      rw [← inf_sup_assoc_of_le a le_sup_right]
      exact sup_le_sup (le_inf p inf_le_right) le_rfl

variable [OrderBot L]

lemma proj_pair (d : Disjoint a b) (hx : x ≤ a) (hy : y ≤ b) :
    (x ⊔ y) ⊓ a = x := by
  rw [sup_inf_assoc_of_le _ hx, (d.symm.mono_left hy).eq_bot, sup_bot_eq]

lemma proj (hx : Split a b x) (d : Disjoint a b) : (x ⊔ b) ⊓ a ≤ x := by
  conv_lhs => rw [hx.eq]
  rw [sup_assoc, sup_eq_right.mpr (inf_le_right (a := x) (b := b)), proj_pair d inf_le_right le_rfl]
  exact inf_le_left

lemma inf (hx : Split a b x) (hy : Split a b y) (d : Disjoint a b) :
    Split a b (x ⊓ y) :=
  of_proj (inf_le_left.trans hx.le)
    (le_inf ((inf_le_inf (sup_le_sup inf_le_left le_rfl) le_rfl).trans (hx.proj d))
      ((inf_le_inf (sup_le_sup inf_le_right le_rfl) le_rfl).trans (hy.proj d)))

lemma proj_sup (hx : Split a b x) (hy : Split a b y) (d : Disjoint a b) :
    (x ⊔ y) ⊓ a = (x ⊓ a) ⊔ (y ⊓ a) := by
  conv_lhs => rw [hx.eq, hy.eq, sup_sup_sup_comm]
  exact proj_pair d (sup_le inf_le_right inf_le_right) (sup_le inf_le_right inf_le_right)

end Split

end Split

open Set MeasureTheory OAI.NumberTheory.HeckeWeil.AR

variable {Ω L : Type*} [MeasurableSpace Ω] [RankLat L] {μ : Measure Ω}

lemma len_sup_disjoint {a b : L} (d : Disjoint a b) : len (a ⊔ b) = len a + len b := by
  rw [← len_val, d.eq_bot, len_bot, zero_add]

lemma split_of_len {a b x : L} (d : Disjoint a b)
    (h : len x ≤ len (x ⊓ a) + len (x ⊓ b)) : Split a b x := by
  rcases (sup_le (inf_le_left (b := a)) (inf_le_left (b := b)) :
      (x ⊓ a) ⊔ (x ⊓ b) ≤ x).eq_or_lt with e|lt
  · exact e.ge
  have := strictMono_len lt

  rw [len_sup_disjoint (d.mono inf_le_right inf_le_right)] at this
  exact (this.not_ge h).elim

/-- Family to adjoin. Require exact set disjointness for complementary events;
the events can be adjusted later by chart completion. -/
structure Requests (C : Prechart L μ) (ι : Type*) where
  e : ι → Set Ω
  left : ι → L
  right : ι → L
  measurable (i) : NullMeasurableSet (e i) μ
  disjoint (i) : Disjoint (left i) (right i)
  cover (i) : left i ⊔ right i = C.hi
  split_left (i j) : Split (left i) (right i) (left j)
  split_right (i j) : Split (left i) (right i) (right j)
  split_root {s x} (i) : C.Has s x → Split (left i) (right i) x
  len_root {s x} (i) : C.Has s x →
    len (x ⊓ left i) = C.scale * μ.real (s ∩ e i)
  chain (i j) :
    C.Has (e i) (left i) ∨ C.Has (e j) (left j) ∨
      ((e i ⊆ e j) ∧ left i ≤ left j) ∨ ((e j ⊆ e i) ∧ left j ≤ left i)

namespace Requests

variable {C : Prechart L μ} {ι : Type*}

section
variable (R : Requests C ι)

private abbrev P (i : ι) := (R.e i, R.left i)
private abbrev Q (i : ι) := ((R.e i)ᶜ, R.right i)

private lemma pq_disjoint (i : ι) : Disjoint (R.P i) (R.Q i) := by
  rw [disjoint_iff]
  exact Prod.ext (disjoint_compl_right.eq_bot) (R.disjoint i).eq_bot

private lemma pq_cover (i : ι) : R.P i ⊔ R.Q i = (univ, C.hi) :=
  Prod.ext (union_compl_self _) (R.cover i)

private lemma splits_of (i : ι) {x : Set Ω × L} (h : Split (R.left i) (R.right i) x.2) :
    Split (R.P i) (R.Q i) x :=
  ⟨by
    change x.1 ≤ (x.1 ⊓ R.e i) ⊔ (x.1 ⊓ (R.e i)ᶜ)
    rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq], h⟩

private lemma splits_P (i j : ι) : Split (R.P i) (R.Q i) (R.P j) :=
  R.splits_of i (R.split_left i j)

private lemma splits_Q (i j : ι) : Split (R.P i) (R.Q i) (R.Q j) :=
  R.splits_of i (R.split_right i j)

private def error (_R : Requests C ι) (x : Set Ω × L) : ℝ :=
  len x.2 - C.scale * μ.real x.1

local instance prodMod {A B : Type*} [Lattice A] [Lattice B]
    [IsModularLattice A] [IsModularLattice B] : IsModularLattice (A × B) := by
  rw [isModularLattice_iff_inf_sup_inf_assoc]
  intros
  exact Prod.ext IsModularLattice.inf_sup_inf_assoc IsModularLattice.inf_sup_inf_assoc

private lemma balance [IsFiniteMeasure μ] (i : ι) {x : Set Ω × L}
    (hx : NullMeasurableSet x.1 μ) (hs : Split (R.P i) (R.Q i) x) :
    R.error x = R.error (x ⊓ R.P i) + R.error (x ⊓ R.Q i) := by
  conv_lhs => rw [hs.eq]
  unfold error
  change len ((x.2 ⊓ R.left i) ⊔ (x.2 ⊓ R.right i)) -
    C.scale * μ.real ((x.1 ∩ R.e i) ∪ (x.1 ∩ (R.e i)ᶜ)) =
    (len (x.2 ⊓ R.left i) - C.scale * μ.real (x.1 ∩ R.e i)) +
    (len (x.2 ⊓ R.right i) - C.scale * μ.real (x.1 ∩ (R.e i)ᶜ))
  rw [len_sup_disjoint ((R.disjoint i).mono inf_le_right inf_le_right),
    measureReal_union₀ (hx.inter (R.measurable i).compl)
      ((disjoint_compl_right.mono inter_subset_right inter_subset_right).aedisjoint)]
  ring

private structure Fine (x : Set Ω × L) : Prop where
  meas : NullMeasurableSet x.1 μ
  splits (i) : Split (R.P i) (R.Q i) x
  zero : R.error x = 0
  localized (i) : R.error (x ⊓ R.P i) = 0

private structure Good (S : Set (Set Ω × L)) : Prop where
  root {x} : C.Has x.1 x.2 → x ∈ S
  sup {x y} : x ∈ S → y ∈ S → x ⊔ y ∈ S
  inf {x y} : x ∈ S → y ∈ S → x ⊓ y ∈ S
  fine {x} : x ∈ S → R.Fine x

private lemma good_root (lo : C.lo = ⊥) : R.Good {x | C.Has x.1 x.2} where
  root h := h
  sup hx hy := C.has_union hx hy
  inf hx hy := C.has_inter hx hy
  fine h := {
    meas := C.nullMeasurable h
    splits i := R.splits_of i (R.split_root i h)
    zero := by rw [error, C.len_eq h, lo, len_bot, zero_add, sub_self]
    localized i := sub_eq_zero.mpr (R.len_root i h)
  }

private def paste (i : ι) (S : Set (Set Ω × L)) : Set (Set Ω × L) :=
  {x | (∀ j, Split (R.P j) (R.Q j) x) ∧ NullMeasurableSet x.1 μ ∧
    (∃ y ∈ S, x ⊓ R.P i = y ⊓ R.P i) ∧ (∃ y ∈ S, x ⊓ R.Q i = y ⊓ R.Q i)}

variable {R} {S : Set (Set Ω × L)}

private lemma Good.subset_paste (h : R.Good S) (i : ι) : S ⊆ R.paste i S :=
  fun _ hx => ⟨(h.fine hx).splits, (h.fine hx).meas, ⟨_, hx, rfl⟩, ⟨_, hx, rfl⟩⟩

private lemma Good.double (h : R.Good S) {x} (hx : x ∈ S) (i j : ι) :
    R.error (x ⊓ R.P j ⊓ R.P i) = 0 := by
  rcases R.chain i j with hi|hj|hle|hle
  · rw [inf_right_comm]
    exact (h.fine (h.inf hx (h.root hi))).localized j
  · exact (h.fine (h.inf hx (h.root hj))).localized i
  · rw [inf_assoc, inf_of_le_right (show R.P i ≤ R.P j from hle)]
    exact (h.fine hx).localized i
  · rw [inf_assoc, inf_of_le_left (show R.P j ≤ R.P i from hle)]
    exact (h.fine hx).localized j

variable [IsFiniteMeasure μ]

private lemma Good.fine_paste (h : R.Good S) (i : ι) {x} (hx : x ∈ R.paste i S) :
    R.Fine x := by
  obtain ⟨hs, hm, ⟨y, hy, ey⟩, ⟨z, hz, ez⟩⟩ := hx
  have fy := h.fine hy
  have fz := h.fine hz
  refine ⟨hm, hs, ?_, fun j => ?_⟩
  · have k := R.balance i fz.meas (fz.splits i)
    rw [fz.localized, fz.zero, zero_add] at k
    rw [R.balance i hm (hs i), ey, ez, fy.localized, ← k, zero_add]
  · have k (t) (mt : NullMeasurableSet t.1 μ) (st : Split (R.P i) (R.Q i) t) :
        R.error (t ⊓ R.P j) =
        R.error (t ⊓ R.P j ⊓ R.P i) + R.error (t ⊓ R.P j ⊓ R.Q i) :=
      R.balance i (mt.inter (R.measurable j)) (st.inf (R.splits_P i j) (R.pq_disjoint i))
    have kz := k z fz.meas (fz.splits i)
    rw [fz.localized, h.double hz, zero_add] at kz
    rw [k x hm (hs i), inf_right_comm x _ (R.P i), inf_right_comm x _ (R.Q i),
      ey, ez, h.double hy, zero_add, inf_right_comm, ← kz]

private lemma Good.paste (h : R.Good S) (i : ι) : R.Good (R.paste i S) := by
  refine ⟨fun {_} hx => h.subset_paste i (h.root hx), ?_, ?_, fun {_} => h.fine_paste i⟩
  · rintro x y ⟨sx, mx, ⟨p, hp, ep⟩, ⟨q, hq, eq⟩⟩ ⟨sy, my, ⟨u, hu, eu⟩, ⟨v, hv, ev⟩⟩
    refine ⟨fun j => (sx j).sup (sy j), mx.union my, ⟨_, h.sup hp hu, ?_⟩,
      ⟨_, h.sup hq hv, ?_⟩⟩
    · rw [(sx i).proj_sup (sy i) (R.pq_disjoint i), ep, eu]
      exact (((h.fine hp).splits i).proj_sup ((h.fine hu).splits i) (R.pq_disjoint i)).symm
    · rw [(sx i).symm.proj_sup (sy i).symm (R.pq_disjoint i).symm, eq, ev]
      exact (((h.fine hq).splits i).symm.proj_sup ((h.fine hv).splits i).symm
        (R.pq_disjoint i).symm).symm
  · rintro x y ⟨sx, mx, ⟨p, hp, ep⟩, ⟨q, hq, eq⟩⟩ ⟨sy, my, ⟨u, hu, eu⟩, ⟨v, hv, ev⟩⟩
    refine ⟨fun j => (sx j).inf (sy j) (R.pq_disjoint j), mx.inter my, ⟨_, h.inf hp hu, ?_⟩,
      ⟨_, h.inf hq hv, ?_⟩⟩
    · rw [inf_right_comm, ep, inf_right_comm, inf_assoc, eu, ← inf_assoc]
    · rw [inf_right_comm, eq, inf_right_comm, inf_assoc, ev, ← inf_assoc]

variable (R)

private lemma exists_good (lo : C.lo = ⊥) :
    ∃ S, R.Good S ∧ ∀ i, R.P i ∈ S ∧ R.Q i ∈ S := by
  obtain ⟨S, _, hg, hm⟩ := zorn_subset_nonempty {S | R.Good S} (by
    rintro c hc ch ⟨a, ha⟩
    change ∀ ⦃b⦄, b ∈ c → R.Good b at hc
    refine ⟨⋃₀ c, ⟨fun hx => ⟨a, ha, (hc ha).root hx⟩, ?_, ?_, ?_⟩, fun _ => subset_sUnion_of_mem⟩
    · rintro x y ⟨b, hb, hx⟩ ⟨d, hd, hy⟩
      obtain ⟨e, he, h₁, h₂⟩ := ch.directedOn b hb d hd
      exact ⟨e, he, (hc he).sup (h₁ hx) (h₂ hy)⟩
    · rintro x y ⟨b, hb, hx⟩ ⟨d, hd, hy⟩
      obtain ⟨e, he, h₁, h₂⟩ := ch.directedOn b hb d hd
      exact ⟨e, he, (hc he).inf (h₁ hx) (h₂ hy)⟩
    · rintro x ⟨b, hb, hx⟩
      exact (hc hb).fine hx) _ (R.good_root lo)
  change R.Good S at hg
  refine ⟨S, hg, fun i => ?_⟩
  have sub : R.paste i S ⊆ S := hm (hg.paste i) (hg.subset_paste i)
  have top : R.P i ⊔ R.Q i ∈ S := by rw [R.pq_cover]; exact hg.root C.univ
  have bot : ⊥ ∈ S := hg.root (show C.Has ∅ ⊥ by rw [← lo]; exact C.empty)
  constructor
  · refine sub ⟨fun j => R.splits_P j i, R.measurable i,
      ⟨_, top, ?_⟩, ⟨_, bot, ?_⟩⟩
    · rw [inf_idem, inf_eq_right.mpr le_sup_left]
    · rw [(R.pq_disjoint i).eq_bot, bot_inf_eq]
  · refine sub ⟨fun j => R.splits_Q j i, (R.measurable i).compl,
      ⟨_, bot, ?_⟩, ⟨_, top, ?_⟩⟩
    · rw [(R.pq_disjoint i).symm.eq_bot, bot_inf_eq]
    · rw [inf_idem, inf_eq_right.mpr le_sup_right]

theorem adjoin (lo : C.lo = ⊥) :
    ∃ D : Prechart L μ, D.lo = ⊥ ∧ D.hi = C.hi ∧ D.scale = C.scale ∧
      (∀ ⦃s x⦄, C.Has s x → D.Has s x) ∧
      ∀ i, D.Has (R.e i) (R.left i) ∧ D.Has (R.e i)ᶜ (R.right i) := by
  obtain ⟨S, h, hs⟩ := R.exists_good lo
  exact ⟨{ C with
    Has := fun s x => (s, x) ∈ S
    empty := h.root C.empty
    univ := h.root C.univ
    nullMeasurable := fun hx => (h.fine hx).meas
    len_eq := fun hx => by
      rw [lo, len_bot, zero_add]
      exact sub_eq_zero.mp (h.fine hx).zero
    has_union := fun hx hy => h.sup hx hy
    has_inter := fun hx hy => h.inf hx hy }, lo, rfl, rfl, fun _ _ hx => h.root hx, hs⟩

end

end Requests

end OAI.NumberTheory.BSD.RADCOM.Jet
