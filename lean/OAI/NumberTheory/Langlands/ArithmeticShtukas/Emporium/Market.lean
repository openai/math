module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.EmporiumSale
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium.Lot

/-!
# Sale layout

Use a prescribed drawer. Positive trial widths, and a layout
for the eventual sale when the widths are taken to zero. This
section concerns only the geometry. The choice of a sufficiently
slow diagonal (along which coin availability and vacancy can also
be guaranteed) is done elsewhere.

Also: obtaining a reserve and the common shifted D arrow.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
open Filter LatticeModifications PIT Supply Cart
open scoped Ac Topology

variable {I : Type} {M : Machine I} {D : Hedge M}
  {x y : Aglet I} {l : I → Lane} {b j : I → ℕ}

/-- An order to fill. -/
structure Request (D : Hedge M) where
  x : Aglet I
  y : Aglet I
  f : Edge D x y
  rx : Grown D x
  ry : Grown D y
  l : I → Lane
  b : I → ℕ
  j : I → ℕ
  reserve : Reserve D x y l b j

lemma ripe (u : Usage D.st.U D.st.K D.st.F D.roles x.w)
    (w : HasWidth D.st.U D.st.F x.w x.width) : Grown D x :=
  ⟨u,w,1, Eventually.of_forall fun i => (M.bench i).rank_unit.le⟩

lemma exists_reserve (h : Leading D.st.U D.st.K D.st.F l)
    (m : HasRole D.st.U D.roles)
    (rx : Grown D x) (ry : Grown D y) :
    ∃ b j, Reserve D x y l b j := by
  let A := fun i => x.w i ∪ y.w i
  have a : Usage D.st.U D.st.K D.st.F D.roles A := rx.usage.union ry.usage
  obtain ⟨j,q,v⟩ := m.supply h.1
  have p := (h.nextBatch a.spare.batchSpare a.valid).add_const h.1 D.st.batch
  let b := fun i => (A i).nextBatch + D.st.batch
  have bef := h.later (b := b) a.valid
    (p.le.mono fun _ hi => ⟨Nat.le_add_right ..,hi⟩) q.le
  refine ⟨b,j,h.1, Eventually.of_forall fun _ => Nat.le_add_left .., h.drawer p q v,?_,?_⟩
  · exact bef.mono fun _ t => t.mono Finset.subset_union_left (Finset.Subset.refl _)
  · exact bef.mono fun _ t => t.mono Finset.subset_union_right (Finset.Subset.refl _)

lemma approaches_white (F : Face) :
    ∃ q : ℕ → Col → ℚ, (∀ n, F.White (q n)) ∧ Tendsto q atTop (𝓝 0) := by
  obtain ⟨v,_,pos,t⟩ := exists_seq_strictAnti_tendsto (0 : ℚ)
  refine ⟨(fun n c => if c ∈ F then v n else 0),?_,tendsto_pi_nhds.mpr ?_⟩
  · refine fun n => ⟨fun c h => ite_eq_right h, ?_, ?_⟩
    · intro c
      change 0 ≤ if c ∈ F then v n else 0
      split
      · exact (pos n).le
      · exact le_rfl
    · intro r hr
      obtain ⟨⟨_,i⟩,mem,rfl⟩ := Finset.mem_image.mp hr
      exact ⟨i, lt_of_lt_of_eq (pos n) (ite_eq_left mem).symm⟩
  · intro c
    by_cases h : c ∈ F
    · simpa [h] using t
    · simp [h]

namespace Request
variable (r : Request D)

lemma xy : r.x.width ≤ r.y.width :=
  r.rx.width.le_of_le r.ry.width r.f.legal.width

lemma support : D.st.F.supports r.x.width :=
  r.rx.width.supports

include r in
lemma ci : D.st.U.CI :=
  ⟨_,r.reserve.growing⟩

def cell (i : I) := (r.l i).cell (r.b i) (r.j i)
def mark (i : I) := (r.l i).marker D.st.F (r.b i) (r.j i)

lemma gate : ∀ᶠ i in D.st.U.f, D.st.Gate (r.mark i) :=
  r.reserve.gate.mono fun _ h _ => h

def Ready (i : I) (t : Lot) (q : Col → ℚ) :=
  t.Fresh D.st.F (D.st.K i) (r.cell i) (r.mark i) r.x.width q

/-- Set up a trial sale at small positive width increment p. -/
lemma trial {p} (w : D.st.F.White p) :
    ∃ t : I → Lot, ∀ᶠ i in D.st.U.f, r.Ready i (t i) p :=
  ⟨_, fresh_reserve (q := fun _ => p) r.reserve.growing r.reserve.drawer
    (.const r.reserve.growing r.support)
    (.const r.reserve.growing (w.supports.sub r.support)) (.of_forall fun _ => w.nonneg)⟩

abbrev Pays (t : I → Lot) (p : Col → ℚ) (a : Aglet I) :=
  Funded D.st.U D.st.F D.st.K D.roles t r.mark a.w r.x.width a.width p

structure Sized (t : I → Lot) (p : Col → ℚ) : Prop where
  sub : ∀ᶠ i in D.st.U.f, (t i).T ⊆ r.cell i
  x : r.Pays t p r.x
  y : r.Pays t p r.y

variable {r} {p : Col → ℚ} {t : I → Lot}

lemma sized {q} (w : Approaches D.st.U D.st.F q p)
    (h : ∀ᶠ i in D.st.U.f, r.Ready i (t i) (q i)) :
    r.Sized t p :=
  ⟨h.mono fun _ hi => hi.sub,
    funded r.reserve.drawer r.support w h r.reserve.left r.rx.usage r.rx.width le_rfl,
    funded r.reserve.drawer r.support w h r.reserve.right r.ry.usage r.ry.width r.xy⟩

lemma sized_final {p : ℕ → Col → ℚ} {k}
    (w : ∀ n, D.st.F.White (p n)) (z : Tendsto p atTop (𝓝 0))
    (hk : Tendsto k D.st.U.f atTop)
    (h : ∀ᶠ i in D.st.U.f, r.Ready i (t i) (p (k i))) :
    r.Sized t 0 :=
  sized (q := p ∘ k) ⟨fun _ _ => rfl, .of_forall fun _ => (w _).supports,
    .of_forall fun _ => (w _).nonneg, z.comp hk⟩ h

lemma Sized.x_width (s : r.Sized t p) :
    HasWidth D.st.U D.st.F (fun i => (t i).W (r.x.w i)) p := by
  simpa only [sub_add_cancel] using s.x.widthW

lemma y_white (r : Request D) (w : D.st.F.White p) :
    D.st.F.White (p-r.x.width+r.y.width) := by
  have le : p ≤ p-r.x.width+r.y.width :=
    calc
      _ = p-r.x.width+r.x.width := (sub_add_cancel ..).symm
      _ ≤ _ := add_le_add le_rfl r.xy
  exact ⟨(w.supports.sub r.support).add r.ry.width.supports, w.nonneg.trans le,
    fun _ h => (w.positive _ h).imp fun _ h => lt_of_lt_of_le h (le _)⟩

end Request

def liftAglet (t : I → Lot) (x : Aglet I) : Aglet I :=
  ⟨fun i => (t i).lift (x.w i), x.width⟩

lemma degree_same {t : Lot} {X Y : Tokens} (x : t.Ready X) (y : t.Ready Y) :
    deg Y - deg X = deg (t.lift Y) - deg (t.lift X) := by
  rw [Lot.lift, Lot.lift, deg_union x.disjT, deg_union y.disjT, add_sub_add_right_eq_sub]

namespace Request
variable (r : Request D) (t : I → Lot)

def z : Aglet I := ⟨fun i => (t i).Z, r.x.width⟩
def x' := liftAglet t r.x
def y' := liftAglet t r.y

open Classical in
def shot : Shoot M ((r.x' t).root M) ((r.y' t).root M) := fun i =>
  if h : (t i).Ready (r.x.w i) ∧ (t i).Ready (r.y.w i)
  then (r.f.shoot.val i).regrade (degree_same h.1 h.2) else 0

lemma shot_val (i : I) (a : (t i).Ready (r.x.w i))
    (b : (t i).Ready (r.y.w i)) :
    (r.shot t).val i = (r.f.shoot.val i).regrade (degree_same a b) :=
  dite_eq_left ⟨a,b⟩

variable {r t}

lemma Pays.lift {x} (g : Grown D x) (h : r.Pays t 0 x) : Grown D (liftAglet t x) :=
  ripe (g.usage.union h.usageT)
    (g.width.union_zero h.widthT (h.ready.mono fun _ d => d.disjT))

namespace Sized

lemma rz (s : r.Sized t 0) : Grown D (r.z t) := ripe s.x.usageZ s.x.widthZ
lemma rx (s : r.Sized t 0) : Grown D (r.x' t) := Pays.lift r.rx s.x
lemma ry (s : r.Sized t 0) : Grown D (r.y' t) := Pays.lift r.ry s.y

private lemma regrade {i g X Y} {f : Car (M.R i) (M.bench i).A g X Y}
    (a : (M.bench i).s.Supports (D.region i) f.arr)
    (b : D.guard.accepts i f) {g'} (e : g = g') :
    (M.bench i).s.Supports (D.region i) (f.regrade e).arr ∧ D.guard.accepts i (f.regrade e) := by
  subst g'; exact ⟨a,b⟩

/-- Shifted edge with unchanged Car. -/
def edge (s : r.Sized t 0) : Edge D (r.x' t) (r.y' t) where
  shoot := r.shot t
  legal := by
    have ok := r.f.legal.supports.and r.f.legal.accepts
    constructor
    · filter_upwards [s.x.ready, s.y.ready,r.f.legal.width] with i a b g
      show ((t i).lift (r.x.w i)).width ≤ ((t i).lift (r.y.w i)).width
      rw [Lot.lift, Lot.lift, Tokens.width_union a.disjT, Tokens.width_union b.disjT]
      exact add_le_add g le_rfl
    · filter_upwards [s.x.ready,s.y.ready,ok] with i a b g
      rw [shot_val _ _ _ a b]
      exact (regrade (D := D) g.1 g.2 _).1
    · filter_upwards [s.x.ready,s.y.ready,ok] with i a b g
      rw [shot_val _ _ _ a b]
      exact (regrade (D := D) g.1 g.2 _).2

end Sized
end Request
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
