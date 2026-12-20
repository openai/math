module
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Window
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Book

/-! Extending up the chain, finishing a seal for tracking targets.

All probe/central/marker steps will be under some U. Targets with the selected
labels, from the same bin, agree here; higher up we'll partition by band masks.
This gives a way to extend any finite set of pairwise apart steps under U
to a partition with tracking.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Search
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set

variable [FlagTheory.{1}] {L : Type 1} [RankLat L]

def Splits (t : Set (F L)) (X Y : L) : Prop :=
  ∃ p, Parts ⟨X,Y⟩ p ∧ ∀ s ∈ p, s.Tracks t

variable {t : Set (F L)} {X Y Z : L}

lemma Splits.trans (h : Splits t X Y) (k : Splits t Y Z) : Splits t X Z := by
  classical
  obtain ⟨p,h,ht⟩ := h
  obtain ⟨q,k,kt⟩ := k
  exact ⟨p ∪ q, h.append k, fun s hs => (Finset.mem_union.mp hs).elim (ht s) (kt s)⟩

lemma Splits.step (le : X ≤ Y) (tr : (Step.mk X Y).Tracks t) : Splits t X Y :=
  ⟨_, Parts.one (s := ⟨X,Y⟩) le, by simpa⟩

lemma Splits.tail (low : ∀ f ∈ t, ∀ x ∈ UnitBand, cut f x ≤ X) :
    Splits t X ⊤ := by
  refine .step le_top ⟨?_, ?_⟩
  · exact fun f hf g _ x hx y _ => Step.clean_low (low _ hf _ hx) _
  · intro f hf g _ x hx y _
    rw [Step.grade_low (low _ hf _ hx)]
    exact .inl (Step.lo_grade ..)

structure Seal (t : Set (F L)) (U : L) : Prop where
  cap : ∀ f ∈ t, B01 f
  agree : ∀ f ∈ t, ∀ g ∈ t, ∀ x ∈ UnitBand, U ⊓ cut f x = U ⊓ cut g x
  splits : Splits t U ⊤

omit [FlagTheory] in
lemma Step.grade_above (s : Step L) (le : s.hi ≤ X) (Y) : s.grade (X ⊓ Y) = s.grade Y := by
  rw [Step.grade, ← inf_assoc, inf_eq_left.mpr le]
  rfl

namespace Seal
variable {U} (h : Seal t U)
include h

lemma same (s : Step L) (le : s.hi ≤ U) {f g} (hf : f ∈ t) (hg : g ∈ t) : s.Same f g :=
  fun x hx => by rw [← s.grade_above le, h.agree _ hf _ hg _ hx, s.grade_above le]

lemma comparable {f g} (hf : f ∈ t) (hg : g ∈ t) (x) {y} (hy : y ∈ UnitBand) :
    U ⊓ cut f x ≤ U ⊓ cut g y ∨ U ⊓ cut g y ≤ U ⊓ cut f x := by
  rw [h.agree _ hg _ hf _ hy]
  exact Or.imp (fun le => inf_le_inf le_rfl ((isFil_cut f).anti le))
    (fun le => inf_le_inf le_rfl ((isFil_cut f).anti le)) (le_total y x)

lemma tracks (s : Step L) (le : s.hi ≤ U) : s.Tracks t := by
  constructor
  · intro f hf g hg x hx y hy
    have c : s.Clean (U ⊓ cut f x) (U ⊓ cut g y) :=
      (h.comparable hf hg x hy).elim Step.clean_le (fun e => (Step.clean_le e).symm)
    unfold Step.Clean at c
    rw [s.grade_above le _, s.grade_above le _] at c
    rw [show (U ⊓ cut f x) ⊓ (U ⊓ cut g y) = U ⊓ (cut f x ⊓ cut g y) by ac_rfl,
      s.grade_above le] at c
    exact c
  · intro f hf g hg x _ y hy
    rw [← s.grade_above le (cut f x), ← s.grade_above le (cut g y)]
    exact Or.imp (fun e => s.grade_mono e) (fun e => s.grade_mono e) (h.comparable hf hg x hy)

lemma extend (q : Set (Step L)) (fin : q.Finite)
    (ok : ∀ s ∈ q, s.Valid) (le : ∀ s ∈ q, s.hi ≤ U) (apart : q.Pairwise Step.Apart) :
    ∃ p : Finset (Step L), Tracks p t ∧ ∀ s ∈ q, s ∈ p := by
  classical
  obtain ⟨p,hp,inc⟩ := Parts.extend (s := ⟨⊥,U⟩) bot_le fin.toFinset (by simpa)
    (fun s hs => ⟨bot_le, le s (by simpa using hs)⟩) (by simpa)
  obtain ⟨r,hr,tr⟩ := h.splits
  exact ⟨p ∪ r, ⟨hp.append hr, h.cap, fun s hs => (Finset.mem_union.mp hs).elim
    (fun k => h.tracks s (hp.inside k).2) (tr s)⟩, by simp; exact fun _ e => .inl (inc (by simpa))⟩

end Seal

variable {g n : ℕ}

def panel (n : ℕ) (j : Scale g) (b m : ℕ) : Set (Coord g n) :=
  {r | r.x ∈ (band n j b m).set}

structure ShapeLaw (A : Atlas g n L) (j : Scale g) (f : Target g n L) : Prop where
  cap (l b m) : B01 (f l b m)
  level (l) (b : Fin n) (m : Fin (grids g n)) {x : ℝ} (hx : x ∈ UnitBand) :
    A.Has l (simplex j b m x) (cut (f l b m) x)

/-- A panel does not split the cell. -/
def UniformFor {α : Type*} (c p : Set α) : Prop :=
  ∀ r ∈ c, r ∈ p → c ⊆ p

omit [FlagTheory] in
lemma UniformFor.mono {α : Type*} {c p : Set α} (u : UniformFor c p) {d} (sub : d ⊆ c) :
    UniformFor d p :=
  fun r hr hp => sub.trans (u r (sub hr) hp)

/-- Root-level data for splitting: all simplex levels under component Z. -/
structure Hood (A : Atlas g n L) (j : Scale g) (f : Target g n L)
    (l : Labs g n) (b : Fin n) (E Z : L) : Prop where
  atlas : A.Ok
  law : ShapeLaw A j f
  room : Window.root.Room E Z
  cover (m) {x} : x ∈ UnitBand → cut (f l b m) x ≤ Z
  panels (m : Fin (grids g n)) : ∃ X, A.Has l (panel n j b m) X

omit [FlagTheory] in
lemma simplex_chain {j : Scale g} {b m m'} {c : Set (Coord g n)}
    (u : UniformFor c (panel n j b m)) (v : UniformFor c (panel n j b m'))
    (x y : ℝ) :
    c ∩ simplex j b m x ⊆ simplex j b m' y ∨
    c ∩ simplex j b m' y ⊆ simplex j b m x := by
  rcases (c ∩ simplex j b m x).eq_empty_or_nonempty with e | ⟨r,hr,er⟩
  · left; rw [e]; exact empty_subset _
  rcases (c ∩ simplex j b m' y).eq_empty_or_nonempty with e | ⟨s,hs,es⟩
  · right; rw [e]; exact empty_subset _
  rcases le_total y x with le|le
  · exact .inl fun _ p => ⟨v s hs es.1 p.1, le.trans p.2.2⟩
  · exact .inr fun _ p => ⟨u r hr er.1 p.1, le.trans p.2.2⟩

namespace Hood
variable {A : Atlas g n L} {j : Scale g} {f l b E} (h : Hood A j f l b E Z)
include h

lemma tracks {d u} (hx : A.Has l d X) (hy : A.Has l u Y) (le : X ≤ Y) (yz : Y ≤ Z)
    (unif : ∀ m : Fin (grids g n), UniformFor (u \ d) (panel n j b m)) :
    (Step.mk (E ⊔ X) (E ⊔ Y)).Tracks (range (f l b)) := by
  let W := Window.root.zoom E X Y
  have eq : W.step = ⟨E ⊔ X, E ⊔ Y⟩ := by
    simp only [W, Window.step, Window.zoom_base, Window.zoom_roof,
      Window.root_view, sup_assoc, sup_eq_right.mpr le]
  have go : Descent A l .root Z W (u \ d) :=
    (root_chart h.atlas).zoom h.room hx hy (by rw [Window.root_view]; exact le.trans yz)
      (by rw [Window.root_view]; exact yz) (by simp)
  have direct m x (hx : x ∈ UnitBand) := go.direct (h.law.level l b m hx) (Window.root_direct _)
    (by rw [Window.root_view]; exact h.cover m hx)
  rw [← eq]
  constructor
  · rintro _ ⟨m,rfl⟩ _ ⟨m',rfl⟩ x hx y hy
    exact go.chart.direct_clean (h.law.level l b m hx) (h.law.level l b m' hy)
      (direct m x hx) (direct m' y hy)
  · rintro _ ⟨m,rfl⟩ _ ⟨m',rfl⟩ x hx y hy
    rw [direct m x hx, direct m' y hy]
    exact Or.imp (go.chart.mono (h.law.level l b m hx) (h.law.level l b m' hy))
      (go.chart.mono (h.law.level l b m' hy) (h.law.level l b m hx))
      (simplex_chain (unif m) (unif m') x y)

lemma split (s : Finset (Fin (grids g n)))
    {d u} (hx : A.Has l d X) (hy : A.Has l u Y) (le : X ≤ Y) (yz : Y ≤ Z)
    (unif : ∀ m ∉ s, UniformFor (u \ d) (panel n j b m)) :
    Splits (range (f l b)) (E ⊔ X) (E ⊔ Y) := by
  induction s using Finset.induction generalizing X Y d u with
  | empty =>
    exact .step (sup_le_sup le_rfl le) (h.tracks hx hy le yz (by simpa using unif))
  | insert i s _ ih =>
    obtain ⟨P,hp⟩ := h.panels i
    have mid := h.atlas.sup hx (h.atlas.inf hy hp)
    have bound : X ⊔ (Y ⊓ P) ≤ Y := sup_le le inf_le_left
    refine (ih hx mid le_sup_left (bound.trans yz) ?_).trans (ih mid hy bound yz ?_)
    · intro m hm
      by_cases e : m = i
      · subst m
        exact fun _ _ _ _ mem => (mem.1.resolve_left mem.2).2
      · exact (unif m (by simp [e, hm])).mono
          (fun _ mem => ⟨(mem.1.resolve_left mem.2).1,mem.2⟩)
    · intro m hm
      by_cases e : m = i
      · subst m
        exact fun _ mem yes => (mem.2 (.inr ⟨mem.1,yes⟩)).elim
      · exact (unif m (by simp [e, hm])).mono
          (fun _ mem => ⟨mem.1, fun hd => mem.2 (.inl hd)⟩)

end Hood

/-- Bin membership in a band is unambiguous on this set. -/
def Clear (j : Scale g) (b : Fin n) (d : Set (Coord g n)) : Prop :=
  ∀ r ∈ d, ∀ m m' : Fin (grids g n),
    r ∈ panel n j b m → r ∈ panel n j b m'

lemma Hood.seal {A : Atlas g n L} {j : Scale g} {f l b E} (h : Hood A j f l b E Z)
    {d z} (hx : A.Has l d X) (hz : A.Has l z Z)
    (le : X ≤ Z) (cl : Clear j b d) :
    Seal (range (f l b)) (E ⊔ X) := by
  have mono m m' t (ht : t ∈ UnitBand) :
      (E ⊔ X) ⊓ cut (f l b m) t ≤ (E ⊔ X) ⊓ cut (f l b m') t := by
    rw [inf_comm, h.room.inf_sup bot_le (h.cover m ht) le,
      inf_comm (E ⊔ X), h.room.inf_sup bot_le (h.cover m' ht) le]
    exact h.atlas.mono (h.atlas.inf (h.law.level l b m ht) hx)
      (h.atlas.inf (h.law.level l b m' ht) hx)
      (fun r p => ⟨⟨cl r p.2 m m' p.1.1,p.1.2⟩,p.2⟩)
  constructor
  · rintro _ ⟨m,rfl⟩; exact h.law.cap ..
  · rintro _ ⟨m,rfl⟩ _ ⟨m',rfl⟩ t ht
    exact (mono _ _ _ ht).antisymm (mono _ _ _ ht)
  · refine (h.split Finset.univ hx hz le le_rfl (by simp)).trans (.tail ?_)
    rintro _ ⟨m,rfl⟩ t ht
    exact (h.cover m ht).trans le_sup_right

namespace Book

variable {k : ℕ}

/-- Intervals aligned below U. -/
structure Align (B : Book L g n k) (r : Frame g n k) (D : Demand g n k) (U : L) : Prop where
  central (x) : (B.central r x).Valid ∧ (B.central r x).hi ≤ U
  marker (b) : (B.marker r b).Valid ∧ (B.marker r b).hi ≤ U
  probe {i p a} : D i p a → ∀ z, ((B.probe r i p a).slot z).Valid ∧
    ((B.probe r i p a).slot z).hi ≤ U
  cc {x y} : x ≠ y → (B.central r x).Apart (B.central r y)
  mm {b c} : b ≠ c → (B.marker r b).Apart (B.marker r c)
  mc (b x) : (B.marker r b).Apart (B.central r x)
  pc {i p a} : D i p a → ∀ z x, ((B.probe r i p a).slot z).Apart (B.central r x)
  pm {i p a} : D i p a → ∀ z b, ((B.probe r i p a).slot z).Apart (B.marker r b)
  pp {i i' p q a b} : D i p a → D i' q b → (⟨i,p⟩ : Addrs g n k) ≠ ⟨i',q⟩ →
    (B.probe r i p a).Apart (B.probe r i' q b)
  within {i p a} : D i p a → ∀ {y z}, y ≠ z →
    ((B.probe r i p a).slot y).Apart ((B.probe r i p a).slot z)

namespace Align

variable {B : Book L g n k} {r : Frame g n k} {D : Demand g n k} {U}
  (h : B.Align r D U)
include h

omit [FlagTheory] in
lemma inj (pos : ∀ x, 0 < (B.central r x).rank) : Function.Injective (B.central r) := by
  intro x y e
  by_contra ne
  have k := e ▸ h.cc ne
  specialize pos y
  exact pos.not_ge (sub_nonpos.mpr (len_mono (or_self_iff.mp k)))

lemma same {t} (s : Seal t U) {i p a} (d : D i p a) {f g} (hf : f ∈ t) (hg : g ∈ t) :
    (B.probe r i p a).Same f g :=
  fun z => s.same _ (h.probe d z).2 hf hg

lemma pack (fit : D.Fits r) (s : Seal t U) :
    ∃ q : Finset (Step L), Tracks q t ∧
      (∀ x, B.central r x ∈ q) ∧
      (∀ b, B.marker r b ∈ q) ∧
      (∀ ⦃i p a⦄, D i p a → ∀ z, (B.probe r i p a).slot z ∈ q) := by
  let probe := ⋃ i, ⋃ p, ⋃ a, ⋃ (_ : D i p a), range (B.probe r i p a).slot
  let all := range (B.central r) ∪ range (B.marker r) ∪ probe
  have iff (x) : x ∈ all ↔
      ((∃ c, B.central r c = x) ∨ (∃ b, B.marker r b = x)) ∨
        (∃ i p a, D i p a ∧ ∃ z, (B.probe r i p a).slot z = x) := by
    simp [all, probe, mem_range]
  have ok (x) (m : x ∈ all) : x.Valid ∧ x.hi ≤ U := by
    rcases (iff x).mp m with (⟨c,rfl⟩|⟨b,rfl⟩) | ⟨_,_,_,d,z,rfl⟩
    · exact h.central c
    · exact h.marker b
    · exact h.probe d z
  have fin : all.Finite :=
    ((finite_range _).union (finite_range _)).union (finite_iUnion fun i =>
      finite_iUnion fun p => finite_iUnion fun a => finite_iUnion fun _ => finite_range _)
  have pr : all.Pairwise Step.Apart := by
    intro x m y m' ne
    rcases (iff x).mp m with (⟨_,rfl⟩|⟨_,rfl⟩) | ⟨i,p,a,d,z,rfl⟩ <;>
      rcases (iff y).mp m' with (⟨_,rfl⟩|⟨_,rfl⟩) | ⟨i',p',a',d',z',rfl⟩
    · exact h.cc (ne ∘ congrArg _)
    · exact (h.mc ..).symm
    · exact (h.pc d' z' _).symm
    · exact h.mc ..
    · exact h.mm (ne ∘ congrArg _)
    · exact (h.pm d' z' _).symm
    · exact h.pc d z _
    · exact h.pm d z _
    · by_cases e : (⟨i,p⟩ : Addrs g n k) = ⟨i',p'⟩
      · cases e
        obtain rfl := fit.unique d d'
        exact h.within d (ne ∘ congrArg _)
      · exact h.pp d d' e z z' (Subsingleton.elim ..)
  obtain ⟨q,tq,inc⟩ := s.extend all fin (fun x m => (ok x m).1) (fun x m => (ok x m).2) pr
  exact ⟨q,tq,
      fun c => inc _ (.inl (.inl ⟨c,rfl⟩)),
      fun b => inc _ (.inl (.inr ⟨b,rfl⟩)),
      fun i p a d z => inc _ ((iff _).mpr (.inr ⟨i,p,a,d,z,rfl⟩))⟩

end Align
end Book
end OAI.NumberTheory.BSD.RADCOM.Find.Search
