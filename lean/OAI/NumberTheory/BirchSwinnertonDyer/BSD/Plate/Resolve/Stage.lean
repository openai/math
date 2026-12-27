module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve.Piece

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve

open BSD.Common AlgebraicGeometry CategoryTheory

/-- Smooth quasi-projective pair, with boundary "walls" (SNC, as a list).
Walls with index ≥ age are padding by units. Slot 0 is also a placeholder. -/
structure Stage (k : Type) [Field k] where
  X : Sch k
  nice : Nice X
  age : ℕ
  pos : 0 < age
  W : ℕ → Idl X
  lp : ∀ i, (W i).LP
  zero : W 0 = ⊤
  pad : ∀ i, age ≤ i → W i = ⊤
  axes : ∀ x, Axes k ⊥ (fun i => (W i).st x) Set.univ

attribute [instance] Stage.nice

variable {k : Type} [Field k] {X Y : Sch k} {A B : Stage k}
    {m n : ℕ}

abbrev Stage.Pt (A : Stage k) := ↥A.X.scheme.left

namespace Idl
variable {I J E : Idl X} {H F : Idl Y} {p : Y ⟶ X}

lemma mul_le (I J : Idl X) : I*J ≤ I :=
  fun _ => _root_.Ideal.mul_le_left

lemma localize (h : I.pull p = H * F^n) {x y} (a : im p y = x)
    {e} (g : F.st y = Ideal.span {e}) :
    Transforms (sm p a) e n (I.st x) (H.st y) := by
  rw [Transforms,← st_pull,h,st_mul,st_pow,g,Ideal.span_singleton_pow]

lemma LP.after (l : I.LP) (h : I.pull p = H * F^n) (c : F.Cartier) :
    H.LP := by
  intro y
  obtain ⟨e,g,r⟩ := c y
  exact (localize h rfl g).principal r (l _)

lemma Cartier.pow (c : E.Cartier) (n : ℕ) : (E^n).Cartier :=
  fun x => by rw [st_pow]; exact (c x).pow n

lemma Cartier.top : (⊤ : Idl X).Cartier := fun _ => .top

lemma LP.top : (⊤ : Idl X).LP := Cartier.top.lp

lemma LP.pull (l : I.LP) (p : Y ⟶ X) : (I.pull p).LP := by
  intro y
  obtain ⟨x,h⟩ := l (im p y)
  rw [st_pull _ _ rfl,h,Ideal.map_span,Set.image_singleton]
  exact ⟨_,rfl⟩

lemma LP.cartier [Nice X] [CharZero k] (l : I.LP)
    (low : ∀ x, I.ord x ≤ 1) : I.Cartier := by
  intro x
  have := domain k (R:=X.stalk x)
  obtain ⟨a,h⟩ := l x
  refine ⟨a,h, isRegular_iff_ne_zero.mpr ?_⟩
  rintro rfl
  have := low x
  rw [ord_top.mpr (by simpa using h)] at this
  simp at this

end Idl

namespace Stage

lemma low (A : Stage k) (i : ℕ) (x) : (A.W i).ord x ≤ 1 :=
  (A.axes x).low (Set.mem_univ i)

lemma cartier [CharZero k] (A : Stage k) (i : ℕ) : (A.W i).Cartier :=
  (A.lp i).cartier (A.low i)

def overlay (A : Stage k) (H : Idl A.X) : ℕ → Idl A.X :=
  fun i => if i = 0 then H else A.W i

/-- Where H cuts well (smooth, crossing with all non-skipped walls).
Slot 0 should never be skipped. -/
def good (A : Stage k) (H : Idl A.X) (skip : Set ℕ) : Set A.Pt :=
  {x | Axes k ⊥ (fun i => (A.overlay H i).st x) skipᶜ}

variable {H : Idl A.X} {s t : Set ℕ} {x : A.Pt}

lemma good_low (a : x ∈ A.good H s) (z : 0 ∉ s) : H.ord x ≤ 1 := by
  simpa [overlay,Idl.ord] using (Axes.low a (i:=0) z)

lemma good_inc (h : s ⊆ t) : A.good H s ⊆ A.good H t :=
  fun _ a => Axes.subset a (Set.compl_subset_compl.mpr h)

lemma good_less (a : x ∈ A.good H s)
    (h : ∀ i ∈ s, i ∉ t → i ≠ 0 ∧ x ∉ (A.W i).V) : x ∈ A.good H t := by
  refine Axes.select a (fun i hi ne => ⟨fun si => ?_,rfl⟩)
  obtain ⟨g,m⟩ := h i si hi
  exact m (by simpa [overlay,g,Idl.mem] using ne)

lemma good_open (l : H.LP) (s : Set ℕ) : IsOpen (A.good H s) := by
  refine isOpen_iff_mem_nhds.mpr (fun x a => ?_)
  change ∀ᶠ y in nhds x, _
  refine (axes_nhds ((Set.finite_Iio A.age).sdiff (t:=s)) ?_ (Axes.subset a fun _ i => i.2)).mono ?_

  · intro i _
    unfold overlay
    split
    · exact l _
    · exact A.lp _ _

  · intro y b
    refine Axes.select b fun i hi ne => ⟨⟨?_,hi⟩,rfl⟩
    change i < _
    refine lt_of_not_ge fun h => ne ?_
    simp [overlay,(A.pos.trans_le h).ne',A.pad i h]

def old (A : Stage k) := Set.Ioo 0 A.age

lemma old_good [CharZero k] (low : H.ord x ≤ 1) :
    x ∈ A.good H A.old := by
  rintro u h ⟨i,hi⟩
  have zero (j) (hj : j ∈ u) : j = 0 := by
    obtain ⟨g,n⟩ := h j hj
    by_contra z
    have l := not_lt.mp (show ¬ j < A.age from fun lt => g ⟨Nat.pos_of_ne_zero z,lt⟩)
    exact n (by simp [overlay,z,A.pad j l])
  obtain rfl := zero i hi
  obtain ⟨d,b⟩ := (low_iff (k:=k) (I:=H.st x) (by simpa [overlay] using (h 0 hi).2)).mp low
  exact ⟨_,hi,d,.bot _,by simpa [overlay],fun j hj n => (n (zero j hj)).elim⟩

def tag (A : Stage k) (C : Idl A.X) : Set ℕ := {i | A.W i ≤ C}

/-- The permissible centers: smooth and crossing with the walls
that don't contain them. -/
structure Perm (A : Stage k) (C : Idl A.X) : Prop where
  neat : C.Neat
  center : ∀ x ∈ C.V,
    Axes k (C.st x) (fun i => (A.W i).st x) (A.tag C)ᶜ

lemma perm_inter (A : Stage k) (f : s.Finite) : A.Perm (⨆ i ∈ s, A.W i) := by
  constructor
  · intro x
    simp only [Idl.st_iSup]
    exact ((A.axes x).subset (Set.subset_univ _)).clean f (fun i _ => A.lp i x)
  · intro x h
    simp only [Idl.st_iSup]
    exact ((A.axes x).cut_many f (Set.subset_univ _) (fun i _ => A.lp i x)
      (fun i hi => Idl.anti (le_iSup₂_of_le i hi le_rfl) h)).subset
        (fun i n => ⟨trivial, fun hi => n (show A.W i ≤ ⨆ j ∈ s, A.W j from le_iSup₂_of_le i hi le_rfl)⟩)

lemma perm_wall (A : Stage k) (i) : A.Perm (A.W i) := by
  simpa using A.perm_inter (Set.finite_singleton i)

end Stage

def bit (s : Set ℕ) := s.indicator (fun _ => 1 : ℕ → ℕ)

lemma bit_yes {s : Set ℕ} {i} (h : i ∈ s) : bit s i = 1 := Set.indicator_of_mem h _

lemma bit_no {s : Set ℕ} {i} (h : i ∉ s) : bit s i = 0 := Set.indicator_of_notMem h _

lemma bit_eq {s t : Set ℕ} {i} (h : i ∈ s ↔ i ∈ t) : bit s i = bit t i := by
  by_cases m : i ∈ s
  · rw [bit_yes m,bit_yes (h.mp m)]
  · rw [bit_no m,bit_no (mt h.mpr m)]

lemma IsBlow.axes [Nice X] {W : ℕ → Idl X} {V : ℕ → Idl Y}
    {C : Idl X} {p : Y ⟶ X} (b : IsBlow C p) (c : C.Neat)
    {s tag : Set ℕ} {l : ℕ}
    (center : ∀ x ∈ C.V, Axes k (C.st x) (fun i => (W i).st x) (s \ tag))
    (new : V l = C.pull p)
    (eq : ∀ i ∈ s, i ≠ l →
      (W i).pull p = V i * (C.pull p)^bit tag i)
    (y) (a : Axes k ⊥ (fun i => (W i).st (im p y)) s) :
    Axes k ⊥ (fun i => (V i).st y) s := by
  obtain ⟨e,g,-⟩ := b.exc y
  refine ((b.stalk rfl g).axes (tag:=tag) (c _) (a.subset (Set.sdiff_subset (t:={l})))
    (fun h => (center _ h).subset (fun _ i => ⟨i.1.1,i.2⟩))
    ?_ ?_ (l:=l) (by rw [new]; exact g)).subset (by grind)
  · intro i hi m
    apply Idl.localize _ rfl g
    simpa only [bit_yes m] using eq i hi.1 hi.2
  · intro i hi m
    rw [← Idl.st_pull,eq i hi.1 hi.2,bit_no m,pow_zero,mul_one]

/-- One permissible blowup. -/
structure Step (A B : Stage k) where
  C : Idl A.X
  perm : A.Perm C
  p : B.X ⟶ A.X
  blow : IsBlow C p
  proper : IsProper p.scheme.left
  age : B.age = A.age + 1
  new : B.W A.age = C.pull p
  eq : ∀ i, i ≠ A.age → (A.W i).pull p = B.W i * (C.pull p)^bit (A.tag C) i

lemma Idl.eq_top_of_pull {I : Idl X} {J E : Idl Y} {p : Y ⟶ X}
    (g : I.pull p = J * E) (e : I = ⊤) : J = ⊤ := by
  rw [e,pull_top] at g
  exact top_unique (g.le.trans (mul_le _ _))

theorem Stage.Perm.next [CharZero k] {C : Idl A.X} (h : A.Perm C) :
    ∃ B, ∃ s : Step A B, s.C = C := by
  obtain ⟨Y,p,b,q,l,o⟩ := blow_smooth Nice.qp h.neat
  have : Nice Y := ⟨l,q⟩
  let V i := if i = A.age then C.pull p else
    ((A.W i).pull p).quotient ((C.pull p)^bit (A.tag C) i)
  have new : V A.age = C.pull p := _root_.ite_eq_left rfl
  have eq i (n : i ≠ A.age) :
      (A.W i).pull p = V i * (C.pull p)^bit (A.tag C) i := by
    simp only [V,_root_.ite_eq_right n]
    exact ((b.exc.pow _).lp.div q (by
      by_cases m : i ∈ A.tag C
      · rw [bit_yes m,pow_one]; exact Idl.pull_mono m _
      · rw [bit_no m]; simp [Idl.one_eq])).symm

  refine ⟨⟨Y,‹_›,_,Nat.succ_pos _,V,?_,Idl.eq_top_of_pull (eq 0 A.pos.ne) A.zero,?_,?_⟩,
    ⟨C,h,p,b,o,rfl,new,eq⟩,rfl⟩
  · intro i
    rcases eq_or_ne i A.age with rfl|n
    · rw [new]; exact b.exc.lp
    · exact (A.lp i).after (eq i n) b.exc
  · intro i hi
    exact Idl.eq_top_of_pull (eq i (by omega)) (A.pad i (by omega))
  · exact fun y => b.axes h.neat (fun x m => (h.center x m).subset fun _ i => i.2) new (fun i _ => eq i)
      y (A.axes _)

namespace Step

variable (s : Step A B) {I J : Idl A.X}

def E : Idl B.X := s.C.pull s.p

lemma cartier : s.E.Cartier := s.blow.exc

lemma gen (y) :
    ∃ e, s.E.st y = Ideal.span {e} ∧ Carries (sm s.p rfl) e :=
  let ⟨e,g,_⟩ := s.cartier y
  ⟨e,g,(s.blow.stalk rfl g).carries⟩

lemma thru {i} (n : i ≠ A.age) {y} (m : y ∈ (B.W i).V) :
    im s.p y ∈ (A.W i).V :=
  (Idl.mem_pull ..).mp (Idl.anti ((s.eq i n).le.trans (Idl.mul_le _ _)) m)

lemma tag_iff [CharZero k] {i} : i ∈ A.tag s.C ↔ s.C.V ⊆ (A.W i).V :=
  ⟨fun h => Idl.anti h,s.perm.neat.le⟩

def act (n : ℕ) (I : Idl A.X) : Idl B.X :=
  (I.pull s.p).quotient (s.E^n)

lemma act_mono (mn : m ≤ n) (ij : I ≤ J) : s.act m I ≤ s.act n J := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le mn
  apply Idl.le_quotient.mpr
  rw [pow_add,← mul_assoc]
  exact (Idl.mul_le _ _).trans ((Idl.quotient_mul_le _ _).trans (Idl.pull_mono ij _))

variable [CharZero k]

lemma exact (h : s.C.V ⊆ I.bad n) :
    I.pull s.p = s.act n I * s.E^n :=
  ((s.cartier.pow n).lp.div Nice.qp
    (by rw [E, ← Idl.pull_pow]; exact Idl.pull_mono (s.perm.neat.power h) _)).symm

lemma first (h : s.C.V ⊆ I.V) : I.pull s.p = s.act 1 I * s.E := by
  simpa using s.exact (n:=1) (I:=I) (by rwa [Idl.bad_one])

lemma act_wall {i} (n : i ≠ A.age) (h : s.C.V ⊆ (A.W i).V) :
    s.act 1 (A.W i) = B.W i := by
  rw [← s.cartier.cancel_eq,← s.first h,s.eq i n,bit_yes (s.tag_iff.mpr h),pow_one]
  rfl

lemma good {t : Set ℕ} (h : s.C.V ⊆ I.V) {y}
    (a : im s.p y ∈ A.good I t) :
    y ∈ B.good (s.act 1 I) t := by
  refine s.blow.axes s.perm.neat (l:=A.age) (tag:=insert 0 (A.tag s.C)) ?_ ?_ ?_ y a
  · intro x m
    refine (s.perm.center x m).select (fun i hi _ => ⟨fun g => hi.2 (.inr g),?_⟩)
    rw [Stage.overlay,_root_.ite_eq_right (fun e => hi.2 (.inl e))]
  · rw [Stage.overlay,_root_.ite_eq_right A.pos.ne',s.new]
  · intro i _ n
    simp only [Stage.overlay]
    split
    next z =>
      rw [bit_yes (by exact Or.inl z),pow_one]
      exact s.first h
    next z =>
      have : bit (insert 0 (A.tag s.C)) i = bit (A.tag s.C) i := bit_eq (by simp [z])
      rw [this,s.eq i n]

end Step

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve
