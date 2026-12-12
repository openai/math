import OAI.Geometry.Skein.CouponArray.PrismArrays

/-!
A family of disjoint placements can be ordered and refined one slot at a time.
-/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks CouponArray Set Function _root_.CategoryTheory
open scoped Classical

variable {M N : Type} [Monoid M] [Separation M] [Monoid N] [Separation N]
variable {X Y Z : Type} {l m n : ℕ}

def SeparatePlacements (x y : M) := away x y ∨ away y x

namespace SeparatePlacements

lemma symm {x y : M} (h : SeparatePlacements x y) : SeparatePlacements y x := Or.symm h

lemma before {x y : M} (h : SeparatePlacements x y) (a b : M) : SeparatePlacements (x*a) (y*b) := by
  rcases h with h|h
  · exact .inl (Separation.away_before a b h)
  · exact .inr (Separation.away_before b a h)

lemma after {x y : M} (h : SeparatePlacements x y) (z : M) : SeparatePlacements (z*x) (z*y) := by
  rcases h with h|h
  · exact .inl (Separation.away_after z h)
  · exact .inr (Separation.away_after z h)

lemma slide {x y : M} (h : SeparatePlacements x y) (s : PlacementHom M N) :
    SeparatePlacements (s.act x) (s.act y) := by
  rcases h with h|h
  · exact .inl (s.away' h)
  · exact .inr (s.away' h)

end SeparatePlacements

class CancellativeSeparation (M : Type) [Monoid M] [Separation M] : Prop where
  irrefl (x : M) : ¬ away x x
  reflect (z : M) {x y} : away (z*x) (z*y) → away x y

namespace SeparatePlacements

variable [CancellativeSeparation M]

lemma irrefl (x : M) : ¬ SeparatePlacements x x :=
  fun h => h.elim (CancellativeSeparation.irrefl _) (CancellativeSeparation.irrefl _)

lemma ne {x y : M} (h : SeparatePlacements x y) : x ≠ y := by
  rintro rfl; exact irrefl _ h

lemma not_dvd {x y : M} (h : SeparatePlacements x y) : ¬ x ∣ y := by
  rintro ⟨w, rfl⟩
  exact (h.before w 1).ne (mul_one _).symm

lemma reflect (z : M) {x y : M} : SeparatePlacements (z*x) (z*y) → SeparatePlacements x y := by
  rintro (h|h)
  · exact .inl (CancellativeSeparation.reflect z h)
  · exact .inr (CancellativeSeparation.reflect z h)

end SeparatePlacements

def SeparatedFibers (f : Incidence M m n) :=
  ∀ ⦃i i' j⦄ (u : f.hit i j) (v : f.hit i' j), i ≠ i' →
    SeparatePlacements (f.put u) (f.put v)

lemma separated_columnFibers (f : HorizontalBar M m n) : SeparatedFibers f.toIncidence :=
  fun _ _ _ u v ne => .inl (f.separated u v ne)

lemma separated_rowFibers (f : VerticalBar M m n) : SeparatedFibers f.toIncidence := by
  intro i i' j u v ne
  rcases lt_or_gt_of_ne ne with h|h
  · exact .inl (f.ordered_placements u v h)
  · exact .inr (f.ordered_placements v u h)

@[ext] structure PlacedLabel (M X : Type) where
  base : M
  payload : X

def PlacedLabel.advance (a : M) (p : X → Y) (x : PlacedLabel M X) : PlacedLabel M Y :=
  ⟨a * x.base, p x.payload⟩

def PlacedLabel.map (s : PlacementHom M N) (p : X → Y) (x : PlacedLabel M X) : PlacedLabel N Y :=
  ⟨s.act x.base, p x.payload⟩

omit [Separation M] in
lemma PlacedLabel.inj [IsCancelMul M] (a : M) {p : X → Y} (hp : Injective p) :
    Injective (PlacedLabel.advance a p) :=
  fun _ _ e => PlacedLabel.ext (mul_left_cancel (congrArg PlacedLabel.base e))
    (hp (congrArg PlacedLabel.payload e))

structure DisjointPlacements (M : Type) [Monoid M] [Separation M] (X : Type) where
  labels : Set (PlacedLabel M X)
  finite : labels.Finite
  sep : labels.Pairwise (fun x y => SeparatePlacements x.base y.base)

namespace DisjointPlacements

lemma ext {u v : DisjointPlacements M X} (h : ∀ x, x ∈ u.labels ↔ x ∈ v.labels) : u = v := by
  cases u; cases v; cases Set.ext h; rfl

def singleton (x : X) : DisjointPlacements M X :=
  ⟨{⟨1, x⟩}, finite_singleton _, pairwise_singleton _ _⟩

lemma mem_singleton (x : X) (y : PlacedLabel M X) : y ∈ (singleton x).labels ↔ y = ⟨1, x⟩ :=
  Iff.rfl

lemma singleton_inj : Injective (singleton (X := X) (M := M)) := by
  intro x y h
  have e : (⟨1,x⟩ : PlacedLabel M X) ∈ (singleton y).labels := by rw [← h]; rfl
  exact congrArg PlacedLabel.payload ((mem_singleton _ _).mp e)

def map (s : PlacementHom M N) (p : X → Y) (u : DisjointPlacements M X) :
    DisjointPlacements N Y where
  labels := PlacedLabel.map s p '' u.labels
  finite := u.finite.image _
  sep := by
    rintro _ ⟨_, hx, rfl⟩ _ ⟨_, hy, rfl⟩ ne
    exact (u.sep hx hy (fun e => ne (by rw [e]))).slide s

lemma map_singleton (s : PlacementHom M N) (p : X → Y) (x : X) :
    map s p (singleton x) = singleton (p x) := by
  apply ext
  intro y
  change y ∈ PlacedLabel.map s p '' _ ↔ y = _
  change y ∈ _ '' {_} ↔ _
  simp [PlacedLabel.map, s.one]

lemma map_id {s : PlacementHom M M} {p : X → X} (hs : s.act = id) (hp : p = id)
    (u : DisjointPlacements M X) : map s p u = u := by
  have e : PlacedLabel.map s p = id := by funext x; simp [PlacedLabel.map,hs,hp]
  exact ext fun _ => by rw [map]; dsimp; rw [e,image_id]

lemma map_comp {L : Type} [Monoid L] [Separation L]
    (s : PlacementHom M N) (t : PlacementHom N L) (p : X → Y) (q : Y → Z)
    {a : PlacementHom M L} {b}
    (hs : t.act ∘ s.act = a.act) (hp : q ∘ p = b)
    (u : DisjointPlacements M X) : map t q (map s p u) = map a b u := by
  have e : (fun x => PlacedLabel.map t q (PlacedLabel.map s p x)) = PlacedLabel.map a b :=
    funext fun _ => PlacedLabel.ext (congrFun hs _) (congrFun hp _)
  exact ext fun _ => by simp only [map,image_image,e]

def RefinedBy (r : X → X → Prop) (u v : DisjointPlacements M X) :=
  ∀ y ∈ v.labels, ∃ x ∈ u.labels, x.base ∣ y.base ∧ r x.payload y.payload

namespace RefinedBy

variable {r : X → X → Prop} {t : Y → Y → Prop} {u v w : DisjointPlacements M X}

lemma refl (hr : ∀ x, r x x) (u : DisjointPlacements M X) : RefinedBy r u u :=
  fun _ h => ⟨_, h, dvd_refl _, hr _⟩

lemma trans (hr : ∀ x y z, r x y → r y z → r x z)
    (h : RefinedBy r u v) (k : RefinedBy r v w) : RefinedBy r u w := by
  intro z hz
  obtain ⟨y, hy, dy, ey⟩ := k z hz
  obtain ⟨x, hx, dx, ex⟩ := h y hy
  exact ⟨x, hx, dx.trans dy, hr _ _ _ ex ey⟩

lemma map (h : RefinedBy r u v) (s : PlacementHom M N)
    {p : X → Y} (hp : ∀ x y, r x y → t (p x) (p y)) :
    RefinedBy t (u.map s p) (v.map s p) := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx, ⟨z, hz⟩, e⟩ := h y hy
  exact ⟨_, ⟨x, hx, rfl⟩, ⟨_, (congrArg s.act hz).trans (s.mult ..)⟩, hp _ _ e⟩

end RefinedBy
end DisjointPlacements

abbrev PlacementFamily (M : Type) [Monoid M] [Separation M] (X : Type) (m : ℕ) :=
  Fin m → DisjointPlacements M X

namespace PlacementFamily

def scatter {f : Incidence M m n} (h : SeparatedFibers f) (p : X → Y)
    (b : GridResolution.PlacementFamily M X m) :
    GridResolution.PlacementFamily M Y n := fun j => {
  labels := {y | ∃ i, ∃ (u : f.hit i j), ∃ x ∈ (b i).labels, PlacedLabel.advance (f.put u) p x = y}
  finite := by
    have : (⋃ i, ⋃ (u : f.hit i j), PlacedLabel.advance (f.put u) p '' (b i).labels).Finite :=
      finite_iUnion fun i => finite_iUnion fun _ => (b i).finite.image _
    exact this.subset fun _ ⟨i, u, k⟩ => mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨u, k⟩⟩
  sep := by
    rintro _ ⟨i, u, x, hx, rfl⟩ _ ⟨i', v, y, hy, rfl⟩ ne
    by_cases e : i = i'
    · subst i'
      exact ((b i).sep hx hy (fun he => ne (by rw [he]))).after _
    · exact (h u v e).before _ _
}

variable {f : Incidence M m n}

lemma scatter_id (h : SeparatedFibers (Incidence.id M m)) {p : X → X} (hp : p = id)
    (b : GridResolution.PlacementFamily M X m) : scatter h p b = b := by
  subst p; funext j
  apply DisjointPlacements.ext; intro x
  constructor
  · rintro ⟨i, e, y, hy, rfl⟩
    change i = j at e
    subst i
    have g : PlacedLabel.advance 1 id y = y := PlacedLabel.ext (one_mul _) rfl
    exact g.symm ▸ hy
  · exact fun hx => ⟨_, rfl, x, hx, PlacedLabel.ext (one_mul _) rfl⟩

lemma scatter_seq {g : Incidence M n l} (h : SeparatedFibers f) (k : SeparatedFibers g)

    (hk : SeparatedFibers (f.seq g)) (p : X → Y) (q : Y → Z) {r}
    (e : q ∘ p = r) (b : GridResolution.PlacementFamily M X m) :
    scatter k q (scatter h p b) = scatter hk r b := by
  subst r; funext j; apply DisjointPlacements.ext; intro z
  constructor
  · rintro ⟨a, v, _, ⟨i, u, x, hx, rfl⟩, rfl⟩
    refine ⟨i, ⟨a, u, v⟩, x, hx, ?_⟩
    rw [Incidence.put_comp u v]; exact PlacedLabel.ext (mul_assoc ..) rfl
  · rintro ⟨i, ⟨a, u, v⟩, x, hx, rfl⟩
    refine ⟨a, v, _, ⟨i, u, x, hx, rfl⟩, ?_⟩
    rw [Incidence.put_comp u v]; exact PlacedLabel.ext (mul_assoc ..).symm rfl

lemma map_scatter {W : Type} (s : PlacementHom M N) (h : SeparatedFibers f)
    (k : SeparatedFibers (f.placementHom s)) (p : X → Y) (q : W → Z)
    (a : X → W) (c : Y → Z) (e : ∀ x, c (p x) = q (a x))
      (b : GridResolution.PlacementFamily M X m) :
    (DisjointPlacements.map s c ∘ scatter h p b) = scatter k q (DisjointPlacements.map s a ∘
        b) := by
  funext j; apply DisjointPlacements.ext; intro z
  constructor
  · rintro ⟨_, ⟨i, u, x, hx, rfl⟩, rfl⟩
    exact ⟨i, u, _, ⟨x, hx, rfl⟩, PlacedLabel.ext (s.mult ..).symm (e _).symm⟩
  · rintro ⟨i, u, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨i, u, x, hx, rfl⟩, PlacedLabel.ext (s.mult ..) (e _)⟩

variable {r : X → X → Prop} {t : Y → Y → Prop} {p : X → Y}

def RefinedBy (r : X → X → Prop) (a b : GridResolution.PlacementFamily M X m) :=
  ∀ i, DisjointPlacements.RefinedBy r (a i) (b i)

lemma refinedBy_scatter (h : SeparatedFibers f) (hp : ∀ x y, r x y → t (p x) (p y))
    {a b : GridResolution.PlacementFamily M X m} (e : RefinedBy r a b) :
    RefinedBy t (scatter h p a) (scatter h p b) := by
  rintro j _ ⟨i, u, y, hy, rfl⟩
  obtain ⟨x, hx, dx, ex⟩ := e i y hy
  exact ⟨_, ⟨i, u, x, hx, rfl⟩, mul_dvd_mul_left _ dx, hp _ _ ex⟩

variable [CancellativeSeparation M] [IsCancelMul M]

lemma mem_scatter (h : SeparatedFibers f) (hp : Injective p)
    (a : GridResolution.PlacementFamily M X m)
    {i j} (u : f.hit i j) (x) :
    PlacedLabel.advance (f.put u) p x ∈ (scatter h p a j).labels ↔ x ∈ (a i).labels := by
  constructor
  · rintro ⟨i', v, y, hy, e⟩
    by_cases k : i' = i
    · subst i'
      obtain rfl := PlacedLabel.inj _ hp e
      exact hy
    · exact (((h v u k).before _ _).ne (congrArg PlacedLabel.base e)).elim
  · exact fun hx => ⟨i, u, x, hx, rfl⟩

lemma scatter_inj (h : SeparatedFibers f) (all : f.Full) (hp : Injective p) :
    Injective (scatter h p) := by
  intro a b e; funext i; obtain ⟨j, u⟩ := all i
  exact DisjointPlacements.ext fun x => by rw [← mem_scatter h hp a u,← mem_scatter h hp b u,e]

lemma scatter_reflect (h : SeparatedFibers f) (all : f.Full)
    (hp : ∀ x y, t (p x) (p y) → r x y) {a b}
    (e : RefinedBy t (scatter h p a) (scatter h p b)) :
    RefinedBy r a b := by
  intro i y hy
  obtain ⟨j, u⟩ := all i
  obtain ⟨_, ⟨i', v, x, hx, rfl⟩, dx, ex⟩ := e j _ ⟨i, u, y, hy, rfl⟩
  obtain rfl : i' = i := by_contra fun k => ((h v u k).before _ _).not_dvd dx
  obtain ⟨z, k⟩ := dx
  change f.put u * y.base = f.put u * x.base * z at k
  exact ⟨x, hx, ⟨z, mul_left_cancel (k.trans (mul_assoc ..))⟩, hp _ _ ex⟩

lemma range_scatter (h : SeparatedFibers f) (all : f.Full) (hp : Injective p)
    (b : GridResolution.PlacementFamily M Y n)
    (im : ∀ j, ∀ y ∈ (b j).labels, ∃ i, ∃ u : f.hit i j,
        y ∈ range (PlacedLabel.advance (f.put u) p)) :
    b ∈ range (scatter h p) := by
  choose k w using all
  let a : GridResolution.PlacementFamily M X m := fun i => {
    labels := (PlacedLabel.advance (f.put (w i)) p) ⁻¹' (b (k i)).labels
    finite := (b _).finite.preimage (PlacedLabel.inj _ hp).injOn
    sep := fun _ hx _ hy ne => SeparatePlacements.reflect _ ((b _).sep hx hy (fun e => ne (PlacedLabel.inj _ hp e)))
  }
  refine ⟨a, ?_⟩
  funext j; apply DisjointPlacements.ext; intro y
  constructor
  · rintro ⟨i, u, x, hx, rfl⟩
    obtain rfl := f.right_unique u (w i)
    exact hx

  · intro hy
    obtain ⟨i, u, x, rfl⟩ := im j y hy
    obtain rfl := f.right_unique u (w i)
    exact ⟨i, u, x, hy, rfl⟩

lemma scatter_lift (h : SeparatedFibers f) (all : f.Full) (hp : Injective p)
    (lift : ∀ x y, t (p x) y → y ∈ range p) {a b}
    (e : RefinedBy t (scatter h p a) b) :
    b ∈ range (scatter h p) := by
  apply range_scatter h all hp; intro j y hy
  obtain ⟨_, ⟨i, u, x, _, rfl⟩, ⟨z, d⟩, k⟩ := e j y hy
  obtain ⟨w, hw⟩ := lift _ _ k
  exact ⟨i, u, ⟨x.base*z, w⟩, PlacedLabel.ext ((mul_assoc ..).symm.trans d.symm) hw⟩

end PlacementFamily

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks CouponArray Set Function _root_.CategoryTheory
open scoped Classical

variable {M : Type} [Monoid M] [Separation M]
variable {P : Topology.Prism} {X : Type} {l m n : ℕ}

namespace PlacementFamily

def Singleton (a : GridResolution.PlacementFamily M X m) :=
  ∀ i, ∃ x, a i = DisjointPlacements.singleton x

instance : CancellativeSeparation (Disk P) where
  irrefl := disk_away_self
  reflect z x y h p := disjoint_left.mpr fun a l r =>
    disjoint_left.mp (h p)
      (((z.get p).closedBall_mul (x.get p) ((z.get p).f a)).mpr (by simpa only [Homothety.inv_cancel] using l))
      (((z.get p).closedBall_mul (y.get p) ((z.get p).f a)).mpr (by simpa only [Homothety.inv_cancel] using r))

instance : CancellativeSeparation (Height P) where
  irrefl := height_away_self
  reflect z x y h p := by
    have e : (z.get p * x.get p).hi ≤ (z.get p * y.get p).lo := h p
    rw [LittleDisk.hi_mul, LittleDisk.lo_mul] at e
    exact (z.get p).mono.le_iff_le.mp e

lemma disk_distant {a b : Disk P} (h : SeparatePlacements a b) : away a b := by
  rcases h with h|h
  · exact h
  · exact fun p => Disjoint.symm (h p)

abbrev LabelAt (b : GridResolution.PlacementFamily M X n) :=
  { x : Fin n × PlacedLabel M X // x.2 ∈ (b x.1).labels }

theorem finite_pin (b : GridResolution.PlacementFamily M X n) : Finite (LabelAt b) := by
  have : (⋃ j, ({j} : Set (Fin n)) ×ˢ (b j).labels).Finite :=
    finite_iUnion (fun j => (finite_singleton _).prod (b j).finite)
  have h : {x : Fin n × PlacedLabel M X | x.2 ∈ (b x.1).labels}.Finite :=
    this.subset (fun _ h => mem_iUnion.mpr ⟨_, rfl, h⟩)
  exact h.to_subtype

namespace LabelAt

def index {b : GridResolution.PlacementFamily M X n} (x : LabelAt b) := x.val.1

def placedLabel {b : GridResolution.PlacementFamily M X n} (x : LabelAt b) := x.val.2

lemma mem {b : GridResolution.PlacementFamily M X n} (x : LabelAt b) :
    x.placedLabel ∈ (b x.index).labels := x.property

lemma sep {b : GridResolution.PlacementFamily M X n} {x y : LabelAt b} (ne : x ≠ y)
    (e : x.index = y.index) :
    SeparatePlacements x.placedLabel.base y.placedLabel.base :=
  (b _).sep x.mem (e.symm ▸ y.mem) (fun g => ne (Subtype.ext (Prod.ext e g)))

end LabelAt

def read {b : GridResolution.PlacementFamily M X n} (e : Fin m ≃ LabelAt b) : Incidence M m n where
  hit i j := (e i).index = j
  right_unique x y := x.symm.trans y
  put {i} _ _ := (e i).placedLabel.base

lemma read_full {b : GridResolution.PlacementFamily M X n} (e : Fin m ≃ LabelAt b) :
    (read e).Full :=
  fun _ => ⟨_, rfl⟩

lemma read_spread {b : GridResolution.PlacementFamily M X n} (e : Fin m ≃ LabelAt b) :
    SeparatedFibers (read e) :=
  fun _ _ _ u v ne => LabelAt.sep (e.injective.ne ne) (u.trans v.symm)

lemma read_scatter {b : GridResolution.PlacementFamily M X n} (e : Fin m ≃ LabelAt b) :
    ∃ a : GridResolution.PlacementFamily M X m, Singleton a ∧ scatter (read_spread e) id a = b := by
  let a : GridResolution.PlacementFamily M X m :=
    fun i => DisjointPlacements.singleton (e i).placedLabel.payload
  have eq (i : Fin m) :
      PlacedLabel.advance (e i).placedLabel.base id ⟨1, (e i).placedLabel.payload⟩ = (e i).placedLabel :=
    PlacedLabel.ext (mul_one _) rfl
  refine ⟨a, fun _ => ⟨_, rfl⟩, ?_⟩
  funext j; apply DisjointPlacements.ext; intro y
  constructor
  · rintro ⟨i, u, x, hx, rfl⟩
    obtain rfl := (DisjointPlacements.mem_singleton _ _).mp hx
    change PlacedLabel.advance (e i).placedLabel.base _ _ ∈ _
    change (e i).index = j at u
    rw [eq, ← u]
    exact (e i).mem
  · intro hy
    obtain ⟨i, k⟩ := e.surjective ⟨⟨j, y⟩, hy⟩
    exact ⟨i, congrArg LabelAt.index k, _, (DisjointPlacements.mem_singleton _ _).mpr rfl,
        (eq i).trans (congrArg LabelAt.placedLabel k)⟩

lemma scatter_read [CancellativeSeparation M] {f : Incidence M m n}
    (h : SeparatedFibers f) (all : f.Full) {a : GridResolution.PlacementFamily M X m}
      (ha : Singleton a)
    {b} (he : scatter h id a = b) :
    ∃ e : Fin m ≃ LabelAt b, f = read e := by
  subst b
  let b := scatter h id a
  choose x hx using ha
  choose j u using all
  let φ (i) : LabelAt b := ⟨⟨j i, ⟨f.put (u i), x i⟩⟩, by
    refine ⟨i, u i, ⟨1, x i⟩, ?_, PlacedLabel.ext (mul_one _) rfl⟩
    rw [hx]; rfl⟩
  have base (i k) (v : f.hit i k) : (φ i).placedLabel.base = f.put v := by
    obtain rfl := f.right_unique v (u i); rfl
  have inj : Injective φ := by
    intro i i' g; by_contra ne
    have v : f.hit i' (j i) := (show j i' = j i from congrArg LabelAt.index g.symm) ▸ u i'
    exact (h (u i) v ne).ne (by rw [← base, ← base, g])
  have sur : Surjective φ := by
    rintro ⟨⟨k, y⟩, hy⟩
    change y ∈ (b k).labels at hy
    obtain ⟨i, v, z, hz, g⟩ := hy
    obtain rfl := f.right_unique v (u i)
    rw [hx, DisjointPlacements.mem_singleton] at hz
    subst z
    refine ⟨i, Subtype.ext (Prod.ext rfl ?_)⟩
    change (φ i).placedLabel = y
    rw [← g]
    exact PlacedLabel.ext (mul_one _).symm rfl
  let e := Equiv.ofBijective φ ⟨inj, sur⟩
  refine ⟨e, Incidence.ext (fun i k => ?_) (fun i k v _ => (base i k v).symm)⟩
  change f.hit i k ↔ j i = k
  exact ⟨f.right_unique (u i), by rintro rfl; exact u i⟩

lemma chord (b : GridResolution.PlacementFamily (Disk P) X n) :
    ∃ (m : ℕ) (g : HorizontalBar (Disk P) m n), g.Full ∧
      ∃ a : GridResolution.PlacementFamily (Disk P) X m, Singleton a ∧
        scatter (separated_columnFibers g) id a = b := by
  have := finite_pin b
  let := Fintype.ofFinite (LabelAt b)
  let e := (Fintype.equivFin (LabelAt b)).symm
  exact ⟨_, ⟨read e, fun u v ne => disk_distant (read_spread e u v ne)⟩,
    read_full e, read_scatter e⟩

lemma chord_perm {g : HorizontalBar (Disk P) m n} {g' : HorizontalBar (Disk P) l n}
    (h : g.Full) (h' : g'.Full)
    {a : GridResolution.PlacementFamily (Disk P) X m} (ha : Singleton a)
      {a' : GridResolution.PlacementFamily (Disk P) X l} (ha' : Singleton a')
    (eq : scatter (separated_columnFibers g) id a = scatter (separated_columnFibers g') id a') :
    ∃ v : Fin l ≃ Fin m, (HorizontalBar.pick _ v.toEmbedding).seq g' = g := by
  obtain ⟨e, he⟩ := scatter_read (separated_columnFibers g) h ha eq
  obtain ⟨e', he'⟩ := scatter_read (separated_columnFibers g') h' ha' rfl
  let v := e'.trans e.symm
  have k (i) : e (v i) = e' i := Equiv.apply_symm_apply _ _
  refine ⟨v, HorizontalBar.ext ?_⟩
  change Incidence.seq _ g'.toIncidence = g.toIncidence
  rw [he', he]
  refine Incidence.ext ?_ ?_
  · intro i j
    change (∃ t, i = v t ∧ (e' t).index = j) ↔ (e i).index = j
    obtain ⟨t, rfl⟩ := v.surjective i
    rw [k]; simp
  · rintro i j ⟨t, u, w⟩ _
    rw [Incidence.put_comp u w]
    change (e' t).placedLabel.base * 1 = (e i).placedLabel.base
    rw [show i = v t from u, k, mul_one]

/-- Dual vertex map of a monotone map on edges. -/
private def Dual (f : Fin m → Fin n) (v : Vertex n → Vertex m) :=
  ∀ j i, (f i).castSucc < j ↔ i.castSucc < v j

private lemma smaller {x y : Vertex m}
    (h : ∀ i : Fin m, i.castSucc < x → i.castSucc < y) : x ≤ y := by
  by_contra! lt
  let i : Fin m := ⟨y.val, lt_of_lt_of_le lt (Fin.le_last x)⟩
  exact (lt_irrefl y) (h i lt)

private lemma dual (f : Fin m → Fin n) (hf : Monotone f) :
    ∃ v, Monotone v ∧ Dual f v := by
  have step (j : Vertex n) : ∃ x : Vertex m,
      ∀ i, (f i).castSucc < j ↔ i.castSucc < x := by
    let s := {i | (f i).castSucc < j}
    by_cases h : s.Nonempty
    · obtain ⟨t, ht, max⟩ := s.exists_max_image id s.toFinite h
      refine ⟨t.succ, ?_⟩
      intro i
      rw [Fin.castSucc_lt_succ_iff]
      exact ⟨fun hi => max i hi, fun hi => lt_of_le_of_lt (hf hi) ht⟩
    · exact ⟨0, fun i => iff_of_false (fun hi => h ⟨i, hi⟩) (Fin.zero_le _).not_gt⟩
  choose v hv using step
  exact ⟨v, fun a b h => smaller fun i l => (hv b i).mp (((hv a i).mpr l).trans_le h), hv⟩

private lemma Dual.over {f : Fin m → Fin n} {v} (hv : Dual f v)
    (i j) : (f i = j) ↔ Over v i j := by
  rw [Over, ← not_lt, ← hv, ← hv, not_lt]
  simp only [Fin.castSucc_lt_succ_iff, Fin.castSucc_le_castSucc_iff]
  exact (le_antisymm_iff.trans and_comm)

private lemma dual_from {f : Fin m → Fin n} {v : Vertex n → Vertex m} (hv : Monotone v)
    (h : ∀ i, Over v i (f i)) : Dual f v := by
  intro j i
  constructor
  · exact fun l => (h i).2.trans_le (hv (show (f i).succ ≤ j from l))
  · intro l
    by_contra! e
    exact l.not_ge ((hv e).trans (h i).1)

lemma eq_of_full_toIncidence_eq {g g' : VerticalBar M m n} (h : g.Full) (e : g.toIncidence = g'.toIncidence) :
    g = g' := by
  choose f hf using h
  have l : Dual f g.vertex := dual_from g.mono (fun i => (g.span ..).mp (hf i))
  have r : Dual f g'.vertex := dual_from g'.mono (fun i => (g'.span ..).mp (by rw [← e]; exact hf i))
  exact VerticalBar.ext e (funext fun j => le_antisymm
    (smaller fun i => by rw [← l, ← r]; exact id)
    (smaller fun i => by rw [← l,← r]; exact id))

private def key {b : GridResolution.PlacementFamily (Height P) X n} (x : LabelAt b) :
    Lex (Fin n × ℝ) :=
  toLex (x.index, (x.placedLabel.base.get P.point).lo)

private lemma key_lt {b : GridResolution.PlacementFamily (Height P) X n} {x y : LabelAt b} :
    key x < key y ↔ x.index < y.index ∨ x.index = y.index ∧
      away x.placedLabel.base y.placedLabel.base := by
  rw [Prod.Lex.lt_iff]
  refine or_congr Iff.rfl ?_
  change x.index = y.index ∧ (x.placedLabel.base.get P.point).lo <
    (y.placedLabel.base.get P.point).lo ↔ _
  constructor
  · rintro ⟨e, h⟩
    have ne : x ≠ y := by rintro rfl; exact lt_irrefl _ h
    rcases LabelAt.sep ne e with l|r
    · exact ⟨e, l⟩
    · exact (h.asymm ((y.placedLabel.base.get P.point).lo_lt_hi.trans_le (r _))).elim
  · rintro ⟨e, l⟩
    exact ⟨e, (x.placedLabel.base.get P.point).lo_lt_hi.trans_le (l _)⟩

private lemma key_inj (b : GridResolution.PlacementFamily (Height P) X n) :
    Injective (key (b := b)) := by
  intro x y g
  have e : x.index = y.index := congrArg (fun z => (ofLex z).1) g
  by_contra ne
  rcases LabelAt.sep ne e with l|r
  · exact (key_lt.mpr (.inr ⟨e, l⟩)).ne g
  · exact (key_lt.mpr (.inr ⟨e.symm, r⟩)).ne g.symm

lemma exists_singletonFactorization (b : GridResolution.PlacementFamily (Height P) X n) :
    ∃ (m : ℕ) (g : VerticalBar (Height P) m n), g.Full ∧
      ∃ a : GridResolution.PlacementFamily (Height P) X m, Singleton a ∧
        scatter (separated_rowFibers g) id a = b := by
  have := finite_pin b
  let := Fintype.ofFinite (LabelAt b)
  let := LinearOrder.lift' _ (key_inj b)
  let k := Fintype.orderIsoFinOfCardEq (LabelAt b) rfl
  let e := k.toEquiv
  have ord : StrictMono (key ∘ e) := k.strictMono
  have mono : Monotone (LabelAt.index ∘ e) := by
    intro i j l
    rcases lt_or_eq_of_le l with lt|rfl
    · rcases key_lt.mp (ord lt) with h|h
      · exact h.le
      · exact h.1.le
    · exact le_rfl
  obtain ⟨v, hv, d⟩ := dual _ mono
  have apart {i i' j} (u : (read e).hit i j) (u' : (read e).hit i' j) (lt : i < i') :
      away ((read e).put u) ((read e).put u') := by
    rcases key_lt.mp (ord lt) with h|h
    · exact (h.ne (u.trans u'.symm)).elim
    · exact h.2
  exact ⟨_, ⟨read e, v, hv, d.over, apart⟩, read_full e, read_scatter e⟩

private lemma strictMono_key_of_read {b : GridResolution.PlacementFamily (Height P) X n} {e : Fin m ≃ LabelAt b}
    {g : VerticalBar (Height P) m n} (r : g.toIncidence = read e) :
    StrictMono (key ∘ e) := by
  have hit (i) : g.hit i (e i).index := by rw [r]; rfl
  intro i j lt
  have l : (e i).index ≤ (e j).index :=
    Over.mono g.mono ((g.span ..).mp (hit i)) ((g.span ..).mp (hit j)) lt.le
  apply key_lt.mpr
  rcases lt_or_eq_of_le l with h|h
  · exact .inl h
  · right; refine ⟨h, ?_⟩
    have : ∀ (u : g.hit i (e i).index) (v : g.hit j (e i).index), away (g.put u) (g.put v) :=
      fun u v => g.ordered_placements u v lt
    rw [r] at this
    exact this rfl h.symm

lemma singletonFactorization_length {g : VerticalBar (Height P) m n} {g' : VerticalBar (Height P) l n}
    (h : g.Full) (h' : g'.Full)
    {a : GridResolution.PlacementFamily (Height P) X m} (ha : Singleton a)
      {a' : GridResolution.PlacementFamily (Height P) X l} (ha' : Singleton a')
    (eq : scatter (separated_rowFibers g) id a = scatter (separated_rowFibers g') id a') :
    m = l := by
  obtain ⟨e, _⟩ := scatter_read (separated_rowFibers g) h ha eq
  obtain ⟨e', _⟩ := scatter_read (separated_rowFibers g') h' ha' rfl
  exact Fin.equiv_iff_eq.mp ⟨e.trans e'.symm⟩

lemma singletonFactorization_unique {g g' : VerticalBar (Height P) m n}
    (h : g.Full) (h' : g'.Full)
    {a a' : GridResolution.PlacementFamily (Height P) X m} (ha : Singleton a) (ha' : Singleton a')
    (eq : scatter (separated_rowFibers g) id a = scatter (separated_rowFibers g') id a') :
    g = g' := by
  obtain ⟨e, r⟩ := scatter_read (separated_rowFibers g) h ha eq
  obtain ⟨e', r'⟩ := scatter_read (separated_rowFibers g') h' ha' rfl
  have k : key ∘ e = key ∘ e' :=
    ((strictMono_key_of_read r).range_inj_of_wellFoundedLT (strictMono_key_of_read r')).mp (by rw [e.surjective.range_comp, e'.surjective.range_comp])
  have p : e = e' := Equiv.ext fun i => key_inj _ (congrFun k i)
  exact eq_of_full_toIncidence_eq h (r.trans ((congrArg _ p).trans r'.symm))

end PlacementFamily

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution
