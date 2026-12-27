module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Slice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Seat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Finite


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
open CategoryTheory

structure Station (n : Node) where
  H : Type
  Q : Type
  [groupH : Group H]
  [topH : TopologicalSpace H]
  [groupQ : Group Q]
  [topQ : TopologicalSpace Q]
  ι : H →ₜ* Q
  seat : Seat n ι
  M : FRep H
  tick : Q → (M.ab ⟶ M.ab)
  tock : Q → (M.ab ⟶ M.ab)
  tick_tock (g : Q) : tick g ≫ tock g = 𝟙 _
  tock_tick (g : Q) : tock g ≫ tick g = 𝟙 _
  lc_tick : IsLocallyConstant tick
  tick_mul (g : Q) (d : H) : tick (g * ι d) = M.spin d ≫ tick g

variable {n n' n'' n''' : Node}

namespace Station

attribute [instance] groupH topH groupQ topQ
attribute [reassoc (attr := simp)] tick_tock tock_tick

variable (X : Station n)

/-- Shortcut. -/
abbrev A := X.M.ab

lemma tock_mul (g : X.Q) (d : X.H) :
    X.tock (g * X.ι d) = X.tock g ≫ X.M.spin d⁻¹ := by
  rw [← Category.id_comp (X.tock g ≫ _), ← X.tock_tick (g * X.ι d), Category.assoc, X.tick_mul]
  simp

lemma lc_tock : IsLocallyConstant X.tock := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [X.lc_tick.eventually_eq g] with a h
  rw [← Category.id_comp (X.tock g), ← X.tock_tick a, Category.assoc, h, X.tick_tock,
    Category.comp_id]

end Station

structure Route (X : Station n) (Y : Station n') where
  change : X.seat.Change Y.seat
  u : (X.M.res change.φ).obj ⟶ Y.M.obj

namespace Route

variable {X : Station n} {Y : Station n'} {Z : Station n''} {W : Station n'''}

/-- Underlying coefficient arrow in FAb. -/
abbrev ab (f : Route X Y) : X.A ⟶ Y.A :=
  ⟨ModuleCat.ofHom f.u.hom⟩

@[reassoc]
lemma spin_ab (f : Route X Y) (d : Y.H) :
    X.M.spin (f.change.φ d) ≫ f.ab = f.ab ≫ Y.M.spin d :=
  FAb.hom_ext (f.u.comm d)

abbrev refl (X : Station n) : Route X X :=
  ⟨.refl X.seat, 𝟙 X.M.obj⟩

abbrev trans (f : Route X Y) (g : Route Y Z) : Route X Z :=
  ⟨f.change.trans g.change, f.u.res g.change.φ ≫ g.u⟩

@[simp] lemma refl_ab (X : Station n) : (refl X).ab = 𝟙 X.A := rfl
@[simp] lemma trans_ab (f : Route X Y) (g : Route Y Z) : (f.trans g).ab = f.ab ≫ g.ab := rfl

@[simp] lemma refl_trans (f : Route X Y) : (refl _).trans f = f := rfl
@[simp] lemma trans_refl (f : Route X Y) : f.trans (refl _) = f := rfl
lemma assoc (f : Route X Y) (g : Route Y Z) (h : Route Z W) :
    (f.trans g).trans h = f.trans (g.trans h) := rfl

@[ext]
lemma ext {f g : Route X Y} (h : f.change = g.change) (e : f.ab = g.ab) : f = g := by
  rcases f with ⟨c,v⟩
  rcases g with ⟨d,w⟩
  cases h
  have : v = w :=
    Common.CRep.hom_injective (congrArg (fun j : X.A ⟶ Y.A => j.hom.hom) e)
  rw [this]

/-- Coefficient transport from root i to root j, extended by zero from the target sector.
Used with both roots in F. -/
def turn (f : Route X Y) (F : Finset ℝ) (i j : ℝ) : Paint → (X.A ⟶ Y.A) :=
  Y.seat.byTag F (fun g => X.tock (f.change.ψ (g i)) ≫ f.ab ≫ Y.tick (g j))

variable (f : Route X Y) {F F' : Finset ℝ} {i j k : ℝ} {x : Paint}

lemma turn_miss (i j) (h : ¬Y.seat.Hit F x) : f.turn F i j x = 0 :=
  Seat.byTag_miss _ h

lemma turn_tags (hi : i ∈ F) (hj : j ∈ F) {g}
    (h : Y.seat.Tags F x g) :
    f.turn F i j x = X.tock (f.change.ψ (g i)) ≫ f.ab ≫ Y.tick (g j) := by
  apply h.byTag
  intro g' d e
  rw [e i hi, e j hj, f.change.comm, X.tock_mul, Y.tick_mul,
    Category.assoc, ← map_inv, f.spin_ab_assoc]
  simp

lemma label_turn (hi : i ∈ F) (hj : j ∈ F) :
    n'.Label F (f.turn F i j) := by
  refine Seat.label_of_tags _ (fun g => X.tock (f.change.ψ (g i)) ≫ f.ab ≫ Y.tick (g j)) 0
    ?_ (fun _ _ => f.turn_tags hi hj) (fun _ => f.turn_miss i j)
  exact ((X.lc_tock.comp_continuous
    (f.change.ψ.continuous.comp (continuous_apply i))).prodMk
      (Y.lc_tick.comp_continuous (continuous_apply j))).comp (fun p => p.1 ≫ f.ab ≫ p.2)

lemma turn_trans (u : Route Y Z) (he : F ⊆ F')
    (hi : i ∈ F) (hj : j ∈ F) (hk : k ∈ F') (x) :
    (f.trans u).turn F' i k x = f.turn F i j x ≫ u.turn F' j k x := by
  by_cases h : Z.seat.Hit F' x
  · obtain ⟨g,h⟩ := h
    rw [turn_tags _ (he hi) hk h, turn_tags f hi hj (u.change.tags (h.mono he)),
      turn_tags u (he hj) hk h, trans_ab]
    simp only [Category.assoc, Function.comp_apply, Station.tick_tock_assoc]
    rfl
  · rw [turn_miss _ _ _ h, turn_miss u _ _ h, Limits.comp_zero]

/-- A compatibility condition ensuring no correction at fixed root. -/
def Matched : Prop :=
  ∀ a, X.tick (f.change.ψ a) ≫ f.ab = f.ab ≫ Y.tick a

lemma matched_refl (X : Station n) : (refl X).Matched :=
  fun _ => by rw [refl_ab, Category.id_comp, Category.comp_id]; rfl

lemma Matched.turn_hit {f : Route X Y} (e : f.Matched) (hi : i ∈ F) (h : Y.seat.Hit F x) :
    f.turn F i i x = f.ab := by
  obtain ⟨g,h⟩ := h
  rw [turn_tags _ hi hi h, ← e, Station.tock_tick_assoc]

end Route

namespace Seat

variable {H Q : Type} [Group H] [TopologicalSpace H] [Group Q] [TopologicalSpace Q]
  {ι : H →ₜ* Q} (s : Seat n ι)

open Classical in
/-- Indicator of sector. -/
def marker (F : Finset ℝ) (A : FAb) (x : Paint) : A ⟶ A :=
  if s.Hit F x then 𝟙 A else 0

lemma label_marker (F A) : n.Label F (s.marker F A) := by
  classical
  exact (s.label_hit F).map (fun p => if p then 𝟙 A else 0)

variable {s} {F : Finset ℝ} {x : Paint}

lemma marker_hit (A) (h : s.Hit F x) : s.marker F A x = 𝟙 _ := _root_.ite_eq_left h
lemma marker_miss (A) (h : ¬s.Hit F x) : s.marker F A x = 0 := _root_.ite_eq_right h

@[reassoc]
lemma marker_comm {A B : FAb} (f : A ⟶ B) :
    s.marker F A x ≫ f = f ≫ s.marker F B x := by
  unfold marker; split <;> simp

@[reassoc (attr := simp)]
lemma marker_idem (A : FAb) : s.marker F A x ≫ s.marker F A x = s.marker F A x := by
  unfold marker; split <;> simp

end Seat

namespace Route

variable {X : Station n} {Y : Station n'}
  {F F' : Finset ℝ} {i : ℝ} (f : Route X Y)

lemma Matched.turn {f : Route X Y} (e : f.Matched) (hi : i ∈ F) (x) :
    f.turn F i i x = f.ab ≫ Y.seat.marker F Y.A x := by
  by_cases h : Y.seat.Hit F x
  · rw [e.turn_hit hi h, Seat.marker_hit _ h, Category.comp_id]
  · rw [turn_miss _ _ _ h, Seat.marker_miss _ h, Limits.comp_zero]

lemma refl_turn (hi : i ∈ F) (x) :
    (refl X).turn F i i x = X.seat.marker F X.A x := by
  rw [(matched_refl X).turn hi, refl_ab, Category.id_comp]

@[reassoc]
lemma marker_turn (he : F ⊆ F') (i j) (x) :
    X.seat.marker F X.A x ≫ f.turn F' i j x = f.turn F' i j x := by
  by_cases h : Y.seat.Hit F' x
  · rw [Seat.marker_hit _ ((f.change.hit h).mono he), Category.id_comp]
  · rw [turn_miss _ _ _ h, Limits.comp_zero]

@[reassoc (attr := simp)]
lemma turn_marker (i j) (x) :
    f.turn F i j x ≫ Y.seat.marker F Y.A x = f.turn F i j x := by
  by_cases h : Y.seat.Hit F x
  · rw [Seat.marker_hit _ h, Category.comp_id]
  · rw [turn_miss _ _ _ h, Limits.zero_comp]

end Route

variable {H Q : Type} [Group H] [TopologicalSpace H] [Group Q] [TopologicalSpace Q]

/-- A dial prescribes a trivialization on any representation of T,
used as a coefficient via its restriction to H. -/
structure Dial (ι : H →ₜ* Q) (T : Type) [Group T] [TopologicalSpace T] where
  hom : H →ₜ* T
  ptr : C(Q,T)
  one : ptr 1 = 1
  mul (g : Q) (d : H) : ptr (g * ι d) = ptr g * hom d

variable {ι : H →ₜ* Q} {T : Type} [Group T] [TopologicalSpace T]

namespace Dial

/-- Use a representation of Q. -/
abbrev via (ι : H →ₜ* Q) (v : Q →ₜ* T) : Dial ι T :=
  ⟨v.comp ι, ⟨v, v.continuous⟩, map_one v, fun _ _ => map_mul v _ _⟩

open TopologicalSpace in
/-- Standard dial: arbitrary retraction. -/
abbrev std [IsTopologicalGroup Q]
    [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [SecondCountableTopology Q]
    [CompactSpace H] (ι : H →ₜ* Q) (h : Function.Injective ι) : Dial ι H where
  hom := ContinuousMonoidHom.id _
  ptr := (Common.exists_slice ι h).choose
  one := (Common.exists_slice ι h).choose_spec.left
  mul := (Common.exists_slice ι h).choose_spec.right

end Dial

namespace Seat
variable (s : Seat n ι) (r : Dial ι T)

/-- Data for the comparison on representation M, using dial r. -/
abbrev station (M : FRep T) : Station n where
  H := H
  Q := Q
  ι := ι
  seat := s
  M := M.res r.hom
  tick g := M.spin (r.ptr g)
  tock g := M.spin (r.ptr g)⁻¹
  tick_tock _ := M.spin_mul_inv _
  tock_tick _ := M.spin_inv_mul _
  lc_tick := M.lc_spin.comp_continuous r.ptr.continuous
  tick_mul g d := by rw [r.mul, M.spin_mul]; rfl

/-- Change of coefficient. -/
abbrev coeff {M N : FRep T} (f : M ⟶ N) :
    Route (s.station r M) (s.station r N) :=
  ⟨Seat.Change.refl s, f.hom.res r.hom⟩

lemma matched_coeff {M N : FRep T} (f : M ⟶ N) :
    (s.coeff r f).Matched :=
  fun _ => FRep.spin_comm _ f

end Seat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
