module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Config


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter
open scoped Topology NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I : Type}

/-! ## Dynamic linear expressions -/

abbrev Scales := ℕ → ℝ≥0

/-- Finitely many coefficients; evaluate on scales to get e.g. a placement. -/
abbrev Coeff (V : Type*) [Zero V] := ℕ →₀ V

namespace Coeff
variable {V : Type*}

def eval [AddCommMonoid V] [SMul ℝ≥0 V] (u : Coeff V) (s : Scales) : V :=
  u.sum fun n x => s n • x

def Supp [Zero V] (u : Coeff V) (J : Set ℕ) : Prop :=
  ∀ i ∉ J, u i = 0

def delay [Zero V] (d : ℕ) (u : Coeff V) : Coeff V :=
  u.embDomain ⟨fun i => d + i, add_right_injective d⟩

def plane (u : Coeff Base) : Coeff Plane :=
  u.mapRange Base.plane (map_zero _)
end Coeff

/-- Position and size involving finitely many scales. We use positions
linear in a specified apartment and sizes linear nonnegative combinations
(in particular, zero or equal to a particular scale). -/
@[ext]
structure DynPose where
  page : Page
  center : Coeff Plane
  size : Coeff ℝ≥0

namespace DynPose
variable (p : DynPose)

def eval (s : Scales) : Pose :=
  ⟨p.page.place (p.center.eval s), p.size.eval s⟩

def Supp (J : Set ℕ) : Prop := p.center.Supp J ∧ p.size.Supp J

def delay (d : ℕ) : DynPose :=
  ⟨p.page, p.center.delay d, p.size.delay d⟩

def shift (u : Coeff Base) : DynPose :=
  ⟨p.page, p.center + u.plane, p.size⟩

end DynPose

abbrev DynObs (F : Type) [Field F] [NumberField F] [Places F] (Λ : Type) :=
  Look F Λ × DynPose

def DynObs.record (u : Coeff Base) (f : Λ → A) : DynObs F Λ :=
  (.record f, ⟨default, u.plane, 0⟩)

abbrev PState (F : Type) [Field F] [NumberField F] [Places F] (Λ : Type) :=
  Multiset (DynObs F Λ)

namespace PState
variable (S T : PState F Λ)

def eval (s : Scales) : Config F Λ :=
  S.map (Prod.map id (fun p => p.eval s))

def Supp (J : Set ℕ) : Prop :=
  ∀ o ∈ S, o.2.Supp J

def delay (d : ℕ) : PState F Λ :=
  S.map (Prod.map id (fun p => p.delay d))

def shift (u : Coeff Base) : PState F Λ :=
  S.map (Prod.map id (fun p => p.shift u))

def pull (f : Λ' → Λ) : PState F Λ' :=
  S.map (Prod.map (Look.pull f) id)

@[simp] lemma eval_add (s) : eval (S + T) s = S.eval s + T.eval s := Multiset.map_add ..

lemma Supp.mono {S : PState F Λ} {J J' : Set ℕ} (h : S.Supp J) (hj : J ⊆ J') :
    S.Supp J' :=
  fun o ho => ⟨fun i hi => (h o ho).1 i (mt (@hj i) hi), fun i hi => (h o ho).2 i (mt (@hj i) hi)⟩

@[simp] lemma supp_add (J) : Supp (S + T) J ↔ S.Supp J ∧ T.Supp J := by
  simp [Supp, or_imp, forall_and]

lemma supp_pull (f : Λ' → Λ) (J) : (S.pull f).Supp J ↔ S.Supp J := by
  simp [Supp, pull, -Prod.forall, -Prod.exists]

lemma eval_pull (f : Λ' → Λ) (s) : (S.pull f).eval s = Config.pull f (S.eval s) := by
  simp only [eval, pull, Config.pull, Multiset.map_map]; rfl

lemma eval_mono {S T : PState F Λ} (h : S ≤ T) (s) : S.eval s ≤ T.eval s := by
  obtain ⟨_,rfl⟩ := exists_add_of_le h
  rw [eval_add]; exact Multiset.le_add_right ..

lemma holds_of_pull (s : Scales) (x : Point) (f : Λ → A) (h : (S.eval s).Holds x f)
    (p : Λ' → Λ) (T : PState F Λ') (hT : S.pull p ≤ T) :
    (T.eval s).Holds x (f ∘ p) := by
  intro l l' g
  apply h
  rintro ⟨k,r⟩ hk hrec hh
  exact g (k.pull p,r) (Multiset.mem_of_le (eval_mono hT s) (by
    rw [eval_pull]; exact Multiset.mem_map.mpr ⟨_,hk,rfl⟩)) (by
      rcases k with ⟨_,_,_ | _⟩ <;> exact hrec) hh

lemma Supp.shift {S : PState F Λ} {J : Set ℕ} {u : Coeff Base}
    (h : S.Supp J) (hu : u.Supp J) : (S.shift u).Supp J := by
  intro _ hmem
  obtain ⟨o,ho,rfl⟩ := Multiset.mem_map.mp hmem
  refine ⟨?_,(h o ho).2⟩
  intro i hi
  simpa [DynPose.shift, Coeff.plane, hu i hi] using (h o ho).1 i hi

@[simp] lemma supp_singleton (o : DynObs F Λ) (J) : Supp {o} J ↔ o.2.Supp J := by
  simp [Supp, -Prod.forall]

lemma supp_record_zero (f : Λ → A) (J) : Supp {(DynObs.record 0 f : DynObs F Λ)} J := by
  simp [DynObs.record, DynPose.Supp, Coeff.Supp, Coeff.plane]

lemma holds_record_zero (f : Λ → A) (h : DynObs.record 0 f ∈ S) (s) :
    (S.eval s).Holds 0 f := by
  intro l l' g
  have : (Obs.record 0 f : Obs F Λ) ∈ S.eval s := Multiset.mem_map.mpr ⟨_,h,by
    simp [Obs.record, DynObs.record, DynPose.eval, Coeff.plane, Coeff.eval]⟩
  exact g _ this trivial rfl

@[simp] lemma supp_sum {ι : Type*} (s : Finset ι) (f : ι → PState F Λ) (J) :
    Supp (∑ i ∈ s, f i) J ↔ ∀ i ∈ s, (f i).Supp J :=
  ⟨fun h i hi o ho => h o (Multiset.mem_sum.mpr ⟨i,hi,ho⟩), fun g o h => by
    obtain ⟨i,hi,ho⟩ := Multiset.mem_sum.mp h
    exact g i hi o ho⟩

end PState

/-! ## Stocks, products -/

structure Stock (F : Type) [Field F] [NumberField F] [Places F] (A : Type) where
  Label : Type
  [finite : Finite Label]
  [nonempty : Nonempty Label]
  state : PState F Label
  bound : ℕ
  supp : state.Supp (Set.Iio bound)
  sym : Label → A
  holds : ∀ s, (state.eval s).Holds 0 sym

attribute [instance] Stock.finite Stock.nonempty

namespace Stock
variable (X : Stock F A)

/-- Values of a stock. -/
def values : Set A := Set.range X.sym

instance : Finite X.values := inferInstanceAs (Finite (Set.range X.sym))

instance : Nonempty X.values := (Set.range_nonempty _).to_subtype

lemma finite_values : X.values.Finite := Set.finite_range _

lemma nonempty_values : X.values.Nonempty := Set.range_nonempty _

@[simp] lemma sym_mem (l) : X.sym l ∈ X.values := ⟨l,rfl⟩

/-- Read a signal instead of the full symbol. -/
@[instance_reducible]
def map (f : A → B) : Stock F B where
  Label := X.Label
  state := X.state
  bound := X.bound
  supp := X.supp
  sym := f ∘ X.sym
  holds s l l' h := congrArg f (X.holds s l l' h)

@[simp] lemma map_id : X.map id = X := rfl
lemma map_map (f : A → B) (g : B → C) : (X.map f).map g = X.map (g ∘ f) := rfl

lemma map_congr {f g : A → B} (h : X.values.EqOn f g) : X.map f = X.map g := by
  have : f ∘ X.sym = g ∘ X.sym := funext fun l => h (X.sym_mem l)

  simp only [map, this]

@[simp] lemma values_map (f : A → B) : (X.map f).values = f '' X.values :=
  Set.range_comp f X.sym

/-- Full independent alphabet, bare record. -/
@[instance_reducible]
def full (F : Type) [Field F] [NumberField F] [Places F] (A : Type)
    [Finite A] [Nonempty A] : Stock F A where
  Label := A
  state := {DynObs.record 0 id}
  bound := 0
  supp := PState.supp_record_zero _ _
  sym := id
  holds := PState.holds_record_zero _ _ (by simp)

@[simp] lemma values_full [Finite A] [Nonempty A] : (full F A).values = Set.univ :=
  Set.range_id

/-- Aligned product of stocks. -/
@[instance_reducible]
def prod (Y : Stock F B) : Stock F (A × B) where
  Label := X.Label × Y.Label
  state := X.state.pull Prod.fst + Y.state.pull Prod.snd
  bound := max X.bound Y.bound
  supp := by
    rw [PState.supp_add, PState.supp_pull, PState.supp_pull]
    exact ⟨X.supp.mono (Set.Iio_subset_Iio (le_max_left ..)),
      Y.supp.mono (Set.Iio_subset_Iio (le_max_right ..))⟩
  sym := Prod.map X.sym Y.sym
  holds := by
    intro s l l' h
    exact Prod.ext
      (X.state.holds_of_pull s 0 X.sym (X.holds _) Prod.fst _ (Multiset.le_add_right ..) l l' h)
      (Y.state.holds_of_pull s 0 Y.sym (Y.holds _) Prod.snd _ (Multiset.le_add_left ..) l l' h)

@[simp] lemma values_prod (Y : Stock F B) : (X.prod Y).values = X.values ×ˢ Y.values := by
  exact Set.range_prodMap (m₁ := X.sym) (m₂ := Y.sym)

section
variable [Fintype I] {D : I → Type} (Y : (i : I) → Stock F (D i))

/-- Aligned product of stocks. -/
@[instance_reducible]
def pi : Stock F ((i : I) → D i) where
  Label := (i : I) → (Y i).Label
  state := ∑ i, (Y i).state.pull (fun l => l i)
  bound := Finset.univ.sup (fun i => (Y i).bound)
  supp := by
    rw [PState.supp_sum]
    intro i hi
    rw [PState.supp_pull]
    exact (Y i).supp.mono (Set.Iio_subset_Iio (Finset.le_sup (f := fun i => (Y i).bound) hi))
  sym := Pi.map fun i => (Y i).sym
  holds := by
    intro s l l' h
    funext i
    refine (Y i).state.holds_of_pull s 0 (Y i).sym ((Y i).holds _) (fun l => l i) _ ?_ l l' h
    exact Finset.single_le_sum (f := fun i => (Y i).state.pull (fun l : ∀ j, (Y j).Label => l i))
      (fun _ _ => Multiset.zero_le _) (Finset.mem_univ i)

@[simp] lemma values_pi : (pi Y).values = Set.univ.pi (fun i => (Y i).values) :=
  Set.range_piMap fun i => (Y i).sym

lemma mem_values_pi (x) : x ∈ (pi Y).values ↔ ∀ i, x i ∈ (Y i).values := by simp [Set.mem_pi]
end

@[instance_reducible]
def promote (e : Axis) : Stock F A where
  Label := X.Label
  state := X.state.shift (-(Finsupp.single X.bound e.val)) + {DynObs.record 0 X.sym}
  bound := X.bound + 1
  supp := by
    rw [PState.supp_add]
    refine ⟨(X.supp.mono (Set.Iio_subset_Iio (Nat.le_succ _))).shift ?_,
      PState.supp_record_zero _ _⟩
    intro i hi
    have h : X.bound ≠ i := by rintro rfl; exact hi (Nat.lt_succ_self _)
    simp [h]
  sym := X.sym
  holds := PState.holds_record_zero _ _ (by simp)

@[simp] lemma values_promote (e) : (X.promote e).values = X.values := rfl
end Stock

noncomputable def Pose.ray (p : Pose) (n : ℕ) : DynPose :=
  let h := Pages.two p.center p.center
  ⟨h.choose, Finsupp.single n h.choose_spec.1.choose, Finsupp.single n p.size⟩

def PState.ray (n : ℕ) (W : Config F Λ) : PState F Λ :=
  W.map <| Prod.map id (fun p => p.ray n)

lemma PState.supp_ray (n : ℕ) (W : Config F Λ) {J : Set ℕ} (h : n ∈ J) :
    (PState.ray n W).Supp J := by
  intro o ho
  obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp ho
  constructor <;> intro i hi <;> have h' : n ≠ i := by rintro rfl; contradiction
  all_goals simp [Pose.ray, h']

namespace Stock
variable (X : Stock F A)

/-- Adjoin any observations at one fresh scale (dilating centers and sizes
by that scale). E.g. new sensors, or revealing a signal by a forward copy
while retaining this port for the residual entropy. -/
@[instance_reducible]
def adjoin (W : Config F A) : Stock F A where
  Label := X.Label
  state := X.state + (PState.ray X.bound W).pull X.sym
  bound := X.bound + 1
  supp := by
    rw [PState.supp_add, PState.supp_pull]
    exact ⟨X.supp.mono (Set.Iio_subset_Iio (Nat.le_succ _)),
      PState.supp_ray _ _ (Nat.lt_succ_self _)⟩
  sym := X.sym
  holds s l l' h := X.holds s l l' fun o ho => h o (by rw [PState.eval_add]; simp [ho])

@[simp] lemma values_adjoin (W) : (X.adjoin W).values = X.values := rfl

end Stock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
