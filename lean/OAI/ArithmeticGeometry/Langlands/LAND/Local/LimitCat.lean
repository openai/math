module

public import OAI.ArithmeticGeometry.Langlands.LAND.Local.Seat.SeatLMS
public import OAI.NumberTheory.Langlands.Row.RowUltraClosure
public import OAI.NumberTheory.Langlands.FullSub.TensorFullSub

/-!
# Seat rows at a tight limit

Objects are sequences, arrows germs. All nonzero objects everywhere active.
To avoid casts our new category's row grade is literally Unit.
-/

@[expose] public section

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.LAND.Local

open NumberTheory.Langlands

open ArithmeticIntersections Filter Topology
open scoped Ac

variable {I : Type} (V : UFrame I)

/-- Wire condition on sizes: strictly positive with strictly positive finite limit
(or identically zero size). -/
def Live (f : I → ℝ) : Prop :=
  (∀ i, f i = 0) ∨ ((∀ i, 0 < f i) ∧ ∃ r, 0 < r ∧ Tendsto f V.f (𝓝 r))

namespace Live

variable {V} {f g : I → ℝ}

theorem zero : Live V (fun _ => 0) := .inl fun _ => rfl
theorem one : Live V (fun _ => 1) := .inr ⟨fun _ => one_pos, _, one_pos, tendsto_const_nhds⟩

theorem add (h : Live V f) (k : Live V g) : Live V (fun i => f i + g i) := by
  rcases h with h|⟨hf, a, ha, hf'⟩
  · simpa [h]
  rcases k with k|⟨hg, b, hb, hg'⟩
  · right; simpa [k] using And.intro hf (Exists.intro a (And.intro ha hf'))
  · exact .inr ⟨fun i => add_pos (hf i) (hg i), _, add_pos ha hb, hf'.add hg'⟩

theorem mul (h : Live V f) (k : Live V g) : Live V (fun i => f i * g i) := by
  rcases h with h|⟨hf, a, ha, hf'⟩
  · left; simp [h]
  rcases k with k|⟨hg, b, hb, hg'⟩
  · left; simp [k]
  · exact .inr ⟨fun i => mul_pos (hf i) (hg i), _, mul_pos ha hb, hf'.mul hg'⟩

theorem reindex {J} {W : UFrame J} {σ : J → I} (h : Live V f) (k : Tendsto σ W.f V.f) :
    Live W (fun j => f (σ j)) := by
  rcases h with h|⟨hf, a, ha, hf'⟩
  · exact .inl fun _ => h _
  · exact .inr ⟨fun _ => hf _, a, ha, hf'.comp k⟩

end Live

namespace Hall

variable {R : Arith} (S : LMS R.B)
local notation "family" => fun _ : I => Seat.cat S

def mass {S : LMS R.B} (X : Seat.cat S) : ℝ := R.rank (R.gen X.a)

@[simp] lemma mass_zero : mass (0 : Seat.cat S) = 0 := R.rank_zero
@[simp] lemma mass_unit : mass (tUnit (Seat.cat S)) = 1 := R.rank_unit
variable {S}
@[simp] lemma mass_bip (X Y : Seat.cat S) : mass (bip X Y) = mass X + mass Y := R.rank_bip ..
@[simp] lemma mass_tensor (X Y : Seat.cat S) : mass (X ⊗ₒ Y) = mass X * mass Y := R.rank_tensor ..
variable (S)

def rack : FullSub (V.prodCat family) where
  mem X := Live V (fun i => mass (X.atU i))
  zero := by simpa using (Live.zero (V := V))
  add h k := by simpa using h.add k

instance : (rack V S).MulClosed :=
  ⟨fun h k => by simpa [rack] using Live.mul h k⟩
instance : (rack V S).UnitClosed :=
  ⟨by simpa [rack] using (Live.one (V := V))⟩

@[instance_reducible] def cat : Ac := (rack V S).cat

instance : Tensor (cat V S) := inferInstanceAs (Tensor (rack V S).cat)

variable {V S}

def Open (X : cat V S) : Prop := ∀ i, 0 < mass (X.1.atU i)

lemma active {X : cat V S} (h : Open X) : Rows.Active 1 X.1 := by
  rcases X.2 with hz|⟨-, r, hr, lim⟩
  · have : ∀ᶠ _ in V.f, False := .of_forall fun i => (h i).ne' (hz i)
    exact this.exists.choose_spec.elim
  exact ⟨r, hr, fun i => ⟨_, (), h i⟩, ⟨rfl, .of_forall fun _ => rfl⟩,
    Row.Ultra.Scale.lim_one_iff.mpr lim⟩

instance : Rows (cat V S) where
  Grade := Unit
  Active _ := Open
  active_one i := (mass_unit S).symm ▸ one_pos
  active_mul {g h X Y} a b i :=
    (mass_tensor (X.1.atU i) (Y.1.atU i)).symm ▸ mul_pos (a i) (b i)
  active_sum {g X Y} a b i :=
    (mass_bip (X.1.atU i) (Y.1.atU i)).symm ▸ add_pos (a i) (b i)
  dim _ X := Rows.dim 1 X.1
  dim_pos h := Rows.dim_pos (active h)
  dim_one := Rows.dim_one
  dim_mul h k := by simpa using! Rows.dim_mul (active h) (active k)
  dim_sum h k := Rows.dim_sum (active h) (active k)
  dim_iso h k e := Rows.dim_iso (active h) (active k) ((rack V S).incl.iso e)

instance : Rows.Regular (cat V S) where
  subsingleton := inferInstanceAs (Subsingleton Unit)
  active {X} h := by
    rcases X.2 with hz|⟨h', -⟩
    · refine (h ?_).elim
      exact V.cls_eq.mpr (.of_forall fun i => by
        by_contra hi
        exact (show 0 < mass (X.1.atU i) from Rows.Regular.active (X := X.1.atU i) hi).ne' (hz i))
    · exact h'

@[instance_reducible] def atRow (A : Row (cat V S)) (i : I) : Row (Seat.cat S) :=
  ⟨A.obj.1.atU i, (), A.active i⟩

def rowOf (a : I → Row (Seat.cat S)) (h : Live V (fun i => (a i).dim)) : Row (cat V S) :=
  ⟨⟨V.prodObj family (fun i => (a i).obj), h⟩, (), fun i => (a i).dim_pos⟩

section Crop

variable {C D : Ac.{0}} [Tensor D] [Rows D] [Tensor C] [Rows C]
    {P : FullSub D} [P.MulClosed] [P.UnitClosed] [Rows P.cat]

@[instance_reducible] def lift
    (s : ∀ A : Row P.cat, Rows.Active 1 A.obj.1) (A : Row P.cat) : Row D :=
  ⟨_, 1, s A⟩

def liftIso (s : ∀ A : Row P.cat, Rows.Active 1 A.obj.1)
    {A B : Row P.cat} (e : A.Iso B) : (lift s A).Iso (lift s B) :=
  ⟨P.incl.iso e.toIsoA, rfl⟩

variable {u : Ultrafilter I}

lemma changeGrade (L : Row.Limit u (fun _ => C) D) {A B A' B' : Row D}
    {e : A.Iso B} {e' : A'.Iso B'} {i} {X Y : Row C} {f : X.Iso Y}
    (h : L.Mark e i f)
    (a : A.obj = A'.obj) (b : B.obj = B'.obj)
    (same : A.grade = A'.grade)
    (hom : e.hom ≍ e'.hom) : L.Mark e' i f := by
  obtain rfl : A = A' := Row.ext a same
  obtain rfl : B = B' := Row.ext b (e.same.symm.trans e'.same)
  cases Row.Iso.ext (eq_of_heq hom)
  exact h

def crop (s : ∀ A : Row P.cat, Rows.Active 1 A.obj.1)
    (k : ∀ A : Row P.cat, A.dim = (lift s A).dim)
    (L : Row.Limit u (fun _ => C) D) : Row.Limit u (fun _ => C) P.cat where
  Rep a A := L.Rep a (lift s A)
  Mark e := L.Mark (liftIso s e)
  surj A := L.surj (lift s A)
  rep_iff := L.rep_iff
  ae_same ha hb _ := L.ae_same ha hb rfl
  tendsto_ratio ha hb _ := by rw [k, k]; exact L.tendsto_ratio ha hb rfl
  rep_one := L.rep_one
  rep_mul {a b A B} ha hb := by
    have e : lift s (A * B) = lift s A * lift s B := Row.ext rfl (one_mul _).symm
    rw [e]
    exact L.rep_mul ha hb
  rep_sum ha hb _ := L.rep_sum ha hb rfl
  ae_mark ha hb e := L.ae_mark ha hb (liftIso s e)
  mark_refl ha := L.mark_refl ha
  mark_symm ha hb e := L.mark_symm ha hb (liftIso s e)
  mark_trans ha hb hx e e' := L.mark_trans ha hb hx (liftIso s e) (liftIso s e')
  mark_mul ha hb hx hy e e' :=
    (L.mark_mul ha hb hx hy (liftIso s e) (liftIso s e')).mono fun _ h _ a _ b =>
      changeGrade L (h _ a _ b) rfl rfl (by simp [lift]) (.refl _)
  mark_sum ha hb hx hy e e' _ := L.mark_sum ha hb hx hy (liftIso s e) (liftIso s e') rfl
  mark_sumAssoc ha hb hx _ _ := L.mark_sumAssoc ha hb hx rfl rfl
  mark_sumComm ha hb _ := L.mark_sumComm ha hb rfl
  mark_mulAssoc ha hb hx :=
    (L.mark_mulAssoc ha hb hx).mono fun _ h =>
      changeGrade L h rfl rfl (by simp [lift]) (.refl _)
  mark_mulComm ha hb :=
    (L.mark_mulComm ha hb).mono fun _ h =>
      changeGrade L h rfl rfl (by simp [lift]) (.refl _)
  mark_oneMul ha :=
    (L.mark_oneMul ha).mono fun _ h =>
      changeGrade L h rfl rfl (by simp [lift]) (.refl _)
  mark_mulOne ha :=
    (L.mark_mulOne ha).mono fun _ h =>
      changeGrade L h rfl rfl (by simp [lift]) (.refl _)
  mark_sumMul ha hb hx _ g :=
    (L.mark_sumMul ha hb hx rfl g).mono fun _ h =>
      changeGrade L h rfl rfl (by simp [lift]) (.refl _)
  mark_mulSum ha hb hx _ g :=
    (L.mark_mulSum ha hb hx rfl g).mono fun _ h =>
      changeGrade L h rfl rfl (by simp [lift]) (.refl _)
  mark_shear ha := L.mark_shear ha

end Crop

def big (A : Row (cat V S)) : Row (V.prodCat family) :=
  ⟨A.obj.1, 1, active A.active⟩

variable (V S) in
def limit : Row.Limit V.ultra family (cat V S) :=
  letI : Rows (rack V S).cat := instRowsCat
  crop (P := rack V S) (fun A => active A.active) (fun _ => rfl) (Row.Ultra.limit V family)

lemma rep (A : Row (cat V S)) : (limit V S).Rep (atRow A) A :=
  ⟨rfl, .of_forall fun _ => rfl⟩

lemma tendsto_dim (A : Row (cat V S)) : Tendsto (fun i => (atRow A i).dim) V.f (𝓝 A.dim) :=
  Row.Ultra.Scale.lim_one_iff.mp (Row.Ultra.Rep.lim (A := big A) (rep A))

lemma mark_of_arrow {A B : Row (cat V S)} (e : A.Iso B)
    (g : ∀ i, Mor (atRow A i).obj (atRow B i).obj)
    (he : V.arrow A.obj.1 B.obj.1 g = e.hom) :
    ∀ᶠ i in V.f, ∀ f : (atRow A i).Iso (atRow B i), f.hom = g i → (limit V S).Mark e i f := by
  filter_upwards [V.atU_of_arrow he] with i hi f k
  exact Row.Ultra.Matches.of_eq (k.trans hi.symm)

end Hall
end OAI.ArithmeticGeometry.Langlands.LAND.Local
