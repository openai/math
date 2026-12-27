module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Ideal

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol CategoryTheory Panel

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
variable {I J : Type} {T : Profile I}

/-- A gauge on a sufficiently full summand. -/
structure Casing (X : Panel C T) where
  disk : I → C
  put : X ⟶ dot T disk
  run : dot T disk ⟶ X
  lock : run ≫ put ≫ run = run
  paid : Good (run ≫ put)
  miss : Soot (𝟙 _ - put ≫ run)

namespace Casing

attribute [reassoc] lock

variable {X Y Z : Panel C T} (x : Casing X) (y : Casing Y) (z : Casing Z)
variable {A B : I → C}

/-- Price in these gauges. -/
def Fare (f : X ⟶ Y) : Prop :=
  Good (x.run ≫ f ≫ y.put)

/-- Nothing missing. -/
def Perfect : Prop := x.put ≫ x.run = 𝟙 _

/-- Trivial gauge. -/
def plain {A : I → C} : Casing (dot T A) :=
  ⟨A,𝟙 _,𝟙 _,by simp,Good.id.comp Good.id,by simpa using
    (Soot.zero (X:=dot T A))⟩

theorem plain_perfect : Perfect (plain (T:=T) (A:=A)) := Category.id_comp _

theorem to_plain (f : X ⟶ dot T A) :
    x.Fare plain f ↔ Good (x.run ≫ f) := by simp [Fare,plain]

theorem from_plain (f : dot T A ⟶ X) :
    plain.Fare x f ↔ Good (f ≫ x.put) := by simp [Fare,plain]

theorem plain_iff {f : dot T A ⟶ dot T B} :
    plain.Fare plain f ↔ Good f := by simp [Fare,plain]

theorem pay_put : x.Fare plain x.put := (to_plain ..).mpr x.paid

theorem pay_run : plain.Fare x x.run := (from_plain ..).mpr x.paid

namespace Fare
theorem id : x.Fare x (𝟙 _) := by simpa only [Fare, Category.id_comp] using x.paid

variable {x y z} {f g : X ⟶ Y}

lemma good (h : x.Fare y f) : Good (x.run ≫ f ≫ y.put) := h

theorem zero : x.Fare y 0 := by
  rw [Fare,Limits.zero_comp,Limits.comp_zero]
  exact Good.zero

theorem add (h : x.Fare y f) (k : x.Fare y g) : x.Fare y (f+g) := by
  rw [Fare,Preadditive.add_comp,Preadditive.comp_add]
  exact h.good.add k.good

theorem neg (h : x.Fare y f) : x.Fare y (-f) := by
  rw [Fare,Preadditive.neg_comp,Preadditive.comp_neg]
  exact h.good.neg

theorem sub (h : x.Fare y f) (k : x.Fare y g) : x.Fare y (f-g) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem sum {ι : Type*} {f : ι → (X ⟶ Y)}
    (h : ∀ i, x.Fare y (f i)) (s : Finset ι) : x.Fare y (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => add) zero (fun i _ => h i)

theorem zsmul (h : x.Fare y f) (n : ℤ) : x.Fare y (n • f) := by
  induction n using Int.induction_on with
  | zero => rw [zero_smul]; exact zero
  | succ i e => rw [add_one_zsmul]; exact e.add h
  | pred i e => rw [sub_one_zsmul]; exact e.sub h

theorem red (h : x.Fare y f) (e : g.red = f.red) : x.Fare y g :=
  h.good.red (by simp [red_comp,e])

theorem soot (h : Soot f) : x.Fare y f := ((h.post _).pre _).good

theorem comp {g : Y ⟶ Z} (h : x.Fare y f) (k : y.Fare z g) : x.Fare z (f ≫ g) := by
  rw [show f ≫ g = (f ≫ y.put ≫ y.run ≫ g) + (f ≫ (𝟙 _ - y.put ≫ y.run) ≫ g) by
    rw [Preadditive.sub_comp,Category.id_comp,Category.assoc,
      Preadditive.comp_sub,add_sub_cancel]]
  refine add ?_ (soot ((y.miss.post _).pre _))
  simpa only [Fare,Category.assoc] using h.good.comp k.good

end Fare

lemma soot {f : X ⟶ Y} (h : x.run ≫ f = 0) : Soot f := by
  simpa [Preadditive.sub_comp,h] using x.miss.post f

/-- Reading via run. A cheap section through the displayed summand. -/
def Seat (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ dot T x.disk, y.Fare plain g ∧ g ≫ x.run ≫ f = 𝟙 _

/-- Reading detects on the displayed summand. -/
def Detect (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ dot T x.disk, y.Fare plain g ∧ x.run ≫ f ≫ g ≫ x.run = x.run

/-- Same using several readings. -/
def Decode {ι : Type} [Fintype ι] (f : ι → (X ⟶ Y)) : Prop :=
  ∃ g : ι → (Y ⟶ X), (∀ i, y.Fare x (g i)) ∧ x.run ≫ (∑ i, f i ≫ g i) = x.run

/-- Missing endomorphism. -/
lemma missing {f : X ⟶ X} (h : x.run ≫ f = x.run) : Soot (𝟙 _ - f) :=
  x.soot (by rw [Preadditive.comp_sub,Category.comp_id,h,sub_self])

lemma fill {f : X ⟶ X} (h : x.run ≫ f = x.run)
    {a : Y ⟶ X} (q : y.Fare x (a ≫ f)) :
    y.Fare x a := by
  simpa only [Preadditive.comp_sub, Category.comp_id, add_sub_cancel] using
    q.add (.soot ((x.missing h).pre a))

variable {x y z} {f : X ⟶ Y}

lemma Seat.section' (h : x.Seat y f) : ∃ g, y.Fare x g ∧ g ≫ f = 𝟙 _ :=
  let ⟨_,p,e⟩ := h
  ⟨_, p.comp x.pay_run, by rw [Category.assoc,e]⟩

lemma Seat.use (h : x.Seat y f) {a : Y ⟶ Z} (q : x.Fare z (f ≫ a)) :
    y.Fare z a := by
  obtain ⟨_,p,e⟩ := h.section'
  simpa only [reassoc_of% e] using p.comp q

lemma Detect.use (h : x.Detect y f) {a : Z ⟶ X} (q : z.Fare y (a ≫ f)) :
    z.Fare x a := by
  obtain ⟨_,p,e⟩ := h
  apply x.fill _ e
  simpa only [Category.assoc] using q.comp (p.comp x.pay_run)

lemma Detect.retraction (h : x.Detect y f) {r : Y ⟶ X} (split : f ≫ r = 𝟙 _) :
    ∃ q, y.Fare x q ∧ f ≫ q = 𝟙 _ := by
  obtain ⟨_,p,e⟩ := h
  refine ⟨_, (p.comp x.pay_run).add (.soot ((x.missing e).pre r)), ?_⟩
  rw [Preadditive.comp_add,reassoc_of% split,add_sub_cancel]

variable {ι : Type} [Fintype ι] {f : ι → (X ⟶ Y)}

lemma Decode.use (h : x.Decode y f) {a : Z ⟶ X} (q : ∀ i, z.Fare y (a ≫ f i)) :
    z.Fare x a := by
  obtain ⟨_,p,e⟩ := h
  apply x.fill _ e
  rw [Preadditive.comp_sum]
  refine Fare.sum (fun i => ?_) _
  rw [← Category.assoc]
  exact (q i).comp (p i)

/-- A cheap arrow out, certified via peek. Unlike the gauge itself,
the certificate needs only one pole, so it's easy to carry on reindexing. -/
def Response (f : ι → (X ⟶ dot T A)) (b : X ⟶ dot T B) : Prop :=
  ∃ g : ι → (dot T A ⟶ dot T B), (∀ i, Good (g i)) ∧ Soot (b - ∑ i, f i ≫ g i)

lemma Decode.response {f : ι → (X ⟶ dot T A)} (h : x.Decode plain f)
    {b : X ⟶ dot T B} (q : x.Fare plain b) :
    Response f b := by
  obtain ⟨_,p,e⟩ := h
  refine ⟨_,fun i => plain_iff.mp ((p i).comp q), ?_⟩
  simpa only [Preadditive.sub_comp,Category.id_comp, Preadditive.sum_comp, Category.assoc] using
    (x.missing e).post b

lemma Response.pay {f : ι → (X ⟶ dot T A)} {b : X ⟶ dot T B}
    (h : Response f b) (p : ∀ i, x.Fare plain (f i)) : x.Fare plain b := by
  obtain ⟨g,l,k⟩ := h
  rw [← sub_add_cancel b (∑ i, f i ≫ g i)]
  exact (Fare.soot k).add (Fare.sum (fun i => (p i).comp (plain_iff.mpr (l i))) _)

/-- Both change-of-gauge arrows have ordinary SQ prices. -/
structure Mundane (x : Casing (dot T A)) : Prop where
  put : Good x.put
  run : Good x.run

lemma Mundane.compare {x : Casing (dot T A)} {y : Casing (dot T B)}
    (a : Mundane x) (b : Mundane y) {g} :
    x.Fare y g ↔ Good g := by
  have i : plain.Fare x (𝟙 _) :=
    (from_plain ..).mpr (by rw [Category.id_comp]; exact a.put)
  have j : y.Fare plain (𝟙 _) :=
    (to_plain ..).mpr (by rw [Category.comp_id]; exact b.run)
  refine ⟨fun h => ?_, fun h => a.run.comp (h.comp b.put)⟩
  simpa using plain_iff.mp (i.comp (h.comp j))

end Casing
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
