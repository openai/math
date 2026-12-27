module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Rule

/-!
# Arrows as almost additive internal functions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2


open CategoryTheory Filter Count
open scoped ENNReal

namespace Count.Reduced
variable {σ : Scale} {I J : Index} {G : ℕ → Type} [∀ n, AddCommGroup (G n)]

theorem mk_eq_zero {x} : mk σ I G x = 0 ↔ cost σ x = 0 := by
  rw [← map_zero (mk σ I G), mk_eq_mk, sub_zero]

theorem reindex_mk (p : ∀ n, J n → I n) (x) :
    reindex p (mk σ I G x) = mk σ J G (fun n i => x n (p n i)) := rfl

@[simp] theorem charge_eq_zero {x : Reduced σ I G} : charge x = 0 ↔ x = 0 := by
  obtain ⟨x,rfl⟩ := mk_surj x
  exact mk_eq_zero.symm

@[simp] theorem charge_zero : charge (0 : Reduced σ I G) = 0 := charge_eq_zero.mpr rfl

@[simp] theorem charge_neg (x : Reduced σ I G) : charge (-x) = charge x := by
  obtain ⟨x,rfl⟩ := mk_surj x
  rw [← map_neg]
  exact cost_neg ..

theorem charge_add_le (x y : Reduced σ I G) :
    charge (x+y) ≤ charge x + charge y := by
  obtain ⟨x,rfl⟩ := mk_surj x
  obtain ⟨y,rfl⟩ := mk_surj y
  rw [← map_add]
  exact cost_add_le ..

theorem charge_reindex_le (x : Reduced σ I G) (p : ∀ n, J n → I n) :
    charge (reindex (J := J) p x) ≤ charge x := by
  obtain ⟨x,rfl⟩ := mk_surj x
  exact cost_reindex_le ..

end Count.Reduced

namespace CountCat
open Reduced

variable {σ : Scale} {X Y Z : CountCat σ} {I J : Index}

@[instance_reducible] def index (X : CountCat σ) : Index where
  val := X
  fintype _ := Fintype.ofFinite _

def universal (X : CountCat σ) : X.Test X.index :=
  X.test _ (fun _ x => x)

theorem charge_le_weight (x : X.Test I) : charge x ≤ X.weight := by
  obtain ⟨x,rfl⟩ := mk_surj x
  apply rate_mono
  exact Eventually.of_forall fun _ => Set.ncard_le_card _

theorem charge_ne_top (x : X.Test I) : charge x ≠ ∞ :=
  ne_top_of_le_ne_top X.bounded (charge_le_weight x)

theorem charge_universal (X : CountCat σ) : charge X.universal = X.weight := by
  change cost σ (fun n (x : X n) => x) = _
  simp [cost, weight]

theorem hom_ext_universal {u v : X ⟶ Y}
    (h : app X.index u X.universal = app X.index v X.universal) : u = v := by
  apply hom_ext
  intro I x
  obtain ⟨x,rfl⟩ := mk_surj x
  change app I u (reindex x X.universal) = app I v (reindex x X.universal)
  rw [← naturality, h, naturality]

/-- The arrow is represented by an internal function. -/
def Rep (u : X ⟶ Y) (f : ∀ n, X n → Y n) : Prop :=
  app X.index u X.universal = Y.test X.index f

theorem exists_rep (u : X ⟶ Y) : ∃ f, Rep u f := by
  obtain ⟨f,h⟩ := mk_surj (app X.index u X.universal)
  exact ⟨f,h.symm⟩

namespace Rep

variable {u v : X ⟶ Y} {f g : ∀ n, X n → Y n}

theorem app_test (h : Rep u f) (x : ∀ n, I n → X n) :
    app I u (X.test I x) = Y.test I (fun n i => f n (x n i)) := by
  change app I u (reindex x X.universal) = _
  unfold Rep at h
  rw [← naturality, h]; rfl

theorem eq_iff (h : Rep u f) (k : Rep v g) :
    u = v ↔ cost σ (f-g) = 0 := by
  unfold Rep at *
  rw [←mk_eq_mk (I := X.index), ← h, ← k]
  exact ⟨fun e => by rw [e], hom_ext_universal⟩

theorem congr (h : Rep u f) (k : cost σ (f-g) = 0) : Rep u g :=
  h.trans ((mk_eq_mk ..).mpr k)

theorem comp {v : Y ⟶ Z} {g} (h : Rep u f) (k : Rep v g) :
    Rep (u ≫ v) (fun n => g n ∘ f n) := by
  unfold Rep at h ⊢
  rw [app_comp,h]
  exact k.app_test _

theorem add (h : Rep u f) (k : Rep v g) : Rep (u+v) (f+g) := by
  unfold Rep at *
  rw [app_add, h, k, map_add]

theorem sub (h : Rep u f) (k : Rep v g) : Rep (u-v) (f-g) := by
  unfold Rep at *
  rw [app_sub, h, k, map_sub]

theorem id : Rep (𝟙 X) (fun _ x => x) := rfl

theorem zero : Rep (0 : X ⟶ Y) 0 := by rw [Rep, app_zero, map_zero]

end Rep

theorem charge_app_le (u : X ⟶ Y) (x : X.Test I) : charge (app I u x) ≤ charge x := by
  obtain ⟨f,h⟩ := exists_rep u
  obtain ⟨x,rfl⟩ := mk_surj x
  rw [h.app_test]
  exact cost_map_le ..

theorem weight_mono_retract (u : X ⟶ Y) (v : Y ⟶ X) (h : u ≫ v = 𝟙 X) :
    X.weight ≤ Y.weight := by
  rw [← charge_universal]
  conv_lhs => rw [← app_id X.index X.universal, ← h, app_comp]
  exact (charge_app_le ..).trans (charge_le_weight _)

end CountCat

namespace Count
open Reduced

variable {A B : ℕ → Type} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
  {σ : Scale}

/-- An internal function with negligible range of its additive defect. -/
def AlmostAdd (σ : Scale) (f : ∀ n, A n → B n) : Prop :=
  cost σ (fun n (z : A n × A n) => f n (z.1 + z.2) - (f n z.1 + f n z.2)) = 0

theorem AlmostAdd.of_eventually {f : ∀ n, A n → B n}
    (h : ∀ᶠ n in σ.f, ∀ x y, f n (x+y) = f n x + f n y) : AlmostAdd σ f := by
  unfold AlmostAdd
  refine (cost_congr ?_).trans (cost_zero σ)
  exact h.mono fun _ hn => funext fun z => sub_eq_zero.mpr (hn ..)

variable [∀ n, Finite (A n)] {f : ∀ n, A n → B n} {I : Index}

def AlmostAdd.additive (h : AlmostAdd σ f) :
    (∀ n, I n → A n) →+ Reduced σ I B where
  toFun x := mk σ I B (fun n i => f n (x n i))
  map_zero' := mk_eq_zero.mpr (cost_const σ I (fun n => f n 0))
  map_add' x y := by
    rw [← map_add, mk_eq_mk]
    exact le_antisymm ((cost_reindex_le σ
      (fun n (z : A n × A n) => f n (z.1 + z.2) - (f n z.1 + f n z.2))
      (fun n i => (x n i, y n i))).trans h.le) zero_le

def AlmostAdd.reduced (h : AlmostAdd σ f) (I : Index) :
    Reduced σ I A →+ Reduced σ I B :=
  QuotientAddGroup.lift _ h.additive (fun x hx =>
    mk_eq_zero.mpr (le_antisymm ((cost_map_le σ x f).trans hx.le) zero_le))

end Count

namespace CountCat
open Reduced

variable {σ : Scale} {X Y : CountCat σ}

/-- Build arrow from an internal function (use if almost-additive). -/
def byRep (X Y : CountCat σ) (f : ∀ n, X n → Y n) : X ⟶ Y := by
  classical
  exact if h : AlmostAdd σ f then mkHom h.reduced
    (fun I J p x => by obtain ⟨x,rfl⟩ := mk_surj x; rfl) else 0

variable {f : ∀ n, X n → Y n}

theorem rep_byRep (h : AlmostAdd σ f) : Rep (byRep X Y f) f := by
  rw [byRep, _root_.dite_eq_left h]; rfl

theorem Rep.almostAdd {u : X ⟶ Y} (h : Rep u f) : AlmostAdd σ f := by
  let I : Index := {
    val n := X n × X n
    fintype _ := Fintype.ofFinite _
  }
  let x : ∀ n, I n → X n := fun _ => Prod.fst
  let y : ∀ n, I n → X n := fun _ => Prod.snd
  change cost σ ((fun n i => f n ((x+y) n i)) -
    ((fun n i => f n (x n i)) + (fun n i => f n (y n i)))) = 0
  rw [← mk_eq_mk, map_add, ← h.app_test, ← h.app_test, ← h.app_test, map_add, map_add]

theorem almostAdd_iff : AlmostAdd σ f ↔ ∃ u : X ⟶ Y, Rep u f :=
  ⟨fun h => ⟨_,rep_byRep h⟩, fun ⟨_,h⟩ => h.almostAdd⟩

def ofAdd (X Y : CountCat σ) (f : ∀ n, X n →+ Y n) : X ⟶ Y :=
  byRep X Y (fun n => f n)

theorem rep_ofAdd (f : ∀ n, X n →+ Y n) :
    Rep (ofAdd X Y f) (fun n => f n) :=
  rep_byRep (.of_eventually (Eventually.of_forall fun _ => map_add _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat
