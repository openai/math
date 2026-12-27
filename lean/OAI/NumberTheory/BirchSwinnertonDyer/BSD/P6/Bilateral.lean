module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PBase.DCut

/-!
# Bilateral depths used for equivariance tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol

universe w w' v u₀

namespace BSD.P6

open SharedCat

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C]
variable {I : Type*} {W : C}

namespace PBase

/-- Depth D times a positive integer. -/
def multiple (b : PBase W I) (m : ℕ+) : PLevel b.D.u where
  val i := i.2 + i.2 * ((m:ℕ) - 1)
  moderate := by
    simp only [Nat.cast_add, Nat.cast_mul]
    exact b.depth.moderate.add (b.depth.moderate.mul (Moderate.const ..))

lemma multiple_apply (b : PBase W I) (m : ℕ+) (i) :
    b.multiple m i = (m:ℕ) * i.2 := by
  change i.2 + _ = _
  calc
    _ = (1 + ((m:ℕ)-1)) * i.2 := by ring
    _ = _ := by rw [Nat.add_sub_of_le (show 1 ≤ (m:ℕ) from m.2)]

lemma multiple_one (b : PBase W I) : b.multiple 1 = b.depth := rfl

lemma multiple_mono (b : PBase W I) : Monotone b.multiple := by
  intro m n h i
  rw [multiple_apply,multiple_apply]
  exact Nat.mul_le_mul_right _ h

end PBase


namespace PCat

variable [CostLinear ℝ C] {b : PBase W I} {X Y Z : PCat b}

@[instance_reducible] def pObj (X : PCat b) (m : ℕ+) : b.Bil.Cat :=
  b.Bil.obj (b.toD.obj X) (b.multiple m)

def pπ (X : PCat b) (m n : ℕ+) : X.pObj m ⟶ X.pObj n :=
  b.Bil.π _ _ _

def Hom.pCut (f : X ⟶ Y) (m n : ℕ+) :
    X.pObj m ⟶ Y.pObj n :=
  b.Bil.cut _ _ (b.toD.map f) (b.Bil.ok_of_bi rfl _)

def PStable (m n : ℕ+) (f : X ⟶ Y) : Prop :=
  b.Bil.Stable (b.multiple m) (b.multiple n) (b.toD.map f)

variable {l m n : ℕ+}

@[simp] lemma pπ_self (X : PCat b) (m : ℕ+) :
    X.pπ m m = 𝟙 _ := rfl

lemma pπ_pπ (X : PCat b) (h : n ≤ m) :
    X.pπ l m ≫ X.pπ m n = X.pπ l n :=
  b.Bil.π_π _ (b.multiple_mono h)

lemma pπ_split (X : PCat b) (h : n ≤ m) :
    X.pπ n m ≫ X.pπ m n = 𝟙 _ :=
  pπ_pπ X h

lemma pCut_pπ (f : X ⟶ Y) (h : n ≤ m) :
    f.pCut l m ≫ Y.pπ m n = f.pCut l n :=
  b.Bil.cut_π _ (b.multiple_mono h)


@[simp] lemma pCut_id (X : PCat b) :
    Hom.pCut (𝟙 X) m n = X.pπ m n := rfl

@[simp] lemma pCut_add (f g : X ⟶ Y) : (f+g).pCut m n = f.pCut m n + g.pCut m n := rfl

lemma pStable_id (X : PCat b) (m : ℕ+) : PStable m m (𝟙 X) :=
  b.Bil.stable_id (X := b.toD.obj X) le_rfl

namespace PStable

variable {f : X ⟶ Y} {g : Y ⟶ Z}

lemma mono (hf : PStable m n f) {m' n' : ℕ+} (hm : m ≤ m') (hn : n' ≤ n) :
    PStable m' n' f :=
  Precision.Stable.mono hf (b.multiple_mono hm) (b.multiple_mono hn)

lemma π_cut (hf : PStable m n f) :
    X.pπ l m ≫ f.pCut m n = f.pCut l n :=
  Precision.Stable.stable hf (b.multiple l)

lemma cut_comp (hg : PStable m n g) (f : X ⟶ Y) :
    (f ≫ g).pCut l n = f.pCut l m ≫ g.pCut m n :=
  Precision.Stable.cut_comp (d := b.multiple l) hg (b.Bil.ok_of_bi rfl (b.toD.map f))

lemma comp (hf : PStable l m f) (hg : PStable m n g) : PStable l n (f ≫ g) :=
  Precision.Stable.comp hf hg

lemma add (hf : PStable m n f) {f' : X ⟶ Y} (hf' : PStable m n f') : PStable m n (f+f') :=
  Precision.Stable.add hf hf'

end PStable


variable [b.Simple]

lemma pStable_del {a : ℝ} {f : X ⟶ Y} (hf : Del a f)
    (h : Real.exp (-a) * (n : ℕ) + 1 ≤ (m : ℕ)) :
    PStable m n f := by
  refine Precision.Clear.stable ?_ (b.Bil.ok_of_bi rfl _) (hf.map b.toD)
  obtain ⟨c,hc,hc'⟩ := b.depth_pays
  refine ⟨c,hc,fun i => ?_⟩
  rw [b.multiple_apply,b.multiple_apply,Nat.cast_mul,Nat.cast_mul, ← mul_assoc]
  refine (add_le_add le_rfl (hc' i)).trans ?_
  rw [b.depth_apply, ← add_one_mul]
  exact mul_le_mul_of_nonneg_right h (by positivity)

lemma pStable_forward {f : X ⟶ Y} (hf : Forward f) (m : ℕ+) :
    PStable m m f := by
  obtain ⟨c,hc,hc'⟩ := b.depth_pays
  exact Precision.stable_forward (hf.map b.toD) le_rfl hc
    (fun i => (hc' i).trans (Nat.cast_le.mpr (b.multiple_mono (one_le : 1 ≤ m) i)))

lemma Hom.exists_pStable (f : X ⟶ Y) (n : ℕ+) : ∃ m, PStable m n f := by
  obtain ⟨a,ha⟩ := SharedCat.exists_del f
  obtain ⟨m,hm⟩ := exists_nat_ge (Real.exp (-a) * (n : ℕ))
  exact ⟨⟨m+1,Nat.succ_pos _⟩, pStable_del ha
    (show _ ≤ ((m+1 : ℕ) : ℝ) by push_cast; gcongr)⟩


lemma Dcut_pObj (X : FCat b) :
    b.positive.functor.obj (b.Dcut.obj X) = X.obj.pObj 1 := rfl

lemma Dcut_pCut {X Y : FCat b} (f : X ⟶ Y) :
    b.positive.functor.map (b.Dcut.map f) = f.hom.pCut 1 1 := rfl

end PCat

namespace PCat

variable [CostLinear ℝ C] {b : PBase W I}
variable {A : Type*} [Category* A]

/-- Compatible endomorphisms in the test category. -/
structure PAction (E : b.Bil.Cat ⥤ A) (X : PCat b) where
  op : ∀ m, E.obj (X.pObj m) ⟶ E.obj (X.pObj m)
  compat : ∀ {m n}, n ≤ m → op m ≫ E.map (X.pπ m n) = E.map (X.pπ m n) ≫ op n

namespace PAction

variable {E : b.Bil.Cat ⥤ A} {X Y : PCat b}

def InterAt (α : PAction E X) (β : PAction E Y) (m n : ℕ+) (f : X ⟶ Y) : Prop :=
  α.op m ≫ E.map (f.pCut m n) = E.map (f.pCut m n) ≫ β.op n

/-- Pro-equivariance; read on every stable pair. -/
def Inter (α : PAction E X) (β : PAction E Y) (f : X ⟶ Y) : Prop :=
  ∀ ⦃m n⦄, PStable m n f → α.InterAt β m n f


variable {α : PAction E X} {β : PAction E Y} {f : X ⟶ Y} {m m' n n' : ℕ+}

lemma InterAt.down (h : α.InterAt β m n' f) (hn : n ≤ n') :
    α.InterAt β m n f := by
  unfold InterAt at *
  rw [← pCut_pπ _ hn, E.map_comp, ← Category.assoc, h, Category.assoc,
    β.compat hn, Category.assoc]

lemma InterAt.descend (h : α.InterAt β m' n f)
    (hf : PStable m n f) (hm : m ≤ m') :
    α.InterAt β m n f := by
  let : IsSplitEpi (E.map (X.pπ m' m)) :=
    ⟨⟨⟨E.map (X.pπ m m'), by rw [← E.map_comp, pπ_split X hm, E.map_id]⟩⟩⟩
  unfold InterAt at *
  rw [← cancel_epi (E.map (X.pπ m' m)), ← Category.assoc, ← α.compat hm,
    Category.assoc, ← E.map_comp, hf.π_cut, h, ← Category.assoc (E.map _),
    ← E.map_comp, hf.π_cut]

lemma inter_of_cofinal (h : ∀ m n, ∃ m' ≥ m, ∃ n' ≥ n, α.InterAt β m' n' f) :
    α.Inter β f := by
  intro m n hf
  obtain ⟨_, hm, _, hn, hi⟩ := h m n
  exact (hi.down hn).descend hf hm


variable [b.Simple]

lemma Inter.forward (h : α.Inter β f) (hf : Forward f) (m : ℕ+) :
    α.op m ≫ E.map (f.pCut m m) = E.map (f.pCut m m) ≫ β.op m :=
  h (pStable_forward hf m)

end PAction
end PCat
end BSD.P6

end OAI.NumberTheory.BirchSwinnertonDyer
