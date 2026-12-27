module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Cross
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Sums

/-!
# Promoting a system of coils to tensor products

Requires a joint detection property. When multiplying by a
bare mask, reindex with a mask coordinate and compose with
its injection into a repeat. After this test the product is
a copy of the original edge operator. By joint detection
this determines the product, which is therefore well-defined.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion

open CategoryTheory Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol FMat

universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℝ C] [CostCat C]
variable {W : C} {I D : Type} {A : Base W I} {X Y Z : A.FCat D}

structure Rig (W : C) (D : Type) where
  c {I : Type} (A : Base W I) : Coil D A
  gen {I : Type} (A : Base W I) : (c A).Generates
  pull {I J : Type} {A : Base W I} {B : Base W J} {r : J → I}
    (h : A.Change r B) {X Y} (a b : Rod X Y) :
    (c A).run a = (c A).run b → (c B).run (a.pull h) = (c B).run (b.pull h)
  precise {I : Type} (A : Base W I) : (c A).bm.Precise
  reflect {I : Type} {A : Base W I} {S} (h : A.S ≤ S) {X Y} (a b : Rod X Y) :
    (c _).run (a.pull (A.changeSupport h)) = (c _).run (b.pull (A.changeSupport h)) →
      (c A).run a = (c A).run b
  detect {I : Type} {A : Base W I} (β : I → Type) [∀ i, Fintype (β i)]
    (hβ : Moderate A.u (fun i => Fintype.card (β i)))
    {X Y} (a b : Rod X Y)
    (p : (A.sigRaw β).obj X ⟶ (A.sigRaw β).obj X)
    (id : sigmaSum β X.n X.n p.mat = 1)
    (eq : (c (A.sig β)).run (.pre p (a.pull (A.changePull _))) =
      (c (A.sig β)).run (.pre p (b.pull (A.changePull _)))) :
    (c A).run a = (c A).run b

namespace Rig
variable (r : Rig W D)
variable {B E : Base W I} (t : A.External B E)

section

variable (β : I → Type) [∀ i, Fintype (β i)]
variable (hβ : Moderate A.u (fun i => Fintype.card (β i)))
variable {M : (A.sig β).FCat D}

include hβ in
lemma column (a b : Rod X Y)
    (u : M ⟶ (A.sigRaw β).obj X) (v : (A.sigRaw β).obj X ⟶ M)
    (id : sigmaSum β X.n X.n (v ≫ u).mat = 1)
    (eq : (r.c (A.sig β)).bm.pre u ((r.c (A.sig β)).run (a.pull (A.changePull _))) =
      (r.c (A.sig β)).bm.pre u ((r.c (A.sig β)).run (b.pull (A.changePull _)))) :
    (r.c A).run a = (r.c A).run b :=
  r.detect β hβ a b (v ≫ u) id (by rw [Coil.run_pre, Coil.run_pre,
    Bimod.comp_pre,Bimod.comp_pre,eq])

/-- Selector onto a column times its transpose. -/
lemma bracket (k : ∀ p, X.n p → β p.1)
    (u : ∀ q, M.n q → X.n (q.1.1,q.2))
    (val : ∀ q x, k _ (u q x) = q.1.2)
    (inj : ∀ q, Function.Injective (u q))
    (sur : ∀ (i : I) (d : D) (x : X.n (i,d)), x ∈ Set.range (u (⟨i,k _ x⟩,d))) :
    sigmaSum β X.n X.n
      (select M ((A.sigRaw β).obj X) u ≫ FMat.insert M ((A.sigRaw β).obj X) u).mat = 1 := by
  ext ⟨i,d⟩ x y
  change (∑ j, ((Matrix.of fun (a : X.n (i,d)) b => if u (⟨i,j⟩,d) b = a then (1 : End W) else 0) *
    (Matrix.of fun b (a : X.n (i,d)) => if u (⟨i,j⟩,d) b = a then (1 : End W) else 0))) x y =
      (1 : Matrix (X.n (i,d)) (X.n (i,d)) (End W)) x y
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single_of_mem (k _ x) (by simp)]
  · obtain ⟨b,h⟩ := sur i d x
    rw [Finset.sum_eq_single_of_mem b (by simp)]
    · rw [_root_.ite_eq_left h, one_mul]; rw [h]
    · intro b' _ ne
      rw [_root_.ite_eq_right (fun e => ne (inj _ (e.trans h.symm))), zero_mul]
  · intro j _ ne
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [_root_.ite_eq_right (fun e => ne ((val _ b).symm.trans (congrArg (k _) e))), zero_mul]

end

lemma link {X' Y' : A.FCat D} (a : Rod X Y) (a' : Rod X' Y')
    (i : X ⟶ X') (j : A.staticObj D a.hs ⟶ A.staticObj D a'.hs)
    (k : Y ⟶ Y') (hj : IsShaft j)
    (f : i ≫ a'.f = a.f ≫ j) (g : j ≫ a'.g = a.g ≫ k) :
    (r.c A).bm.pre i ((r.c A).run a') =
      (r.c A).bm.post ((r.c A).run a) k := by
  rw [Coil.run, ← Bimod.pre_post, ← Bimod.comp_pre, f, Bimod.comp_pre,
    ← (r.c A).shaft _ _ _ hj, Coil.run]
  simp [g]

section Left
variable {s : I → Log.Shape} (hs : B.Static s)

private abbrev selLeft (X : A.FCat D) (p : (Σ i, s i) × D) (x : X.n (p.1.1,p.2)) :=
  (x,p.1.2)

private def incLeft (X : A.FCat D) :
    ((t.left.trans (E.changePull Sigma.fst)).F D).obj X ⟶
      (E.sigRaw (fun i => s i)).obj ((t.kron D).fobj X (B.staticObj D hs)) :=
  FMat.insert _ _ (selLeft X)

private lemma incLeft_fmap (f : X ⟶ Y) :
    incLeft t hs X ≫ (E.sigRaw (fun i => s i)).map ((t.kron D).fmap f (𝟙 _)) =
      ((t.left.trans (E.changePull Sigma.fst)).F D).map f ≫ incLeft t hs Y := by
  ext ⟨⟨i,j⟩,d⟩ ⟨a,b⟩ c
  rw [incLeft, insert_comp]
  change f.mat (i,d) a c * (1 : Matrix (s i) (s i) (End W)) b j =
    (∑ x, (if (x,j) = (a,b) then (1 : End W) else 0) * f.mat (i,d) x c)
  rw [Matrix.one_apply, Finset.sum_eq_single_of_mem a (by simp)]
  · simp [eq_comm]
  · intro x _ h
    rw [_root_.ite_eq_right (fun e => h (congrArg Prod.fst e)), zero_mul]

private lemma linkLeft (a : Rod X Y) :
    (r.c (E.sig (fun i => s i))).bm.pre (incLeft t hs X)
      ((r.c _).run ((a.cross t (.mask hs)).pull (E.changePull _))) =
    (r.c _).bm.post ((r.c _).run (a.pull (t.left.trans (E.changePull _))))
      (incLeft t hs Y) := by
  refine link r _ _ _ (incLeft t hs (A.staticObj D a.hs)) _ ?_ ?_ ?_
  · exact isShaft_insert (D := D)
      ((t.left.trans (E.changePull (Sigma.fst (β := fun i => s i)))).static a.hs)
      ((E.changePull _).static (t.static a.hs hs)) (fun q x => (x,q.2))
  · exact incLeft_fmap t hs a.f
  · exact incLeft_fmap t hs a.g

lemma left (a a' : Rod X Y) (eq : (r.c A).run a = (r.c A).run a') :
    (r.c E).run (.cross t a (.mask hs)) = (r.c E).run (.cross t a' (.mask hs)) := by
  apply r.column _ (mSize_iff.mp (t.right.static hs)) _ _ (incLeft t hs X)
    (select _ _ (selLeft X))
  · exact bracket (X := (t.kron D).fobj X (B.staticObj D hs))
      (M := ((t.left.trans (E.changePull _)).F D).obj X) (fun i => s i) (fun _ x => x.2) (selLeft X) (fun _ _ => rfl)
      (fun _ _ _ e => congrArg Prod.fst e) (fun _ _ x => ⟨x.1,rfl⟩)
  · rw [linkLeft,linkLeft,r.pull _ _ _ eq]

end Left

section Right
variable {P Q : B.FCat D}
variable {s : I → Log.Shape} (hs : A.Static s)

private abbrev selRight (P : B.FCat D) (p : (Σ i, s i) × D) (x : P.n (p.1.1,p.2)) :=
  (p.1.2,x)

private def incRight (P : B.FCat D) :
    ((t.right.trans (E.changePull Sigma.fst)).F D).obj P ⟶
      (E.sigRaw (fun i => s i)).obj ((t.kron D).fobj (A.staticObj D hs) P) :=
  FMat.insert _ _ (selRight P)

private lemma incRight_fmap (f : P ⟶ Q) :
    incRight t hs P ≫ (E.sigRaw (fun i => s i)).map ((t.kron D).fmap (𝟙 _) f) =
      ((t.right.trans (E.changePull Sigma.fst)).F D).map f ≫ incRight t hs Q := by
  ext ⟨⟨i,j⟩,d⟩ ⟨b,a⟩ c
  rw [incRight, insert_comp]
  change (1 : Matrix (s i) (s i) (End W)) b j * f.mat (i,d) a c =
    (∑ x, (if (j,x) = (b,a) then (1 : End W) else 0) * f.mat (i,d) x c)
  rw [Matrix.one_apply, Finset.sum_eq_single_of_mem a (by simp)]
  · simp [eq_comm]
  · intro x _ h
    rw [_root_.ite_eq_right (fun e => h (congrArg Prod.snd e)), zero_mul]

private lemma linkRight (a : Rod P Q) :
    (r.c (E.sig (fun i => s i))).bm.pre (incRight t hs P)
      ((r.c _).run ((Rod.cross t (.mask hs) a).pull (E.changePull _))) =
    (r.c _).bm.post ((r.c _).run (a.pull (t.right.trans (E.changePull _))))
      (incRight t hs Q) := by
  refine link r _ _ _ (incRight t hs (B.staticObj D a.hs)) _ ?_ ?_ ?_
  · exact isShaft_insert (D := D)
      ((t.right.trans (E.changePull (Sigma.fst (β := fun i => s i)))).static a.hs)
      ((E.changePull _).static (t.static hs a.hs)) (fun q x => (q.2,x))
  · exact incRight_fmap t hs a.f
  · exact incRight_fmap t hs a.g

lemma right (a a' : Rod P Q) (eq : (r.c B).run a = (r.c B).run a') :
    (r.c E).run (.cross t (.mask hs) a) = (r.c E).run (.cross t (.mask hs) a') := by
  apply r.column _ (mSize_iff.mp (t.left.static hs)) _ _ (incRight t hs P)
    (select _ _ (selRight P))
  · exact bracket (X := (t.kron D).fobj (A.staticObj D hs) P)
      (M := ((t.right.trans (E.changePull _)).F D).obj P) (fun i => s i) (fun _ x => x.1) (selRight P) (fun _ _ => rfl)
      (fun _ _ _ e => congrArg Prod.snd e) (fun _ _ x => ⟨x.2,rfl⟩)
  · rw [linkRight,linkRight,r.pull _ _ _ eq]

end Right

lemma tensor_exists :
    ∃ m : Bimod.Map₂ (r.c A).bm (r.c B).bm (r.c E).bm (t.kron D).fobj (t.kron D).fmap,
      ∀ {X Y P Q} (a : Rod X Y) (b : Rod P Q),
        m.edge ((r.c A).run a) ((r.c B).run b) = (r.c E).run (.cross t a b) :=
  Coil.tensor_exists t _ _ _ (fun a a' hs => r.left t hs a a')
    (fun hs => r.right t hs) (r.gen _) (r.gen _)

lemma pull_exists {J : Type} {B : Base W J} {f : J → I} (h : A.Change f B) :
    ∃ m : Bimod.Map (r.c A).bm (r.c B).bm (h.F D), ∀ {X Y} (a : Rod X Y),
      m.edge ((r.c A).run a) = (r.c B).run (a.pull h) :=
  Coil.pull_exists _ _ h (r.gen _) (r.pull h)

/-- Promotion to a full kit. -/
@[instance_reducible]
def kit : EdgeKit W D where
  raw A := (r.c A).bm
  precise := r.precise
  mask A := (r.c A).gen
  generate A _ _ a := by
    obtain ⟨b,rfl⟩ := r.gen _ a
    exact ⟨_,b.hs,b.f,b.g,rfl⟩
  scalar A := (r.c A).shaft
  pullRaw h := (r.pull_exists h).choose
  tensorRaw t := (r.tensor_exists t).choose
  pullMask h _ hs := by
    rw [←Coil.run_mask, (r.pull_exists _).choose_spec]
    exact Coil.run_mask _ _
  tensorMask t _ _ hs hz := by
    rw [← Coil.run_mask _ hs, ← Coil.run_mask _ hz, (r.tensor_exists _).choose_spec, Rod.cross_mask]
    exact Coil.run_mask _ _
  supportReflects A _ h _ _ := by
    intro a b eq
    obtain ⟨a,rfl⟩ := r.gen _ a
    obtain ⟨b,rfl⟩ := r.gen _ b
    rw [(r.pull_exists _).choose_spec,(r.pull_exists _).choose_spec] at eq
    exact r.reflect h _ _ eq

lemma pull_run {J : Type} {B : Base W J} {f : J → I} (h : A.Change f B) (a : Rod X Y) :
    (r.kit.pullRaw h).edge ((r.c A).run a) = (r.c B).run (a.pull h) :=
  (r.pull_exists h).choose_spec a

end Rig
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
