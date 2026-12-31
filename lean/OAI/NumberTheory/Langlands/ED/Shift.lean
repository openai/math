module

public import OAI.NumberTheory.Langlands.ED.Rigid
public import OAI.NumberTheory.Langlands.ED.Square
public import OAI.NumberTheory.Langlands.ED.TE.TowerMaps
public import OAI.NumberTheory.Langlands.AG.QC.BoxTensor

/-!
# Walks on the unary division tower

Starting at zero, transport frames along a single walk on unary TE;
this gives transported evaluations along all Gaussian-linear maps.
The shift lemma (product of translated functions) uses a two-variable
line identity in Pic.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open CategoryTheory AG Space QC Line

variable {k : Type} [Field k] {X Y : Space k} {x : X (Base k)} {y : Y (Base k)}

/-- Künneth in degree zero. -/
def H0Kun (X Y : Space k) : Prop :=
  ∀ (M : QC X) (N : QC Y), Function.Bijective (boxTensorSecs M N)

namespace Walk

variable {ι κ : Type}

/-- Function on the index set obtained by walk evaluations. -/
def evalFn (p : ι → Walk x) {L : Line X} (e : L.Frame x) :
    L.sheaf.Sec →ₗ[k] (ι → k) := LinearMap.pi fun i => (p i).eval e

/-- Space of all functions obtained for a given line class. -/
def code (p : ι → Walk x) (c : Pic X) : Submodule k (ι → k) :=
  (evalFn p (Frame.nonempty c.rep x).some).range

lemma range_le (p : ι → Walk x) {L M : Line X} (e : L.Frame x) (d : M.Frame x)
    (h : L.cls = M.cls) : (evalFn p e).range ≤ (evalFn p d).range := by
  obtain ⟨i, hi⟩ := exists_to e d h
  rintro _ ⟨s, rfl⟩
  exact ⟨s.map i.hom, funext fun j => (p j).eval_iso i hi s⟩

lemma code_cls (p : ι → Walk x) {L : Line X} (e : L.Frame x) :
    code p L.cls = (evalFn p e).range :=
  le_antisymm (range_le _ _ _ (Pic.cls_rep _)) (range_le _ _ _ (Pic.cls_rep _).symm)

lemma one_mem (p : ι → Walk x) : 1 ∈ code p 0 := by
  rw [← cls_one, code_cls p (Frame.one x)]
  exact ⟨(1 : (QC.unit X).Sec), funext fun _ => eval_one _⟩

lemma code_mul {p : ι → Walk x} {a b : Pic X} {u v : ι → k}
    (hu : u ∈ code p a) (hv : v ∈ code p b) : u * v ∈ code p (a + b) := by
  induction a; induction b
  rename_i L M
  obtain ⟨e⟩ := Frame.nonempty L x; obtain ⟨d⟩ := Frame.nonempty M x
  rw [code_cls _ e] at hu; rw [code_cls _ d] at hv
  obtain ⟨s, rfl⟩ := hu; obtain ⟨t, rfl⟩ := hv
  rw [← cls_mul, code_cls p (e.mul d)]
  exact ⟨s.tensor t, funext fun i => (p i).eval_tensor ..⟩

lemma code_pull (f : X ⟶ Y) (h : f.app x = y) {p : ι → Walk x} {q : κ → Walk y}
    {c : Pic Y} {u} (hu : u ∈ code q c) (g : ι → κ) (w : ∀ i, (p i).map f h = q (g i)) :
    (fun i => u (g i)) ∈ code p (Pic.pull f c) := by
  induction c; rename_i L
  obtain ⟨e⟩ := Frame.nonempty L y

  rw [code_cls q e] at hu
  obtain ⟨s, rfl⟩ := hu
  rw [Pic.pull_cls, code_cls p (framePull f h e)]
  refine ⟨s.pull f, funext fun i => ?_⟩
  change (p i).eval _ _ = (q _).eval _ _
  rw [eval_pull, w]

lemma code_box_right_constant (hk : H0Kun X Y) (p : ι → Walk x) (q : Walk y)
    (r : ι → Walk ((x, y) : (X ×ₛ Y) (Base k)))
    (hp : ∀ i, (r i).map (y := x) prod.fst rfl = p i)
    (hq : ∀ i, (r i).map (y := y) prod.snd rfl = q) (a : Pic X) (b : Pic Y) :
    code r (Pic.pull prod.fst a + Pic.pull prod.snd b) ≤ code p a := by
  induction a; induction b; rename_i L M
  obtain ⟨e⟩ := Frame.nonempty L x; obtain ⟨d⟩ := Frame.nonempty M y
  rw [Pic.pull_cls, Pic.pull_cls, ← cls_mul, code_cls r
    ((framePull prod.fst rfl e).mul (framePull prod.snd rfl d)), code_cls p e]
  rintro _ ⟨s, rfl⟩
  obtain ⟨t, ht⟩ := (hk L.sheaf M.sheaf).2 s
  subst s
  induction t with
  | add _ _ ih ih' => erw [map_add, map_add]; exact add_mem ih ih'
  | tmul u v =>
    refine ⟨q.eval d v • u, funext fun i => ?_⟩
    rw [boxTensorSecs_tmul]
    change (p i).eval e _ = (r i).eval _ _
    erw [eval_tensor, eval_pull, hp, eval_pull, hq, map_smul, smul_eq_mul, mul_comm]
    rfl

lemma code_prod (p : ι → Walk x) (a : κ → Pic X) (u : κ → ι → k)
    (h : ∀ i, u i ∈ code p (a i)) (s : Finset κ) :
    (fun j => ∏ i ∈ s, u i j) ∈ code p (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact one_mem _
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact code_mul (h _) ih

lemma map_congr (p : Walk x) {f g : X ⟶ Y} {h k} (w : f = g) :
    p.map (y := y) f h = p.map g k := by subst g; rfl
end Walk

open Walk

variable [Curve]

/-- Projection of unary tower at a Gaussian rational. -/
def singleEval (t : GaussRat) : TE Unit ⟶ E where
  app x := x () t
  naturality _ _ := rfl

/-- Input walk along a single tower coordinate. -/
abbrev Seed := Walk (TE.origin Unit)

/-- Gaussian-rational family of walks on E induced by a seed. -/
def unaryWalk (p : Seed) (t : GaussRat) : Walk (0 : E (Base K0)) :=
  p.map (singleEval t) rfl

private def translate (t : GaussRat) : E ×ₛ TE Unit ⟶ E :=
  prod.lift prod.fst (prod.snd ≫ singleEval t) ≫ eAdd

private def pairWalk (p : Seed) (x : GaussRat) :
    Walk (X := E ×ₛ TE Unit) (0, TE.origin Unit) :=
  p.map (prod.lift (singleEval x) (𝟙 _)) rfl

private lemma pointed (t : GaussRat) : (translate t).app (0, TE.origin Unit) = 0 :=
  add_zero _

private lemma walk_translate (p : Seed) (t x : GaussRat) :
    (pairWalk p x).map (translate t) (pointed t) = unaryWalk p (x + t) := by
  unfold unaryWalk pairWalk
  have he : singleEval (x+t) = prod.lift (singleEval x) (𝟙 _) ≫ translate t :=
    Space.hom_ext fun _ z => map_add (z ()) x t
  erw [Walk.map_map]
  exact Walk.map_congr _ he.symm

variable [OriginData] [CurveSquare]

private def mixed : GaussRat →+ Pic (E ×ₛ TE Unit) where
  toFun t := CurveSquare.mixed prod.fst (prod.snd ≫ singleEval t)
  map_zero' := CurveSquare.mixed_zero _ _ (fun x => map_zero (x.2 ()))
  map_add' t u :=
    CurveSquare.mixed_mid _ _ _ _ (prod.snd ≫ singleEval ((t+u)/2))
      (fun x => map_add (x.2 ()) t u)
      (fun x => by
        change x.2 () _ = x.2 () _ + x.2 () _
        rw [← map_add, add_halves])

private lemma split_class (t : GaussRat) :
    thetaClass (translate t) =
      mixed t + Pic.pull prod.fst theta.cls + Pic.pull prod.snd (thetaClass (singleEval t)) := by
  change _ = CurveSquare.mixed _ _ + thetaClass prod.fst + _
  rw [← thetaClass_comp]
  unfold CurveSquare.mixed translate
  abel

set_option backward.isDefEq.respectTransparency.types false in
/-- Product of translated degree-one evaluations. -/
lemma code_shift (hk : H0Kun E (TE Unit)) (p : Seed)
    {u : GaussRat → K0} (hu : u ∈ code (unaryWalk p) theta.cls)
    {ι : Type} [Fintype ι] (s : ι → GaussRat) (hs : ∑ i, s i = 0) :
    (fun x => ∏ i, u (x + s i)) ∈ code (unaryWalk p) (Fintype.card ι • theta.cls) := by
  apply code_box_right_constant hk (unaryWalk p) p (pairWalk p) (fun _ => rfl)
    (fun _ => rfl) _ (∑ i, thetaClass (singleEval (s i)))
  have eq : ∑ i, thetaClass (translate (s i)) =
      Pic.pull prod.fst (Fintype.card ι • theta.cls) +
      Pic.pull prod.snd (∑ i, thetaClass (singleEval (s i))) := by
    simp_rw [split_class, Finset.sum_add_distrib]
    rw [← map_sum, hs]
    simp
  rw [← eq]
  exact code_prod _ _ (fun i x => u (x + s i)) (fun i =>
    code_pull _ (pointed _) hu _ (fun x => walk_translate ..)) _

end OAI.NumberTheory.Langlands.ED
