module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow.Hear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader.Perfect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Theory.TheorySub

/-!
# A geometric setting for the frames argument
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow

open CategoryTheory BSD.Plate Bar BSD.Common.TruncPath

universe v u

variable {C : Type u} [Category.{v} C] [ProdCat C]

structure Album (V : C ⥤ StageCat) (X : C) (a : V.obj X) where
  prod : ProdCat.Preserves V
  pt : C
  term : Limits.IsTerminal pt
  dot : IsDot (StageCat.space.obj (V.obj pt))
  rose : Rose (V.obj X)
  lift : V.obj X → (pt ⟶ X)
  tip (b t) : V.map (lift b) t = b
  hear : Hear
  book : ScaleBook V
  log : ℕ → (soap V).Sub
  strict (p) : ((log p).obj X).Adapted
  one : (1 : (V.obj X).stage.dR) ∈ (log 0).obj X
  thin (U p) : ∀ x ∈ (log (p+1)).obj U, ((soap V).obj U).Deg p x → x = 0
  anti : Antitone (fun p => (log p).obj X)
  cup (p q r : ℕ) : (r ≤ p + q) → (soapCup V).Respects (log p) (log q) (log r)
  page (D : Dia C) (p : ℕ) : (D.eval (soap V)).Sub
  get (D p x) : x ∈ page D p ↔ ∀ i, D.get (soap V) x i ∈ (log p).obj (D.X i)
  pull (D E p t) : ∀ x ∈ page E p, D.pull E (soap V) t x ∈ page D p
  reads (D) : (book.port hear D).Reads (page D)

section Pump

variable {B X B' X' : C} (V : C ⥤ StageCat) (S : Reader B X) (d : ℕ)

@[instance_reducible] def pump :
    (V.obj B).stage.dR.Pair ((S.W d).eval (soap V)) ((S.W d).eval (soap V)) :=
  (S.drum (soapCup V)).eval (spans d).D

lemma pump_get (x y) (i) :
    (S.W d).get (soap V) (pump V S d x y) i =
    (soapCup V).app _ ((soap V).pull (S.p _) (((V.obj B).stage.dR.par ((S.W d).deg i)) x))
      ((S.W d).get (soap V) y i) :=
  (S.drum (soapCup V)).get_eval (spans d).D _ _ i

lemma pump_assoc (x y z) :
    pump V S d (x*y) z = pump V S d x (pump V S d y z) := by
  exact Drum.eval_assoc ((soapCup V).app _) (S.drum (soapCup V)) (S.drum (soapCup V))
    (S.drum (soapCup V)) (spans d).D (fun i x y z => by
      rw [S.drum_app, (soapCup V).natural, S.drum_app, S.drum_app]
      exact mul_assoc (G:= (V.obj _).stage.dR) ..) x y z

lemma pump_const (c : ℂ) (x) : pump V S d (c • 1) x = c • x := by
  refine Dia.eval_ext fun i => ?_
  rw [pump_get, (((V.obj B).stage.dR_deg_one).smul c).par]
  simp
  have e {U W : C} (f : U ⟶ W) (y : (V.obj U).stage.dR) :
      Stage.dRPull _ _ (V.map f).smooth (c • 1) * y = c • y := by
    rw [Stage.dRPull_linear, Stage.dRPull_one, smul_mul_assoc, one_mul]
    rfl
  exact e _ _

lemma pump_link {S' : Reader B' X'} (l : S.Link S') (x y) :
    (l.w d).eval (soap V) (pump V S' d x y) =
      pump V S d (Glob.pull (V.map l.b) x) ((l.w d).eval (soap V) y) :=
  (l.drum_sq (soapCup V)).eval (spans d).D x y

end Pump

namespace Album

variable {V : C ⥤ StageCat} {X : C} {a : V.obj X} (A : Album V X a) (d : ℕ) (b : V.obj X)

abbrev port (D) := A.book.port A.hear D

lemma page_of (U p) :
    A.page (Dia.of U) p = (A.log p).obj U :=
  DG.Sub.ext (fun x => by rw [A.get]; exact ⟨fun h => h (), fun h _ => h⟩)

include A in
lemma curve_le : ((Dia.of X).ev (sing V)).LE 1 :=
  letI := A.rose.metrizable
  A.rose.bouquet.betti_le ℂ

/-- The curve as base of forms. -/
@[instance_reducible] def scale : Scale (V.obj X).stage where
  f := A.page (Dia.of X)
  anti := by intro p q h; rw [A.page_of, A.page_of]; exact A.anti h
  mul p q r h := by
    rw [A.page_of, A.page_of, A.page_of]
    exact A.cup p q r h X
  adapted p := by rw [A.page_of]; exact A.strict p
  van := A.hear.exact_of_vanishes _ (A.curve_le (by decide))

@[instance_reducible] def T : Reader X X :=
  .std (A.term.from X ≫ A.lift a) (𝟙 _)

@[instance_reducible] def S : Reader A.pt X :=
  .std (A.lift a) (A.lift b)

lemma total : A.T.Total := ⟨rfl, fun x y => by
  change x ≫ A.term.from X ≫ _ = y ≫ A.term.from X ≫ _
  rw [← Category.assoc, ← Category.assoc, A.term.hom_ext (x ≫ _) (y ≫ _)]⟩

lemma reach : (A.S b).Reach A.T := ⟨A.total, by
  change A.lift a = A.lift b ≫ A.term.from X ≫ A.lift a
  rw [← Category.assoc, A.term.hom_ext (A.lift b ≫ _) (𝟙 _), Category.id_comp]⟩

include A in
lemma space : ProdCat.Preserves (V ⋙ StageCat.space) :=
  A.prod.comp StageCat.preserves_space

lemma ends : ((A.S b).map _ A.space).Ends a b := ⟨A.dot, A.tip a, A.tip b⟩

@[instance_reducible] def beat : Beat A.scale ((A.T.W d).eval (soap V)) where
  f := A.page _
  r := pump V A.T d
  assoc := pump_assoc V A.T d
  mul p q r h x hx y hy := by
    rw [A.get] at hy ⊢
    change x ∈ A.page (Dia.of X) _ at hx
    rw [A.page_of] at hx
    intro i
    rw [pump_get]
    exact A.cup p q r h _ _ ((A.log p).pull_mem _ (((A.log p).obj X).par_mem hx _)) _ (hy i)

/-- Pairing with paths. -/
@[instance_reducible] def pair :
    ((A.S b).W d).ev (sing V) →ₗ[ℂ] Module.Dual ℂ (P ℂ d a b) :=
  (A.ends b).pair d ℂ

def flag : Flag d a := fun b => {
  carrier := {y | ∀ x ∈ (A.port ((A.S b).W d)).F 1, A.pair d b x y = 0}
  add_mem' hu hv x hx := by rw [map_add, hu _ hx, hv _ hx, add_zero]
  zero_mem' _ _ := map_zero _
  smul_mem' c y hy x hx := by rw [map_smul, hy _ hx, smul_zero]
}

lemma single : (((A.S b).W d).ev (sing V)).Single 0 := (A.ends b).single ℂ A.rose d
lemma left : Function.Injective (A.pair d b) := ((A.ends b).left ℂ A.rose d).1
lemma right : Function.Injective (A.pair d b).flip := ((A.ends b).right ℂ A.rose d).1

@[instance_reducible] def shell : Shell (A.beat d) (A.flag d b) where
  C := ((A.S b).W d).eval (soap V)
  port := A.port _
  linear := A.hear.lin' V _
  sp := ((A.reach b).res.w d).eval (soap V)
  vanish x dx y := by
    rw [show (A.beat d).r = pump V A.T d from rfl, pump_link,
      glob_vanish (V.map (A.reach b).res.b) b (A.tip b) x dx]
    simp
  high p v h hv := (A.reads _ p _).mp
    (DG.Sub.mem_hIm.mpr ⟨_, h, A.pull _ _ _ ((A.reach b).res.w d).mat v hv, rfl⟩)
  pair := A.pair d b
  left x _ h := A.left d b (by rw [map_zero]; exact LinearMap.ext h)
  right y h := A.right d b (by rw [map_zero]; exact LinearMap.ext fun x => h x (A.single d b x))
  flag y := ⟨fun h x _ => h x, fun h x => h x (A.single d b x)⟩

private lemma right_one (x : (V.obj X).stage.dR) :
    (A.beat 0).r x (1 : (V.obj X).stage.dR) = x := by
  change (show (V.obj X).stage.dR from Glob.pull (V.map (𝟙 X)) x) * 1 = x
  rw [V.map_id, Glob.pull_id, mul_one]

private lemma shell_zero :
    (A.shell 0 b).sp (1 : (V.obj X).stage.dR) = (1 : (V.obj A.pt).stage.dR) :=
  Stage.dRPull_one _ _ (V.map ((A.reach b).res.nat.app Ar.empty)).smooth

@[instance_reducible] def initial : Prelude (A.beat 0) where
  u := (1 : (V.obj X).stage.dR)
  deg := (V.obj X).stage.dR_deg_one
  cycle := (V.obj X).stage.dR_cycle_one
  mem := by
    change (1 : (V.obj X).stage.dR) ∈ A.page (Dia.of X) 0
    rw [A.page_of]; exact A.one

private def seed {D : DG} (K : Port D) (x : K.H) :=
  x ≠ 0 ∧ (∀ y ∈ K.D 0, ∃ c : ℂ, c • x = y) ∧ (∀ y ∈ K.D 0, y ∈ K.F 1 → y = 0)

private lemma seed_unit {U : StageCat} (K : Port U.stage.dR) (l : K.per.Linear ℂ)
    {f} (r : K.Reads f) (z : ∀ v ∈ f 1, U.stage.dR.Deg 0 v → v = 0)
    (d : IsDot (StageCat.space.obj U)) (x : U.stage.dR) (e : x = 1)
    (h : U.stage.dR.Cycle x) : seed K (K.per (U.stage.dR.cl x h)) := by
  subst x
  have : Subsingleton U := d.uniq
  obtain ⟨t⟩ : Nonempty U := d.exists_pt
  exact ⟨K.ne _ t, fun y _ => K.span _ t l y, K.van r z⟩

lemma plays_zero : (A.shell 0 b).Plays A.initial.start := by
  let p := A.initial
  let L := A.shell 0 b
  have s : seed L.port (L.basis p.start ()) :=
    seed_unit (U:=V.obj A.pt) (A.port (Dia.of A.pt)) (A.hear.lin' V _) (A.reads _)
      (by rw [A.page_of]; exact A.thin _ 0) A.dot _ (A.shell_zero b) (L.cycle p.start ())
  exact p.plays L _ rfl s.1 s.2.1 s.2.2

lemma letters :
    ∃ (I : Type) (_ : Fintype I) (α : I → Letter A.scale),
      Alphabet (A.port (Dia.of X)) α :=
  alphabet _ (A.reads (Dia.of X)) ((A.port (Dia.of X)).van (A.reads _) (by
    rw [A.page_of]; exact A.thin _ 1))

lemma tuned_zero {I : Type} [Fintype I] {α : I → Letter A.scale}
    (h : Alphabet (A.port (Dia.of X)) α) :
    (A.initial.bud α).Tuned (A.port _) := by
  let e := A.initial.bud α
  have eq (i : I) : e.label i = (α i).class := by
    refine DG.cl_congr ?_
    rw [Score.word, Fintype.sum_unique]
    exact A.right_one _
  change Staff _ _ _ (fun i => (A.port _).per (e.label i))
  simp_rw [eq]
  exact h

end Album
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow
