module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalReflection
public import OAI.NumberTheory.BSD.RADCOM.C06.PP.Fun
public import OAI.NumberTheory.BSD.RADCOM.C06.PP.Abel

/-!
# Lifting PP in grids and tensoring raw PP categories
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.PP

open OAI.NumberTheory.HeckeWeil.AR Sheet

variable {Q : Shape} {C D E R : Sheet}

structure Grid (Q : Shape) (D E : Sheet) where
  G : Q.Lane → Fun D E
  edge {y z} : Q.Edge y z → D.Ob → E.Arr
  nat {y z} (p : Q.Edge y z) : Natural (G y) (G z) (edge p)

namespace Grid
variable (t : Grid Q D E)

def rep (A : D.Ob) : Rep Q E :=
  ⟨fun y => (t.G y).ob A, fun p => t.edge p A⟩

lemma valid (A) : (t.rep A).Valid := fun _ _ p => (t.nat p).on A

def app (f : D.Arr) (y : Q.Lane) : E.Arr := (t.G y).arr f

lemma hom {A B} {f} (hf : f :ₒ A ⟶ B) :
    (t.rep A).Hom (t.rep B) (t.app f) where
  on y := (t.G y).arr_on hf
  nat _ _ p := ((t.nat p).nat_on hf).symm

structure Lift (c : Rep Q C) (b : Bi D C E) : Prop where
  map (A) : c.map (b.L A).toMap = t.rep A
  strict (A) : (b.L A).Strict
  lane (y) : b.R (c.ob y) = t.G y

def tree : Tree Q → Fun D E
  | .leaf y => t.G y
  | .plus X Y => (tree X).sum (tree Y)

variable {c : Rep Q C}

lemma lift_of_rows (g : Generated c) (L : D.Ob → Fun C E)
    (map : ∀ A, c.map (L A).toMap = t.rep A)
    (s : ∀ A, (L A).Strict) :
    ∃ b, t.Lift c b := by
  let r X := t.tree ((Equiv.ofBijective c.obj g.bij).symm X)
  have e X : r (c.obj X) = t.tree X :=
    congrArg t.tree ((Equiv.ofBijective c.obj g.bij).left_inv X)
  have leaf y : r (c.ob y) = t.G y := by simpa [tree] using e (.leaf y)
  have plus X Y : r (X ⊞ Y) = (r X).sum (r Y) := by
    obtain ⟨X,rfl⟩ := g.bij.2 X
    obtain ⟨Y,rfl⟩ := g.bij.2 Y
    rw [← Rep.obj, e,e,e, tree]
  refine ⟨⟨L, r, ?_, ?_⟩, map, s, leaf⟩
  · intro A
    refine g.induction (fun y => ?_) (fun X Y hx hy => ?_)
    · rw [leaf]
      exact congrArg (fun z => z.ob y) (map A).symm
    · rw [plus,(s A).ob, ← hx, ← hy]; rfl
  · intro f a
    obtain ⟨η,p⟩ := g.trans (F := (L f.src).toMap) (G := (L f.tgt).toMap)
      (m := t.app f) (by rw [map,map]; exact t.hom f.on_self)
    have k : ∀ X, η.app X = (r X).arr f := by
      refine g.induction (fun y => ?_) (fun X Y hx hy => ?_)
      · rw [leaf,p]; rfl
      · rw [(s _).app (s _) η, hx, hy, plus]; rfl
    rw [← k, ← k]
    exact η.natural' a (by simp) (by simp)

variable [E.Length]

lemma cost_plus (A B) (w) :
    (t.rep (A ⊞ B)).cost w = (t.rep A).cost w + (t.rep B).cost w := by
  rw [← (t.valid A).cost_plus (t.valid B)]
  refine Rep.Hom.cost_eq (m := fun y => (t.G y).addator A B) ?_
    (t.valid _) ((t.valid A).plus (t.valid B)) (fun y => (t.G y).iso_addatorT ..) w
  exact ⟨fun y => by simp [rep],
    fun _ _ p => ((t.nat p).trans.addator_app (by simp) (by simp)).symm⟩

variable [C.Length] [R.Length] [E.Ranked] {e : Rep Q R}

lemma lift (h : Raw e c)
    (l : ∀ A, ∃ k, ∀ w, (t.rep A).cost w = k * c.cost w) :
    ∃ b, t.Lift c b := by
  choose k l using l
  choose F tt pp s m using fun A => h.extend ⟨h.valid,t.valid A,l A⟩
  exact t.lift_of_rows h.toGenerated (fun A => ⟨F A⟩) m s

end Grid

lemma Raw.reference [R.Length] [R.Ranked] [C.Length]
    {e : Rep Q R} {c : Rep Q C} (h : Raw e c) :
    ∃ F : Fun C R, F.LengthPreserving ∧ c.map F.toMap = e := by
  obtain ⟨F,_,_,_,rfl⟩ := h.extend (k := 1)
    ⟨h.valid, h.ref_valid, fun t => by rw [h.cost, one_mul]⟩
  exact ⟨⟨F⟩, ⟨fun _ hu => (h.toGenerated.scale (F := F) (k := 1)
    (fun t => by rw [h.cost, one_mul]) hu).trans (one_mul _)⟩, rfl⟩

variable [Monoid Q.Lane] {M : Braid Q} {c : Rep Q C}

lemma Braid.Coherent.reflect (F : C.Map R) [F.Total] [F.Faithful]
    (h : M.Coherent (c.map F)) (v : c.Valid) :
    M.Coherent c := by
  constructor
  all_goals
    intros
    apply (F.arr_injT (by simp [(v _).src,(v _).tgt,mul_assoc])).mp
  · exact h.left_one _
  · exact h.right_one _
  · exact h.left_left ..
  · exact h.left_right ..
  · exact h.right_right ..
  · rw [F.arr_compT, F.arr_compT]
    exact h.interchange ..
    all_goals rw [(v _).tgt,(v _).src]
  · rw [F.arr_compT,F.arr_idT]
    exact h.swap_swap ..
    rw [(v _).tgt,(v _).src]
  · rw [F.arr_compT,F.arr_compT]
    exact h.swap_nat ..
    all_goals rw [(v _).tgt,(v _).src]
  · rw [F.arr_compT]
    exact h.swap_mul ..
    rw [(v _).tgt,(v _).src,mul_assoc]

variable (M) in
def Braid.lrow (c : Rep Q C) (x : Q.Lane) : Rep Q C :=
  ⟨fun y => c.ob (x*y), fun g => c.arr (M.left x g)⟩

variable (M) in
def Braid.rrow (c : Rep Q C) (y : Q.Lane) : Rep Q C :=
  ⟨fun x => c.ob (x*y), fun f => c.arr (M.right f y)⟩

lemma Rep.Valid.lrow (v : c.Valid) (M : Braid Q) (x) : (M.lrow c x).Valid :=
  fun _ _ _ => v _

lemma Rep.Valid.rrow (v : c.Valid) (M : Braid Q) (y) : (M.rrow c y).Valid :=
  fun _ _ _ => v _

lemma iso_inv {f g : C.Arr} {A B} (hf : f :ₒ A ⟶ B)
    (h : g ⊚ f = A.id) (h' : f ⊚ g = B.id) : f.Iso :=
  ⟨Arr.mono_of_left_inv (hf.src.symm ▸ h), Arr.epi_of_right_inv (hf.tgt.symm ▸ h')⟩

lemma Braid.Coherent.cost_right [C.Length] (h : M.Coherent c) (v : c.Valid) (y t) :
    (M.rrow c y).cost t = (M.lrow c y).cost t := by
  apply Rep.Hom.cost_eq (m := fun x => c.arr (M.swap x y)) _ (v.rrow ..) (v.lrow ..)
  · exact fun x => iso_inv (v _) (h.swap_swap x y) (h.swap_swap y x)
  · exact ⟨fun _ => v _, fun _ _ f => (h.swap_nat f y).symm⟩

/-- Exact agreement on lanes and edges. -/
structure Models (M : Braid Q) (d : Rep Q D) (c : Rep Q C) (e : Rep Q E)
    (b : Bi D C E) : Prop where
  mul (x y) : (b.L (d.ob x)).ob (c.ob y) = e.ob (x*y)
  left (x) {y z} (g : Q.Edge y z) : (b.L (d.ob x)).arr (c.arr g) = e.arr (M.left x g)
  right {x z} (f : Q.Edge x z) (y) : (b.R (c.ob y)).arr (d.arr f) = e.arr (M.right f y)

structure Setup (M : Braid Q) (c : Rep Q C) (b : Bi C C C) : Prop
    extends Models M c c c b where
  coh : M.Coherent c
  sl (X) : (b.L X).Strict
  sr (y) : (b.R (c.ob y)).Strict

lemma Grid.Lift.models {t : Grid Q D E} {d : Rep Q D} {e : Rep Q E}
    {b : Bi D C E} (l : t.Lift c b)
    (hl : ∀ x, t.rep (d.ob x) = M.lrow e x)
    (hr : ∀ y, d.map (t.G y).toMap = M.rrow e y) :
    Models M d c e b where
  mul x y := congrArg (·.ob y) ((l.map _).trans (hl x))
  left x _ _ g := congrArg (·.arr g) ((l.map _).trans (hl x))
  right f y := by rw [l.lane]; exact congrArg (·.arr f) (hr y)

variable [C.Length] [R.Length] {e : Rep Q R}

lemma Grid.internal [C.Ranked] (h : Raw e c) (co : M.Coherent c)
    (price : ∀ x w, (M.lrow c x).cost w = (c.ob x).rk * c.cost w) :
    ∃ t : Grid Q C C, (∀ x, t.rep (c.ob x) = M.lrow c x) ∧
      (∀ y, c.map (t.G y).toMap = M.rrow c y) ∧ (∀ y, (t.G y).Strict) := by
  have row y : ∃ r : Fun C C, r.Strict ∧ c.map r.toMap = M.rrow c y := by
    obtain ⟨F,_,_,k,l⟩ := h.extend (k := (c.ob y).rk)
      ⟨h.valid,h.valid.rrow M y,fun w => by rw [co.cost_right h.valid, price]⟩
    exact ⟨⟨F⟩,k,l⟩
  choose R s hr using row
  have act {y z} (g : Q.Edge y z) :
      ∃ m, Natural (R y) (R z) m ∧ ∀ x, m (c.ob x) = c.arr (M.left x g) := by
    obtain ⟨η,hη⟩ := h.toGenerated.trans (F := (R y).toMap) (G := (R z).toMap)
      (m := fun x => c.arr (M.left x g)) (by
        rw [hr,hr]
        exact ⟨fun x => h.valid _,fun _ _ f => (co.interchange f g).symm⟩)
    exact ⟨_,Natural.of_trans η,hη⟩
  choose m n hm using @act
  refine ⟨⟨R,m,n⟩,fun x => Rep.ext ?_ ?_,hr,s⟩
  · funext y; exact congrArg (·.ob x) (hr y)
  · funext y z g; exact hm g x

lemma setup [C.Ranked] (h : Raw e c) (co : M.Coherent c)
    (price : ∀ x w, (M.lrow c x).cost w = (c.ob x).rk * c.cost w) :
    ∃ b, Setup M c b := by
  obtain ⟨t,hl,hr,s⟩ := Grid.internal h co price
  have k : ∀ A w, (t.rep A).cost w = A.rk * c.cost w := by
    refine h.toGenerated.induction (fun x w => by rw [hl,price]) ?_
    intro A B ha hb w
    rw [t.cost_plus, ha, hb, Ob.rk_plus, add_mul]
  obtain ⟨b,l⟩ := t.lift h (fun A => ⟨_,k A⟩)
  exact ⟨b,l.models hl hr,co,l.strict,fun y => l.lane y ▸ s y⟩

variable [D.Length]

def Scale (b : Bi D C R) : Prop :=
  ∀ S ⦃A : C.Ob⦄ ⦃U⦄, U ≤ A.full → len ((b.L S).cut U) = S.rk * len U

lemma external [R.Ranked] (h : Raw e c) {d : Rep Q D} (grid : M.Grid e d) :
    ∃ b, Models M d c e b ∧ Scale b := by
  obtain ⟨G,_,_,η,o,r,l,p⟩ := grid
  let t : Grid Q D R := ⟨fun y => ⟨G y⟩, fun g => (η g).app, fun g =>
    ⟨(η g).on, fun f => (η g).natural' f (by simp) (by simp)⟩⟩
  have k : ∀ A w, (t.rep A).cost w = A.rk * c.cost w :=
    fun A w => by rw [h.cost]; exact p A w
  obtain ⟨b,j⟩ := t.lift h (fun A => ⟨_,k A⟩)
  refine ⟨b,j.models ?_ ?_,?_⟩
  · intro x
    apply Rep.ext
    · funext y; exact o ..
    · funext y z g; exact l ..
  · intro y
    apply Rep.ext
    · funext x; exact o ..
    · funext x z f; exact r ..
  · intro S A U hu
    exact h.toGenerated.scale (fun w => by rw [j.map]; exact k S w) hu

lemma from_grid [C.Ranked] [R.Ranked]
    (F : Fun C R) [F.LengthPreserving] (h : Raw (c.map F.toMap) c)
    (j : Fun C D) [j.LengthPreserving]
    (co : M.Coherent (c.map F.toMap))
    (grid : M.Grid (c.map F.toMap) (c.map j.toMap)) :
    (∃ b, Setup M c b) ∧
      ∃ d, Models M (c.map j.toMap) c (c.map F.toMap) d ∧ Scale d := by
  obtain ⟨d,md,s⟩ := external h grid
  have := F.reflects_of_length
  refine ⟨setup h (co.reflect F.toMap h.valid) ?_, d,md,s⟩
  intro x w
  have eq : (M.lrow c x).map F.toMap = c.map (d.L (j.ob (c.ob x))).toMap := by
    apply Rep.ext
    · funext y; exact (md.mul x y).symm
    · funext _ _ g; exact (md.left x g).symm
  rw [← (h.valid.lrow ..).pres_cost F.toMap, eq,
    h.valid.cost_map_cut _ _ (s (j.ob (c.ob x))), j.rk_ob (by simp)]

end OAI.NumberTheory.BSD.RADCOM.C06.PP
