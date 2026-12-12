import OAI.CategoryTheory.DG.AttachingCells.Basic

/-!
The cofree DG construction lifts maps of underlying ungraded morphism spaces.
-/

/-! Right adjoint construction for the vectors functor. -/

namespace OAI.CategoryTheory.DG

noncomputable section

namespace CofreeDG

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

open Chains

set_option backward.isDefEq.respectTransparency false

variable (V : Type) [AddCommGroup V] [Module ℂ V]

abbrev diskFamily : Chains.GradedPieces where
  X _ := ModuleCat.of ℂ (V × V)
  d i j := if i + step = j then
    ModuleCat.ofHom ((LinearMap.snd ℂ V V).prod 0) else 0
  shape _ _ h := ite_eq_right h
  d_comp_d' _ _ _ h h' := by
    change _ + step = _ at h h'
    rw [ite_eq_left h, ite_eq_left h']; rfl

@[implicit_reducible]
def diskSum : Cochain := Assemble.chain (diskFamily V)

variable {V}

def inPair (i : Degree) : V × V →ₗ[ℂ] diskSum V :=
  Assemble.ι (diskFamily V) i

lemma mem_pair (i : Degree) (x : V × V) :
    inPair i x ∈ (diskSum V).G i := Assemble.mem ..

lemma exists_pair {i : Degree} {x : diskSum V} (h : x ∈ (diskSum V).G i) :
    ∃ y : V × V, inPair i y = x :=
  ⟨_, Assemble.section_ (diskFamily V) _ _ h⟩

lemma d_pair (i : Degree) (x : V × V) :
    (diskSum V).d (inPair i x) = inPair (i + step) (x.2, 0) := by
  have e := Assemble.d_ι (diskFamily V) i x
  simp only [diskFamily, ite_true] at e
  exact e

def ε : diskSum V →ₗ[ℂ] V :=
  DirectSum.toModule ℂ Degree V (fun _ => LinearMap.fst ℂ V V)

lemma ε_pair (i : Degree) (x : V × V) : ε (inPair i x) = x.1 :=
  DirectSum.toModule_lof ..

lemma ext {i : Degree} {x y : diskSum V} (hx : x ∈ (diskSum V).G i) (hy : y ∈ (diskSum V).G i)
    (h : ε x = ε y) (hd : ε ((diskSum V).d x) = ε ((diskSum V).d y)) : x = y := by
  obtain ⟨s, rfl⟩ := exists_pair hx
  obtain ⟨t, rfl⟩ := exists_pair hy
  rw [ε_pair, ε_pair] at h
  rw [d_pair, d_pair, ε_pair, ε_pair] at hd
  rw [Prod.ext h hd]

variable {X Y : Cochain}

def read (f : X →ₗ[ℂ] V) : X →ₗ[ℂ] diskSum V :=
  X.cx.sumMaps fun i => (inPair i).comp (f.prod (f.comp X.d))

lemma read_of_mem (f : X →ₗ[ℂ] V) {i : Degree} {x : X} (h : x ∈ X.G i) :
    read f x = inPair i (f x, f (X.d x)) :=
  X.cx.toGrading.sumMaps_apply h ..

def lift (f : X →ₗ[ℂ] V) : X ⟶ diskSum V where
  map := read f
  preservesDegree _ _ h := by rw [read_of_mem f h]; exact mem_pair ..
  comm x := by
    induction x using X.cx.toGrading.induction with
    | H i x hx =>
      rw [read_of_mem f hx, d_pair, read_of_mem f (X.cx.d_mem hx), X.dd, map_zero]
    | A _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

lemma ε_lift (f : X →ₗ[ℂ] V) (x : X) : ε (lift f x) = f x := by
  induction x using X.cx.toGrading.induction with
  | H i x hx =>
    change ε (read f x) = _
    rw [read_of_mem f hx, ε_pair]
  | A _ _ hx hy => rw [map_add, map_add, hx, hy, map_add]

lemma lift_unique {f g : X ⟶ diskSum V} (h : ∀ x, ε (f x) = ε (g x)) : f = g := by
  apply DFunLike.ext; intro x
  induction x using X.cx.toGrading.induction with
  | H i x hx =>
    refine ext (f.preservesDegree hx) (g.preservesDegree hx) (h x) ?_
    erw [← f.comm x, ← g.comm x]; exact h _
  | A _ _ hx hy => rw [map_add, hx, hy, map_add]

lemma pair_ext (p q : Pairing X Y (diskSum V))
    (h : ∀ x y, ε (p.e x y) = ε (q.e x y)) (x y) :
    p.e x y = q.e x y := by
  have w : Tensor.lift p = Tensor.lift q := by
    refine lift_unique ?_
    refine Tensor.induction _ _ _ ?_ h ?_
    · rw [map_zero, map_zero (show tensor X Y ⟶ diskSum V from Tensor.lift q)]
    · intro _ _ hx hy; simp only [map_add, hx, hy]
  exact Chains.app_eq ((product _ _).e x y) w

lemma fill {k : Degree} {b : diskSum V} (hb : b ∈ (diskSum V).G (k + step))
    (bd : (diskSum V).d b = 0) (v : V) :
    ∃ z : diskSum V, z ∈ (diskSum V).G k ∧ (diskSum V).d z = b ∧ ε z = v := by
  refine ⟨inPair k (v, ε b), mem_pair .., ?_, ε_pair ..⟩
  apply ext ((diskSum V).cx.d_mem (mem_pair ..)) hb
  · rw [d_pair, ε_pair]
  · rw [bd, (diskSum V).dd]

variable {I : Type} (R : I → Type)
variable [∀ i, AddCommGroup (R i)] [∀ i, Module ℂ (R i)]

abbrev maps (a b : I) := diskSum (R a →ₗ[ℂ] R b)

def compBase (a b c : I) :
    maps R b c →ₗ[ℂ] maps R a b →ₗ[ℂ] (R a →ₗ[ℂ] R c) :=
  ((((LinearMap.llcomp ℂ (R a) (R b) (R c)).comp ε).flip.comp ε)).flip

def comp (a b c : I) : Pairing (maps R b c) (maps R a b) (maps R a c) :=
  (product _ _).post (lift (Tensor.linear (compBase R a b c)))

lemma ε_comp {a b c} (x : maps R b c) (y : maps R a b) :
    ε ((comp R a b c).e x y) = (ε x).comp (ε y) :=
  ε_lift _ ((product _ _).e x y)

lemma assoc {a b c d}
    (x : maps R c d) (y : maps R b c) (z : maps R a b) :
    (comp R a b d).e ((comp R b c d).e x y) z =
      (comp R a c d).e x ((comp R a b c).e y z) := by
  refine pair_ext ((comp R b c d).compose (comp R a b d))
    ((comp R a c d).arg₂ (Tensor.lift (comp R a b c)))
    ?_ x ((product _ _).e y z)
  intro u
  refine Tensor.induction _ _ _ ?_ ?_ ?_
  · simp only [map_zero]
  · intro v w
    rw [Pairing.compose_prod, Pairing.e_arg₂, Tensor.lift_prod, ε_comp, ε_comp, ε_comp, ε_comp]
    rfl
  · intro _ _ hv hw
    simp only [map_add, hv, hw]

def one (a : I) : maps R a a := inPair 0 (LinearMap.id, 0)

lemma one_mem (a) : one R a ∈ (maps R a a).G 0 := mem_pair ..

lemma one_d (a) : (maps R a a).d (one R a) = 0 :=
  (d_pair _ _).trans (map_zero _)

lemma ε_one (a) : ε (one R a) = LinearMap.id := ε_pair ..

abbrev dg : DG.DGCat where
  Obj := I
  homComplex := maps R
  comp := comp R
  assoc' x y z := (assoc R x y z).symm
  units := {
    u := one R
    d := one_d R
    deg := one_mem R
    before := by
      intro a b x
      change (comp R a a b).e x (one R a) = x
      induction x using (maps R a b).cx.toGrading.induction with
      | H k x hx =>
        refine ext (by simpa only [add_zero] using
          (comp R a a b).deg hx (one_mem R a)) hx ?_ ?_
        · rw [ε_comp, ε_one]; rfl
        · rw [Pairing.deriv, one_d, map_zero, add_zero, ε_comp, ε_one]; rfl
      | A _ _ hx hy => rw [map_add, LinearMap.add_apply,hx,hy]
    after := by
      intro a b x
      change (comp R a b b).e (one R b) x = x
      induction x using (maps R a b).cx.toGrading.induction with
      | H k x hx =>
        refine ext (by simpa only [zero_add] using
          (comp R a b b).deg (one_mem R b) hx) hx ?_ ?_
        · rw [ε_comp, ε_one]; rfl
        · rw [Pairing.diff _ (one_mem R b), one_d, map_zero, LinearMap.zero_apply,
            zero_add, sign_zero, one_smul, ε_comp, ε_one]
          rfl
      | A _ _ hx hy => rw [map_add,hx,hy]
  }

variable {A : DG.DGCat} (color : A.Obj → I)
  (act : ∀ a b, A.homComplex a b →ₗ[ℂ] R (color a) →ₗ[ℂ] R (color b))
  (mul : ∀ a b c x y, act a c ((A.comp a b c).e x y) =
    (act b c x).comp (act a b y))
  (unit : ∀ a, act a a (A.unit a) = LinearMap.id)

include mul unit

abbrev classify : A ⟶ dg R where
  obj := color
  map a b := lift (act a b)
  map_comp := by
    intro a b c x y
    refine pair_ext ((A.comp a b c).post (lift (act a c)))
      (((comp R _ _ _).arg₁ (lift (act b c))).arg₂ (lift (act a b)))
      ?_ x y
    intro u v
    change ε (lift (act a c) ((A.comp a b c).e u v)) =
      ε ((comp R _ _ _).e (lift (act b c) u) (lift (act a b) v))
    rw [ε_lift, ε_comp, ε_lift, ε_lift, mul]
  map_unit := by
    intro a
    refine ext ((lift (act a a)).preservesDegree A.unit_deg) (one_mem R _) ?_ ?_
    · exact (ε_lift ..).trans ((unit a).trans (ε_one R _).symm)
    · erw [← (lift (act a a)).comm (A.unit a), A.unit_closed,
        LinearMap.map_zero, one_d]

end CofreeDG

end

/-! ## Word recursion on dg cell attachments -/

noncomputable section

namespace AttachingCells

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

set_option backward.isDefEq.respectTransparency false

variable {A : DG.DGCat} (C : AttachingCells A)

abbrev includeHom {a b : A.Obj} : A.homComplex a b →ₗ[ℂ] C.attach.homComplex a b :=
  (C.ι.map a b).map

/-- A longer word. -/
def cons {a b : A.Obj} (i : C.I) :
    A.homComplex (C.tgt i) b →ₗ[ℂ] C.attach.homComplex a (C.src i) →ₗ[ℂ] C.attach.homComplex a b :=
  (((C.attach.comp a (C.tgt i) b).e.comp C.includeHom).flip.comp
    ((C.attach.comp a (C.src i) (C.tgt i)).e (C.gen i))).flip

lemma cons_apply {a b : A.Obj} (i : C.I) (y : A.homComplex (C.tgt i) b)
    (w : C.attach.homComplex a (C.src i)) :
    C.cons i y w = (C.attach.comp _ _ _).e (C.includeHom y)
      ((C.attach.comp _ _ _).e (C.gen i) w) := rfl

lemma includeHom_comp {a b c : A.Obj} (x : A.homComplex b c) (y : A.homComplex a b) :
    C.includeHom ((A.comp a b c).e x y) =
      (C.attach.comp a b c).e (C.includeHom x) (C.includeHom y) := C.ι.map_comp ..

variable (R : A.Obj → Type)
variable [∀ a, AddCommGroup (R a)] [∀ a, Module ℂ (R a)]

lemma extendAction (act : ∀ a b, A.homComplex a b →ₗ[ℂ] R a →ₗ[ℂ] R b)
    (mul : ∀ a b c x y, act a c ((A.comp a b c).e x y) =
      (act b c x).comp (act a b y))
    (unit : ∀ a, act a a (A.unit a) = LinearMap.id)
    (θ : ∀ i, R (C.src i) →ₗ[ℂ] R (C.tgt i)) :
    ∃ p : ∀ a b, C.attach.homComplex a b →ₗ[ℂ] R a →ₗ[ℂ] R b,
      (∀ a b y, p a b (C.includeHom y) = act a b y) ∧
      (∀ a b i y w v, p a b (C.cons i y w) v =
        act (C.tgt i) b y (θ i (p a (C.src i) w v))) := by
  let f := CofreeDG.classify R id act mul unit
  choose z mz dz ez using fun i =>
    CofreeDG.fill ((f.map _ _).preservesDegree (C.attachingCycle_gr i))
      (by erw [← (f.map _ _).comm (C.attachingCycle i), C.attachingCycle_closed, map_zero]) (θ i)
  let g := C.lift f z mz dz
  have bot (a b y) :
      CofreeDG.ε (g.map a b (C.includeHom y)) = act a b y := by
    erw [C.lift_map f z mz dz a b y]
    exact CofreeDG.ε_lift ..
  refine ⟨fun a b => CofreeDG.ε.comp (g.map a b).map, bot, ?_⟩
  intro a b i y w v
  change CofreeDG.ε (g.map a b (C.cons i y w)) v = _

  have map (r s t x y) :
      CofreeDG.ε (g.map r t ((C.attach.comp r s t).e x y)) =
      (CofreeDG.ε (g.map s t x)).comp (CofreeDG.ε (g.map r s y)) := by
    rw [g.map_comp]
    exact CofreeDG.ε_comp ..
  rw [cons_apply, map, map, bot, show g.map _ _ (C.gen i) = z i from C.lift_gen .., ez]
  rfl

namespace CoinducedAction

abbrev State (a : A.Obj) := ∀ b, A.homComplex a b →ₗ[ℂ] R b

def precomp (a b : A.Obj) :
    A.homComplex a b →ₗ[ℂ] State R a →ₗ[ℂ] State R b where
  toFun x := {
    toFun := fun v c => (v c).comp ((A.comp a b c).e.flip x)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  map_add' := by
    intro x y
    ext v c z
    change v c ((A.comp a b c).e z (x + y)) = _
    rw [map_add, map_add]; rfl
  map_smul' := by
    intro k x
    ext v c z
    change v c ((A.comp a b c).e z (k • x)) = _
    rw [map_smul, map_smul]; rfl

lemma mul (a b c x y) :
    precomp R a c ((A.comp a b c).e x y) =
      (precomp R b c x).comp (precomp R a b y) := by
  ext v d z
  exact congrArg (v d) (A.assoc' z x y)

lemma unit (a) : precomp R a a (A.unit a) = LinearMap.id := by
  ext v b y
  exact congrArg (v b) (A.id_comp y)

def evalUnit (a) : State R a →ₗ[ℂ] R a where
  toFun v := v a (A.unit a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma evalUnit_precomp (a b x v) :
    evalUnit R b (precomp R a b x v) = v b x :=
  congrArg (v b) (A.comp_id x)

end CoinducedAction

open CoinducedAction

/-- Linear recursion. -/
lemma word_rec (a : A.Obj)
    (f : ∀ b, A.homComplex a b →ₗ[ℂ] R b)
    (g : ∀ b i, A.homComplex (C.tgt i) b →ₗ[ℂ] R (C.src i) →ₗ[ℂ] R b) :
    ∃ p : ∀ b, C.attach.homComplex a b →ₗ[ℂ] R b,
      (∀ b y, p b (C.includeHom y) = f b y) ∧
      (∀ b i y w, p b (C.cons i y w) = g b i y (p _ w)) := by
  let θ (i : C.I) : State R (C.src i) →ₗ[ℂ] State R (C.tgt i) :=
    LinearMap.pi fun b => (g b i).flip.comp (evalUnit R _)
  obtain ⟨q, qf, qg⟩ :=
    C.extendAction (State R) (precomp R) (mul R) (unit R) θ
  refine ⟨fun b => (evalUnit R b).comp ((q a b).flip f), ?_, ?_⟩
  · intro b y
    change evalUnit R b (q a b (C.includeHom y) f) = _
    rw [qf, evalUnit_precomp]
  · intro b i y w
    change evalUnit R b (q a b (C.cons i y w) f) = _
    rw [qg, evalUnit_precomp]
    rfl

end AttachingCells

end

end OAI.CategoryTheory.DG
