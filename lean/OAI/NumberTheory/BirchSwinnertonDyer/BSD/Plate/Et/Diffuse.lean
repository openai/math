module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGProducts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Eval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Cohomology
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
DG ultraproduct
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter

namespace BSD.Plate.Et

variable {I : Type}

/-- A concrete model of the ultraproduct: DG complex, with evaluation
operations respecting structure along the ultrafilter. -/
structure Device (F : Ultrafilter I) (A : I → DG) where
  obj : DG
  ev : obj → ∀ i, A i
  add x y : ∀ᶠ i in F, ev (x+y) i = ev x i + ev y i
  d x : ∀ᶠ i in F, ev (obj.d x) i = (A i).d (ev x i)
  part n x : ∀ᶠ i in F, ev (obj.part n x) i = (A i).part n (ev x i)
  ext {x y} : (∀ᶠ i in F, ev x i = ev y i) → x = y

structure Diffuse (F : Ultrafilter I) (A : I → DG) extends Device F A where
  lift {n} {x : ∀ i, A i} : (∀ᶠ i in F, (A i).Deg n (x i)) → ∃ y, ∀ᶠ i in F, ev y i = x i

variable {F : Ultrafilter I} {A B : I → DG}

namespace Device
variable (D : Device F A)

lemma zero : ∀ᶠ i in F, D.ev 0 i = 0 := by
  filter_upwards [D.add 0 0] with i h
  simpa using h

lemma neg (x) : ∀ᶠ i in F, D.ev (-x) i = -D.ev x i := by
  filter_upwards [D.zero, D.add (-x) x] with i h e
  rw [neg_add_cancel,h] at e
  exact eq_neg_of_add_eq_zero_left e.symm

lemma sub (x y) : ∀ᶠ i in F, D.ev (x-y) i = D.ev x i - D.ev y i := by
  filter_upwards [D.neg y,D.add x (-y)] with i h e
  rw [sub_eq_add_neg, e, h, sub_eq_add_neg]

lemma tw (n x) : ∀ᶠ i in F, D.ev (Plate.tw n x) i = Plate.tw n (D.ev x i) := by
  filter_upwards [D.neg x] with i h
  unfold Plate.tw
  split
  · rfl
  · exact h

lemma deg {n x} (h : D.obj.Deg n x) : ∀ᶠ i in F, (A i).Deg n (D.ev x i) := by
  filter_upwards [D.part n x] with i hi
  rw [h.eq] at hi
  exact hi.symm

lemma cycle {x} (h : D.obj.Cycle x) : ∀ᶠ i in F, (A i).Cycle (D.ev x i) := by
  filter_upwards [D.d x,D.zero] with i e z
  rw [DG.cycle_iff,← e,h.eq,z]


lemma boundary {x} (h : D.obj.Boundary x) : ∀ᶠ i in F, (A i).Boundary (D.ev x i) := by
  obtain ⟨y,rfl⟩ := h
  filter_upwards [D.d y] with i e
  rw [e]
  exact DG.boundary_d ..

lemma boundary_sub {x y} (h : D.obj.Boundary (x-y)) :
    ∀ᶠ i in F, (A i).Boundary (D.ev x i - D.ev y i) := by
  filter_upwards [D.boundary h,D.sub x y] with i b e
  rwa [← e]

lemma ge {n} (h : ∀ i, (A i).GE n) : D.obj.GE n := by
  intro k hk x hx
  apply D.ext
  filter_upwards [D.deg hx,D.zero] with i d z
  rw [z]
  exact h i hk d

@[instance_reducible]
def constant (F : Ultrafilter I) (A : DG) : Device F (fun _ => A) where
  obj := A
  ev x _ := x
  add _ _ := .of_forall fun _ => rfl
  d _ := .of_forall fun _ => rfl
  part _ _ := .of_forall fun _ => rfl
  ext h := h.exists.choose_spec

end Device

namespace Diffuse
variable (D : Diffuse F A)


lemma lift_pred {n} (P : ∀ i, A i → Prop)
    (h : ∀ᶠ i in F, ∃ y, (A i).Deg n y ∧ P i y) :
    ∃ x, ∀ᶠ i in F, P i (D.ev x i) := by
  classical
  let f (i) := if hi : ∃ y, (A i).Deg n y ∧ P i y then hi.choose else 0
  have hf : ∀ᶠ i in F, (A i).Deg n (f i) ∧ P i (f i) := by
    filter_upwards [h] with i hi
    unfold f; rw [_root_.dite_eq_left hi]
    exact hi.choose_spec
  obtain ⟨x,hx⟩ := D.lift (hf.mono fun _ hi => hi.1)
  use x
  filter_upwards [hx,hf] with i e hi
  rw [e]
  exact hi.2

lemma detect {x} (h : ∀ᶠ i in F, (A i).Boundary (D.ev x i)) : D.obj.Boundary x := by
  refine DG.of_parts _ (DG.boundary_zero _) (fun _ _ => DG.Boundary.add) ?_
  intro n
  have hy : ∀ᶠ i in F, ∃ y, (A i).Deg (n-1) y ∧ (A i).d y = D.ev (D.obj.part n x) i := by
    filter_upwards [D.part n x,h] with i e b
    rw [e]
    exact (b.part n).lift_deg (DG.deg_part ..)
  obtain ⟨y,hy⟩ := D.lift_pred _ hy
  use y
  apply D.ext
  filter_upwards [D.d y,hy] with i e k using e.trans k


section
variable (S : Device F B) (f : ∀ i, (B i).Hom (A i))

lemma exists_map : ∃ g : S.obj.Hom D.obj,
    ∀ x, ∀ᶠ i in F, D.ev (g x) i = f i (S.ev x i) := by
  have hg (x) : ∃ y, ∀ᶠ i in F, D.ev y i = f i (S.ev x i) := by
    induction x using DG.induction with
    | deg n x dx =>
      apply D.lift (n := n)
      filter_upwards [S.deg dx] with i d using (f i).deg₀ d
    | add x y hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      use a+b
      filter_upwards [D.add a b,S.add x y,ha,hb] with i e e' ha hb
      rw [e,e',ha,hb,map_add]
  choose g hg using hg
  let h : S.obj →+ D.obj :=
    { toFun := g
      map_zero' := by
        apply D.ext
        filter_upwards [hg 0,S.zero,D.zero] with i e z z'
        rw [e,z,z',map_zero]
      map_add' x y := by
        apply D.ext
        filter_upwards [hg (x+y),hg x,hg y,S.add x y,D.add (g x) (g y)] with i e a b c d
        rw [e,d,c,a,b,map_add] }
  have hg : ∀ x, ∀ᶠ i in F, D.ev (h x) i = f i (S.ev x i) := hg
  refine ⟨.mkZero h (.of_part ?_) ?_, hg⟩
  · intro n x
    apply D.ext
    filter_upwards [hg x,hg (S.obj.part n x),D.part n (h x),S.part n x] with i a b c d
    rw [c,b,a,d,(f i).part_apply₀]
  · intro x
    apply D.ext
    filter_upwards [hg x,hg (S.obj.d x),D.d (h x),S.d x] with i a b c d
    rw [c,b,a,d,(f i).d_apply₀]

def map : S.obj.Hom D.obj := (D.exists_map S f).choose

lemma ev_map (x) : ∀ᶠ i in F, D.ev (D.map S f x) i = f i (S.ev x i) :=
  (D.exists_map S f).choose_spec x

end

section
variable {K : DG} (f : ∀ i, K.Hom (A i))

/-- Assemble maps from a fixed complex. -/
def assemble : K.Hom D.obj := D.map (.constant _ _) f

lemma ev_assemble (x) : ∀ᶠ i in F, D.ev (D.assemble f x) i = f i x :=
  D.ev_map (.constant _ _) f x


lemma qi_assemble [Finite K.H] (h : ∀ᶠ i in F, (f i).QI) : (D.assemble f).QI := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨x,hx,rfl⟩ := DG.exists_cl _ a
    rw [DG.Hom.H_cl,DG.cl_eq_zero] at ha
    obtain ⟨i,hi,b,e⟩ := (h.and ((D.boundary ha).and (D.ev_assemble f x))).exists
    apply hi.injective
    rw [map_zero, DG.Hom.H_cl, DG.cl_eq_zero, ← e]
    exact b
  · intro a
    obtain ⟨x,hx,rfl⟩ := DG.exists_cl _ a
    let P (y) (i) := ∃ c, (f i).H y = (A i).cl (D.ev x i) c
    have : ∀ᶠ i in F, ∃ y, P y i := by
      filter_upwards [h,D.cycle hx] with i hi c
      obtain ⟨y,e⟩ := hi.surjective ((A i).cl _ c)
      exact ⟨y,c,e⟩
    obtain ⟨y,hy⟩ := Ultrafilter.eventually_exists_iff.mp this
    use y
    obtain ⟨z,hz,rfl⟩ := DG.exists_cl _ y
    rw [DG.Hom.H_cl, DG.cl_eq]
    apply D.detect
    filter_upwards [hy,D.sub _ x,D.ev_assemble f z] with i hi e k
    rw [e,k]
    obtain ⟨c,hc⟩ := hi
    rwa [DG.Hom.H_cl,DG.cl_eq] at hc

end
end Diffuse


universe v u
variable {C : Type u} [Category.{v} C]

structure Haze (F : Ultrafilter I) (U : I → Theory C) where
  atObj (X) : Diffuse F (fun i => (U i).obj X)

namespace Haze

variable {U : I → Theory C} (H : Haze F U) {X Y Z : C}

def pull (f : X ⟶ Y) : (H.atObj Y).obj.Hom (H.atObj X).obj :=
  (H.atObj X).map (H.atObj Y).toDevice fun i => (U i).pull f

lemma ev_pull (f : X ⟶ Y) (x) : ∀ᶠ i in F,
    (H.atObj X).ev (H.pull f x) i = (U i).pull f ((H.atObj Y).ev x i) :=
  (H.atObj X).ev_map _ _ _

@[instance_reducible]
def theory : Theory C where
  obj X := (H.atObj X).obj
  pull f := H.pull f
  pull_id X x := by
    apply (H.atObj X).ext
    filter_upwards [H.ev_pull (𝟙 X) x] with i e
    rw [e, Theory.pull_id]
  pull_comp {X Y Z} f g x := by
    apply (H.atObj X).ext
    filter_upwards [H.ev_pull (f ≫ g) x,H.ev_pull f (H.pull g x),H.ev_pull g x] with i a b c
    rw [a,b,c,Theory.pull_comp]


variable {T : Theory C}

structure Eventual (F : Ultrafilter I) (T : Theory C) (U : I → Theory C) where
  app (i : I) (X : C) : (T.obj X).Hom ((U i).obj X)
  natural {X Y : C} (f : X ⟶ Y) : ∀ᶠ i in F, ∀ x, app i X (T.pull f x) = (U i).pull f (app i Y x)

@[instance_reducible]
def assemble (u : Eventual F T U) : T.Hom H.theory where
  app X := (H.atObj X).assemble fun i => u.app i X
  natural {X Y} f x := by
    let a := fun (X) => (H.atObj X).assemble fun i => u.app i X
    change a X (T.pull f x) = H.pull f (a Y x)
    have ha X (x) : ∀ᶠ i in F, (H.atObj X).ev (a X x) i = u.app i X x :=
      (H.atObj X).ev_assemble _ _
    apply (H.atObj X).ext
    filter_upwards [ha X (T.pull f x),H.ev_pull f (a Y x),ha Y x,u.natural f] with i b c d e
    rw [b,c,d,e x]

lemma ev_assemble (u : Eventual F T U) (X) (x) :
    ∀ᶠ i in F, (H.atObj X).ev ((H.assemble u).app X x) i = u.app i X x :=
  (H.atObj X).ev_assemble _ _

lemma qi_assemble (u : Eventual F T U) (X) [Finite (T.obj X).H]
    (h : ∀ᶠ i in F, (u.app i X).QI) :
    ((H.assemble u).app X).QI :=
  (H.atObj X).qi_assemble _ h

end Haze

instance : Nonempty (Diffuse F A) := by
  let s : (DG.prodAll A).Sub :=
    { carrier := {x | ∀ᶠ i in F, x i = 0}
      zero_mem' := Filter.Eventually.of_forall fun _ => rfl
      add_mem' := by
        intro x y hx hy
        change ∀ᶠ i in F, x i + y i = 0
        filter_upwards [hx,hy] with i a b
        rw [a,b,zero_add]
      neg_mem' := by
        intro x hx
        change ∀ᶠ i in F, -x i = 0
        filter_upwards [hx] with i a
        rw [a,neg_zero]
      d_mem' := by
        intro x hx
        change ∀ᶠ i in F, (A i).d (x i) = 0
        filter_upwards [hx] with i a
        rw [a,map_zero]
      part_mem' := by
        intro x hx n
        change ∀ᶠ i in F, (A i).part n (x i) = 0
        filter_upwards [hx] with i a
        rw [a,map_zero] }

  have e (x y) : s.mkQ x = s.mkQ y ↔ ∀ᶠ i in F, x i = y i := by
    rw [s.mkQ_eq]
    change (∀ᶠ i in F, x i - y i = 0) ↔ _
    simp only [sub_eq_zero]
  choose r hr using s.surjective_mkQ
  have e' (x y) : x = s.mkQ y ↔ ∀ᶠ i in F, r x i = y i := by rw [← e,hr]
  refine ⟨{
    obj := s.Quot
    ev x i := r x i
    add x y := (e' _ (r x + r y)).mp (by rw [map_add,hr,hr])
    d x := (e' _ ((DG.prodAll A).d (r x))).mp (by rw [← s.mkQ.d_apply₀,hr])
    part n x := (e' _ ((DG.prodAll A).part n (r x))).mp (by rw [← s.mkQ.part_apply₀,hr])
    ext h := ((e' _ _).mpr h).trans (hr _)
    lift {n x} hx := ?_ }⟩
  let z := DG.prodAll.mk _ (DG.joint_part n x)
  use s.mkQ z
  filter_upwards [(e' _ z).mp rfl,hx] with i k d using k.trans d.eq

instance (U : I → Theory C) : Nonempty (Haze F U) :=
  ⟨⟨fun _ => Classical.ofNonempty⟩⟩


lemma Device.word {J : Type*} (D : Device F A) (w : Word J) (x : J → D.obj)
    (y : ∀ i, J → A i)
    (h : ∀ j, ∀ᶠ i in F, D.ev (x j) i = y i j) :
    ∀ᶠ i in F, D.ev (w.run x) i = w.run (y i) := by
  induction w using Word.induction_on with
  | single j => exact h j
  | zero => exact D.zero
  | add u v ih kh =>
    filter_upwards [ih,kh,D.add (u.run x) (v.run x)] with i a b c
    rw [Word.run_add,Word.run_add,c,a,b]
  | neg u ih =>
    filter_upwards [ih,D.neg (u.run x)] with i a b
    rw [Word.run_neg,Word.run_neg,b,a]

namespace Haze
variable {U : I → Theory C} (H : Haze F U) (D : Dia C)

def rep (x : D.eval H.theory) (i : I) : D.eval (U i) :=
  D.pack (U i) (fun j => (H.atObj (D.X j)).ev (D.get _ x j) i)

lemma get_rep (x i j) :
    D.get _ (H.rep D x i) j = (H.atObj (D.X j)).ev (D.get _ x j) i :=
  congrFun (D.get_pack _ _) j


lemma ev_d (x : D.eval H.theory) (j) : ∀ᶠ i in F,
    (H.atObj (D.X j)).ev (D.get _ ((D.eval _).d x) j) i =
    D.get _ ((D.eval _).d (H.rep D x i)) j := by
  simp only [Dia.get_d, get_rep]
  let S := H.atObj (D.X j)
  let a := D.get _ x j
  let b := S.obj.d a
  let t := tw (D.deg j) b
  let v (p : Σ k, D.X j ⟶ D.X k) := H.theory.pull p.2 (D.get _ x p.1)
  let y (i) (p : Σ k, D.X j ⟶ D.X k) :=
    (U i).pull p.2 ((H.atObj (D.X p.1)).ev (D.get _ x p.1) i)
  have w := S.word (D.δ j) v y (fun p => H.ev_pull p.2 (D.get _ x p.1))
  filter_upwards [S.add t ((D.δ j).run v), S.tw (D.deg j) b, S.d a, w] with i e h k l
  exact e.trans (congrArg₂ _ (h.trans (congrArg _ k)) l)


variable {T : Theory C}

/-- Vertexwise application to an element; not necessarily a chain map. -/
def Eventual.act (u : Eventual F T U) (x : D.eval T) (i) : D.eval (U i) :=
  D.pack _ (fun j => u.app i (D.X j) (D.get _ x j))

lemma Eventual.get_act (u : Eventual F T U) (x i j) :
    D.get _ (u.act D x i) j = u.app i _ (D.get _ x j) :=
  congrFun (D.get_pack _ _) j

lemma descend (u v : Eventual F T U) {x : D.eval T} (hx : (D.eval T).Cycle x)
    (h : ((H.assemble u).eval D).H (DG.cl _ x hx) =
         ((H.assemble v).eval D).H (DG.cl _ x hx)) :
    ∀ᶠ i in F, (D.eval (U i)).Boundary (u.act D x i - v.act D x i) := by
  rw [DG.Hom.H_cl,DG.Hom.H_cl,DG.cl_eq] at h
  obtain ⟨b,hb⟩ := h
  suffices ∀ᶠ i in F, ∀ j,
      D.get _ ((D.eval _).d (H.rep D b i)) j =
      D.get _ (u.act D x i - v.act D x i) j by
    filter_upwards [this] with i hi using ⟨_, Dia.eval_ext hi⟩
  rw [eventually_all]
  intro j
  have hs := (H.atObj (D.X j)).sub
    ((H.assemble u).app _ (D.get _ x j)) ((H.assemble v).app _ (D.get _ x j))
  filter_upwards [H.ev_d D b j, hs,
    H.ev_assemble u _ (D.get _ x j), H.ev_assemble v _ (D.get _ x j)] with i e k a b
  rw [← e,hb,map_sub,map_sub,Pi.sub_apply,Pi.sub_apply, Theory.Hom.get_eval₀,
    Theory.Hom.get_eval₀, k, a, b, Eventual.get_act, Eventual.get_act]

end Haze
end BSD.Plate.Et

end OAI.NumberTheory.BirchSwinnertonDyer
