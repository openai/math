module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvalObj

/-!
# Functoriality of total evaluation

`Dia.Hom.eval`, `Theory.Hom.eval`, including degrees. We also provide the more
basic matrix pull operation, with a formula for its commutator with differential.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']
variable {D E K L : Dia C} {k l m n : ℤ}
  {T U V W : Theory C}
  {R S : Type} [CommRing R] [CommRing S]

namespace Dia

lemma δ_deg' (D : Dia C) : D.δ.Deg D.deg D.deg 1 := D.δ_deg

section Pull

variable (D E K T)

/-- Evaluation of an arbitrary formal matrix as pullback between totals. -/
@[instance_reducible] def pull (a : DMat D.X E.X) : E.eval T →+ D.eval T where
  toFun x := D.pack T ((D.runner E T a).act (E.get T x))
  map_zero' := by
    change D.pack T (a.act T (E.get T 0)) = 0
    simp
  map_add' x y := by
    change D.pack T (a.act T (E.get T (x+y))) =
      D.pack T (a.act T (E.get T x)) + D.pack T (a.act T (E.get T y))
    simp

lemma get_pull' (a : DMat D.X E.X) (x) :
    D.get T (D.pull E T a x) = a.act T (E.get T x) :=
  D.get_pack T _

lemma get_pull (a : DMat D.X E.X) (x) (i) :
    D.get T (D.pull E T a x) i =
      (a i).run fun b => T.pull b.2 (E.get T x b.1) :=
  congrFun (D.get_pull' E T a x) i

lemma pull_seq (a : DMat D.X E.X) (b : DMat E.X K.X) (x) :
    D.pull K T (a ≫ₘ b) x = D.pull E T a (E.pull K T b x) :=
  D.get_injective T (by rw [get_pull', get_pull', get_pull', DMat.act_seq])

@[simp] lemma pull_id (x) : D.pull D T (DMat.id D.X) x = x :=
  D.get_injective T (by rw [get_pull', DMat.act_id])

@[simp] lemma pull_zero (z) :
    D.pull E T (0 : DMat D.X E.X) z = 0 :=
  D.get_injective T (by simp [get_pull'])

@[simp] lemma pull_add (x y : DMat D.X E.X) (z) :
    D.pull E T (x + y) z = D.pull E T x z + D.pull E T y z :=
  D.get_injective T (by simp [get_pull'])

@[simp] lemma pull_neg (x : DMat D.X E.X) (z) :
    D.pull E T (-x) z = -D.pull E T x z :=
  D.get_injective T (by simp [get_pull'])

@[simp] lemma pull_sub (x y : DMat D.X E.X) (z) :
    D.pull E T (x - y) z = D.pull E T x z - D.pull E T y z :=
  D.get_injective T (by simp [get_pull'])

@[simp] lemma pull_nsmul (n : ℕ) (x : DMat D.X E.X) (z) :
    D.pull E T (n • x) z = n • D.pull E T x z :=
  D.get_injective T (by simp [get_pull'])

@[simp] lemma pull_zsmul (n : ℤ) (x : DMat D.X E.X) (z) :
    D.pull E T (n • x) z = n • D.pull E T x z :=
  D.get_injective T (by simp [get_pull'])

lemma pull_sign (k : ℤ) (a : DMat D.X E.X) (z) :
    D.pull E T (sg k • a) z = tw k (D.pull E T a z) := by
  rw [pull_zsmul, sg_smul_eq_tw]

lemma pull_smul [∀ X, Module R (T.obj X)] [T.Linear R] (a : DMat D.X E.X) (r : R) (x) :
    D.pull E T a (r • x) = r • D.pull E T a x :=
  D.get_injective T (by simp [get_pull', DMat.act_smul])

lemma ofDeg_pull {a : DMat D.X E.X} (ha : a.Deg D.deg E.deg k) :
    DG.OfDeg (E.eval T) (D.eval T) k (D.pull E T a) :=
  .of_part (fun _ _ => D.get_injective T (by simp [get_part', get_pull', ha.part_act]))

lemma d_pull {a : DMat D.X E.X} (ha : a.Deg D.deg E.deg k) (x) :
    (D.eval T).d (D.pull E T a x) =
    tw k (D.pull E T a ((E.eval T).d x)) +
      D.pull E T (D.δ ≫ₘ a - sg k • a ≫ₘ E.δ) x := by
  apply D.get_injective T
  simp only [get_d', Columns.diff_eq, map_add, map_tw, get_pull', DMat.act_sub,
    DMat.act_sign, DMat.act_seq, ha.vertical_act, tw_add]
  rw [add_assoc, add_sub_cancel]

lemma pull_map (a : DMat D.X E.X) (F : C ⥤ C') (T : Theory C') :
    (D.map F).pull (E.map F) T (a.map F) = D.pull E (T.pre F) a := rfl

end Pull

namespace Hom

/-- Evaluate a diagram morphism giving a pullback of total complexes. -/
@[instance_reducible] def eval (f : D.Hom E k) (T : Theory C) :
    (E.eval T).Hom (D.eval T) k where
  toAddMonoidHom := D.pull E T f.mat
  map_deg := D.ofDeg_pull E T f.deg
  d_map x := by rw [D.d_pull E T f.deg, f.closed, sub_self, pull_zero, add_zero]

lemma eval_apply (f : D.Hom E k) (T : Theory C) (x) :
    f.eval T x = D.pull E T f.mat x := rfl

lemma get_eval (f : D.Hom E k) (T : Theory C) (x) (i) :
    D.get T (f.eval T x) i =
      (f.mat i).run fun b => T.pull b.2 (E.get T x b.1) :=
  D.get_pull E T f.mat x i

lemma eval_linear (f : D.Hom E k) (T : Theory C) (R : Type) [CommRing R]
    [∀ X, Module R (T.obj X)] [T.Linear R] : (f.eval T).Linear R :=
  D.pull_smul E T f.mat

@[simp] lemma eval_smul (f : D.Hom E k) [∀ X, Module R (T.obj X)] [T.Linear R] (r : R) (x) :
    f.eval T (r • x) = r • f.eval T x :=
  D.pull_smul E T f.mat r x

@[simp] lemma eval_id (D : Dia C) (T : Theory C) :
    D.id.eval T = (D.eval T).id :=
  DG.Hom.ext (D.pull_id T)

@[simp] lemma eval_seq (f : D.Hom E k) (g : E.Hom K l) (T : Theory C) :
    (f.seq g).eval T = ((f.eval T).compose (g.eval T)).cast (add_comm ..) :=
  DG.Hom.ext (D.pull_seq E K T f.mat g.mat)

@[simp] lemma eval_rez (f : D.Hom E k) (l) (h : k = l) (T : Theory C) :
    (f.rez l h).eval T = (f.eval T).cast h := rfl

@[simp] lemma eval_post (f : D.Hom E k) (g : E ⟶ᵈ K) (T : Theory C) :
    (f ≫ᵈ g).eval T = (f.eval T).composeRight (g.eval T) :=
  DG.Hom.ext (D.pull_seq E K T f.mat g.mat)

@[simp] lemma eval_pre (g : E.Hom K k) (f : D ⟶ᵈ E) (T : Theory C) :
    (g.pre f).eval T = (f.eval T).composeLeft (g.eval T) :=
  DG.Hom.ext (D.pull_seq E K T f.mat g.mat)

lemma eval_map (f : D.Hom E k) (F : C ⥤ C') (T : Theory C') :
    (f.map F).eval T = f.eval (T.pre F) := rfl

@[simp] lemma eval_zero (T : Theory C) :
    (0 : D.Hom E k).eval T = 0 :=
  DG.Hom.ext (by simp [eval_apply])

@[simp] lemma eval_add (x y : D.Hom E k) (T : Theory C) :
    (x + y).eval T = x.eval T + y.eval T :=
  DG.Hom.ext (by simp [eval_apply])

@[simp] lemma eval_neg (x : D.Hom E k) (T : Theory C) :
    (-x).eval T = -x.eval T :=
  DG.Hom.ext (by simp [eval_apply])

@[simp] lemma eval_sub (x y : D.Hom E k) (T : Theory C) :
    (x - y).eval T = x.eval T - y.eval T :=
  DG.Hom.ext (by simp [eval_apply])

@[simp] lemma eval_nsmul (n : ℕ) (x : D.Hom E k) (T : Theory C) :
    (n • x).eval T = n • x.eval T :=
  DG.Hom.ext (by simp [eval_apply])

@[simp] lemma eval_zsmul (n : ℤ) (x : D.Hom E k) (T : Theory C) :
    (n • x).eval T = n • x.eval T :=
  DG.Hom.ext (by simp [eval_apply])

lemma eval_sum {I : Type*} (s : Finset I) (f : I → D.Hom E k) (T : Theory C) :
    (∑ i ∈ s, f i).eval T = ∑ i ∈ s, (f i).eval T :=
  map_sum (AddMonoidHom.mk' (fun f : D.Hom E k => f.eval T) (fun _ _ => eval_add ..)) f s

end Hom

lemma eval_ofHom {X Y : C} (u : X ⟶ Y) (T : Theory C) :
    (ofHom u).eval T = T.pull u := rfl

namespace Iso

variable (e : D.Iso E) (T : Theory C)

@[simp] lemma eval_hom_inv (x) :
    e.hom.eval T (e.inv.eval T x) = x := by
  rw [← DG.Hom.composeRight_apply, ← Hom.eval_post, e.hom_inv]
  simp

@[simp] lemma eval_inv_hom (x) :
    e.inv.eval T (e.hom.eval T x) = x :=
  e.symm.eval_hom_inv T x

lemma eval_bijective : Function.Bijective (e.hom.eval T) :=
  ⟨Function.LeftInverse.injective (e.eval_inv_hom T),
    Function.RightInverse.surjective (e.eval_hom_inv T)⟩

end Iso
end Dia

open Dia

namespace Theory.Hom

variable (α : T.Hom U k)

/-- Apply the natural map on components, signed. -/
@[instance_reducible] def evalFn (D : Dia C) : D.eval T → D.eval U :=
  fun x => D.shape.mode.packTw _ k fun i => α.app (D.X i) (D.get T x i)

lemma get_evalFn (D : Dia C) (x) (i) :
    D.get U (α.evalFn D x) i = tw (k * D.deg i) (α.app (D.X i) (D.get T x i)) :=
  D.shape.mode.get_packTw ..

lemma evalFn_d (D : Dia C) (x) :
    (D.eval U).d (α.evalFn D x) = tw k (α.evalFn D ((D.eval T).d x)) := by
  refine eval_ext fun i => ?_
  rw [get_d, map_tw, tw_pi_apply, get_evalFn, get_evalFn, get_d, map_tw,
    DG.Hom.d_apply, map_add, map_tw, tw_add, tw_add]
  congr 1
  · rw [tw_comm (D.deg i), tw_comm (D.deg i), tw_comm (k * D.deg i)]
  · rw [Word.map_run, Word.tw_run, Word.tw_run]
    refine (D.δ_deg' i).congr fun b hb => ?_
    rw [get_evalFn, map_tw, α.natural, hb, mul_add, mul_one]
    rw [add_comm, tw_add_apply, tw_tw]

/-- Evaluate a theory morphism on a diagram. -/
@[instance_reducible] def eval (D : Dia C) : (D.eval T).Hom (D.eval U) k where
  toFun := α.evalFn D
  map_zero' := eval_ext fun _ => by simp [get_evalFn]
  map_add' _ _ := eval_ext fun _ => by simp [get_evalFn]
  map_deg := .of_part (fun n x => by
    change (D.eval U).part n (α.evalFn D x) = α.evalFn D _
    refine eval_ext fun i => ?_
    simp [get_evalFn, sub_right_comm])
  d_map := α.evalFn_d D

@[simp] lemma get_eval (D : Dia C) (x) (i) :
    D.get U (α.eval D x) i = tw (k * D.deg i) (α.app (D.X i) (D.get T x i)) :=
  α.get_evalFn ..

lemma get_eval₀ (α : T.Hom U) (D : Dia C) (x) (i) :
    D.get U (α.eval D x) i = α.app (D.X i) (D.get T x i) := by simp

lemma eval_apply₀ (α : T.Hom U) (D : Dia C) (x) :
    α.eval D x = D.pack U (fun i => α.app (D.X i) (D.get T x i)) := rfl

lemma eval_of (X : C) : α.eval (of X) = α.app X := rfl

lemma eval_pre (F : C' ⥤ C) (D : Dia C') :
    (α.pre F).eval D = α.eval (D.map F) := rfl

lemma eval_pull (D E : Dia C) {a : DMat D.X E.X} (ha : a.Deg D.deg E.deg l) (x) :
    α.eval D (D.pull E T a x) = tw (k*l) (D.pull E U a (α.eval E x)) := by
  refine eval_ext fun i => ?_
  rw [get_eval, get_pull, map_tw, tw_pi_apply, get_pull, Word.map_run,
    Word.tw_run, Word.tw_run]
  refine (ha i).congr fun b hb => ?_
  rw [get_eval, α.natural, map_tw, hb, mul_add, add_comm, tw_add_apply]

lemma eval_natural_tw (f : D.Hom E l) (x) :
    α.eval D (f.eval T x) = tw (k*l) (f.eval U (α.eval E x)) :=
  α.eval_pull D E f.deg x

lemma eval_natural (α : T.Hom U) (f : D.Hom E l) (x) :
    α.eval D (f.eval T x) = f.eval U (α.eval E x) := by
  simp [eval_natural_tw]

lemma eval_pull₀ (α : T.Hom U) (D E : Dia C) (a : DMat D.X E.X) (x) :
    α.eval D (D.pull E T a x) = D.pull E U a (α.eval E x) := by
  refine eval_ext fun i => ?_
  simp [get_pull, Word.map_run, α.natural]

lemma eval_congr (β : T.Hom U k) (D : Dia C)
    (h : ∀ i x, α.app (D.X i) x = β.app (D.X i) x) :
    α.eval D = β.eval D :=
  DG.Hom.ext fun _ => eval_ext fun _ => by simp [h]

@[simp] lemma eval_id (T : Theory C) (D : Dia C) : T.id.eval D = (D.eval T).id :=
  DG.Hom.ext fun _ => eval_ext fun _ => by simp

@[simp] lemma eval_cast (e : k = l) (D : Dia C) :
    (α.cast e).eval D = (α.eval D).cast e := by subst l; rfl

@[simp] lemma eval_compose (β : U.Hom V l) (α : T.Hom U k) (D : Dia C) :
    (β.compose α).eval D = (β.eval D).compose (α.eval D) :=
  DG.Hom.ext fun _ => eval_ext fun _ => by simp [add_mul, tw_add_apply, tw_comm]

@[simp] lemma eval_composeLeft (β : U.Hom V) (α : T.Hom U k) (D : Dia C) :
    (β.composeLeft α).eval D = (β.eval D).composeLeft (α.eval D) := by
  rw [composeLeft, eval_cast, eval_compose]
  rfl

@[simp] lemma eval_composeRight (β : U.Hom V k) (α : T.Hom U) (D : Dia C) :
    (β.composeRight α).eval D = (β.eval D).composeRight (α.eval D) := by
  rw [composeRight, eval_cast, eval_compose]
  rfl

@[simp] lemma eval_comp (β : U.Hom V) (α : T.Hom U) (D : Dia C) :
    (β.comp α).eval D = (β.eval D).comp (α.eval D) :=
  eval_compose ..

lemma eval_semilinear_of [∀ X, Module R (T.obj X)] [∀ X, Module S (U.obj X)]
    (D : Dia C) {σ : R →+* S} (h : ∀ i, (α.app (D.X i)).Semilinear σ) :
    (α.eval D).Semilinear σ :=
  fun _ _ => eval_ext fun i => by simp [smul_tw, (h i).map_smul]

lemma Semilinear.eval [∀ X, Module R (T.obj X)] [∀ X, Module S (U.obj X)]
    {α : T.Hom U k} {σ : R →+* S} (h : α.Semilinear σ) (D : Dia C) :
    (α.eval D).Semilinear σ :=
  α.eval_semilinear_of D (fun _ => h _)

lemma Linear.eval [∀ X, Module R (T.obj X)] [∀ X, Module R (U.obj X)]
    {α : T.Hom U k} (h : α.Linear R) (D : Dia C) :
    (α.eval D).Linear R :=
  Semilinear.eval h D

lemma eval_injective (D : Dia C) (h : ∀ i, Function.Injective (α.app (D.X i))) :
    Function.Injective (α.eval D) :=
  fun _ _ e => eval_ext fun i => h i (by simpa using congrArg (fun z => D.get U z i) e)

/-- Image criterion (without signs). -/
lemma eval_range (D : Dia C) (y) :
    (∃ x, α.eval D x = y) ↔ ∀ i, ∃ x, α.app (D.X i) x = D.get U y i := by
  constructor
  · rintro ⟨x,rfl⟩ i
    exact ⟨tw (k * D.deg i) (D.get T x i), by rw [get_eval, map_tw]⟩
  · intro h
    choose x hx using h
    exact ⟨D.pack T (fun i => tw (k * D.deg i) (x i)), eval_ext fun _ => by simp [hx]⟩

lemma eval_surjective (D : Dia C) (h : ∀ i, Function.Surjective (α.app (D.X i))) :
    Function.Surjective (α.eval D) :=
  fun _ => (α.eval_range ..).mpr fun i => h i _

lemma eval_bijective (D : Dia C) (h : ∀ i, Function.Bijective (α.app (D.X i))) :
    Function.Bijective (α.eval D) :=
  ⟨α.eval_injective D (fun i => (h i).1), α.eval_surjective D (fun i => (h i).2)⟩

lemma eval_eq_zero_iff (D : Dia C) (x) :
    α.eval D x = 0 ↔ ∀ i, α.app (D.X i) (D.get T x i) = 0 := by
  rw [← (D.get_injective U).eq_iff, funext_iff]
  simp

end Theory.Hom

lemma Dia.eval_nat (D : Dia C) {F G : C ⥤ C'} (η : F ⟶ G) (T : Theory C') :
    (D.nat η).eval T = (T.nat η).eval D := rfl

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
