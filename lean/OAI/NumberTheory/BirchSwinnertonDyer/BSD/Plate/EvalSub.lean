module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Eval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Theory.TheorySub

/-!
# Filtrations on total evaluations

* `s.eval D` for a subtheory.
* `w.eval D r` convolution of an increasing filtration with the column weights.
  Step r in column of degree j uses step r+j of w.
* Commutation with diagrams, natural transformations. The horizontal differential
  strictly lowers weight.
* Strict definitions on singletons and pairs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

namespace Dia.Index.Mode

@[instance_reducible] def offset (r : ℤ) : ℤ → ℤ
  | .ofNat 0 => r
  | .ofNat (.succ n) => r + .ofNat (.succ n)
  | .negSucc n => r + .negSucc n

lemma offset_eq (r n : ℤ) : offset r n = r+n := by
  rcases n with _|_
  · rename_i n
    cases n
    · exact (add_zero r).symm
    · rfl
  · rfl

variable {I : Type} {deg : I → ℤ} (mode : Mode deg)
  (A : I → DG)

@[instance_reducible] def test :
    (∀ i, (A i).Sub) → mode.Carrier A → Prop :=
  match (generalizing := true) I, deg, mode with
  | _, _, unit => fun s x => x ∈ s ()
  | _, _, pair => fun s x => x.1 ∈ s (.inr ()) ∧ x.2 ∈ s (.inl ())
  | _, _, many => fun s x => ∀ i, x i ∈ s i

lemma test_iff (s : ∀ i, (A i).Sub) (x) :
    mode.test A s x ↔ ∀ i, mode.get A x i ∈ s i := by
  cases mode with
  | unit => exact ⟨fun h _ => h, fun h => h ()⟩
  | pair =>
    constructor
    · rintro ⟨hr,hl⟩ (i|i)
      · exact hl
      · exact hr
    · exact fun h => ⟨h (.inr ()), h (.inl ())⟩
  | many => rfl

end Dia.Index.Mode

lemma Word.All.run_mem_sub {A : Type*} {M : DG} {a : Word A} {P : A → Prop} (h : a.All P)
    (s : M.Sub) {f : A → M} (hf : ∀ x, P x → f x ∈ s) :
    a.run f ∈ s :=
  h.run_induction (R := (· ∈ s)) hf s.zero_mem (fun _ _ => s.add_mem) (fun _ => s.neg_mem)

namespace Theory

open Dia

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']
variable {D E K L : Dia C} {k l m n r : ℤ}
  {T U V W : Theory C}
  {R S : Type} [CommRing R] [CommRing S]
  {s : T.Sub} {t : U.Sub}
  {w : T.Weight} {v : U.Weight}

namespace Weight

open Dia.Index.Mode (offset offset_eq test_iff)

@[instance_reducible] def holds (w : T.Weight) (D : Dia C) (r : ℤ) :
    D.eval T → Prop :=
  D.shape.mode.test (D.cols T) fun i => (w (offset r (D.deg i))).obj (D.X i)

lemma holds_iff (w : T.Weight) (D : Dia C) (r : ℤ) (x) :
    w.holds D r x ↔ ∀ i, D.get T x i ∈ (w (r + D.deg i)).obj (D.X i) := by
  unfold holds
  rw [test_iff]
  simp_rw [offset_eq]
  rfl

lemma run_holds (w : T.Weight) {a : DMat D.X E.X} (ha : a.Deg D.deg E.deg k)
    (e : r ≤ m + k) {x} (hx : w.holds E r x) (i) :
    ((a i).run fun b => T.pull b.2 (E.get T x b.1)) ∈ (w (m + D.deg i)).obj (D.X i) := by
  refine (ha i).run_mem_sub _ fun b hb => ?_
  rw [holds_iff] at hx
  apply Sub.pull_mem
  exact w.mono (by omega) _ (hx b.1)

/-- The total filtration: step r in column of degree j is step r+j. -/
@[instance_reducible] def eval (w : T.Weight) (D : Dia C) (r : ℤ) : (D.eval T).Sub where
  carrier := {x | w.holds D r x}
  zero_mem' := by simp [holds_iff]
  add_mem' := by
    simp only [_root_.Set.mem_ofPred_eq, holds_iff, map_add, Pi.add_apply]
    exact fun hx hy i => add_mem (hx i) (hy i)
  neg_mem' := by
    simp only [_root_.Set.mem_ofPred_eq, holds_iff, map_neg, Pi.neg_apply]
    exact fun hx i => neg_mem (hx i)
  part_mem' := by
    simp only [_root_.Set.mem_ofPred_eq, holds_iff, get_part]
    exact fun _ hx _ i => DG.Sub.part_mem _ (hx i) _
  d_mem' := by
    simp only [_root_.Set.mem_ofPred_eq]
    intro x hx
    rw [holds_iff]
    intro i
    rw [get_d]
    exact add_mem (DG.Sub.tw_mem _ (DG.Sub.d_mem _ ((w.holds_iff ..).mp hx i)) _)
      (w.run_holds D.δ_deg' (by omega) hx i)

lemma mem_eval {x} :
    x ∈ w.eval D r ↔ ∀ i, D.get T x i ∈ (w (r + D.deg i)).obj (D.X i) :=
  holds_iff ..

lemma get_mem (w : T.Weight) {x} (hx : x ∈ w.eval D r) (i) :
    D.get T x i ∈ (w (r + D.deg i)).obj (D.X i) := mem_eval.mp hx i

lemma pack_mem {x} :
    D.pack T x ∈ w.eval D r ↔ ∀ i, x i ∈ (w (r + D.deg i)).obj (D.X i) := by
  rw [mem_eval, get_pack]

lemma eval_pre (w : T.Weight) (F : C' ⥤ C) (D : Dia C') :
    (w.pre F).eval D = w.eval (D.map F) := rfl

lemma eval_of (w : T.Weight) (X : C) (r) :
    w.eval (of X) r = (w r).obj X := rfl

lemma pull_mem_eval (w : T.Weight) {a : DMat D.X E.X} (ha : a.Deg D.deg E.deg k)
    (e : r ≤ m + k) {x} (hx : x ∈ w.eval E r) :
    D.pull E T a x ∈ w.eval D m := by
  rw [mem_eval]
  intro i
  rw [get_pull]
  exact w.run_holds ha e hx i

lemma pull_mem_eval₀ (w : T.Weight) {a : DMat D.X E.X} (ha : a.Deg D.deg E.deg 0)
    {x} (hx : x ∈ w.eval E r) : D.pull E T a x ∈ w.eval D r :=
  w.pull_mem_eval ha (by omega) hx

lemma eval_mem (w : T.Weight) (f : D.Hom E k) {x} (hx : x ∈ w.eval E r) :
    f.eval T x ∈ w.eval D (r-k) :=
  w.pull_mem_eval f.deg (by omega) hx

lemma eval_mem₀ (w : T.Weight) (f : D ⟶ᵈ E) {x} (hx : x ∈ w.eval E r) :
    f.eval T x ∈ w.eval D r :=
  w.pull_mem_eval₀ f.deg hx

lemma d_error (w : T.Weight) {x} (hx : x ∈ w.eval D r) (i) :
    D.get T ((D.eval T).d x) i - tw (D.deg i) ((T.obj (D.X i)).d (D.get T x i))
      ∈ (w (r + D.deg i - 1)).obj (D.X i) := by
  rw [get_d, add_sub_cancel_left, add_sub_right_comm]
  exact w.run_holds D.δ_deg' (by omega) hx i

lemma eval_le {v : T.Weight}
    (h : ∀ i, (w (r + D.deg i)).obj (D.X i) ≤ (v (n + D.deg i)).obj (D.X i)) :
    w.eval D r ≤ v.eval D n :=
  fun _ hx => mem_eval.mpr fun i => h i (w.get_mem hx i)

lemma eval_mono (w : T.Weight) (D : Dia C) : Monotone (w.eval D) :=
  fun _ _ h => eval_le fun _ => w.mono (by omega) _

lemma eval_bot (h : ∀ i, (w (r + D.deg i)).obj (D.X i) = ⊥) :
    w.eval D r = ⊥ := by
  ext x
  rw [mem_eval, DG.Sub.mem_bot, ← (D.get_injective T).eq_iff, funext_iff]
  simp [h]

lemma eval_top (h : ∀ i, (w (r + D.deg i)).obj (D.X i) = ⊤) :
    w.eval D r = ⊤ := by
  ext; simp [mem_eval, h]

lemma eval_inf (w v : T.Weight) (D : Dia C) (r) :
    (w ⊓ v).eval D r = w.eval D r ⊓ v.eval D r := by
  ext; simp [mem_eval, forall_and]

instance (w : T.Weight) [∀ X, Module R (T.obj X)] [∀ i, (w i).Linear R]
    (D : Dia C) (r) : (w.eval D r).Linear R where
  smul_mem a _ hx := by
    rw [mem_eval, get_smul]
    intro i
    exact DG.Sub.smul_mem _ a (w.get_mem hx i)

end Weight

namespace Sub

/-- Evaluation of a subtheory, as a subcomplex of the total. -/
@[instance_reducible] def eval (s : T.Sub) (D : Dia C) : (D.eval T).Sub :=
  (Weight.const s).eval D 0

lemma mem_eval {x} :
    x ∈ s.eval D ↔ ∀ i, D.get T x i ∈ s.obj (D.X i) :=
  Weight.mem_eval

lemma get_mem (s : T.Sub) {x} (hx : x ∈ s.eval D) (i) :
    D.get T x i ∈ s.obj (D.X i) := mem_eval.mp hx i

lemma pack_mem {x} :
    D.pack T x ∈ s.eval D ↔ ∀ i, x i ∈ s.obj (D.X i) := Weight.pack_mem

lemma eval_pre (s : T.Sub) (F : C' ⥤ C) (D : Dia C') :
    (s.pre F).eval D = s.eval (D.map F) := rfl

lemma eval_of (s : T.Sub) (X : C) :
    s.eval (of X) = s.obj X := rfl

lemma pull_mem_eval (s : T.Sub) (D E : Dia C) (a : DMat D.X E.X)
    {x} (hx : x ∈ s.eval E) : D.pull E T a x ∈ s.eval D := by
  rw [mem_eval]
  intro i
  rw [get_pull]
  exact (Word.All.of_forall (fun _ => True.intro)).run_mem_sub _
    (fun b _ => s.pull_mem b.2 (s.get_mem hx b.1))

lemma eval_mem (s : T.Sub) (f : D.Hom E k) {x} (hx : x ∈ s.eval E) :
    f.eval T x ∈ s.eval D :=
  s.pull_mem_eval D E f.mat hx

lemma eval_le {t : T.Sub} (h : ∀ i, s.obj (D.X i) ≤ t.obj (D.X i)) :
    s.eval D ≤ t.eval D :=
  Weight.eval_le h

lemma eval_mono (D : Dia C) : Monotone (fun s : T.Sub => s.eval D) :=
  fun _ _ h => eval_le fun _ => h _

lemma eval_eq {t : T.Sub} (h : ∀ i, s.obj (D.X i) = t.obj (D.X i)) :
    s.eval D = t.eval D :=
  le_antisymm (eval_le fun i => (h i).le) (eval_le fun i => (h i).ge)

lemma eval_bot (h : ∀ i, s.obj (D.X i) = ⊥) :
    s.eval D = ⊥ := Weight.eval_bot h

lemma eval_top (h : ∀ i, s.obj (D.X i) = ⊤) :
    s.eval D = ⊤ := Weight.eval_top h

@[simp] lemma eval_bot_eq (T : Theory C) (D : Dia C) : (⊥ : T.Sub).eval D = ⊥ :=
  eval_bot fun _ => rfl
@[simp] lemma eval_top_eq (T : Theory C) (D : Dia C) : (⊤ : T.Sub).eval D = ⊤ :=
  eval_top fun _ => rfl

lemma eval_inf (s t : T.Sub) (D : Dia C) :
    (s ⊓ t).eval D = s.eval D ⊓ t.eval D :=
  (Weight.const s).eval_inf (Weight.const t) D 0

lemma eval_sup (s t : T.Sub) (D : Dia C) :
    (s ⊔ t).eval D = s.eval D ⊔ t.eval D := by
  refine le_antisymm ?_ (sup_le (eval_mono D le_sup_left) (eval_mono D le_sup_right))
  intro x hx
  simp only [mem_eval, obj_sup, DG.Sub.mem_sup] at hx
  choose y hy z hz e using hx
  exact DG.Sub.mem_sup.mpr ⟨D.pack T y,pack_mem.mpr hy,D.pack T z,pack_mem.mpr hz,
    eval_ext fun i => by simp [e]⟩

instance (s : T.Sub) [∀ X, Module R (T.obj X)] [s.Linear R]
    (D : Dia C) : (s.eval D).Linear R :=
  inferInstanceAs (((Weight.const s).eval D 0).Linear R)

end Sub

lemma Weight.const_eval (s : T.Sub) (D : Dia C) (r) :
    (Weight.const s).eval D r = s.eval D := rfl

namespace Hom

lemma eval_weight (α : T.Hom U k) (D : Dia C)
    (h : ∀ i, ∀ x ∈ (w (r + D.deg i)).obj (D.X i),
      α.app (D.X i) x ∈ (v (m + D.deg i)).obj (D.X i)) :
    ∀ x ∈ w.eval D r, α.eval D x ∈ v.eval D m := by
  intro x hx
  rw [Weight.mem_eval]
  intro i
  rw [get_eval]
  exact DG.Sub.tw_mem _ (h i _ (w.get_mem hx i)) _

lemma eval_sub (α : T.Hom U k) (D : Dia C)
    (h : ∀ i, ∀ x ∈ s.obj (D.X i), α.app (D.X i) x ∈ t.obj (D.X i)) :
    ∀ x ∈ s.eval D, α.eval D x ∈ t.eval D :=
  α.eval_weight D h

lemma Respects.eval {α : T.Hom U k} (h : α.Respects s t) (D : Dia C) :
    ∀ x ∈ s.eval D, α.eval D x ∈ t.eval D :=
  α.eval_sub D fun _ => h _

end Hom

namespace Sub

variable (s : T.Sub) (D : Dia C)

lemma eval_ι_injective : Function.Injective (s.ι.eval D) :=
  s.ι.eval_injective D fun _ _ _ => Subtype.ext

lemma mem_eval_iff_range {y} : y ∈ s.eval D ↔ ∃ x, s.ι.eval D x = y := by
  rw [s.ι.eval_range, mem_eval]
  refine forall_congr' fun i => ⟨fun h => ⟨⟨_,h⟩,rfl⟩,?_⟩
  rintro ⟨x,hx⟩
  rw [← hx]
  exact s.ι_mem ..

lemma eval_ι_mem (x) : s.ι.eval D x ∈ s.eval D :=
  (s.mem_eval_iff_range D).mpr ⟨_,rfl⟩

/-- Comparison between total-of-subcomplex and subcomplex-of-total. -/
def evalCmp : (D.eval s.theory).Hom (s.eval D).dg :=
  (s.ι.eval D).codRestrict _ (s.eval_ι_mem D)

@[simp] lemma val_evalCmp (x) : (s.evalCmp D x).val = s.ι.eval D x := rfl

lemma evalCmp_bijective : Function.Bijective (s.evalCmp D) := by
  constructor
  · exact fun _ _ e => s.eval_ι_injective D (congrArg Subtype.val e)
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := (s.mem_eval_iff_range D).mp hy
    exact ⟨x,rfl⟩

lemma evalCmp_of (X : C) :
    s.evalCmp (of X) = (s.obj X).dg.id := rfl

lemma evalCmp_natural {D : Dia C} (f : D.Hom E k) (x) :
    s.evalCmp D (f.eval s.theory x) =
      (f.eval T).restrict (s.eval E) (s.eval D) (fun _ => s.eval_mem f) (s.evalCmp E x) :=
  Subtype.ext (s.ι.eval_natural f x)

lemma evalCmp_linear (R : Type) [CommRing R] [∀ X, Module R (T.obj X)] [s.Linear R] :
    (s.evalCmp D).Linear R :=
  DG.Hom.Semilinear.codRestrict ((s.ι_linear R).eval D) _ _

end Sub

lemma Hom.eval_ι_restrict (α : T.Hom U k) (h : α.Respects s t) (D : Dia C) (x) :
    t.ι.eval D ((α.restrict s t h).eval D x) = α.eval D (s.ι.eval D x) :=
  eval_ext fun i => by simp [ι_restrict]

lemma Hom.evalCmp_restrict (α : T.Hom U k) (h : α.Respects s t) (D : Dia C) (x) :
    t.evalCmp D ((α.restrict s t h).eval D x) =
      (α.eval D).restrict _ _ (h.eval D) (s.evalCmp D x) :=
  Subtype.ext (α.eval_ι_restrict h D x)

end Theory
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
