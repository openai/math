module

public import OAI.NumberTheory.HeckeWeil.T.Generator
public import OAI.NumberTheory.RankCircuits.ScoreSector.Basic

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.HeckeWeil.T Filter
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

lemma IsScore.toView {S X : Type} {L : Layout S X} [Finite X] {w : X → ℝ}
    (hw : L.IsScore w) : L.view.Score w := by
  cases isEmpty_or_nonempty X with
  | inl =>
    rw [show w = fun _ => 0 by ext x; exact isEmptyElim x]
    exact .const 0
  | inr hx =>
    obtain ⟨a⟩ := hx
    choose t ht using fun (F : Finset S) (x : X) => L.glue a (fun s => if s ∈ F then x else a)
    have aux (F : Finset S) : L.view.Score (fun x => w (t F x)) := by
      induction F using Finset.induction with
      | empty =>
        have h (x) : t ∅ x = a := L.separate fun s => by simpa using ht ∅ x s
        simp_rw [h]
        exact .const _
      | @insert s F _ ih =>
        let G := insert s F
        have e : (fun x => w (t (insert s F) x)) =
            (fun x => w (t F x) + (w (t G x) - w (t F x))) := by
          ext; unfold G; abel
        rw [e]
        refine .add ih (.site s ?_)
        intro x y hxy
        let l : Bool → X | true => t G x | false => t F y
        let r : Bool → X | true => t F x | false => t G y
        suffices h : L.SameHist l r by
          have e := hw h
          simp only [Fintype.sum_bool, l, r] at e
          exact sub_eq_sub_iff_add_eq_add.mpr (e.trans (add_comm ..))
        intro u
        by_cases hu : u = s
        · subst u
          have congr (A : Finset S) : L.rel s (t A x) (t A y) := by
            refine L.trans (ht ..) (L.trans ?_ (L.symm (ht ..)))
            split
            · exact hxy
            · exact L.refl ..
          refine ⟨Equiv.swap true false, ?_⟩
          rintro (_|_)
          · rw [Equiv.swap_apply_right]; exact L.symm (congr _)
          · rw [Equiv.swap_apply_left]; exact congr _
        · have congr z : L.rel u (t G z) (t F z) := by
            refine L.trans (ht ..) (L.trans ?_ (L.symm (ht ..)))
            simp [G, hu]
          exact ⟨Equiv.refl _, by rintro (_|_); exact L.symm (congr _); exact congr _⟩
    have e (x) : t L.finite_supp.toFinset x = x := by
      apply L.separate
      intro s
      by_cases h : s ∈ L.supp
      · simpa [h] using ht L.finite_supp.toFinset x s
      · exact L.view.rel_of_notMem h _ _
    simpa only [e] using aux L.finite_supp.toFinset

end OAI.NumberTheory.Transcendence.Tensor.Layout

namespace OAI.NumberTheory.BSD.RADCOM

/-- A scored tensor with compatible finite trims. The type `A` holds
the value at all rows for one column (e.g. `R → K`). -/
structure Flight (S A : Type) where
  X : Type
  loc : Layout S X
  w : X → ℝ
  isScore : loc.IsScore w
  val : X → A
  Y : ℕ → Type
  [fin : ∀ k, Finite (Y k)]
  inc : ∀ k, Y k → X
  good (k) : ∃ L : Layout S (Y k), L.rel = (fun s x y => loc.rel s (inc k x) (inc k y))
  exhaust (x) : ∀ᶠ k in atTop, x ∈ Set.range (inc k)

attribute [instance] Flight.fin

namespace Flight

variable {S S' A B C : Type} (D : Flight S A)

/-- Trim layout. -/
def locY (k : ℕ) : Layout S (D.Y k) where
  rel s x y := D.loc.rel s (D.inc k x) (D.inc k y)
  equivalence := by
    obtain ⟨L,e⟩ := D.good k
    simpa only [e] using @Layout.equivalence _ _ L
  separate := by
    obtain ⟨L,e⟩ := D.good k
    simpa only [e] using @Layout.separate _ _ L
  glue := by
    obtain ⟨L,e⟩ := D.good k
    simpa only [e] using @Layout.glue _ _ L

lemma isScore_Y (k : ℕ) : (D.locY k).IsScore (fun y => D.w (D.inc k y)) :=
  D.isScore.pull (f := D.inc k) (fun _ _ _ => id)

lemma supp_locY (k : ℕ) : (D.locY k).supp ⊆ D.loc.supp :=
  fun _ ⟨_,_,h⟩ => ⟨_,_,h⟩

/-- Truncate to finite generator. -/
def gene {R K : Type} (D : Flight Plane (R → K)) (k : ℕ) : Gen K R where
  X := D.Y k
  view := (D.locY k).view
  sep := fun _ _ => (D.locY k).separate
  s x := D.w (D.inc k x)
  hs := (D.isScore_Y k).toView
  T := Matrix.of fun r x => D.val (D.inc k x) r

lemma gene_supp {R K : Type} (D : Flight Plane (R → K)) (k : ℕ) :
    (D.gene k).supp ⊆ D.loc.supp :=
  D.supp_locY k


/-! ### Constructors -/

abbrev map (f : A → B) : Flight S B :=
  { D with val := fun x => f (D.val x) }

abbrev bonus (c : ℝ) : Flight S A :=
  { D with w := fun x => D.w x + c, isScore := D.isScore.add (.const _ _) }

abbrev scale (c : ℝ) : Flight S A :=
  { D with w := fun x => c * D.w x, isScore := D.isScore.const_mul c }

abbrev move (f : S → S') : Flight S' A :=
  { D with
    loc := D.loc.map f
    isScore := D.isScore.map f
    good := fun k => ⟨(D.locY k).map f, rfl⟩ }

abbrev push (f : S → S') (c : ℝ) : Flight S' A :=
  (D.move f).scale c

abbrev finite {X : Type} [Finite X] (L : Layout S X) (w : X → ℝ) (hw : L.IsScore w)
    (f : X → A) : Flight S A where
  X := X
  loc := L
  w := w
  isScore := hw
  val := f
  Y _ := X
  inc _ := id
  good _ := ⟨L, rfl⟩
  exhaust x := .of_forall fun _ => ⟨x, rfl⟩

abbrev pure (a : A) : Flight S A :=
  finite (.subsingle S Unit) (fun _ => 0) (.const _ _) (fun _ => a)

abbrev atom {X : Type} [Finite X] (s : S) (w : X → ℝ) (f : X → A) : Flight S A :=
  finite (.atom s X) w (Layout.isScore_atom s w) f

abbrev join (E : Flight S B) (f : A → B → C) : Flight S C where
  X := D.X × E.X
  loc := D.loc.prod E.loc
  w x := D.w x.1 + E.w x.2
  isScore :=
    (D.isScore.pull (M := D.loc.prod E.loc)
        (f := Prod.fst) (fun _ _ _ h => h.1)).add
      (E.isScore.pull (M := D.loc.prod E.loc)
        (f := Prod.snd) (fun _ _ _ h => h.2))
  val x := f (D.val x.1) (E.val x.2)
  Y k := D.Y k × E.Y k
  inc k x := (D.inc k x.1, E.inc k x.2)
  good k := ⟨(D.locY k).prod (E.locY k), rfl⟩
  exhaust := by
    rintro ⟨x,y⟩
    filter_upwards [D.exhaust x, E.exhaust y] with k hx hy
    obtain ⟨x,rfl⟩ := hx; obtain ⟨y,rfl⟩ := hy
    exact ⟨(x,y), rfl⟩

abbrev prod [Mul A] (E : Flight S A) : Flight S A :=
  D.join E (· * ·)

variable {I : Type} [Fintype I]

abbrev family {T : I → Type} (D : ∀ i, Flight S (T i)) : Flight S (∀ i, T i) where
  X := ∀ i, (D i).X
  loc := .pi fun i => (D i).loc
  w x := ∑ i, (D i).w (x i)
  isScore := Layout.IsScore.sum fun i _ =>
    (D i).isScore.pull (M := .pi fun i => (D i).loc)
      (f := (· i)) (fun _ _ _ h => h i)
  val x i := (D i).val (x i)
  Y k := ∀ i, (D i).Y k
  inc k x i := (D i).inc k (x i)
  good k := ⟨.pi fun i => (D i).locY k, rfl⟩
  exhaust x := by
    filter_upwards [eventually_all.mpr (fun i => (D i).exhaust (x i))] with k h
    choose y hy using h
    exact ⟨y, funext hy⟩

abbrev pi [CommMonoid A] (D : I → Flight S A) : Flight S A :=
  (family D).map (fun a => ∏ i, a i)


variable {R T K : Type}

abbrev rows (D : Flight S (R → K)) (f : T → R) : Flight S (T → K) :=
  D.map (fun v t => v (f t))

abbrev tensor [Mul K] (D : Flight S (R → K)) (E : Flight S (T → K)) :
    Flight S (R × T → K) :=
  D.join E (fun x y p => x p.1 * y p.2)

abbrev pack [CommMonoid K] {R : I → Type} (D : ∀ i, Flight S (R i → K)) :
    Flight S ((∀ i, R i) → K) :=
  (family D).map (fun x y => ∏ i, x i (y i))

abbrev singleLeg {X : Type} [Finite X] (s : S) (w : X → ℝ) (M : Matrix R X K) :
    Flight S (R → K) :=
  atom s w (fun x r => M r x)

abbrev wire (K R : Type) [Field K] [Finite R] (s : S) : Flight S (R → K) :=
  singleLeg s (fun _ => 0) (1 : Matrix R R K)

section gene

variable (D : Flight Plane (R → K)) (k : ℕ)

lemma gene_move (f : Plane → Plane) :
    (D.move f).gene k = (D.gene k).move f := rfl

lemma gene_rows (f : T → R) :
    (D.rows f).gene k = (D.gene k).rows f := rfl

lemma gene_bonus (c : ℝ) : (D.bonus c).gene k = (D.gene k).shift c := rfl

lemma gene_tensor [Field K] (E : Flight Plane (T → K)) :
    (D.tensor E).gene k = (D.gene k).prod (E.gene k) := rfl

lemma gene_wire (K R : Type) [Field K] [Finite R] (p : Plane) :
    (wire K R p).gene k = Gen.wire K R p := rfl

end gene

end Flight
end OAI.NumberTheory.BSD.RADCOM
