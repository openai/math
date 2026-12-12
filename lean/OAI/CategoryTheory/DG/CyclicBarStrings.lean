import OAI.CategoryTheory.DG.SeamTerms

/-!
Nonempty vertex strings index the cyclic bar diagram. Each gap of an image string determines a word
in consecutive gaps.
-/

/-!
## Cyclic bar shape

`VertexString V` is the category of nonempty lists in V with faces and degeneracies.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

namespace WordTerm

variable {C : Type u} [WordGrammar C] {x y : TermContext C} {c d : C}

def castColor (v : WordTerm x c) (e : c = d) : WordTerm x d := e ▸ v

@[simp]
theorem castColor_vars (v : WordTerm x c) (e : c = d) :
    (v.castColor e).vars = v.vars := by cases e; rfl

@[simp]
theorem pullback_castColor (v : WordTerm y c) (e : c = d) (f : x ⟶ y) :
    (v.castColor e).pullback f = (v.pullback f).castColor e := by cases e; rfl

theorem castColor_symm (v : WordTerm x c) (e : c = d) :
    (v.castColor e).castColor e.symm = v := by cases e; rfl

@[simp] theorem castColor_trans {b : C} (v : WordTerm x c) (e : c = d) (h : d = b) :
    (v.castColor e).castColor h = v.castColor (e.trans h) := by cases e; cases h; rfl

@[simp] theorem castColor_refl (v : WordTerm x c) : v.castColor rfl = v := rfl

theorem castColor_injective (e : c = d) :
    Function.Injective (fun v : WordTerm x c => v.castColor e) := by cases e; exact fun _ _ h => h

theorem asVar_eq (i : x.Pos) (e : x.color i = c) :
    asVar x i c e = (var x i).castColor e := by cases e; rfl

@[simp] theorem pullback_asVar (i : y.Pos) (e : y.color i = c) (f : x ⟶ y) :
    (asVar y i c e).pullback f = (terms f i).castColor e := by rw [asVar_eq, pullback_castColor, pullback_var]

end WordTerm

@[ext]
structure VertexString (V : Type u) where
  n : ℕ
  color : Fin (n+1) → V

namespace VertexString
variable {V : Type u}

/-- Indices of vertices. -/
abbrev Pos (l : VertexString V) := Fin (l.n+1)

abbrev Gap (l : VertexString V) := Fin l.n

abbrev top (l : VertexString V) := Fin.last l.n

def one (p : V) : VertexString V := ⟨0, fun _ => p⟩

def cons (p : V) (l : VertexString V) : VertexString V :=
  ⟨l.n+1, Fin.cases p l.color⟩

@[ext]
structure Hom (l m : VertexString V) where
  atPos : m.Pos → l.Pos
  mono : Monotone atPos
  preservesColor (i : m.Pos) : l.color (atPos i) = m.color i

instance : Category.{0} (VertexString V) where
  Hom := Hom
  id l := ⟨id, monotone_id, fun _ => rfl⟩
  comp f g := ⟨_, f.mono.comp g.mono, fun i => (f.preservesColor _).trans (g.preservesColor i)⟩

variable {l m n : VertexString V}

instance : CoeFun (Hom l m) (fun _ => m.Pos → l.Pos) := ⟨Hom.atPos⟩
instance : CoeFun (l ⟶ m) (fun _ => m.Pos → l.Pos) := ⟨Hom.atPos⟩

@[simp] theorem id_apply (i : l.Pos) : (𝟙 l : l ⟶ l) i = i := rfl

@[simp] theorem comp_apply (f : l ⟶ m) (g : m ⟶ n) (i) : (f ≫ g) i = f (g i) := rfl

@[ext]
theorem hom_ext {f g : l ⟶ m} (h : ∀ i, f i = g i) : f = g :=
  Hom.ext (funext h)

@[simps]
def pick (l : VertexString V) {k} (r : Fin (k+1) → l.Pos) : VertexString V :=
  ⟨k, fun i => l.color (r i)⟩

def select (l : VertexString V) {k} (r : Fin (k+1) → l.Pos) (hr : Monotone r) :
    l ⟶ l.pick r := ⟨r, hr, fun _ => rfl⟩

/-- Every arrow is a canonical selection. -/
@[elab_as_elim]
theorem selection {l : VertexString V} {motive : (m : VertexString V) → (l ⟶ m) → Prop}
    (select : ∀ {k} (r : Fin (k+1) → l.Pos) (hr), motive _ (l.select r hr))
    {m} (f : l ⟶ m) : motive m f := by
  rcases m with ⟨k,p⟩
  rcases f with ⟨r,hr,h⟩
  change Fin (k+1) → l.Pos at r
  change Monotone r at hr
  change ∀ i, l.color (r i) = p i at h
  cases funext h
  exact select r hr

def vertex (l : VertexString V) (i : l.Pos) : l ⟶ one (l.color i) :=
  l.select (fun _ => i) monotone_const

end VertexString

scoped macro "tune⟦" ps:term,+ "⟧" : term => do
  match ps.getElems.toList.reverse with
  | [] => Lean.Macro.throwError "expected nonempty list"
  | p :: qs => qs.foldlM (fun l q => `(VertexString.cons $q $l)) (← `(VertexString.one $p))

namespace VertexString

/-! Fold over a nonempty segment. -/
section
variable {n : ℕ} (i : Fin (n+1))
  (P : (j : Fin (n+1)) → i ≤ j → Sort u)
  (base : P i le_rfl)
  (step : (k : Fin n) → (h : i ≤ k.castSucc) → P k.castSucc h →
    P k.succ (le_trans h k.castSucc_lt_succ.le))

private def baseAt (j : Fin (n+1)) (h : i ≤ j) (e : i = j) : P j h :=
  @Eq.rec _ i (fun j _ => ∀ h, P j h) (fun _ => base) j e h

def after (j : Fin (n+1)) : ∀ (h : i ≤ j), P j h :=
  Fin.induction (motive := fun j => ∀ h, P j h)
    (fun h => baseAt i P base 0 h (by simpa using h))
    (fun k ih h =>
      if g : i ≤ k.castSucc then step k g (ih g)
      else baseAt i P base k.succ h (le_antisymm h (show k.castSucc < i from not_le.mp g))) j

theorem after_base : after i P base step i le_rfl = base := by
  cases i using Fin.cases with
  | zero => rfl
  | succ k =>
    simp only [after, Fin.induction_succ]
    rw [dite_eq_right k.castSucc_lt_succ.not_ge]
    rfl

theorem after_step (k : Fin n) (h : i ≤ k.castSucc) :
    after i P base step k.succ (le_trans h k.castSucc_lt_succ.le) =
      step k h (after i P base step k.castSucc h) := by
  simp [after, h]

@[elab_as_elim]
theorem between {motive : (j : Fin (n+1)) → i ≤ j → Prop}
    (base : motive i le_rfl)
    (step : (k : Fin n) → (h : i ≤ k.castSucc) → motive k.castSucc h →
      motive k.succ (le_trans h k.castSucc_lt_succ.le))
    (j : Fin (n+1)) (h : i ≤ j) : motive j h := after i motive base step j h

end

open Seam.Color

variable {s : Seam.{u}} {l m n : VertexString s.Node} {x y z : TermContext s.Color}

/-- Words assigned to all paths, with strict laws. A cycle with A-words along the edges and one
M-word to close it up. -/
@[ext]
structure BarTerms (x : TermContext s.Color) (l : VertexString s.Node) where
  run (i j : l.Pos) (h : i ≤ j) :
    WordTerm x (arrow (l.color i) (l.color j))
  back (i j : l.Pos) :
    WordTerm x (bimodule (l.color i) (l.color j))
  unit (i) : run i i le_rfl = .unit x _
  stack (i j k) (h : i ≤ j) (g : j ≤ k) :
    (run i j h).stack (run j k g) = run i k (le_trans h g)
  left (i j k) (h : i ≤ j) : (run i j h).left (back j k) = back i k
  right (i j k) (h : j ≤ k) : (back i j).right (run j k h) = back i k

namespace BarTerms

abbrev edgeTerm (P : BarTerms x l) (i : l.Gap) :=
  P.run i.castSucc i.succ i.castSucc_lt_succ.le

abbrev last (P : BarTerms x l) := P.back l.top 0

theorem unique {P Q : BarTerms x l}
    (hn : ∀ i, P.edgeTerm i = Q.edgeTerm i)
    (hb : P.last = Q.last) : P = Q := by
  have hr (i j : l.Pos) (h : i ≤ j) : P.run i j h = Q.run i j h := by
    induction j, h using between i with
    | base => rw [P.unit,Q.unit]
    | step k h ih =>
      rw [← P.stack _ _ _ h k.castSucc_lt_succ.le, ← Q.stack _ _ _ h k.castSucc_lt_succ.le]
      exact congr (congrArg WordTerm.stack ih) (hn k)
  apply BarTerms.ext
  · funext i j h; exact hr i j h
  · funext i j
    erw [← P.right i 0 _ (Fin.zero_le j), ← Q.right i 0 _ (Fin.zero_le j),
      ← P.left _ l.top _ (Fin.le_last i), ← Q.left _ l.top _ (Fin.le_last i)]
    simp only [hr]
    rw [show P.back l.top 0 = _ from hb]

def occurrences (P : BarTerms x l) : Multiset x.Pos := (P.back 0 0).vars

theorem corner_vars (P : BarTerms x l) (i : l.Pos) :
    (P.back i i).vars = P.occurrences := by
  rw [occurrences, ← P.right i 0 _ (Fin.zero_le i), ← P.left 0 i 0 (Fin.zero_le i)]
  exact add_comm _ _

theorem run_full_vars (P : BarTerms x l) :
    (P.run 0 l.top (Fin.zero_le _)).vars = ∑ i : l.Gap, (P.edgeTerm i).vars := by
  let f (i : l.Pos) := (P.run 0 i (Fin.zero_le _)).vars
  have h0 : f 0 = 0 := by simp [f,P.unit]
  apply add_left_cancel (a := ∑ i : Fin l.n, f i.castSucc)
  change _ + f (Fin.last _) = _
  rw [← Fin.sum_univ_castSucc, Fin.sum_univ_succ, h0, zero_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    unfold f
    rw [← P.stack 0 i.castSucc _ (Fin.zero_le _) i.castSucc_lt_succ.le]
    rfl

theorem occurrences_sum (P : BarTerms x l) :
    P.occurrences = (∑ i : l.Gap, (P.edgeTerm i).vars) + P.last.vars := by
  rw [occurrences, ← P.left 0 l.top _ (Fin.zero_le _), WordTerm.left_vars, P.run_full_vars]

section

variable (a : ∀ i : l.Gap, WordTerm x (arrow (l.color i.castSucc) (l.color i.succ)))
  (b : WordTerm x (bimodule (l.color l.top) (l.color 0)))

private def fold (i : l.Pos) (j : l.Pos) (h : i ≤ j) :
    WordTerm x (arrow (l.color i) (l.color j)) :=
  after i (fun k _ => WordTerm x (arrow (l.color i) (l.color k))) (.unit x _)
    (fun k _ v => v.stack (a k)) j h

private theorem fold_step (i : l.Pos) (k : l.Gap) (h : i ≤ k.castSucc) :
    fold a i k.succ (le_trans h k.castSucc_lt_succ.le) =
      (fold a i k.castSucc h).stack (a k) := by
  rw [fold, after_step _ _ _ _ _ h]
  rfl

private theorem fold_unit (i : l.Pos) : fold a i i le_rfl = .unit x _ :=
  after_base ..

private theorem fold_stack (i j k : l.Pos) (h : i ≤ j) (g : j ≤ k) :
    (fold a i j h).stack (fold a j k g) = fold a i k (le_trans h g) := by
  induction k, g using between j with
  | base => rw [fold_unit, WordTerm.stack_unit]
  | step k g ih =>
    rw [fold_step _ _ _ g, ← WordTerm.stack_assoc, ih, fold_step _ _ _ (le_trans h g)]

/-- `BarTerms` from its generators. -/
def build : BarTerms x l where
  run := fold a
  back i j := (fold a i l.top (Fin.le_last _)).left (b.right (fold a 0 j (Fin.zero_le _)))
  unit := fold_unit a
  stack := fold_stack a
  left _ _ _ _ := by rw [WordTerm.left_left, fold_stack]
  right _ _ _ _ := by rw [WordTerm.right_left, WordTerm.right_right, fold_stack]

@[simp] theorem edgeTerm_build (i) : (build a b).edgeTerm i = a i := by
  change fold a i.castSucc i.succ i.castSucc_lt_succ.le = _
  rw [fold_step _ _ _ le_rfl, fold_unit, WordTerm.unit_stack]

@[simp] theorem last_build : (build a b).last = b := by
  simp [last, build, fold_unit]

end

@[simps]
def pullback (P : BarTerms y l) (f : x ⟶ y) : BarTerms x l where
  run i j h := (P.run i j h).pullback f
  back i j := (P.back i j).pullback f
  unit _ := by rw [P.unit, WordTerm.pullback_unit]
  stack _ _ _ _ _ := by rw [← WordTerm.pullback_stack, P.stack]
  left _ _ _ _ := by rw [← WordTerm.pullback_left, P.left]
  right _ _ _ _ := by rw [← WordTerm.pullback_right, P.right]

@[simp]
theorem pullback_id (P : BarTerms x l) : P.pullback (𝟙 x) = P := by
  apply BarTerms.ext <;> funext <;> simp

theorem pullback_comp (P : BarTerms z l) (f : x ⟶ y) (g : y ⟶ z) :
    P.pullback (f ≫ g) = (P.pullback g).pullback f := by
  apply BarTerms.ext <;> funext <;> simp [WordTerm.pullback_comp]

@[simps]
def along (P : BarTerms x l) (f : l ⟶ m) : BarTerms x m where
  run i j h := (P.run _ _ (f.mono h)).castColor (congr (congrArg arrow (f.preservesColor i)) (f.preservesColor j))
  back i j := (P.back _ _).castColor (congr (congrArg bimodule (f.preservesColor i)) (f.preservesColor j))
  unit := by
    induction f using selection
    intro
    exact P.unit _
  stack := by
    induction f using selection
    intros _ _ _ _ _
    exact P.stack _ _ _ _ _
  left := by
    induction f using selection
    intros _ _ _ _
    exact P.left _ _ _ _
  right := by
    induction f using selection
    intros _ _ _ _
    exact P.right _ _ _ _

@[simp]
theorem along_id (P : BarTerms x l) : P.along (𝟙 l) = P := rfl

theorem along_comp (P : BarTerms x l) (f : l ⟶ m) (g : m ⟶ n) :
    P.along (f ≫ g) = (P.along f).along g := by
  induction f using selection
  induction g using selection
  rfl

theorem along_pullback (P : BarTerms y l) (f : l ⟶ m) (g : x ⟶ y) :
    (P.along f).pullback g = (P.pullback g).along f := by
  induction f using selection; rfl

@[simp]
theorem occurrences_along (P : BarTerms x l) (f : l ⟶ m) :
    (P.along f).occurrences = P.occurrences := by
  rw [occurrences,along_back, WordTerm.castColor_vars,corner_vars]

/-- The closed cycle. -/
def close (P : BarTerms x l) (h : s.Closed) : WordTerm x (join h) :=
  (P.back 0 0).close h

theorem corner_close (P : BarTerms x l) (h : s.Closed) (i : l.Pos) :
    (P.back i i).close h = P.close h := by
  rw [← P.right i 0 _ (Fin.zero_le i), WordTerm.close_right, P.left]
  rfl

@[simp]
theorem close_along (P : BarTerms x l) (h : s.Closed) (f : l ⟶ m) :
    (P.along f).close h = P.close h := by
  induction f using selection
  rename_i r hr
  exact P.corner_close h (r 0)

@[simp]
theorem pullback_close (P : BarTerms y l) (h : s.Closed) (g : x ⟶ y) :
    (P.close h).pullback g = (P.pullback g).close h :=
  WordTerm.pullback_close ..

end BarTerms

def barColor (l : VertexString s.Node) : l.Pos → s.Color :=
  Fin.lastCases (bimodule (l.color l.top) (l.color 0))
    (fun i => arrow (l.color i.castSucc) (l.color i.succ))

def barContext (l : VertexString s.Node) : TermContext s.Color :=
  TermContext.pack _ l.barColor

theorem barContext_color (l : VertexString s.Node) (i : l.Pos) :
    l.barContext.color i = l.barColor i :=
  congrFun (TermContext.etaFin_eq _ l.barColor) i

theorem barContext_gap (l : VertexString s.Node) (i : l.Gap) :
    l.barContext.color i.castSucc = arrow (l.color i.castSucc) (l.color i.succ) := by
  rw [l.barContext_color, barColor, Fin.lastCases_castSucc]

theorem barContext_top (l : VertexString s.Node) :
    l.barContext.color l.top = bimodule (l.color l.top) (l.color 0) := by
  rw [l.barContext_color, barColor, top, Fin.lastCases_last]

def BarTerms.toTuple (P : BarTerms x l) : WordTerm.Tuple x l.barContext :=
  Fin.lastCases (motive := fun i => WordTerm x (l.barContext.color i))
    (P.last.castColor l.barContext_top.symm) (fun i => (P.edgeTerm i).castColor (l.barContext_gap i).symm)

theorem BarTerms.toTuple_gap (P : BarTerms x l) (i : l.Gap) :
    P.toTuple i.castSucc = (P.edgeTerm i).castColor (l.barContext_gap i).symm :=
  Fin.lastCases_castSucc ..

theorem BarTerms.toTuple_top (P : BarTerms x l) :
    P.toTuple l.top = P.last.castColor l.barContext_top.symm :=
  Fin.lastCases_last ..

theorem BarTerms.total_toTuple (P : BarTerms x l) : WordTerm.occurrences P.toTuple = P.occurrences := by
  change ∑ i : Fin (l.n+1), (P.toTuple i).vars = _
  rw [Fin.sum_univ_castSucc]
  change _ + (P.toTuple l.top).vars = _
  simp only [toTuple_top, toTuple_gap, WordTerm.castColor_vars, occurrences_sum]

def universalTerms (l : VertexString s.Node) : BarTerms l.barContext l :=
  .build (fun i => .asVar _ _ _ (l.barContext_gap i)) (.asVar _ _ _ l.barContext_top)

theorem edgeTerm_universalTerms (l : VertexString s.Node) (i : l.Gap) :
    l.universalTerms.edgeTerm i = WordTerm.asVar _ _ _ (l.barContext_gap i) :=
  BarTerms.edgeTerm_build ..

theorem last_universalTerms (l : VertexString s.Node) :
    l.universalTerms.last = WordTerm.asVar _ _ _ l.barContext_top :=
  BarTerms.last_build ..

theorem toTuple_universalTerms (l : VertexString s.Node) :
    l.universalTerms.toTuple = WordTerm.var _ := by
  funext i
  induction i using Fin.lastCases
  · erw [l.universalTerms.toTuple_top, last_universalTerms, WordTerm.asVar_eq, WordTerm.castColor_symm]
  · erw [BarTerms.toTuple_gap, edgeTerm_universalTerms, WordTerm.asVar_eq, WordTerm.castColor_symm]

theorem universalTerms_occurrences (l : VertexString s.Node) : l.universalTerms.occurrences = Finset.univ.val := by
  rw [← l.universalTerms.total_toTuple, toTuple_universalTerms, WordTerm.occurrences_bind]
  exact (Multiset.bind_singleton _ id).trans (Multiset.map_id _)

theorem toTuple_universalTerms_pullback (f : x ⟶ l.barContext) :
    (l.universalTerms.pullback f).toTuple = WordTerm.terms f := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    rw [BarTerms.toTuple_top]
    change (l.universalTerms.last.pullback _).castColor _ = _
    erw [last_universalTerms, WordTerm.pullback_asVar, WordTerm.castColor_symm]
  | cast i =>
    rw [BarTerms.toTuple_gap]
    change ((l.universalTerms.edgeTerm i).pullback _).castColor _ = _
    erw [edgeTerm_universalTerms, WordTerm.pullback_asVar, WordTerm.castColor_symm]

theorem universalTerms_ext {f g : x ⟶ l.barContext} (h : l.universalTerms.pullback f = l.universalTerms.pullback g) : f = g :=
  WordTerm.arrow_ext (by rw [← toTuple_universalTerms_pullback, ← toTuple_universalTerms_pullback, h]; intros; rfl)

theorem BarTerms.toTuple_injective (P Q : BarTerms x l)
    (h : P.toTuple = Q.toTuple) : P = Q := by
  apply BarTerms.unique
  · intro i
    have hi := congrFun h i.castSucc
    rw [P.toTuple_gap, Q.toTuple_gap] at hi
    exact WordTerm.castColor_injective _ hi
  · have hi := congrFun h l.top
    rw [P.toTuple_top, Q.toTuple_top] at hi
    exact WordTerm.castColor_injective _ hi

def barMap (f : l ⟶ m) : ActiveCat.mk l.barContext ⟶ ActiveCat.mk m.barContext :=
  WordTerm.activeMap (l.universalTerms.along f).toTuple (by
    rw [BarTerms.total_toTuple, BarTerms.occurrences_along, universalTerms_occurrences])

/-- Formula for the tuple of the bar transition. -/
theorem terms_barMap (f : l ⟶ m) :
    WordTerm.terms (barMap f).underlying = (l.universalTerms.along f).toTuple := rfl

@[simp]
theorem universalTerms_barMap (f : l ⟶ m) :
    m.universalTerms.pullback (barMap f).underlying = l.universalTerms.along f :=
  BarTerms.toTuple_injective _ _ ((toTuple_universalTerms_pullback _).trans (terms_barMap f))

/-- Shape for cyclic bar diagram of a seam. Evaluates to the cyclic string context. -/
@[simps]
def cyclicBar (s : Seam.{u}) : VertexString s.Node ⥤ ActiveCat (TermContext s.Color) where
  obj l := ⟨l.barContext⟩
  map := barMap
  map_id l := ActiveCat.Hom.ext <| universalTerms_ext <| by
    rw [universalTerms_barMap, BarTerms.along_id, ActiveCat.underlying_id, BarTerms.pullback_id]
  map_comp f g := ActiveCat.Hom.ext <| universalTerms_ext <| by
    rw [universalTerms_barMap, BarTerms.along_comp, ActiveCat.underlying_comp, BarTerms.pullback_comp, universalTerms_barMap,
      BarTerms.along_pullback, universalTerms_barMap]

def cycle (l : VertexString s.Node) (h : s.Closed) :
    ActiveCat.mk l.barContext ⟶ ActiveCat.mk ctx⟦join h⟧ :=
  WordTerm.activeMap vt⟦l.universalTerms.close h⟧ (by
    rw [WordTerm.occurrences_cons, WordTerm.occurrences_nil, add_zero]
    exact l.universalTerms_occurrences)

/-- Join cocone, as a strict natural transformation. -/
@[simps]
def augmentation (s : Seam.{u}) (h : s.Closed) :
    cyclicBar s ⟶ (CategoryTheory.Functor.const _).obj (ActiveCat.mk ctx⟦join h⟧) where
  app l := cycle l h
  naturality := by
    intro l m f
    change barMap f ≫ cycle m h = cycle l h ≫ 𝟙 _
    rw [comp_id]
    apply ActiveCat.Hom.ext
    rw [ActiveCat.underlying_comp]
    apply WordTerm.arrow_ext
    intro i
    induction i using Fin.cases
    · erw [WordTerm.terms_comp]
      change (m.universalTerms.close h).pullback (barMap f).underlying = l.universalTerms.close h
      rw [BarTerms.pullback_close, universalTerms_barMap, BarTerms.close_along]
    · exact Fin.elim0 ‹_›

theorem cycle_one (p : s.Node) (h : s.Closed) :
    cycle (one p) h = Seam.close p h := by
  -- Works directly by word reduction.
  apply ActiveCat.Hom.ext
  apply WordGrammar.hom_ext
  intro i
  cases i using Fin.cases
  · funext e; cases e; rfl
  · exact Fin.elim0 ‹_›

theorem barMap_left (p q : s.Node) :
    barMap ((tune⟦p,q⟧).vertex 0) = Seam.left p q p := by
  apply ActiveCat.Hom.ext
  apply WordGrammar.hom_ext
  intro i
  cases i using Fin.cases
  · funext e; cases e <;> rfl
  · exact Fin.elim0 ‹_›

theorem barMap_right (p q : s.Node) :
    barMap ((tune⟦p,q⟧).vertex (Fin.last 1)) = Seam.right q p q := by
  apply ActiveCat.Hom.ext
  apply WordGrammar.hom_ext
  intro i
  cases i using Fin.cases
  · funext e; cases e <;> rfl
  · exact Fin.elim0 ‹_›

end VertexString

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

namespace VertexString

section
variable {n : ℕ} {i j : Fin (n+1)} {a b : Fin n}

def steps (i j : Fin (n+1)) : List (Fin n) :=
  List.ofFn fun k : Fin (j.val - i.val) => ⟨i.val + k.val, by omega⟩

theorem length_steps (i j : Fin (n+1)) :
    (steps i j).length = j.val - i.val :=
  List.length_ofFn

theorem get_steps (i j : Fin (n+1)) (k : ℕ) (hk : k < (steps i j).length) :
    ((steps i j)[k]).val = i.val + k := by simp [steps]

theorem mem_steps :
    a ∈ steps i j ↔ i.val ≤ a.val ∧ a.val < j.val := by
  rw [steps, List.mem_ofFn]
  constructor
  · rintro ⟨k,rfl⟩
    change i.val ≤ i.val + k.val ∧ i.val + k.val < j.val
    omega
  · exact fun _ => ⟨⟨a.val-i.val,by omega⟩, Fin.ext (by simp; omega)⟩

theorem steps_sorted (i j : Fin (n+1)) : (steps i j).Pairwise (· < ·) :=
  List.pairwise_ofFn.mpr fun _ _ h => Nat.add_lt_add_left h _

theorem steps_nodup (i j : Fin (n+1)) : (steps i j).Nodup :=
  (steps_sorted i j).imp (fun h => ne_of_lt h)

theorem steps_nil (h : j ≤ i) : steps i j = [] :=
  List.length_eq_zero_iff.mp ((length_steps ..).trans (Nat.sub_eq_zero_of_le h))

theorem steps_self (i : Fin (n+1)) : steps i i = [] :=
  steps_nil le_rfl

theorem steps_one (a : Fin n) : steps a.castSucc a.succ = [a] :=
  List.ext_getElem (by simp [length_steps]) (fun k _ hk => by
    have : k = 0 := by simpa using hk
    subst k
    exact Fin.ext (by rw [get_steps]; rfl))

theorem append_steps {k} (h₁ : i ≤ j) (h₂ : j ≤ k) :
    steps i j ++ steps j k = steps i k := by
  apply List.ext_getElem
  · rw [List.length_append, length_steps,length_steps,length_steps]
    omega
  intro a _ _
  rw [List.getElem_append]
  split
  · exact Fin.ext (by rw [get_steps,get_steps])
  · next ha =>
    exact Fin.ext (by rw [get_steps,get_steps]; rw [length_steps] at *; omega)

theorem map_steps_of {m} {i' j' : Fin (m+1)} (r : Fin n → Fin m)
    (size : j.val-i.val = j'.val-i'.val)
    (gap : ∀ k : Fin n, i.val ≤ k.val → k.val < j.val →
      (r k).val + i.val = k.val + i'.val) :
    (steps i j).map r = steps i' j' := by
  apply List.ext_getElem (by rw [List.length_map,length_steps,length_steps,size])
  intro k h₁ _
  rw [List.getElem_map]
  rw [List.length_map] at h₁
  have := get_steps i j k h₁
  have bound : k < j.val - i.val := (length_steps i j).symm ▸ h₁
  have := gap ((steps i j)[k]) (by omega) (by omega)
  apply Fin.ext
  rw [get_steps]
  omega

theorem flatMap_steps {m} (r : Fin (n+1) → Fin (m+1)) (hr : Monotone r)
    (h : i ≤ j) :
    (steps i j).flatMap (fun k => steps (r k.castSucc) (r k.succ)) =
      steps (r i) (r j) := by
  induction j,h using between i with
  | base => rw [steps_self,steps_self];rfl
  | step k h ih =>
    rw [← append_steps h k.castSucc_lt_succ.le,List.flatMap_append,ih,
      steps_one,List.flatMap_singleton,append_steps (hr h) (hr k.castSucc_lt_succ.le)]

theorem reverse_steps (i j : Fin (n+1)) :
    (steps i j).reverse.map Fin.rev = steps j.rev i.rev := by
  apply List.ext_getElem
  · rw [List.length_map,List.length_reverse,length_steps,length_steps]
    unfold Fin.rev
    simp only
    omega
  intro k _ hk
  rw [List.getElem_map,List.getElem_reverse]
  apply Fin.ext
  rw [get_steps]
  simp only [Fin.val_rev,get_steps,length_steps]
  rw [length_steps] at hk
  simp only [Fin.val_rev] at hk
  omega
end

variable {s : Seam} {l m : VertexString s.Node}
open WordGrammar

/-- Transport an edge along a color equality. -/
def castEdge {C : Type*} [WordGrammar C] {c d : C}
    (e : c = d) (k : Edge c) : Edge d :=
  e ▸ k

theorem word_castColor {C : Type*} [WordGrammar C] {x : TermContext C} {c d : C}
    (v : WordTerm x c) (e : c = d) (k : Edge c) :
    (v.castColor e).word (castEdge e k) = v.word k := by subst d; rfl

theorem word_asVar {C : Type*} [WordGrammar C] {x : TermContext C}
    (i : x.Pos) (c) (e : x.color i = c) (k : Edge c) :
    (WordTerm.asVar x i c e).word k = [.var i (castEdge e.symm k)] := by subst c; rfl

/-- A edge. -/
abbrev gapEdge (l : VertexString s.Node) (i : l.Gap) : Edge (l.barContext.color i.castSucc) :=
  castEdge (l.barContext_gap i).symm ()

abbrev endEdge (l : VertexString s.Node) (b : Bool) : Edge (l.barContext.color l.top) :=
  castEdge l.barContext_top.symm b

abbrev gapLetter (l : VertexString s.Node) (i : l.Gap) : Letter l.barContext :=
  .var i.castSucc (l.gapEdge i)

abbrev endLetter (l : VertexString s.Node) (b : Bool) : Letter l.barContext :=
  .var l.top (l.endEdge b)

theorem universalTerms_run_word (l : VertexString s.Node) (i j : l.Pos) (h : i ≤ j) :
    (l.universalTerms.run i j h).word () = (steps i j).map l.gapLetter := by
  induction j,h using between i with
  | base => rw [l.universalTerms.unit,steps_self]; rfl
  | step k h ih =>
    rw [← l.universalTerms.stack _ _ _ h k.castSucc_lt_succ.le,← append_steps h k.castSucc_lt_succ.le]
    change _ ++ (l.universalTerms.edgeTerm k).word () = _
    rw [ih, edgeTerm_universalTerms, word_asVar, List.map_append, steps_one]
    rfl

theorem universalTerms_back_word (l : VertexString s.Node) (i j : l.Pos) (b : Bool) :
    (l.universalTerms.back i j).word b =
      if b then
        (steps i l.top).map l.gapLetter ++ [l.endLetter true]
      else
        l.endLetter false :: (steps 0 j).map l.gapLetter := by
  rw [← l.universalTerms.right _ 0 _ (Fin.zero_le _),← l.universalTerms.left _ l.top _ (Fin.le_last _)]
  change (((l.universalTerms.run _ _ _).left l.universalTerms.last).right _).word _ = _
  rw [last_universalTerms]
  cases b <;> simp [WordTerm.left,WordTerm.right,universalTerms_run_word,word_asVar,endLetter,endEdge]

theorem barContext_barMap_gap (f : l ⟶ m) (i : m.Gap) :
    ((barMap f).underlying.term i.castSucc).word (m.gapEdge i) =
      (steps (f i.castSucc) (f i.succ)).map l.gapLetter := by
  change (WordTerm.terms (barMap f).underlying i.castSucc).word (castEdge (m.barContext_gap i).symm ()) = _
  rw [terms_barMap,BarTerms.toTuple_gap,word_castColor]
  induction f using selection
  exact universalTerms_run_word ..

theorem barContext_barMap_top (f : l ⟶ m) (b : Bool) :
    ((barMap f).underlying.term m.top).word (m.endEdge b) =
      if b then
        (steps (f m.top) l.top).map l.gapLetter ++ [l.endLetter true]
      else
        l.endLetter false :: (steps 0 (f 0)).map l.gapLetter := by
  change (WordTerm.terms (barMap f).underlying m.top).word (castEdge m.barContext_top.symm b) = _
  rw [terms_barMap,BarTerms.toTuple_top,word_castColor]
  induction f using selection
  exact universalTerms_back_word ..

/-- Extensionality on these slots. -/
theorem barContext_arrow_ext {x : TermContext s.Color} {f g : x ⟶ l.barContext}
    (gap : ∀ i : l.Gap, (f.term i.castSucc).word (l.gapEdge i) =
      (g.term i.castSucc).word (l.gapEdge i))
    (last : ∀ b, (f.term l.top).word (l.endEdge b) =
      (g.term l.top).word (l.endEdge b)) :
    f = g := by
  have onto {c d : s.Color} (e : c = d) : Function.Surjective (castEdge e) := by
    subst e; exact Function.surjective_id
  refine WordGrammar.hom_ext fun i => ?_
  induction i using Fin.lastCases with
  | last =>
    funext k
    obtain ⟨b,rfl⟩ := onto l.barContext_top.symm k
    exact last b
  | cast i =>
    funext k
    obtain ⟨_,rfl⟩ := onto (l.barContext_gap i).symm k
    exact gap i

end VertexString

end

end OAI.CategoryTheory.DG
