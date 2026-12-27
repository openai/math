module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species.Exact
public import OAI.NumberTheory.BirchSwinnertonDyer.Blocks

/-!
Reading powers of the one-letter species (the unit object moved to each
singleton). Power array coordinates are words in the alphabet ℕ,
indexed by tensor positions. Coordinates with repeated letters are present
in the shape but the numerator is zero there.

Coordinates correspond to assignments into ℕ.
For the taking-out of a subfamily, we track the action of
the coherence isomorphism on both Tokens and these coordinates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory BSD.SharedCat

def Shape.letter : Shape where
  carrier := ℕ
  supp n := {n}
  finite s := Finite.of_injective (fun k => (⟨k.val, k.property (Finset.mem_singleton_self _)⟩ : s))
    (fun _ _ h => Subtype.ext (show (_ : ℕ) = _ from (Subtype.mk.inj h)))
  bound := ⟨1, by simp⟩
  move σ := σ
  supp_move _ _ := by simp
  move_id _ := rfl
  move_trans _ _ _ := rfl
  move_congr n h := h (Finset.mem_singleton_self _)

@[simp] lemma supp_letter (n : ℕ) : Shape.letter.supp n = {n} := rfl
@[simp] lemma move_letter (σ : Equiv.Perm ℕ) (n : ℕ) : Shape.letter.move σ n = σ n := rfl

variable {M : Type*} [AddCommGroup M] [Language M]

variable (M) in
def seed : Obj M := ⟨.letter, ⊤, ⊥, bot_le⟩

variable [Rank M]
variable {X Y Z W : Obj M}

lemma den_tensor (hx : X.den = ⊥) (hy : Y.den = ⊥) : (X ⊗ Y).den = ⊥ := by
  change X.den.box Y.num ⊔ X.num.box Y.den = ⊥
  simp [hx, hy]

variable {ι κ : Type}

variable (M) in
def word (l : List ι) : Obj M := tensorList (fun _ => seed M) l

variable (M) in
def powers (ι : Type) [Finite ι] := tensorPi (fun _ : ι => seed M)

lemma den_powers [Finite ι] : (powers M ι).den = ⊥ := by
  suffices ∀ l : List ι, (word M l).den = ⊥ from this _
  intro l
  induction l with
  | nil => rfl
  | cons i l ih => exact den_tensor (X := seed M) (Y := word M l) rfl ih

open Classical
variable (M)

def coords : (l : List ι) → (ι → ℕ) → (word M l).shape
  | [], _ => ()
  | i::l, p => (p i, coords l p)

lemma eq_coords (l : List ι) (p q : ι → ℕ) :
    coords M l p = coords M l q ↔ ∀ i ∈ l, p i = q i := by
  induction l with
  | nil => simp [coords]
  | cons i l ih =>
    rw [coords,coords]
    exact (Prod.mk.injEq ..).to_iff.trans ((and_congr_right fun _ => ih).trans (by
      simp only [List.mem_cons, forall_eq_or_imp]))

lemma extend_coord {l : List ι} {i : ι} (hi : i ∉ l) (n : ℕ) (p : ι → ℕ) :
    ∃ q : ι → ℕ, q i = n ∧ coords M l q = coords M l p :=
  ⟨Function.update p i n, Function.update_self ..,
    (eq_coords ..).mpr fun _ hj => Function.update_of_ne (by rintro rfl; exact hi hj) ..⟩

lemma coords_surjective {l : List ι} (h : l.Nodup) :
    Function.Surjective (coords M l) := by
  induction l with
  | nil => exact fun _ => ⟨fun _ => 0, rfl⟩
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp h
    rintro ⟨n,k⟩
    obtain ⟨p,rfl⟩ := ih hl k
    obtain ⟨q,rfl,eq⟩ := extend_coord M hi n p
    exact ⟨q,by rw [← eq]; rfl⟩

lemma coords_supp (l : List ι) (p : ι → ℕ) (n : ℕ) :
    n ∈ (word M l).shape.supp (coords M l p) ↔ ∃ i ∈ l, n = p i := by
  induction l with
  | nil =>
    change n ∈ (∅ : Finset ℕ) ↔ _
    simp
  | cons i l ih =>
    change n ∈ {p i} ∪ (word M l).shape.supp (coords M l p) ↔ _
    simp [ih]


lemma mem_word {l : List ι} (h : l.Nodup) (x : (word M l).arr) :
    x ∈ (word M l).num ↔
      ∀ p, ¬ Set.InjOn p {i | i ∈ l} → x (coords M l p) = 0 := by
  induction l with
  | nil => exact ⟨fun _ => by simp, fun _ => Cut.mem_top _⟩
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp h
    have e (p : ι → ℕ) : Set.InjOn p {j | j ∈ i::l} ↔ Set.InjOn p {j | j ∈ l} ∧
        Disjoint {p i} ((word M l).shape.supp (coords M l p)) := by
      rw [show {j | j ∈ i::l} = insert i {j | j ∈ l} by ext; simp,
        Set.injOn_insert (show i ∉ {j | j ∈ l} from hi), Finset.disjoint_singleton_left, coords_supp]
      simp [Set.mem_image, eq_comm]
    change x ∈ (seed M).num.box (word M l).num ↔ _
    simp only [e, coords]
    constructor
    · intro hx p hp
      by_cases hi : Set.InjOn p {j | j ∈ l}
      · exact hx.overlap _ _ (fun he => hp ⟨hi,he⟩)
      · exact (ih hl _).mp (hx.row _) p hi
    · intro hx
      refine ⟨fun _ => Cut.mem_top _, fun n => (ih hl _).mpr ?_, ?_⟩
      · intro p hp
        obtain ⟨q,rfl,e⟩ := extend_coord M hi n p
        rw [← e]
        exact hx q (fun h => hp (h.1.congr (fun _ => (eq_coords ..).mp e _)))
      · rintro n k hk
        obtain ⟨p,h⟩ := coords_surjective M (List.nodup_cons.mpr ⟨hi,hl⟩) (n,k)
        cases h
        exact hx p (fun h => hk h.2)


section
variable [Finite ι]

def coord : (ι → ℕ) ≃ (powers M ι).shape :=
  Equiv.ofBijective (coords M (tensorPi.indices ι))
    ⟨fun _ _ h => funext fun i => (eq_coords ..).mp h _ (tensorPi.mem_indices i),
      coords_surjective M tensorPi.indices_nodup⟩

lemma mem_num (x : (powers M ι).arr) :
    x ∈ (powers M ι).num ↔ ∀ p, ¬ Function.Injective p → x (coord M p) = 0 := by
  have h := mem_word M tensorPi.indices_nodup x
  simpa only [tensorPi.mem_indices, _root_.Set.ofPred_true, Set.injOn_univ] using! h

lemma supp_coord (p : ι → ℕ) (n : ℕ) :
    n ∈ (powers M ι).shape.supp (coord M p) ↔ ∃ i, n = p i :=
  (coords_supp M _ p n).trans (by simp [tensorPi.mem_indices])

lemma move_coord (σ : Equiv.Perm ℕ) (p : ι → ℕ) :
    (powers M ι).shape.move σ (coord M p) = coord M (σ ∘ p) := by
  suffices ∀ l, (word M l).shape.move σ (coords M l p) = coords M l (σ ∘ p) from this _
  intro l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [coords, coords, ← ih]
    rfl

end

/-! ## Permuting letters

Expressions processing tokens and coordinates in parallel.
-/

structure Expr (ι : Type) where
  obj : Obj M
  token : (ι → Token (seed M)) → Token obj
  pos : (ι → ℕ) → obj.shape

def exprList (l : List ι) : Expr M ι :=
  ⟨word M l, fun x => Token.list x l, coords M l⟩


namespace Expr

open Tensor

def atom (i : ι) : Expr M ι :=
  ⟨seed M, (· i), (· i)⟩

variable {M}

def reindex (a : Expr M ι) (f : ι → κ) : Expr M κ :=
  ⟨a.obj, fun x => a.token (x ∘ f), fun p => a.pos (p ∘ f)⟩

def pair (a b : Expr M ι) : Expr M ι where
  obj := a.obj ⊗ b.obj
  token x := (a.token x).tensor (b.token x)
  pos p := (a.pos p, b.pos p)

def Reaches (a b : Expr M ι) : Prop :=
  ∃ (f : a.obj ⟶ b.obj), ∃ v, Acts f v ∧
    (∀ p, v.idx (b.pos p) = a.pos p) ∧
    (∀ x, Token.ap f (a.token x) = b.token x)

variable {a b c : Expr M ι}

lemma Reaches.refl (a : Expr M ι) : Reaches a a :=
  ⟨_,_,Acts.id _, fun _ => rfl, fun _ => by simp⟩

lemma Reaches.trans (h : Reaches a b) (h' : Reaches b c) :
    Reaches a c := by
  obtain ⟨f,v,A,P,T⟩ := h
  obtain ⟨g,w,B,Q,U⟩ := h'
  exact ⟨_,_, A.comp B, fun p => (congrArg v.idx (Q p)).trans (P p),
    fun _ => by simp [T,U]⟩



lemma Reaches.left (h : Reaches b c) (a : Expr M ι) :
    Reaches (a.pair b) (a.pair c) := by
  obtain ⟨f,v,A,P,T⟩ := h
  exact ⟨a.obj ◁ f,_, A.wl _, fun p => Prod.ext rfl (P p),
    fun x => (Token.ap_whiskerLeft ..).trans (congrArg _ (T x))⟩

lemma Reaches.right (h : Reaches a b) (c : Expr M ι) :
    Reaches (a.pair c) (b.pair c) := by
  obtain ⟨f,v,A,P,T⟩ := h
  exact ⟨f ▷ c.obj,_, A.wr _, fun p => Prod.ext (P p) rfl,
    fun x => (Token.ap_whiskerRight ..).trans (congrArg (Token.tensor · _) (T x))⟩

variable (a b c)

lemma swap : Reaches (a.pair b) (b.pair a) :=
  ⟨(β_ a.obj b.obj).hom,_, swap_acts .., fun _ => rfl,
    fun _ => Token.ap_braiding_hom ..⟩

lemma assoc : Reaches ((a.pair b).pair c) (a.pair (b.pair c)) :=
  ⟨(α_ a.obj b.obj c.obj).hom,_, assoc_acts .., fun _ => rfl,
    fun _ => Token.ap_associator_hom ..⟩

lemma unassoc : Reaches (a.pair (b.pair c)) ((a.pair b).pair c) :=
  ⟨(α_ a.obj b.obj c.obj).inv,_, assoc_inv_acts .., fun _ => rfl,
    fun _ => Token.ap_associator_inv ..⟩

lemma unit : Reaches a ((exprList M []).pair a) :=
  ⟨(λ_ a.obj).inv,_, (left_ch _).acts_inv, fun _ => rfl, fun _ => Token.ap_leftUnitor_inv ..⟩


variable (M)

lemma list_perm {l m : List ι} (h : l.Perm m) :
    Reaches (exprList M l) (exprList M m) := by
  induction h with
  | nil => exact .refl _
  | cons i _ ih => exact ih.left (atom M i)
  | trans _ _ ih jh => exact ih.trans jh
  | swap i j l =>
    exact (unassoc (atom M j) (atom M i) (exprList M l)).trans
      (((swap _ _).right _).trans (assoc ..))

lemma list_append (l m : List ι) :
    Reaches (exprList M (l ++ m)) ((exprList M l).pair (exprList M m)) := by
  induction l with
  | nil => exact unit _
  | cons i l ih => exact (ih.left (atom M i)).trans (unassoc ..)

lemma list_map (f : ι → κ) (l : List ι) :
    Reaches (exprList M (l.map f)) ((exprList M l).reindex f) := by
  induction l with
  | nil => exact Reaches.refl (exprList M [])
  | cons i _ ih => exact ih.left (atom M (f i))

end Expr

open tensorPi
variable [Finite ι] [Finite κ]

lemma take_coord (f : ι ↪ κ) :
    ∃ v, Tensor.Acts (take f (fun _ => seed M)).hom v ∧
      ∀ p, v.idx (coord M (p ∘ f), coord M (p ∘ (Subtype.val : Rest f → _))) = coord M p := by
  let g : Rest f → κ := Subtype.val
  have perm : (indices κ).Perm ((indices ι).map f ++ (indices (Rest f)).map g) := by
    rw [List.perm_ext_iff_of_nodup indices_nodup]
    · intro a
      simp only [mem_indices, List.mem_append, List.mem_map, true_and, true_iff]
      by_cases h : a ∈ Set.range f
      · exact .inl h
      · exact .inr ⟨⟨a,h⟩, rfl⟩
    · apply List.Nodup.append (indices_nodup.map f.injective) (indices_nodup.map Subtype.val_injective)
      simp only [List.Disjoint, List.mem_map, mem_indices, true_and]
      rintro _ h ⟨r,rfl⟩
      exact r.property h
  obtain ⟨h,v,A,P,T⟩ := (Expr.list_perm M perm).trans ((Expr.list_append M _ _).trans
    (((Expr.list_map M f _).right _).trans ((Expr.list_map M g _).left _)))
  have e : (take f (fun _ => seed M)).hom = h :=
    Token.ext_pi fun x => (ap_take_hom ..).trans (T x).symm
  rw [e]
  exact ⟨_, A,P⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species
