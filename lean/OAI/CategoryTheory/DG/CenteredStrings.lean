import OAI.CategoryTheory.DG.DiagramRecursion
import OAI.CategoryTheory.DG.StringSplitting

/-!
Vertex strings with an optional center carry a recursion for lifting algebra and module diagrams.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

namespace RepLift.Recursion

variable {J : Type*} [Category* J] (R : Recursion J)

theorem uniqueRules_of
    (has : R.HasRules)
    (epi_c : ∀ {x} h, Epi (R.pullStep (x := x) h))
    (mono_e : ∀ {y} h, Mono (R.pushStep (x := y) h))
    (cross : ∀ {x y} (_ : x ⟶ y), R.CanPush x → ¬ R.CanPull y)
    (from_c : ∀ {x y} h (_ : R.trg (x := x) h ⟶ y), ¬ R.CanPull y)
    (into_e : ∀ {x y} h (_ : x ⟶ R.src (x := y) h), ¬ R.CanPush x)
    (apart : ∀ {x y} (h : R.CanPull x) (k : R.CanPush y)
      (f : R.trg h ⟶ y) (g : x ⟶ R.src k), R.pullStep h ≫ f ≠ g ≫ R.pushStep k) :
    R.UniqueRules := by
  refine ⟨has, ?_⟩
  intro x y f r s
  cases r <;> cases s <;> try rfl
  case base.pre hx _ h _ _ => exact (hx.1 h).elim
  case base.post _ hy h _ _ => exact (hy.2 h).elim
  case base.source hx _ h => exact (hx.2 h).elim
  case base.target _ hy h => exact (hy.1 h).elim
  case pre.base h _ _ hx _ => exact (hx.1 h).elim
  case post.base h _ _ _ hy => exact (hy.2 h).elim
  case source.base h hx _ => exact (hx.2 h).elim
  case target.base h _ hy => exact (hy.1 h).elim
  case pre.pre h g w _ g' w' =>
    let := epi_c h
    obtain rfl := (cancel_epi (R.pullStep h)).mp (w.trans w'.symm)
    rfl
  case post.post h g w _ g' w' =>
    let := mono_e h
    obtain rfl := (cancel_mono (R.pushStep h)).mp (w.trans w'.symm)
    rfl
  case pre.post _ _ w _ _ w' => exact (apart _ _ _ _ (w.trans w'.symm)).elim
  case post.pre _ _ w _ _ w' => exact (apart _ _ _ _ (w'.trans w.symm)).elim
  case source.target h k => exact (cross f h k).elim
  case target.source h k => exact (cross f k h).elim
  case pre.source h _ _ k => exact (R.apart h k).elim
  case pre.target _ g _ k => exact (from_c _ g k).elim
  case post.source _ g _ k => exact (into_e _ g k).elim
  case post.target h _ _ k => exact (R.apart k h).elim
  case source.pre k h _ _ => exact (R.apart h k).elim
  case target.pre k _ g _ => exact (from_c _ g k).elim
  case source.post k _ g _ => exact (into_e _ g k).elim
  case target.post k h _ _ => exact (R.apart k h).elim

end RepLift.Recursion

namespace RepLift

structure CenteredString (m : Bool) (V : Type) where
  size : ℕ
  color : Fin size → V
  center : Bool
  closed : size = 0 → center = true ∧ m = true

namespace CenteredString

variable {m : Bool} {V W : Type} {x y z : CenteredString m V}

abbrev Pos (x : CenteredString m V) := Fin x.size

structure Hom (x y : CenteredString m V) where
  idx : y.Pos → x.Pos
  mono : Monotone idx
  preservesColor (i : y.Pos) : x.color (idx i) = y.color i
  use : y.center = false → x.center = false
  first : y.center = false → ∀ i : y.Pos, i.val = 0 → (idx i).val = 0
  last : m = false → ∀ i : y.Pos, i.val + 1 = y.size → (idx i).val + 1 = x.size

instance : Category (CenteredString m V) where
  Hom := Hom
  id _ := ⟨id, monotone_id, fun _ => rfl, id, fun _ _ => id, fun _ _ => id⟩
  comp f g := ⟨f.idx ∘ g.idx, f.mono.comp g.mono,
    fun i => (f.preservesColor _).trans (g.preservesColor i),
    f.use ∘ g.use,
    fun h i => (f.first (g.use h) _) ∘ (g.first h i),
    fun h i => (f.last h _) ∘ (g.last h i)⟩

lemma hom_ext {f g : x ⟶ y} (h : ∀ i, f.idx i = g.idx i) : f = g := by
  cases f; cases g; cases funext h; rfl

lemma comp_idx (f : x ⟶ y) (g : y ⟶ z) (i) :
    (f ≫ g).idx i = f.idx (g.idx i) := rfl

/-- Normal rather than closed stage. -/
abbrev path (m center : Bool) (x : VertexString V) : CenteredString m V :=
  ⟨_, x.color, center, by simp⟩

abbrev plain (m : Bool) := path (V := V) m false

/-- Closed stage. -/
abbrev tip (p : Fin 0 → V := Fin.elim0) : CenteredString true V :=
  ⟨0, p, true, fun _ => ⟨rfl, rfl⟩⟩

abbrev endHom (x : CenteredString true V) (p : Fin 0 → V) : x ⟶ tip p :=
  ⟨Fin.elim0, fun i => Fin.elim0 i, (fun i => Fin.elim0 i), (fun h => nomatch h),
    (fun h => nomatch h), (fun h => nomatch h)⟩

instance (x : CenteredString true V) (p : Fin 0 → V) : Unique (x ⟶ tip p) :=
  ⟨⟨endHom x p⟩, fun _ => hom_ext (fun i => Fin.elim0 i)⟩

/-- Change vertices. -/
def relabel (m : Bool) (j : V → W) : CenteredString m V ⥤ CenteredString m W where
  obj x := { x with color := j ∘ x.color }
  map f := { f with preservesColor := fun i => congrArg j (f.preservesColor i) }
  map_id _ := rfl
  map_comp _ _ := rfl

namespace Path

variable {k l : VertexString V} {c d : Bool}

abbrev ofStringMap (f : k ⟶ l) (use : d = false → c = false)
    (first : d = false → f 0 = 0)
    (last : m = false → f l.top = k.top) :
    path m c k ⟶ path m d l :=
  ⟨f, f.mono, f.preservesColor, use,
    by
      intro h i hi
      obtain rfl : (i : l.Pos) = 0 := Fin.ext hi
      exact congrArg Fin.val (first h),
    by
      intro h i hi
      obtain rfl : (i : l.Pos) = l.top := Fin.ext (Nat.succ.inj hi)
      change (f l.top).val + 1 = _
      rw [last h]; rfl⟩

abbrev plainHom (f : VertexString.ActiveMap m k l) : plain m k ⟶ plain m l :=
  ofStringMap f.hom id (fun _ => f.first) f.final_of

end Path

def CanPull (x : CenteredString m V) : Prop := x.center = false ∧ (x.size = 1 → m = true)

def CanPush (x : CenteredString m V) : Prop := x.center = true ∧ x.size ≠ 0

lemma pos (hx : x.center = false) : 0 < x.size := by
  by_contra! h
  rw [(x.closed (Nat.eq_zero_of_le_zero h)).1] at hx
  cases hx

abbrev tailIndex (x : CenteredString m V) (i : Fin (x.size - 1)) : x.Pos :=
  ⟨i.val + 1, by omega⟩

abbrev tail (hx : CanPull x) : CenteredString m V :=
  ⟨x.size - 1, x.color ∘ x.tailIndex, true,
    fun h => ⟨rfl, hx.2 (by have := pos hx.1; omega)⟩⟩

abbrev pullStep (hx : CanPull x) : x ⟶ tail hx :=
  ⟨x.tailIndex, fun _ _ => Nat.succ_le_succ, fun _ => rfl, fun _ => hx.1,
    fun h => False.elim (Bool.noConfusion (show true = false from h)),
    by
      intro _ i hi
      change _ = x.size - 1 at hi
      change i.val + 1 + 1 = x.size
      omega⟩

abbrev src (hx : CanPush x) : CenteredString m V :=
  ⟨x.size, x.color, false, fun h => (hx.2 h).elim⟩

abbrev pushStep (hx : CanPush x) : src hx ⟶ x :=
  ⟨id, monotone_id, fun _ => rfl, fun _ => rfl,
    fun _ _ => id, fun _ _ => id⟩

def recursion (m : Bool) (V : Type) : Recursion (CenteredString m V) where
  CanPull := CanPull
  CanPush := CanPush
  apart hx hy := Bool.noConfusion (hx.1.symm.trans hy.1)
  trg := tail
  pullStep := pullStep
  src := src
  pushStep := pushStep
  deg x := 2 * x.size + x.center.toNat
  pull_decreases := by
    intro x hx
    have := pos hx.1
    change 2 * (x.size-1) + 1 < _
    omega
  push_decreases := by
    intro x hx
    simp [hx.1]

instance (hx : CanPull x) : Epi (pullStep hx) := by
  constructor
  intro z f g h
  apply hom_ext
  intro i
  exact Fin.ext (Nat.succ.inj (congrArg (fun k => (Hom.idx k i).val) h))

instance (hx : CanPush x) : Mono (pushStep hx) := by
  constructor
  intro z f g h
  apply hom_ext
  intro i
  exact congrArg (fun k : z ⟶ x => Hom.idx k i) h

def liftPull (hx : CanPull x) (f : x ⟶ y) (cy : y.center = true)
    (h : ∀ i, 0 < (f.idx i).val) : tail hx ⟶ y where
  idx i := ⟨(f.idx i).val - 1, by change _ < x.size - 1; have := h i; omega⟩
  mono _ _ hij := Nat.sub_le_sub_right (f.mono hij) 1
  preservesColor i := by
    refine Eq.trans ?_ (f.preservesColor i)
    apply congrArg x.color
    exact Fin.ext (Nat.sub_add_cancel (h i))
  use hy := Bool.noConfusion (cy.symm.trans hy)
  first hy := Bool.noConfusion (cy.symm.trans hy)
  last hm i hi := by
    have := h i
    have := f.last hm i hi
    change (f.idx i).val - 1 + 1 = x.size - 1
    omega

lemma c_lift (hx : CanPull x) (f : x ⟶ y) (cy : y.center = true)
    (h : ∀ i, 0 < (f.idx i).val) :
    pullStep hx ≫ liftPull hx f cy h = f :=
  hom_ext fun i => Fin.ext (Nat.sub_add_cancel (h i))

abbrev liftPush (hy : CanPush y) (f : x ⟶ y) (cx : x.center = false)
    (h : ∀ i : y.Pos, i.val = 0 → (f.idx i).val = 0) :
    x ⟶ src hy :=
  ⟨f.idx, f.mono, f.preservesColor, fun _ => cx, fun _ => h, f.last⟩

lemma center_or_end (cx : x.center = true) (hx : ¬ CanPush x) : x.size = 0 := by
  by_contra h; exact hx ⟨cx, h⟩

lemma plain_or_start (cx : x.center = false) (hx : ¬ CanPull x) :
    x.size = 1 ∧ m = false := by
  by_contra! h
  exact hx ⟨cx, by simpa using h⟩

lemma tip_base (hx : x.size = 0) : (recursion m V).Base x :=
  ⟨fun hc => Bool.noConfusion ((x.closed hx).1.symm.trans hc.1), fun he => he.2 hx⟩

lemma plain_base (cx : x.center = false) (hx : x.size = 1) (hm : m = false) :
    (recursion m V).Base x :=
  ⟨fun hc => Bool.noConfusion (hm.symm.trans (hc.2 hx)),
    fun he => Bool.noConfusion (cx.symm.trans he.1)⟩

lemma rules (m : Bool) (V : Type) : (recursion m V).HasRules := by
  intro x y f
  by_cases xs : CanPush x
  · exact ⟨.source xs⟩
  by_cases yt : CanPull y
  · exact ⟨.target yt⟩
  by_cases cx : x.center = true
  · have hx := center_or_end cx xs
    have hy : y.size = 0 := by
      by_contra h
      have := (f.idx ⟨0, by omega⟩).isLt
      omega
    exact ⟨.base (tip_base hx) (tip_base hy)⟩
  have cx : x.center = false := by simpa using cx
  cases cy : y.center
  · obtain ⟨hy, hm⟩ := plain_or_start cy yt
    have hx : x.size = 1 := by
      let i : y.Pos := ⟨0, by omega⟩
      rw [← f.last hm i hy.symm, f.first cy i rfl]
    exact ⟨.base (plain_base cx hx hm) (plain_base cy hy hm)⟩
  · by_cases h : ∀ i, 0 < (f.idx i).val
    · have hc : CanPull x := by
        by_contra k
        obtain ⟨hx, hm⟩ := plain_or_start cx k
        have hy : y.size ≠ 0 := fun ey => Bool.noConfusion (hm.symm.trans (y.closed ey).2)
        have := h ⟨0, by omega⟩
        omega
      exact ⟨.pre hc _ (c_lift hc f cy h)⟩
    · obtain ⟨i, hi⟩ := not_forall.mp h
      have he : CanPush y := ⟨cy, by have := i.isLt; omega⟩
      have fi : ∀ k : y.Pos, k.val = 0 → (f.idx k).val = 0 := by
        intro k hk
        have : (f.idx k).val ≤ (f.idx i).val := f.mono (show k.val ≤ i.val by omega)
        omega
      exact ⟨.post he (liftPush he f cx fi) rfl⟩

lemma uniqueRules (m : Bool) (V : Type) : (recursion m V).UniqueRules := by
  refine Recursion.uniqueRules_of _ (rules m V)
    (fun h => inferInstanceAs (Epi (pullStep h))) (fun h => inferInstanceAs (Mono (pushStep h)))
    (fun f hx hy => Bool.noConfusion (hx.1.symm.trans (f.use hy.1)))
    (fun _ f hy => Bool.noConfusion (show true = false from f.use hy.1))
    (fun _ f hx => Bool.noConfusion (hx.1.symm.trans (f.use rfl)))
    ?_
  intro x y hx hy f g w
  let i : y.Pos := ⟨0, Nat.pos_of_ne_zero hy.2⟩
  have t := congrArg (fun k => (Hom.idx k i).val) w
  change (f.idx i).val + 1 = (g.idx i).val at t
  rw [g.first rfl i rfl] at t
  omega

lemma algebra_size_ne_zero (x : CenteredString false V) : x.size ≠ 0 :=
  fun h => Bool.noConfusion (x.closed h).2

lemma algebra_base_iff {x : CenteredString false V} :
    (recursion false V).Base x ↔ x.center = false ∧ x.size = 1 := by
  refine ⟨fun h => ?_, fun h => plain_base h.1 h.2 rfl⟩
  cases cx : x.center with
  | true => exact (algebra_size_ne_zero x (center_or_end cx h.2)).elim
  | false => exact ⟨rfl, (plain_or_start cx h.1).1⟩

lemma module_base {x : CenteredString true V} :
    (recursion true V).Base x ↔ x.size = 0 := by
  refine ⟨fun h => ?_, tip_base⟩
  cases cx : x.center with
  | false => exact Bool.noConfusion (plain_or_start cx h.1).2
  | true => exact center_or_end cx h.2

abbrev start (p : V) : CenteredString false V :=
  plain false (.one p)

lemma start_base (p : V) : (recursion false V).Base (start p) :=
  plain_base rfl rfl rfl

lemma start_eq {x : CenteredString false V} (hx : (recursion false V).Base x) :
    ∃ p, x = start p := by
  obtain ⟨cx, e⟩ := algebra_base_iff.mp hx
  obtain ⟨s, p, c, h⟩ := x
  cases e; cases cx
  refine ⟨p 0, congrArg (fun q => CenteredString.mk 1 q false h) ?_⟩
  exact funext (fun i => congrArg p (Subsingleton.elim i 0))

lemma tip_eq {x : CenteredString true V} (hx : (recursion true V).Base x) (p) :
    x = tip p := by
  have e := module_base.mp hx
  have c := (x.closed e).1
  obtain ⟨s, q, cen, h⟩ := x
  cases e; cases c
  have eq : q = p := funext (fun i => Fin.elim0 i)
  subst eq; rfl

lemma base_discrete (hx : (recursion m V).Base x) (hy : (recursion m V).Base y)
    (f : x ⟶ y) : ∃ h : x = y, f = eqToHom h := by
  cases m
  · obtain ⟨p, rfl⟩ := start_eq hx
    obtain ⟨q, rfl⟩ := start_eq hy
    obtain rfl : p = q := f.preservesColor (⟨0, by exact Nat.zero_lt_succ 0⟩)
    exact ⟨rfl, hom_ext (fun _ => @Subsingleton.elim (Fin 1) _ _ _)⟩
  · cases tip_eq hx Fin.elim0
    cases tip_eq hy Fin.elim0
    exact ⟨rfl, Subsingleton.elim _ _⟩

lemma relabel_base (j : V → W) (hx : (recursion m V).Base x) :
    (recursion m W).Base ((relabel m j).obj x) := hx

end CenteredString
end RepLift

end

end OAI.CategoryTheory.DG
