module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Camera
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck.Defs

/-!
# Recording the downstairs face diagram as invariants

The tuple coordinate products upgrade this identification
to coinduction. They also imply that on refinement, we get
exactly the families invariant under the former kernel:
we can use the same coarse tuple position to organize the products.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open P2 SharedCat
open scoped Cut Classical
universe v u
variable {I : Type} {p : Nat.Primes}

open Mobile

variable {C : Type u} [Category.{v} C]
variable [Abelian C]

namespace Camera
variable {J : Finset ℝ} {A : C} {W V : Coloring}
variable (N : Camera J I p A)
variable {P Q R : Runs I p} {s t : Faces J} {a b : ℝ → Tile p W}
variable {i j : ℝ} {d e : Wind I}

structure Mount (spin : WeilGroup p →* N.Op) (W : Coloring)
    (X : Diagram J (Pro C)) where
  trivial {w} : w ∈ W.kernel p → spin w = 1
  inc : X ⟶ N.whole W
  invariant (w) : inc ≫ N.turn spin W w = inc
  mono (s : Faces J) : Mono (inc.app s)
  factor {s : Faces J} {Z : Pro C} (y : Z ⟶ (N.whole W).obj s)
      (h : ∀ w, y ≫ (N.turn spin W w).app s = y) :
    ∃ z, z ≫ inc.app s = y

namespace Mount

attribute [local instance] mono

def root (s : Faces J) := s.property.2.choose

lemma root_mem (s : Faces J) : root s ∈ s.val := s.property.2.choose_spec

def Position (s : Faces J) (a : ℝ → Tile p W) (x : WeilGroup p) : Prop :=
  (a (root s)).slice.tile.shift x = a (root s)

variable {x y w : WeilGroup p}

lemma all_pos (s : Faces J) (a : ℝ → Tile p W) : ∃ x, Position s a x :=
  Tile.slice_inj.mp (Slice.tile_slice _)

lemma Position.same (h : Position s a x) (k : Same s a b) : Position s b x := by
  rwa [Position,← k _ (root_mem _)]

lemma Position.sh (h : Position s a x) (w) : Position s (shift a w) (x*w) := by
  unfold Position shift
  rw [Tile.shift_slice,Tile.shift_mul,h]

lemma Position.kernel (h : Position s a x) (k : Position s a y) :
    x * y⁻¹ ∈ W.kernel p := by
  let a₀ := (a (root s)).slice.tile
  have eq : a₀.shift x = a₀.shift y := Eq.trans h k.symm
  rw [← a₀.shift_eq, Tile.shift_mul, eq, Tile.shift_shift_inv]

lemma Position.left (h : Position s a x) (k : w ∈ W.kernel p) : Position s a (w*x) := by
  unfold Position
  rw [Tile.shift_mul,(Tile.shift_eq _).mpr k]
  exact h

lemma normal : (W.kernel p).Normal := by unfold Coloring.kernel; infer_instance

variable {N} {spin : WeilGroup p →* N.Op}
    {X : Diagram J (Pro C)} (M : N.Mount spin W X)
    (v : W.Push V)
    {Z : Pro C}

@[reassoc] lemma inc_turn (w) :
    M.inc.app s ≫ (N.turn spin W w).app s = M.inc.app s :=
  congrArg (fun f => f.app s) (M.invariant w)

def Match (x : WeilGroup p) (g : Z ⟶ (N.whole W).obj s)
    (z : Z ⟶ X.obj s) : Prop :=
  ∀ a, Position s (project v a) x →
    g ≫ (N.board W).atTile s a = z ≫ M.inc.app s ≫ (N.board W).atTile s a

lemma match_inc (x) (z : Z ⟶ X.obj s) :
    M.Match v x (z ≫ M.inc.app s) z :=
  fun _ _ => Category.assoc ..

variable {M v} {g g' : Z ⟶ (N.whole W).obj s} {z z' : Z ⟶ X.obj s}

lemma Match.pre (h : M.Match v x g z) {Z' : Pro C} (f : Z' ⟶ Z) :
    M.Match v x (f ≫ g) (f ≫ z) :=
  fun _ k => by rw [Category.assoc,Category.assoc,h _ k]

lemma Match.turn (h : M.Match v x g z) (e : y*w = x) :
    M.Match v y (g ≫ (N.turn spin W w).app s) z := by
  intro a k
  have k' : Position s (project v (shift a w)) x := by
    rw [project_shift,← e]; exact k.sh _
  rw [← M.inc_turn_assoc w,Category.assoc,turn_tile,← Category.assoc,h _ k',
      Category.assoc,Category.assoc]

lemma Match.unique (h : M.Match v x g z) (h' : M.Match v x g z') : z = z' := by
  rw [← cancel_mono (M.inc.app s)]
  apply Wallpaper.whole_ext
  intro a
  obtain ⟨y,k⟩ := all_pos s (project v a)
  have e := mul_inv_cancel_left y x
  rw [Category.assoc,Category.assoc, ← h.turn e a k, ← h'.turn e a k]

lemma ext_match (h : ∀ x, ∃ z, M.Match v x g z ∧ M.Match v x g' z) :
    g = g' := by
  apply Wallpaper.whole_ext
  intro a
  obtain ⟨x,k⟩ := all_pos s (project v a)
  obtain ⟨z,i,j⟩ := h x
  rw [i a k,j a k]

variable (M v)

/-- Splice families by their coarse positions. -/
private lemma splice (F : WeilGroup p → (Z ⟶ (N.whole W).obj s))
    (h : ∀ x y, x * y⁻¹ ∈ V.kernel p → F x = F y) :
    ∃ g : Z ⟶ (N.whole W).obj s, ∀ a x, Position s (project v a) x →
      g ≫ (N.board W).atTile s a = F x ≫ (N.board W).atTile s a := by
  choose y k using fun a => all_pos s (project v a)
  refine ⟨(N.board W).draw (fun a => F (y a) ≫ (N.board W).atTile s a) ?_, ?_⟩
  · intro a b e
    rw [Category.assoc,Wallpaper.same_atTile,
      h _ _ (((k a).same (e.project v)).kernel (k b))]
  · intro a x p
    rw [Wallpaper.draw_atTile,h _ _ ((k a).kernel p)]

lemma assemble (z : WeilGroup p → (Z ⟶ X.obj s))
    (h : ∀ k ∈ V.kernel p, ∀ x, z (k*x) = z x) :
    ∃ g, ∀ x, M.Match v x g (z x) := by
  obtain ⟨g,i⟩ := splice v (s := s) (fun x => z x ≫ M.inc.app s) (by
    intro x y k
    rw [← h _ k y,mul_assoc,inv_mul_cancel,mul_one])
  exact ⟨g,fun x a k => (i a x k).trans (Category.assoc ..)⟩

lemma exists_match
    (h : ∀ k ∈ V.kernel p, g ≫ (N.turn spin W k).app s = g) (x) :
    ∃ z, M.Match v x g z := by
  obtain ⟨g',e⟩ := splice v (s := s) (fun y => g ≫ (N.turn spin W (y⁻¹ * x)).app s) (by
    intro y u k
    have gk := h _ (normal.conj_mem' _ k x)
    rw [show u⁻¹ * x = (y⁻¹ * x) * (x⁻¹ * (y * u⁻¹) * x) by group, N.turn_mul _ (y⁻¹ * x),
        NatTrans.comp_app,← Category.assoc,gk])
  have inv (w) : g' ≫ (N.turn spin W w).app s = g' := by
    apply Wallpaper.whole_ext
    intro a
    obtain ⟨y,k⟩ := all_pos s (project v a)
    have k' : Position s (project v (shift a w)) (y*w) := (project_shift ..).symm ▸ k.sh _
    rw [Category.assoc,turn_tile, ← Category.assoc,e _ _ k',e _ _ k,
        Category.assoc, ← turn_tile,Category.assoc, ← Category.assoc ((N.turn _ _ _).app s),
        ← NatTrans.comp_app, ← turn_mul, show w * ((y*w)⁻¹ * x) = y⁻¹ * x by group, Category.assoc]
  obtain ⟨z,r⟩ := M.factor g' inv
  exact ⟨z,fun a k => by rw [← Category.assoc,r,e _ _ k,inv_mul_cancel,
    turn_one,NatTrans.id_app,Category.comp_id]⟩

lemma exists_here (g : Z ⟶ (N.whole W).obj s) (x) :
    ∃ z, M.Match (.id W) x g z :=
  M.exists_match _ (fun _ k => by rw [turn_trivial _ _ k (M.trivial k),
    NatTrans.id_app,Category.comp_id]) _

lemma coinduced (s : Faces J) : Deck.IsCoinduced (W.kernel p)
    (fun x => (N.turn spin W x).app s) (M.inc.app s) := by
  obtain ⟨p,hp⟩ := M.exists_here (s := s) (𝟙 _) 1
  have rect {Z : Pro C} (g : Z ⟶ (N.whole W).obj s) x :
      M.Match (.id W) x g (g ≫ (N.turn spin W x).app s ≫ p) := by
    obtain ⟨z,h⟩ := M.exists_here g x
    have k := hp.pre (g ≫ (N.turn spin W x).app s)
    rw [Category.comp_id,Category.assoc] at k
    rw [k.unique (h.turn (one_mul x))]
    exact h
  refine ⟨p, ?_, ?_, ?_⟩
  · refine Match.unique ?_ (M.match_inc (.id W) 1 (𝟙 _))
    simpa using hp.pre (M.inc.app s)
  · intro Z f g h
    exact ext_match (fun x => ⟨_,rect f x,by rw [h x]; exact rect g x⟩)
  · intro Z z hz
    obtain ⟨g,h⟩ := M.assemble (.id W) z hz
    exact ⟨g,fun x => (rect g x).unique (h x)⟩

variable {M v}
variable {M' : N.Mount spin V X}

lemma Match.refine
    (eq : M'.inc ≫ N.refineMap v = M.inc)
    {f : Z ⟶ (N.whole V).obj s}
    (h : M'.Match (.id V) x f z) :
    M.Match v x (f ≫ (N.refineMap v).app s) z := by
  intro a k
  rw [Category.assoc, ← eq,NatTrans.comp_app,Category.assoc,refine_tile]
  have ha := h (project v a) k
  rw [← Category.assoc,ha,Category.assoc,Category.assoc]

lemma refine_mono
    (eq : M'.inc ≫ N.refineMap v = M.inc)
    (s) : Mono ((N.refineMap v).app s) := by
  constructor
  intro Z f g h
  apply ext_match (M := M') (v := .id V)
  intro x
  obtain ⟨z,i⟩ := M'.exists_here f x
  obtain ⟨w,j⟩ := M'.exists_here g x
  have k := i.refine eq
  rw [h] at k
  obtain rfl := k.unique (j.refine eq)
  exact ⟨z,i,j⟩

lemma of_fixed
    (eq : M'.inc ≫ N.refineMap v = M.inc)
    (h : ∀ k ∈ V.kernel p, g ≫ (N.turn spin W k).app s = g) :
    ∃ f, f ≫ (N.refineMap v).app s = g := by
  choose z k using M.exists_match v h
  obtain ⟨f,j⟩ := M'.assemble (.id V) z (fun w hw x =>
    Match.unique (fun _ p => k _ _ (p.left hw)) (k x))
  exact ⟨f,ext_match (fun x => ⟨_,(j x).refine eq,k x⟩)⟩

/-- Coinduction passes from components to terms of the complex. -/
lemma combine {D : Type*} [Category* D] [Preadditive D]
    {ι : Type} [Preorder ι] (c : SharedCat.Cell ι) [c.HasCochain D]
    {S : Type} [Group S] (H : Subgroup S) {L Y : ι ⥤ D}
    (r : S → (Y ⟶ Y)) (j : L ⟶ Y)
    (h : ∀ i, Deck.IsCoinduced H (fun x => (r x).app i) (j.app i)) (n : ℤ) :
    Deck.IsCoinduced H (fun x => (c.cochainMap (r x)).f n) ((c.cochainMap j).f n) := by
  choose p pid pu pe using h
  let q := c.lift L n (fun i _ => c.π Y n i ≫ p i)
  have qp i (hi : c.deg i = n) : q ≫ c.π L n i = c.π Y n i ≫ p i :=
    c.lift_π _ _ _ hi
  refine ⟨q,c.π_ext L (fun i hi => ?_),?_,?_⟩
  · rw [Category.assoc,qp i hi,c.cochainMap_π_assoc,pid,Category.comp_id,Category.id_comp]
  · intro Z f g k
    refine c.π_ext Y (fun i hi => pu i _ _ (fun x => ?_))
    rw [Category.assoc,Category.assoc,
      ← c.cochainMap_π_assoc (r x),← qp i hi]
    simpa only [Category.assoc] using congrArg (· ≫ c.π L n i) (k x)
  · intro Z z hz
    choose g e using fun i => pe i (fun x => z x ≫ c.π L n i)
      (fun k hk x => by rw [hz k hk x])
    refine ⟨c.lift Y n (fun i _ => g i),fun x => c.π_ext L (fun i hi => ?_)⟩
    rw [Category.assoc,Category.assoc,qp i hi,c.cochainMap_π_assoc,
        ← Category.assoc, c.lift_π _ _ _ hi, e]

lemma terms (n : ℤ) : Deck.IsCoinduced (W.kernel p)
    (fun x => (Mobile.map (N.turn spin W x)).f n)
    ((Mobile.map M.inc).f n) :=
  combine (F J) _ (N.turn spin W) M.inc M.coinduced n

end Mount
end Camera
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
