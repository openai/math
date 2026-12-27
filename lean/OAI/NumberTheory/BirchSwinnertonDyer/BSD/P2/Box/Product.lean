module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Glue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Rep.Unit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScalarProduct
import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Products on boxes

With support assigned to axis sets, take Kronecker products and
merge boxes on disjoint sets. Coherence via the presentation labels.
-/

namespace BSD.P2.Box

open Log

variable {I ι κ : Type} {b : Budget ι} {Ω : ι → Set I}
variable {P : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ] {r : P}

variable [IsOrderedAddMonoid P] [Fresh P] [Positive r]
variable {C : Type*} [Category C] [Preadditive C] {V : Box I r ⥤ C} [Binary V]
variable {A : Type*} [Ring A] {ρ : Rep V A} {L : Plot A} {M : Support I A}

variable {s t u st tu z : Set I}
variable {D E F D' E' F' : Box I r}

section
omit [Lattice P] [Mass P ℝ] [IsOrderedAddMonoid P] [Fresh P] [Positive r]
-- Lenient notation for a box supported on a set.
abbrev On (s : Set I) (D : Box I r) : Prop := D.live ⊆ s

omit [AddCommGroup P] in
lemma On.disjoint (d : On s D) (e : On t E) (x : Forked s t z) :
    Disjoint D.live E.live := x.disjoint.mono d e

lemma On.glue (d : On s D) (e : On t E) (x : Forked s t z) :
    Glue D E (D.plus E) := glue_plus (d.disjoint e x)

lemma On.plus (d : On s D) (e : On t E) (x : Forked s t z) : On z (D.plus E) := by
  rw [On,(d.glue e x).live]
  exact Set.union_subset (d.trans x.left) (e.trans x.right)

omit [AddCommGroup P] in
lemma on_base (s : Set I) : On s (base : Box I r) := by simp [On]

end
omit [Mass P ℝ] [Fresh P] [Positive r] in
lemma plus_mono (hd : D ≤ D') (he : E ≤ E') : D.plus E ≤ D'.plus E' :=
  fun i => sub_le_sub (add_le_add (hd i) (he i)) le_rfl

namespace Rep.Supported

variable (p : ρ.Supported M)

@[instance_reducible]
def here (d : On s D) : RawOver (M s) :=
  RawOver.lift _ (p.obj D d)

def move (d : On s D) (e : On s E) (h : D ≤ E) : p.here d ⟶ p.here e :=
  RawOver.liftHom _ (p.map h d e)

@[simp] lemma move_id (d : On s D) : p.move d d le_rfl = 𝟙 _ :=
  Proj.Hom.raw_ext (inc_id ρ.rect D)

@[reassoc (attr := simp)]
lemma move_move (d : On s D) (e : On s E) (f : On s F) (h : D ≤ E) (k : E ≤ F) :
    p.move d e h ≫ p.move e f k = p.move d f (h.trans k) :=
  Proj.Hom.raw_ext (inc_trans ρ.rect h k)

def one (s : Set I) : Proj.Relabel (M.one s) (p.here (on_base s)) :=
  ⟨ρ.unitLabel.e,ρ.unitLabel.natural⟩

def unit (d : On s D) (h : base ≤ D) : M.one s ⟶ p.here d :=
  (p.one s).hom ≫ p.move _ d h

def pair (x : Forked s t z) (d : On s D) (e : On t E) (f : On z F) (g : Glue D E F) :
    Proj.Relabel ((M.kron x).obj (p.here d) (p.here e)) (p.here f) where
  e _ := g.equiv
  natural _ _ _ := ρ.entry_glue_obj g _ _ _ _

def mul (x : Forked s t z) (d : On s D) (e : On t E) (f : On z F) (h : D.plus E ≤ F) :
    (M.kron x).obj (p.here d) (p.here e) ⟶ p.here f :=
  (p.pair x d e (d.plus e x) (d.glue e x)).hom ≫ p.move _ f h

lemma mul_as (x : Forked s t z) (d : On s D) (e : On t E) (f : On z F)
    (h : D.plus E ≤ F) (a : On z F') (g : Glue D E F') :
    p.mul x d e f h = (p.pair x d e a g).hom ≫ p.move a f (g.plus_eq ▸ h) := by
  obtain rfl := g.plus_eq
  rfl

lemma mul_glue (x : Forked s t z) (d : On s D) (e : On t E) (f : On z F)
    (g : Glue D E F) :
    p.mul x d e f g.plus_eq.le = (p.pair x d e f g).hom := by
  rw [p.mul_as x d e f _ f g,move_id,Category.comp_id]

@[reassoc]
lemma unit_move (d : On s D) (e : On s E) (h : base ≤ D) (i : D ≤ E) :
    p.unit d h ≫ p.move d e i = p.unit e (h.trans i) := by simp [unit]

@[reassoc]
lemma mul_move (x : Forked s t z) (d : On s D) (e : On t E) (f : On z F)
    (h : D.plus E ≤ F) (f' : On z F') (k : F ≤ F') :
    p.mul x d e f h ≫ p.move f f' k = p.mul x d e f' (h.trans k) := by simp [mul]

@[reassoc]
lemma move_pair (x : Forked s t z)
    (d : On s D) (e : On t E) (f : On z F)
    (d' : On s D') (e' : On t E') (f' : On z F')
    (g : Glue D E F) (g' : Glue D' E' F')
    (i : D ≤ D') (j : E ≤ E') :
    (M.kron x).map (p.move d d' i) (p.move e e' j) ≫ (p.pair x d' e' f' g').hom =
      (p.pair x d e f g).hom ≫ p.move f f' (g.mono g' i j) :=
  (p.pair x d e f g).square (p.pair x d' e' f' g')
    ((M.kron x).map (p.move d d' i) (p.move e e' j)).rep (p.move f f' _).rep
    (fun _ _ _ => ρ.entry_glue_inc g g' i j
      (x.disjoint.mono (Set.union_subset d d') (Set.union_subset e e')) _ _ _ _)

@[reassoc]
lemma move_mul (x : Forked s t z)
    (d : On s D) (e : On t E) (d' : On s D') (e' : On t E') (f : On z F)
    (i : D ≤ D') (j : E ≤ E') (h : D'.plus E' ≤ F) :
    (M.kron x).map (p.move d d' i) (p.move e e' j) ≫ p.mul x d' e' f h =
      p.mul x d e f ((plus_mono i j).trans h) := by
  rw [mul,mul,p.move_pair_assoc x d e (d.plus e x) _ _ _ (d.glue e x),move_move]

lemma comm (x : Forked s t z)
    (d : On s D) (e : On t E) (f : On z F)
    (h : D.plus E ≤ F) (k : E.plus D ≤ F) :
    ((M.kron x).braid (M.kron x.symm) _ _).hom ≫ p.mul x.symm e d f k =
      p.mul x d e f h := by
  rw [p.mul_as x.symm e d f k (d.plus e x) (d.glue e x).symm,
      ← Category.assoc, Proj.Relabel.hom_comp,mul]
  refine congrArg (fun a => Proj.Relabel.hom a ≫ p.move (d.plus e x) f h) ?_
  exact Proj.Relabel.ext (fun _ v => ((d.glue e x).pair_comm v.1 v.2).symm)

/-- A tree fragment with two relabeled sources followed by increases. -/
lemma fuse (x : Forked s t z)
    (d : On s D) (e : On t E) (d' : On s D') (e' : On t E') (f' : On z F')
    {X Y} (a : Proj.Relabel X (p.here d)) (b : Proj.Relabel Y (p.here e))
    (i : D ≤ D') (j : E ≤ E') (h : D'.plus E' ≤ F')
    (f : On z F) (g : Glue D E F) :
    (M.kron x).map (a.hom ≫ p.move d d' i) (b.hom ≫ p.move e e' j) ≫ p.mul x d' e' f' h =
      ((a.kron (M.kron x) b).trans (p.pair x d e f g)).hom ≫
        p.move f f' (g.plus_eq ▸ (plus_mono i j).trans h) := by
  rw [Kronecker.map_comp, Category.assoc, move_mul, p.mul_as x d e f' _ f g,
    ← Category.assoc, Proj.Relabel.kron_hom, Proj.Relabel.hom_comp]

private lemma refl_id (d : On s D) :
    (Proj.Relabel.refl _).hom ≫ p.move d d le_rfl = 𝟙 _ := by simp

lemma left (x : Forked s t z) (d : On s D) (e : On t E) (f : On z F)
    (h : D.plus E ≤ F) (i : base ≤ D) (j : E ≤ F) :
    (M.kron x).map (p.unit d i) (𝟙 _) ≫ p.mul x d e f h =
      ((M.kron x).lunit (M.enlarge x.right) _).hom ≫ p.move (e.trans x.right) f j := by
  rw [unit, ← p.refl_id e,
    p.fuse x _ _ _ _ _ _ _ _ _ _ (e.trans x.right) (glue_base E)]
  refine congrArg (fun a => Proj.Relabel.hom a ≫ p.move (e.trans x.right) f j) ?_
  refine Proj.Relabel.ext (fun _ v => ?_)
  change (glue_base E).pair _ v.2 = v.2
  exact Index.ext_val (fun i => by rw [Glue.pair_val, Index.zero_of_ref _ (by rfl), zero_add])

lemma right (x : Forked s t z) (d : On s D) (e : On t E) (f : On z F)
    (h : D.plus E ≤ F) (i : base ≤ E) (j : D ≤ F) :
    (M.kron x).map (𝟙 _) (p.unit e i) ≫ p.mul x d e f h =
      ((M.kron x).runit (M.enlarge x.left) _).hom ≫ p.move (d.trans x.left) f j := by
  rw [unit, ← p.refl_id d,
    p.fuse x _ _ _ _ _ _ _ _ _ _ (d.trans x.left) (glue_base D).symm]
  refine congrArg (fun a => Proj.Relabel.hom a ≫ p.move (d.trans x.left) f j) ?_
  refine Proj.Relabel.ext (fun _ v => ?_)
  change (glue_base D).symm.pair v.1 _ = v.1
  rw [Glue.pair_comm]
  exact Index.ext_val (fun i => by rw [Glue.pair_val, Index.zero_of_ref _ (by rfl), zero_add])

lemma assoc (x : Forked s t st) (y : Forked st u z)
    (x' : Forked t u tu) (y' : Forked s tu z)
    {B C' Z : Box I r} (d : On s D) (e : On t E) (f : On u F)
    (b : On st B) (c : On tu C') (g : On z Z)
    (h : D.plus E ≤ B) (k : B.plus F ≤ Z) (h' : E.plus F ≤ C') (k' : D.plus C' ≤ Z) :
    (M.kron y).map (p.mul x d e b h) (𝟙 _) ≫ p.mul y b f g k =
      ((M.kron x).assoc (M.kron y) (M.kron x') (M.kron y') _ _ _).hom ≫
        (M.kron y').map (𝟙 _) (p.mul x' e f c h') ≫ p.mul y' d c g k' := by
  let a := (d.plus e x).plus f y
  let ga := (d.plus e x).glue f y
  have ga' : Glue D (E.plus F) ((D.plus E).plus F) := by
    have : (D.plus E).plus F = D.plus (E.plus F) := by
      ext; simp only [plus_apply]; abel
    exact this.symm ▸ (d.glue (e.plus f x') y')
  rw [mul, ← p.refl_id f, p.fuse y _ _ _ _ _ _ _ _ _ _ a ga,
    mul, ← p.refl_id d, p.fuse y' _ _ _ _ _ _ _ _ _ _ a ga',
    ← Category.assoc, Proj.Relabel.hom_comp]
  refine congrArg (fun w => Proj.Relabel.hom w ≫ p.move a g _) ?_
  exact Proj.Relabel.ext (fun _ v =>
    (d.glue e x).pair_assoc ga (e.glue f x') ga' v.1.1 v.1.2 v.2)

def follow (d : On s D) (e : On s E) {w : Route I P} (h : w.Valid D E) (a : On s w) :
    p.here d ⟶ p.here e :=
  RawOver.liftHom _ (p.eval h d e a)

@[reassoc]
lemma follow_pair (x : Forked s t z)
    (d : On s D) (e : On t E) (f : On z F)
    (d' : On s D') (e' : On t E') (f' : On z F')
    (g : Glue D E F) (g' : Glue D' E' F')
    {w v : Route I P} (i : w.Valid D D') (j : v.Valid E E')
    (a : On s w) (b : On t v) (k : (w ++ v).Valid F F') (c : On z (w ++ v)) :
    (M.kron x).map (p.follow d d' i a) (p.follow e e' j b) ≫ (p.pair x d' e' f' g').hom =
      (p.pair x d e f g).hom ≫ p.follow f f' k c :=
  (p.pair x d e f g).square (p.pair x d' e' f' g')
    ((M.kron x).map (p.follow d d' i a) (p.follow e e' j b)).rep (p.follow f f' k c).rep
    (fun _ _ _ => ρ.entry_glue g g' i j
      (x.disjoint.mono (Set.union_subset (Set.union_subset d d') a)
        (Set.union_subset (Set.union_subset e e') b)) _ _ _ _)

lemma pre_entry {T : Subring A} {X Y Z : RawOver T} (w : Proj.Relabel X Y) (a : Y ⟶ Z) (j i) :
    (w.hom ≫ a).raw.matrix j i = a.raw.matrix j (w.e () i) :=
  (congrArg (fun m => m () j i) (w.pre_rep a.rep).eq).trans
    (MF.mul_insert_apply (fun i => w.e i) a.mat () j i)

lemma mul_entry (x : Forked s t z) (d : On s D) (e : On t E) (f : On z F) (h : D.plus E ≤ F)
    (j : F.Index) (a : D.Index) (b : E.Index) :
    (p.mul x d e f h).raw.matrix j (a,b) =
      (inc ρ.rect h).matrix j ((d.glue e x).pair a b) :=
  pre_entry (p.pair x d e _ _) (p.move (d.plus e x) f h) j (a,b)

lemma unit_entry (d : On s D) (h : base ≤ D) (j : D.Index) :
    (p.unit d h).raw.matrix j () = (inc ρ.rect h).matrix j
      (default : Index (base : Box I r)) :=
  pre_entry (p.one s) (p.move _ d h) j ()

end Rep.Supported
end BSD.P2.Box

end OAI.NumberTheory.BirchSwinnertonDyer
