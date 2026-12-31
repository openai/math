module
public import OAI.NumberTheory.Langlands.BlochKato.Price.Bay.Deck
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Breaking by a coend
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Bay

open scoped Ac

variable {O : Type} [CommRing O] {A : Site O}
variable {D : Deck A} {M : Dock D}

variable {p q r p' q' r' : D.C}

/-- Generator of the break. Wires p and q respectively end and start
the two halves; r passes information between them. -/
structure Atom (M : Dock D) where
  {p : D.C}
  {q : D.C}
  {r : D.C}
  x : Out M (p ⊗ₒ r)
  y : In (q ⊗ₒ r)

variable {V : Type} [AddCommGroup V] [Module O V]

/-- The relations of the coend: bilinearity; sliding the carry,
simultaneously allowing change of outer wires by inclusions. -/
structure Rules (f : Atom M → V) : Prop where
  fst {p q r : D.C} (c : O) (x z : Out M (p ⊗ₒ r)) (y : In (q ⊗ₒ r)) :
    f ⟨c • x + z,y⟩ = c • f ⟨x,y⟩ + f ⟨z,y⟩
  snd {p q r : D.C} (c : O) (x : Out M (p ⊗ₒ r)) (y z : In (q ⊗ₒ r)) :
    f ⟨x,c • y + z⟩ = c • f ⟨x,y⟩ + f ⟨x,z⟩
  slide {p q r p' q' r' : D.C} (i : Mor p p') (j : Mor q q') (k : Mor r r')
      (hi : Enter i) (hj : Exit j) (x : Out M (p ⊗ₒ r)) (y : In (q' ⊗ₒ r')) :
    f ⟨x,pre (j ⊗ₐ k) y⟩ = f ⟨post (i ⊗ₐ k) x,y⟩

def rels (M : Dock D) : Submodule O (Atom M →₀ O) where
  carrier := { a | ∀ {V : Type} [AddCommGroup V] [Module O V]
    (f : Atom M → V), Rules f → (Finsupp.lift V O _ f) a = 0 }
  zero_mem' := by intro _ _ _ _ _; exact map_zero _
  add_mem' hx hy _ _ _ f h := by rw [map_add,hx f h,hy f h,add_zero]
  smul_mem' c x hx _ _ _ f h := by rw [map_smul,hx f h,smul_zero]

def Break (M : Dock D) := (Atom M →₀ O) ⧸ (rels M)

instance : AddCommGroup (Break M) := by unfold Break; infer_instance
instance : Module O (Break M) := Submodule.Quotient.module _

def quotientMap (M : Dock D) : (Atom M →₀ O) →ₗ[O] Break M := (rels M).mkQ

def write (a : Atom M) : Break M :=
  quotientMap M (Finsupp.single a 1)

lemma write_rules : Rules (write (M:=M)) := by
  constructor
  · intro _ _ _ c x z y
    rw [write,write,write,← map_smul,← map_add]
    apply (Submodule.Quotient.eq _).mpr
    intro V _ _ f h
    rw [map_sub,map_add,map_smul]
    simp [h.fst]
  · intro _ _ _ c x y z
    rw [write,write,write,← map_smul,← map_add]
    apply (Submodule.Quotient.eq _).mpr
    intro V _ _ f h
    rw [map_sub,map_add,map_smul]
    simp [h.snd]
  · intro _ _ _ _ _ _ i j k hi hj x y
    apply (Submodule.Quotient.eq _).mpr
    intro V _ _ f h
    rw [map_sub]
    simp [h.slide i j k hi hj]

def byAxpy {U : Type} [AddCommGroup U] [Module O U]
    (f : U → V) (h : ∀ (c : O) x y, f (c • x + y) = c • f x + f y) :
    U →ₗ[O] V where
  toFun := f
  map_add' x y := by simpa using h 1 x y
  map_smul' c x := by
    have z : f 0 = 0 := by simpa using (h 1 0 0).symm
    simpa [z] using h c x 0

/-- The basic generator. -/
def box : Out M (p ⊗ₒ r) →ₗ[O] In (q ⊗ₒ r) →ₗ[O] Break M :=
  byAxpy (fun x => byAxpy (fun y => write ⟨x,y⟩)
    (fun c _ _ => write_rules.snd c x ..)) (fun c x z => by
      apply LinearMap.ext
      intro y
      rw [LinearMap.add_apply,LinearMap.smul_apply]
      exact write_rules.fst c x z y)

lemma slide {i : Mor p p'} {j : Mor q q'} (hi : Enter i) (hj : Exit j)
    (k : Mor r r') (x : Out M (p ⊗ₒ r)) (y : In (q' ⊗ₒ r')) :
    box x (pre (j ⊗ₐ k) y) = box (post (i ⊗ₐ k) x) y :=
  write_rules.slide _ _ _ hi hj _ _

lemma changeBox {i : Mor p p'} {j : Mor q q'} (hi : Enter i) (hj : Exit j)
    (k : Mor r r') {x : Out M (p ⊗ₒ r)} {x' : Out M (p' ⊗ₒ r')}
    {y : In (q ⊗ₒ r)} {y' : In (q' ⊗ₒ r')}
    (hx : post (i ⊗ₐ k) x = x') (hy : y = pre (j ⊗ₐ k) y') :
    box x y = box x' y' := by rw [hy,slide hi hj,hx]

lemma shift (k : Mor r r') {x : Out M (p ⊗ₒ r)} {x' : Out M (p ⊗ₒ r')}
    {y : In (q ⊗ₒ r)} {y' : In (q ⊗ₒ r')}
    (hx : post (p ◁ₐ k) x = x') (hy : y = pre (q ◁ₐ k) y') :
    box x y = box x' y' :=
  changeBox (enter p) (exit q) k hx hy

def lift (f : Atom M → V) (h : Rules f) : Break M →ₗ[O] V :=
  (rels M).liftQ (Finsupp.lift V O _ f) (fun _ hx => hx f h)

lemma lift_box (f : Atom M → V) (h : Rules f)
    (x : Out M (p ⊗ₒ r)) (y : In (q ⊗ₒ r)) :
    lift f h (box x y) = f ⟨x,y⟩ := by
  show Finsupp.lift V O _ f (Finsupp.single _ _) = _
  simp

lemma raise {i : Mor p p'} {j : Mor q' q} (hi : Enter i) (hj : Exit j)
    (x : Out M (p ⊗ₒ r)) (y : In (q ⊗ₒ r)) :
    box (post (i ▷ₐ r) x) (pre (j ▷ₐ r) y) = box x y := by
  rw [← slide hi (exit q'), tMap_aid,pre_id,
    slide (enter p) hj,tMap_aid,post_id]

/-- Representability as one generator with outer wires p and q. -/
def Shape (z : Break M) (p q : D.C) : Prop :=
  ∃ (r : D.C) (x : Out M (p ⊗ₒ r)) (y : In (q ⊗ₒ r)), box x y = z

lemma Shape.raise {z : Break M} (h : Shape z p q) (a : Below p p') (b : Below q q') :
    Shape z p' q' := by
  obtain ⟨_,x,y,rfl⟩ := h
  obtain ⟨_,hi⟩ := a.enter
  obtain ⟨_,hj⟩ := b.exit
  exact ⟨_,_,_,Bay.raise hi hj x y⟩

lemma pre_zero (Z) (y : In q) : pre (0 : Mor Z q) y = 0 :=
  Subtype.ext (by simp [pre_val])

lemma left_zero (p q r : D.C) : p ◁ₐ (0 : Mor q r) = 0 :=
  D.inj (by simp [D.map])

lemma Shape.add {z w : Break M} (a : Shape z p q) (b : Shape w p q) :
    Shape (z+w) p q := by
  obtain ⟨r,x,y,rfl⟩ := a
  obtain ⟨s,u,v,rfl⟩ := b
  refine ⟨bip r s, post (p ◁ₐ bip.inl) x + post (p ◁ₐ bip.inr) u,
    pre (q ◁ₐ bip.fst) y + pre (q ◁ₐ bip.snd) v, ?_⟩
  rw [map_add box,LinearMap.add_apply,← slide (enter p) (exit q),
    ← slide (enter p) (exit q)]
  congr 1
  · rw [map_add (pre _),pre_pre,pre_pre,tMap_seq_tMap,tMap_seq_tMap,
      Mor.aid_seq,bip.inl_fst,bip.inl_snd,tMap_aid,left_zero,pre_id,pre_zero,add_zero]
  · rw [map_add (pre _),pre_pre,pre_pre,tMap_seq_tMap,tMap_seq_tMap,
      Mor.aid_seq,bip.inr_fst,bip.inr_snd,tMap_aid,left_zero,pre_id,pre_zero,zero_add]

theorem has_shape (z : Break M) : ∃ p q, Shape z p q := by
  obtain ⟨a,rfl⟩ := (show Function.Surjective (quotientMap M) from (rels M).mkQ_surjective) z
  induction a using Finsupp.induction_linear with
  | zero => exact ⟨0,0,0,0,0,by rw [map_zero (quotientMap _),map_zero (box _)]⟩
  | add a b h g =>
    obtain ⟨p,q,h⟩ := h
    obtain ⟨i,j,g⟩ := g
    obtain ⟨_,hp,hi⟩ := together p i
    obtain ⟨_,hq,hj⟩ := together q j
    rw [map_add]
    exact ⟨_,_,(h.raise hp hq).add (g.raise hi hj)⟩
  | single a c =>
    refine ⟨_,_,_,a.x,c • a.y,?_⟩
    rw [map_smul]
    show c • write a = _
    rw [write,← map_smul]
    simp

@[elab_as_elim]
theorem atom (z : Break M) {motive : Break M → Prop}
    (step : ∀ (p q r : D.C) (x : Out M (p ⊗ₒ r)) (y : In (q ⊗ₒ r)), motive (box x y)) :
    motive z := by
  obtain ⟨_,_,_,_,_,rfl⟩ := has_shape z
  exact step ..

variable {N : Dock D}

def lift₂ (f : Atom M → Atom N → V)
    (h : ∀ b, Rules fun a => f a b) (j : ∀ a, Rules (f a)) :
    Break M →ₗ[O] Break N →ₗ[O] V :=
  lift (fun a => lift (f a) (j a)) {
    fst := by
      intros
      apply LinearMap.ext
      intro z
      refine atom z ?_
      intros
      rw [lift_box,LinearMap.add_apply,LinearMap.smul_apply,lift_box,lift_box]
      exact (h _).fst ..
    snd := by
      intros
      apply LinearMap.ext
      intro z
      refine atom z ?_
      intros
      rw [lift_box,LinearMap.add_apply,LinearMap.smul_apply,lift_box,lift_box]
      exact (h _).snd ..
    slide := by
      intro _ _ _ _ _ _ i j k hi hj x y
      apply LinearMap.ext
      intro z
      refine atom z ?_
      intros
      rw [lift_box,lift_box]
      exact (h _).slide i j k hi hj x y
  }

lemma lift₂_box (f : Atom M → Atom N → V) (h j)
    (x : Out M (p ⊗ₒ r)) (y : In (q ⊗ₒ r))
    (u : Out N (p' ⊗ₒ r')) (v : In (q' ⊗ₒ r')) :
    lift₂ f h j (box x y) (box u v) = f ⟨x,y⟩ ⟨u,v⟩ := by
  rw [lift₂,lift_box,lift_box]
