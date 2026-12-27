module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScalarDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VectorTensor

/-!
# Global vectors

For a scalar system on a layout, vectors tagged by their twists.
There are no windows or matrix sheaves here. On disjoint supports
we have an associative unital commutative multiplication of such
vectors. In its definition the supports can be omitted (the extra
values on incompatible inputs have no significance).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open CategoryTheory Log
variable {A P S R : Type*} [Ring R]
  [AddCommGroup P] [PartialOrder P] [AddCommGroup S] [PartialOrder S] [SeamFlip S]
  {r : P} {G : Layout A P S r} {L : Plot R} {M : Support A R}
variable {D E F : Twist A P S} {s t u z : Set A}

namespace ScalarCore

variable (W : ScalarCore G L M)

structure Atom where
  deg : Twist A P S
  good : G.Good deg
  val : Vec (W.raw good)

@[instance_reducible] def localAtom (d : G.On s D) (v : Vec (W.here d)) : W.Atom :=
  ⟨D,d.good,v.push (RawOver.forget _)⟩

theorem localAtom_injective (d : G.On s D) :
    Function.Injective (W.localAtom d) := by
  intro v w e
  exact Vec.push_injective (RawOver.forget _) (eq_of_heq (Atom.mk.inj e).2)


theorem localAtom_enlarge (d : G.On s D) (h : s ⊆ t) (v : Vec (W.here d)) :
    W.localAtom (d.enlarge h) (v.push (RawOver.enlarge (M.mono h))) =
      W.localAtom d v := rfl

theorem localAtom_map (d : G.On s D) (e : G.On s E) (h : D = E) (v : Vec (W.here d)) :
    W.localAtom e (v.ap (W.hereMap d e h.le)) = W.localAtom d v := by
  subst E
  rw [hereMap_id, Vec.ap_id]

variable {W}

inductive Atom.Over : Set A → W.Atom → Prop
| localAtom {s : Set A} {D} (d : G.On s D) (v) : Over s (W.localAtom d v)

theorem Atom.Over.mono {x : W.Atom} (hx : x.Over s) (h : s ⊆ t) : x.Over t := by
  cases hx with
  | localAtom d v =>
    rw [← W.localAtom_enlarge d h]
    exact .localAtom _ _

end ScalarCore

namespace Scalar
variable (W : Scalar G L M)


def unitAtom : W.Atom :=
  ⟨_, G.base, Vec.mk (W.rawUnit G.base le_rfl)⟩

theorem unitAtom_local (d : G.On s D) (h : Twist.base r = D) :
    W.unitAtom = W.localAtom d (Vec.mk (W.hereUnit d h.le)) := by
  subst D; rfl

theorem unitAtom_over (s) : W.unitAtom.Over s := by
  rw [W.unitAtom_local (G.on_base s) rfl]
  exact .localAtom _ _

def mv {X Y : Raw R} (f : X ⟶ Y) (c : Matrix X.shape Unit R) : Vec Y :=
  Vec.mk (Raw.hom (f.matrix * c) (Matrix.mul_one _)
    ((Matrix.mul_assoc ..).symm.trans (by rw [f.left_matrix])))

def mulAtom' (x y : W.Atom) (hd : Disjoint (x.deg.live r) (y.deg.live r)) : W.Atom :=
  have he := G.good_boxplus x.good y.good hd
  ⟨_, he, mv (W.rawMul x.good y.good hd he le_rfl)
    (Matrix.of fun i _ => x.val.hom.matrix i.1 () * y.val.hom.matrix i.2 ())⟩

open Classical in
def mulAtom (x y : W.Atom) : W.Atom :=
  if hd : Disjoint (x.deg.live r) (y.deg.live r) then W.mulAtom' x y hd else W.unitAtom

def mvMul (p : Forked s t z) (d : G.On s D) (e : G.On t E) (f : G.On z F)
    (i : D.boxplus r E ≤ F) (v : Vec (W.here d)) (w : Vec (W.here e)) :
    Vec (W.here f) :=
  (Vec.prod (M.kron p).biAdd v w).ap (W.hereMul p d e f i)


theorem mulAtom_local (p : Forked s t z)
    (d : G.On s D) (e : G.On t E) (f : G.On z F) (h : D.boxplus r E = F)
    (v : Vec (W.here d)) (w : Vec (W.here e)) :
    W.mulAtom (W.localAtom d v) (W.localAtom e w) =
      W.localAtom f (W.mvMul p d e f h.le v w) := by
  unfold mulAtom
  rw [_root_.dite_eq_left (by exact d.disjoint e p)]
  subst F
  rfl

theorem mulAtom_over {x y : W.Atom} (p : Forked s t z) (hx : x.Over s) (hy : y.Over t) :
    (W.mulAtom x y).Over z := by
  obtain ⟨d,v⟩ := hx
  obtain ⟨e,w⟩ := hy
  rw [W.mulAtom_local p d e (d.boxplus e p) rfl]
  exact .localAtom _ _

theorem mvMul_comm (p : Forked s t z)
    (d : G.On s D) (e : G.On t E) (f : G.On z F)
    (h : D.boxplus r E ≤ F) (k : E.boxplus r D ≤ F)
    (v : Vec (W.here d)) (w : Vec (W.here e)) :
    W.mvMul p d e f h v w = W.mvMul p.symm e d f k w v := by
  unfold mvMul
  rw [← W.laws.comm p d e f h k, Vec.ap_comp, Kronecker.vec_braid]

theorem mulAtom_comm {x y : W.Atom} (hx : x.Over s) (hy : y.Over t) (hd : Disjoint s t) :
    W.mulAtom x y = W.mulAtom y x := by
  obtain ⟨d,v⟩ := hx
  obtain ⟨e,w⟩ := hy
  have p := Forked.union hd
  rw [W.mulAtom_local p d e (d.boxplus e p) rfl,
      W.mulAtom_local p.symm e d (d.boxplus e p) (Twist.boxplus_comm ..)]
  exact congrArg _ (W.mvMul_comm ..)

theorem unitAtom_mul {x : W.Atom} (hx : x.Over s) :
    W.mulAtom W.unitAtom x = x := by
  obtain ⟨e,w⟩ := hx
  rename_i E
  have p : Forked ∅ s s := ⟨Set.empty_subset _, le_rfl, disjoint_bot_left⟩
  have d := G.on_base ∅
  have h := Twist.base_boxplus r E
  rw [W.unitAtom_local d rfl, W.mulAtom_local p d e e h]
  apply congrArg
  let K := M.kron p
  let u := Vec.prod K.biAdd Vec.one w
  have i := W.laws.left p d e e h.le le_rfl le_rfl
  erw [W.hereMap_id, Category.comp_id] at i
  have k : u.ap ((M.kron p).map (W.hereUnit d le_rfl) (𝟙 _) ≫ W.hereMul p d e e h.le) = w := by
    rw [i]
    exact K.vec_lunit (M.enlarge p.right) w
  have l := Vec.prod_ap K.biAdd Vec.one w (W.hereUnit d le_rfl) (𝟙 _)
  rw [Vec.ap_one, Vec.ap_id] at l
  rw [Vec.ap_comp] at k
  exact (congrArg (Vec.ap _) l).symm.trans k

theorem mul_unitAtom {x : W.Atom} (hx : x.Over s) :
    W.mulAtom x W.unitAtom = x := by
  rw [W.mulAtom_comm hx (W.unitAtom_over ∅) disjoint_bot_right, W.unitAtom_mul hx]

theorem mvMul_assoc {st tu : Set A} {B C Z : Twist A P S}
    (p : Forked s t st) (q : Forked st u z)
    (p' : Forked t u tu) (q' : Forked s tu z)
    (d : G.On s D) (e : G.On t E) (f : G.On u F)
    (b : G.On st B) (c : G.On tu C) (g : G.On z Z)
    (h : D.boxplus r E ≤ B) (k : B.boxplus r F ≤ Z)
    (h' : E.boxplus r F ≤ C) (k' : D.boxplus r C ≤ Z)
    (v : Vec (W.here d)) (w : Vec (W.here e)) (a : Vec (W.here f)) :
    W.mvMul q b f g k (W.mvMul p d e b h v w) a =
      W.mvMul q' d c g k' v (W.mvMul p' e f c h' w a) := by
  let v₁ := Vec.prod (M.kron p).biAdd v w
  let w₁ := Vec.prod (M.kron p').biAdd w a
  have i := Vec.prod_ap (M.kron q).biAdd v₁ a (W.hereMul p d e b h) (𝟙 _)
  have j := Vec.prod_ap (M.kron q').biAdd v w₁ (𝟙 _) (W.hereMul p' e f c h')
  rw [Vec.ap_id] at i j
  unfold mvMul
  erw [← i, ← j, ← Vec.ap_comp, W.laws.assoc p q p' q' d e f b c g h k h' k',
    Vec.ap_comp, Kronecker.vec_assoc, Vec.ap_comp]

  rfl

theorem mulAtom_assoc {x y a : W.Atom}
    (hx : x.Over s) (hy : y.Over t) (ha : a.Over u)
    (h : Disjoint s t) (k : Disjoint s u) (j : Disjoint t u) :
    W.mulAtom (W.mulAtom x y) a = W.mulAtom x (W.mulAtom y a) := by
  obtain ⟨d,v⟩ := hx
  obtain ⟨e,w⟩ := hy
  obtain ⟨f,a⟩ := ha
  have p := Forked.union h
  have p' := Forked.union j
  have q := Forked.union (Set.disjoint_union_left.mpr ⟨k,j⟩)
  have q' : Forked s (t ∪ u) (s ∪ t ∪ u) := (Set.union_assoc s t u).symm ▸
    Forked.union (Set.disjoint_union_right.mpr ⟨h,k⟩)
  have b := d.boxplus e p
  have c := e.boxplus f p'
  have g := b.boxplus f q
  rw [W.mulAtom_local p d e b rfl, W.mulAtom_local q b f g rfl,
      W.mulAtom_local p' e f c rfl,
      W.mulAtom_local q' d c g (Twist.boxplus_assoc ..).symm]
  exact congrArg _ (W.mvMul_assoc ..)

end Scalar
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
