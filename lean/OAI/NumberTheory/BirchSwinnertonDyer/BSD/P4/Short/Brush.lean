module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.InsertAvail

/-!
# Zero-fee operations on markers

`Brush V x y`: bundles an available zero-fee operation all of whose
keys are global or archimedean-marker keys on `V`. Such operations can
be used and equations checked by matrices wherever the slot listens on
the axes in `V`. `Wash V x y` is an invertible pair of brushes.

Uses are to change slot coordinates to ones already modeled, especially
in the factor and dual Tate arguments.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Short
open P2 SharedCat
variable {I J : Type} {V V' : Set I} {W : Set J}
variable {x y z r t : Wrd I}

def BrushKey (V : Set I) (k : WKey I) : Prop :=
  k = .glob ∨ ∃ i ∈ V, ∃ s, k = .pin i (.infinite ratInf) s

lemma BrushKey.mono {k : WKey I} (hk : BrushKey V k) (h : V ⊆ V') : BrushKey V' k :=
  hk.imp_right fun ⟨i,hi,s,e⟩ => ⟨i,h hi,s,e⟩

lemma BrushKey.reaxis {k : WKey I} (hk : BrushKey V k) {e : I → J} (h : Set.MapsTo e V W) :
    BrushKey W (k.reaxis e) := by
  rcases hk with rfl|⟨i,hi,s,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨_, h hi, s, rfl⟩

structure Brush (V : Set I) (x y : Wrd I) where
  op : WOp x y
  avail : op.Avail
  fees : op.fee = []
  keys : ∀ k ∈ op.keys, BrushKey V k

namespace Brush

lemma cost (f : Brush V x y) : f.op.cost = 0 := by
  simp [WOp.cost_eq, f.fees]

@[simps] def id (V : Set I) (x : Wrd I) : Brush V x x where
  op := .id x
  avail := WOp.avail_id
  fees := rfl
  keys := by simp

@[simps] def comp (f : Brush V x y) (g : Brush V y z) : Brush V x z where
  op := f.op.comp g.op
  avail := f.avail.comp g.avail
  fees := by simp [f.fees, g.fees]
  keys k hk := (List.mem_append.mp hk).elim (f.keys k) (g.keys k)

@[simps] def left (f : Brush V x y) (t : Wrd I) : Brush V (t*x) (t*y) where
  op := f.op.left t
  avail := f.avail.left t
  fees := by simp [f.fees]
  keys := by simpa using f.keys

@[simps] def right (f : Brush V x y) (t : Wrd I) : Brush V (x*t) (y*t) where
  op := f.op.right t
  avail := f.avail.right t
  fees := by simp [f.fees]
  keys := by simpa using f.keys

def tensor (f : Brush V x y) (g : Brush V r t) : Brush V (x*r) (y*t) :=
  (f.right r).comp (g.left y)

@[simp] lemma tensor_op (f : Brush V x y) (g : Brush V r t) :
    (f.tensor g).op = f.op.tensor g.op := rfl

@[simps] def mono (f : Brush V x y) (h : V ⊆ V') : Brush V' x y where
  op := f.op
  avail := f.avail
  fees := f.fees
  keys k hk := (f.keys k hk).mono h

@[simps] def reaxis (f : Brush V x y) (e : I ↪ J) (h : Set.MapsTo e V W) :
    Brush W (x.reaxis e) (y.reaxis e) where
  op := f.op.reaxis e
  avail := f.avail.reaxis e.injective
  fees := by simp [f.fees]
  keys := by
    intro k hk
    simp only [WOp.keys_reaxis,List.mem_map] at hk
    obtain ⟨k,hk,rfl⟩ := hk
    exact (f.keys k hk).reaxis h

end Brush

structure Wash (V : Set I) (x y : Wrd I) where
  hom : Brush V x y
  inv : Brush V y x
  hom_inv (p g) : inv.op.mat p g * hom.op.mat p g = 1
  inv_hom (p g) : hom.op.mat p g * inv.op.mat p g = 1

namespace Wash

@[simps hom inv]
def refl (V : Set I) (x : Wrd I) : Wash V x x where
  hom := .id V x
  inv := .id V x
  hom_inv := by simp
  inv_hom := by simp

@[simps hom inv]
def symm (e : Wash V x y) : Wash V y x where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

@[simps hom inv]
def trans (e : Wash V x y) (f : Wash V y z) : Wash V x z where
  hom := e.hom.comp f.hom
  inv := f.inv.comp e.inv
  hom_inv := by
    simp only [Brush.comp_op, WOp.mat_comp, Matrix.mul_assoc]
    intro p g
    rw [← Matrix.mul_assoc _ (f.hom.op.mat _ _), f.hom_inv, Matrix.one_mul, e.hom_inv]
  inv_hom := by
    simp only [Brush.comp_op, WOp.mat_comp, Matrix.mul_assoc]
    intro p g
    rw [← Matrix.mul_assoc _ (e.inv.op.mat _ _), e.inv_hom, Matrix.one_mul, f.inv_hom]

@[simps hom inv]
def mono (e : Wash V x y) (h : V ⊆ V') : Wash V' x y where
  hom := e.hom.mono h
  inv := e.inv.mono h
  hom_inv := e.hom_inv
  inv_hom := e.inv_hom

@[simps hom inv]
def reaxis (f : Wash V x y) (e : I ↪ J) (h : Set.MapsTo e V W) :
    Wash W (x.reaxis e) (y.reaxis e) where
  hom := f.hom.reaxis e h
  inv := f.inv.reaxis e h
  hom_inv := by simp [f.hom_inv]
  inv_hom := by simp [f.inv_hom]

@[simps hom inv]
def left (e : Wash V x y) (t : Wrd I) : Wash V (t*x) (t*y) where
  hom := e.hom.left t
  inv := e.inv.left t
  hom_inv p g := by
    simp only [Brush.left_op, WOp.mat_left]
    rw [← Matrix.mul_kronecker_mul, e.hom_inv, Matrix.one_mul, Matrix.one_kronecker_one]
  inv_hom p g := by
    simp only [Brush.left_op, WOp.mat_left]
    rw [← Matrix.mul_kronecker_mul, e.inv_hom, Matrix.one_mul, Matrix.one_kronecker_one]

@[simps hom inv]
def right (e : Wash V x y) (t : Wrd I) : Wash V (x*t) (y*t) where
  hom := e.hom.right t
  inv := e.inv.right t
  hom_inv p g := by
    simp only [Brush.right_op, WOp.mat_right]
    rw [← Matrix.mul_kronecker_mul, e.hom_inv, Matrix.one_mul, Matrix.one_kronecker_one]
  inv_hom p g := by
    simp only [Brush.right_op, WOp.mat_right]
    rw [← Matrix.mul_kronecker_mul, e.inv_hom, Matrix.one_mul, Matrix.one_kronecker_one]

@[simps hom inv]
def tensor (e : Wash V x y) (f : Wash V r t) : Wash V (x*r) (y*t) where
  hom := e.hom.tensor f.hom
  inv := e.inv.tensor f.inv
  hom_inv p g := by
    simp only [Brush.tensor_op, WOp.mat_tensor]
    rw [← Matrix.mul_kronecker_mul, e.hom_inv, f.hom_inv, Matrix.one_kronecker_one]
  inv_hom p g := by
    simp only [Brush.tensor_op, WOp.mat_tensor]
    rw [← Matrix.mul_kronecker_mul, e.inv_hom, f.inv_hom, Matrix.one_kronecker_one]

variable (e : Wash V x y) (d : Wash V z t)
variable (p : Nat.Primes) (g : I → GQ)
variable (A : Matrix z.ι x.ι ℤ_[p]) (B : Matrix t.ι y.ι ℤ_[p])

lemma conj_iff :
    d.hom.op.mat p g * A = B * e.hom.op.mat p g ↔
      A = d.inv.op.mat p g * B * e.hom.op.mat p g := by
  constructor
  · intro h
    rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, d.hom_inv, Matrix.one_mul]
  · rintro rfl
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, d.inv_hom, Matrix.one_mul]

lemma conj_inv_iff :
    d.hom.op.mat p g * A = B * e.hom.op.mat p g ↔
      d.inv.op.mat p g * B = A * e.inv.op.mat p g := by
  constructor
  · intro h
    rw [(conj_iff ..).mp h, Matrix.mul_assoc (_*_),
      e.inv_hom, Matrix.mul_one]
  · intro h
    rw [conj_iff, h, Matrix.mul_assoc, e.hom_inv, Matrix.mul_one]

lemma hom_inv_testMat (n : ℕ) :
    e.inv.op.testMat p n g * e.hom.op.testMat p n g = 1 := by
  simp [WOp.testMat, ← Matrix.map_mul, e.hom_inv]

lemma inv_hom_testMat (n : ℕ) :
    e.hom.op.testMat p n g * e.inv.op.testMat p n g = 1 :=
  e.symm.hom_inv_testMat p g n

end Wash

end BSD.P4.Short

end OAI.NumberTheory.BirchSwinnertonDyer
