module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Right
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Effective

/-! # Coordinate columns and rows against background -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW

variable {L : Type} (x y : WW L) (bg : Option (WW L))
variable (R : Type*) [Semiring R] (a : x.ι)

/-- Matrix inserting a coordinate at left. -/
def put : Matrix (x.onRight bg).ι (bg.getD 1).ι R :=
  .of fun i j => if i = x.pairRight bg (a, j) then 1 else 0

/-- Matrix reading a coordinate at left. -/
def take : Matrix (bg.getD 1).ι (x.onRight bg).ι R :=
  .of fun i j => if x.pairRight bg (a, i) = j then 1 else 0

@[simp] lemma put_apply (i j) :
    x.put bg R a i j = if i = x.pairRight bg (a,j) then 1 else 0 := rfl

@[simp] lemma take_apply (i j) :
    x.take bg R a i j = if x.pairRight bg (a,i) = j then 1 else 0 := rfl

@[simp] lemma put_none : x.put none R a = Coord.col R a := rfl
@[simp] lemma take_none : x.take none R a = Coord.row R a := rfl

@[simp] lemma transpose_put : (x.put bg R a).transpose = x.take bg R a := by
  ext; simp [eq_comm]

@[simp] lemma transpose_take : (x.take bg R a).transpose = x.put bg R a := by
  ext; simp [eq_comm]

lemma take_put (b) : x.take bg R a * x.put bg R b = if a=b then 1 else 0 := by
  ext i j
  by_cases h : a=b <;> simp [Matrix.mul_apply, h, Matrix.one_apply]

variable {R}

@[simp] lemma map_put {T : Type*} [Semiring T] (f : R →+* T) :
    (x.put bg R a).map f = x.put bg T a := by ext; simp

@[simp] lemma map_take {T : Type*} [Semiring T] (f : R →+* T) :
    (x.take bg R a).map f = x.take bg T a := by ext; simp

@[simp] lemma mul_put_apply {ι : Type*} (A : Matrix ι (x.onRight bg).ι R) (i j) :
    (A * x.put bg R a) i j = A i (x.pairRight bg (a,j)) := by simp [Matrix.mul_apply]

@[simp] lemma take_mul_apply {ι : Type*} (A : Matrix (x.onRight bg).ι ι R) (i j) :
    (x.take bg R a * A) i j = A (x.pairRight bg (a,i)) j := by simp [Matrix.mul_apply]

lemma take_rightMat_put (M : Matrix y.ι x.ι R) (b) :
    y.take bg R b * rightMat x y bg M * x.put bg R a = M b a • 1 := by
  ext i j
  simp [Matrix.one_apply]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW
