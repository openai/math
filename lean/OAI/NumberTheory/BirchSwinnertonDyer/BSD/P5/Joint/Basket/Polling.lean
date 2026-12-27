module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Basket.Overlap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Pointe

/-! External pair of voters in their disjoint supports. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Basket

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Delta Log P4 P4.Invariant P3 P3.Vol

attribute [-simp] End.one_def End.mul_def

variable {B : Basin} {p : Nat.Primes}
variable {X Y : SWallet B}
variable {I J κ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

open Channels
attribute [local instance] purse

variable {K : Type} [Field K] [NumberField K]

open scoped Kronecker

section

variable {M N : Type*} [Ring M] [Ring N]
variable {a b c a' b' c' : Type}

private lemma map_tensor (f : M →+* N) (x : Matrix a b M) (y : Matrix a' b' M) :
    (x ⊗ₖ y).map f = x.map f ⊗ₖ y.map f :=
  Matrix.ext fun _ _ => map_mul f _ _

variable [Fintype a] [DecidableEq a] [Fintype a'] [DecidableEq a']
variable [Fintype b] [DecidableEq b] [Fintype b'] [DecidableEq b']
variable [Fintype c] [DecidableEq c] [Fintype c'] [DecidableEq c']

private lemma tensor_mul {S T U : Subring M} (h : Cross S T U)
    {x : Matrix a b M} {y : Matrix a' b' M}
    {z : Matrix b c M} {w : Matrix b' c' M}
    (hz : ∀ i j, z i j ∈ S) (hy : ∀ i j, y i j ∈ T) :
    (x ⊗ₖ y) * (z ⊗ₖ w) = (x * z) ⊗ₖ (y * w) :=
  h.mul (m := .of a) (n := .of b) (p := .of c)
    (m' := .of a') (n' := .of b') (p' := .of c') x y z w hz hy

end

namespace Voter

variable {r : K × ℚ →ₐ[ℚ] Mat I ℚ_[p]} {a b : Voter B r}
variable (h : Disjoint a.U b.U)

def mark (a : Voter B r) (x) := bid (a.f x).coeHom

lemma tight (a : Voter B r) (x) : ∀ i j, a.mark x i j ∈ B.R.paletteAQ.live a.U :=
  Needle.tight_of_reads a.here _ (a.linked.read x)

lemma mark_one (a : Voter B r) : a.mark 1 = cash a.X := by
  rw [mark,map_one,End.coeHom_one,bid_id]

lemma mark_mul (a : Voter B r) (x y) : a.mark (x*y) = a.mark x * a.mark y := by
  rw [mark,map_mul]; rfl

abbrev obj (a : Voter B r) :=
  RawOver.lift a.X.back.raw (Needle.tight_obj a.here)

lemma cross {R : Type*} [Ring R] (M : Support ℝ R) {U V : Set ℝ}
    (d : Disjoint U V) : Cross (M U) (M V) (M (U ∪ V)) :=
  ⟨M.mono Set.subset_union_left, M.mono Set.subset_union_right, M.commute d⟩

abbrev coat (h : Disjoint a.U b.U) :=
  (cross B.R.palette.live h).kron.obj a.obj b.obj

/-- Integral presentation over the pair of supports. -/
@[instance_reducible]
def double (h : Disjoint a.U b.U) : SWallet B :=
  SWallet.make B (coat h).raw (fun i j =>
    (SWallet.ring B).mul_mem (a.X.back.raw_over i.1 j.1) (b.X.back.raw_over i.2 j.2))

lemma cash_double : cash (double h) = cash a.X ⊗ₖ cash b.X :=
  map_tensor B.R.W.aAQ a.X.back.raw.proj b.X.back.raw.proj

include h in
lemma tensors (x y z w) : (a.mark x ⊗ₖ b.mark y) * (a.mark z ⊗ₖ b.mark w) =
    a.mark (x*z) ⊗ₖ b.mark (y*w) := by
  rw [mark_mul, mark_mul]
  exact tensor_mul (cross B.R.paletteAQ.live h) (a.tight _) (b.tight _)

/-- Rational operators in the two slots. -/
def ballot (x y : K × ℚ) : End (double h) :=
  End.coeEnd (make (a.mark x ⊗ₖ b.mark y)
    (by rw [cash_double, ← a.mark_one, ← b.mark_one, tensors h, mul_one, mul_one])
    (by rw [cash_double, ← a.mark_one, ← b.mark_one, tensors h, one_mul, one_mul])
    (fun i j => (SWallet.ringQ B).mul_mem ((a.f x).coeHom.hom.raw_over i.1 j.1)
      ((b.f y).coeHom.hom.raw_over i.2 j.2)))

lemma ballot_bid (x y) :
    bid (ballot h x y).coeHom = a.mark x ⊗ₖ b.mark y := rfl

lemma ballot_one : ballot h 1 1 = 1 :=
  End.coeHom_injective <| bid_inj (by
    rw [ballot_bid, mark_one, mark_one, End.coeHom_one, bid_id, cash_double])

lemma ballot_mul (x y z w) : ballot h x y * ballot h z w = ballot h (x*z) (y*w) :=
  End.coeHom_injective <| bid_inj (by
    rw [End.coeHom_mul, bid_comp, ballot_bid, ballot_bid, ballot_bid, tensors h])

lemma mark_add (a : Voter B r) (x y) : a.mark (x+y) = a.mark x + a.mark y := by
  rw [mark,map_add]; rfl

lemma mark_zero (a : Voter B r) : a.mark 0 = 0 := by
  rw [mark,map_zero]; rfl

def booth1 : K × ℚ →ₐ[ℚ] End (double h) :=
  RingHom.toRatAlgHom {
    toFun x := ballot h x 1
    map_one' := ballot_one _
    map_mul' _ _ := by rw [ballot_mul, one_mul]
    map_add' _ _ := End.coeHom_injective <| bid_inj (by
      rw [End.coeHom_add, bid_add, ballot_bid, ballot_bid, ballot_bid, mark_add,
        Matrix.add_kronecker])
    map_zero' := End.coeHom_injective <| bid_inj (by
      rw [End.coeHom_zero, bid_zero, ballot_bid, mark_zero,
        Matrix.zero_kronecker])
  }

def booth2 : K × ℚ →ₐ[ℚ] End (double h) :=
  RingHom.toRatAlgHom {
    toFun x := ballot h 1 x
    map_one' := ballot_one _
    map_mul' _ _ := by rw [ballot_mul, one_mul]
    map_add' _ _ := End.coeHom_injective <| bid_inj (by
      rw [End.coeHom_add, bid_add, ballot_bid, ballot_bid, ballot_bid, mark_add,
        Matrix.kronecker_add])
    map_zero' := End.coeHom_injective <| bid_inj (by
      rw [End.coeHom_zero, bid_zero, ballot_bid, mark_zero,
        Matrix.kronecker_zero])
  }

lemma booths (x y) : booth1 h x * booth2 h y = ballot h x y := by
  change ballot h x 1 * ballot h 1 y = _
  rw [ballot_mul, mul_one, one_mul]

lemma booths' (x y) : booth2 h y * booth1 h x = ballot h x y := by
  change ballot h 1 y * ballot h x 1 = _
  rw [ballot_mul, one_mul, mul_one]

abbrev sections (a : Voter B r) := a.n.col * a.n.row

lemma sections_eq (a : Voter B r) : a.sections = (cash a.X).map (B.R.af p) :=
  a.n.cr

/-- External columns and external inverse through the tower. -/
def papers : Needle p (forget (double h)) (I × I) where
  col := a.n.col ⊗ₖ b.n.col
  row := a.n.row ⊗ₖ b.n.row
  cr := by
    rw [tensor_mul (cross (B.R.paletteFPlus p).live h) a.here.2 b.here.1]
    change a.sections ⊗ₖ b.sections = (cash (double h)).map (B.R.af p)
    rw [sections_eq, sections_eq, cash_double, map_tensor]
  rc := by
    rw [tensor_mul (cross (B.R.paletteFPlus p).live h) a.here.1 b.here.2,
      a.n.rc, b.n.rc, Matrix.one_kronecker_one]

lemma sky_mark (a : Voter B r) (x) :
    (a.mark x).map (B.R.af p) = a.n.col * (r x).map (algebraMap ℚ_[p] (B.R.F p)) * a.n.row :=
  a.linked.read x

/-- External reading. -/
lemma accounts (x y) :
    vf (papers h) (ballot h x y) = veil B (r x ⊗ₖ r y) := by
  let c := cross (B.R.paletteFPlus p).live h
  suffices (papers h).Reads ((SWallet.free B).map (ballot h x y).coeHom) (r x ⊗ₖ r y)
    from ((papers h).reads_iff ..).mp this
  change (a.mark x ⊗ₖ b.mark y).map (B.R.af p) =
    (a.n.col ⊗ₖ b.n.col) * _ * (a.n.row ⊗ₖ b.n.row)
  rw [map_tensor, map_tensor, sky_mark, sky_mark, tensor_mul c _ b.here.1,
    tensor_mul c a.here.2]
  · intro i j
    exact Subring.sum_mem _ (fun k _ =>
      mul_mem (b.here.1 i k) ((B.R.FsupportPlus _ _).algebraMap_mem (r y k j)))
  · exact fun i j => (B.R.FsupportPlus _ _).algebraMap_mem (r x i j)

section

variable (r)

def office1 : K × ℚ →ₐ[ℚ] Mat (I × I) ℚ_[p] :=
  RingHom.toRatAlgHom {
    toFun x := r x ⊗ₖ 1
    map_one' := by rw [map_one, Matrix.one_kronecker_one]
    map_mul' _ _ := by rw [← Matrix.mul_kronecker_mul, map_mul, mul_one]
    map_add' _ _ := by rw [map_add, Matrix.add_kronecker]
    map_zero' := by rw [map_zero, Matrix.zero_kronecker]
  }

def office2 : K × ℚ →ₐ[ℚ] Mat (I × I) ℚ_[p] :=
  RingHom.toRatAlgHom {
    toFun x := 1 ⊗ₖ r x
    map_one' := by rw [map_one, Matrix.one_kronecker_one]
    map_mul' _ _ := by rw [← Matrix.mul_kronecker_mul, map_mul, mul_one]
    map_add' _ _ := by rw [map_add, Matrix.kronecker_add]
    map_zero' := by rw [map_zero, Matrix.kronecker_zero]
  }

lemma office_commute (x y) : Commute (office1 r x) (office2 r y) := by
  change (r x ⊗ₖ 1) * (1 ⊗ₖ r y) = (1 ⊗ₖ r y) * (r x ⊗ₖ 1)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    mul_one, mul_one, one_mul, one_mul]

lemma office_complex [Algebra ℚ_[p] ℂ] (x y : Split K) :
    split (proofprint (office1 r)) x * split (proofprint (office2 r)) y =
      split (proofprint r) x ⊗ₖ split (proofprint r) y := by
  induction x using split_induction with
  | zero => rw [map_zero, map_zero, zero_mul, Matrix.zero_kronecker]
  | add _ _ ih jh => rw [map_add, add_mul, ih, jh, map_add, Matrix.add_kronecker]
  | gen a m =>
    induction y using split_induction with
    | zero => rw [map_zero, map_zero, mul_zero, Matrix.kronecker_zero]
    | add _ _ ih jh => rw [map_add, mul_add, ih, jh, map_add, Matrix.kronecker_add]
    | gen b n =>
      simp only [map_smul, split_rat, smul_mul_assoc, mul_smul_comm,
        Matrix.smul_kronecker, Matrix.kronecker_smul]
      congr 2
      change sea (r (a,m) ⊗ₖ 1) * sea (1 ⊗ₖ r (b,n)) = _
      rw [← map_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul]
      exact map_tensor (algebraMap ℚ_[p] ℂ) _ _

end

lemma linked1 : Linked (papers h) (booth1 h) (office1 r) := fun x =>
  (accounts h x 1).trans (by rw [map_one]; rfl)

lemma linked2 : Linked (papers h) (booth2 h) (office2 r) := fun x =>
  (accounts h 1 x).trans (by rw [map_one]; rfl)

variable (d : Datum B)

/-- Coincidence count on the pair presentation. -/
lemma pair [Algebra ℚ_[p] ℂ] {m : ℝ} (hm : Uniform r m) :
    ∑ i, glaze (ringlet (view d (booth1 h)) i * ringlet (view d (booth2 h)) i) =
      2 * (Fintype.card (E K) * (m*m)) := by
  have c := agreement d (linked1 h) (linked2 h)
    (fun x y => (booths h x y).trans (booths' ..).symm)
    (office_commute r)
  unfold Uniform ringlet at hm
  unfold ringlet at c
  simp_rw [office_complex, Matrix.trace_kronecker, hm _,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at c
  exact_mod_cast c

end Voter
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Basket
