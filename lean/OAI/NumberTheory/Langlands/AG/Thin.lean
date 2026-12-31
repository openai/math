module

public import OAI.NumberTheory.Langlands.AG.Space.Lift
public import OAI.NumberTheory.Langlands.AG.QIdeal.Ops

/-!
# Thinning ideals on perfect spaces

Pull back through absolute inverse Frobenius; the zero loci decrease
to the reduction.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {X Y : Space k} [IsPerfect p X] [IsPerfect p Y] {A : CommAlgCat.{0} k}

namespace Space

variable (X) in
def rootOne : X ⟶ X.baseChange (rootTwist p) := inv (X.rootProjHom p)

lemma map_rootOne (x : X A) :
    X.map (rootProj p A) ((X.rootOne p).app x) = x :=
  congrArg (·.app x) (IsIso.inv_hom_id (X.rootProjHom p))

lemma rootOne_nat (f : X ⟶ Y) (x : X A) :
    (Y.rootOne p).app (f.app x) = f.app ((X.rootOne p).app x) := by
  apply (IsPerfect.bijective (p := p) (X := Y) A).injective
  erw [map_rootOne, ← f.naturality, map_rootOne]

end Space

namespace QIdeal

def rootOne (I : QIdeal X) : QIdeal X where
  val {A} x := I.val (A := rootAlg p A) ((X.rootOne p).app x)
  naturality φ x := by
    rw [(X.rootOne p).naturality]
    exact I.naturality (restrictMap _ φ) _

lemma map_rootOne (I : QIdeal X) (x : X A) :
    Ideal.map (pfrob A p) ((I.rootOne p).val x) = I.val x :=
  (I.naturality (rootProj p A) ((X.rootOne p).app x)).symm.trans
    (congrArg I.val (Space.map_rootOne ..))

def thin (I : QIdeal X) : ℕ → QIdeal X
  | 0 => I
  | n+1 => (thin I n).rootOne p

variable (I : QIdeal X)

@[simp] lemma thin_zero : I.thin p 0 = I := rfl

lemma pull_rootOne (f : Y ⟶ X) :
    (I.rootOne p).pull f = (I.pull f).rootOne p :=
  ext fun y => congrArg I.val (Space.rootOne_nat p f y)

lemma pull_thin (n : ℕ) (f : Y ⟶ X) :
    (I.thin p n).pull f = (I.pull f).thin p n := by
  induction n <;> simp [thin, pull_rootOne, *]

variable {I} in
lemma FG.thin (h : I.FG) (n : ℕ) : (I.thin p n).FG := by
  induction n with
  | zero => exact h
  | succ n ih => exact fun _ x => ih ((X.rootOne p).app x)

lemma map_thin_succ (n : ℕ) (x : X A) :
    Ideal.map (pfrob A p) ((I.thin p (n+1)).val x) = (I.thin p n).val x :=
  map_rootOne ..

lemma thin_monotone : Monotone (I.thin p) :=
  monotone_nat_of_le_succ fun n _ x => by
    rw [← I.map_thin_succ p n x]
    exact Ideal.map_le_iff_le_comap.mpr fun _ ha =>
      Ideal.pow_mem_of_mem _ ha _ (Fact.out (p := p.Prime)).pos

lemma le_thin (n : ℕ) : I ≤ I.thin p n :=
  I.thin_monotone p (Nat.zero_le n)

variable {I} in
lemma pow_mem_of_thin {x : X A} {a : A} (n : ℕ) (h : a ∈ (I.thin p n).val x) :
    a ^ (p ^ n) ∈ I.val x := by
  induction n generalizing a with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ', pow_mul]
    apply ih
    rw [← I.map_thin_succ p n x]
    exact Ideal.mem_map_of_mem (pfrob A p) h

@[simp] lemma vanishing_thin (n : ℕ) : (I.thin p n).vanishing = I.vanishing := by
  ext z
  induction z with
  | point A x t =>
    rw [mem_vanishing, mem_vanishing]
    exact ⟨(I.le_thin p n _).trans, fun h _ ha =>
      t.isPrime.mem_of_pow_mem _ (h (pow_mem_of_thin p n ha))⟩

@[simp] lemma good_thin (n : ℕ) : (I.thin p n).good = I.good := by simp [good]

variable [PerfectRing A p]

lemma mem_thin (n : ℕ) (x : X A) (a : A) :
    a ∈ (I.thin p n).val x ↔ a ^ (p ^ n) ∈ I.val x := by
  refine ⟨pow_mem_of_thin p n, ?_⟩
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_mul]
    intro h
    have e := ih _ h
    rw [← I.map_thin_succ p n x] at e
    change pfrobEquiv A p a ∈ Ideal.map (pfrobEquiv A p) _ at e
    rw [Ideal.mem_map_of_equiv] at e
    obtain ⟨b, hb, q⟩ := e
    rw [← (pfrobEquiv A p).injective q]
    exact hb

lemma exists_mem_thin (x : X A) (a : A) :
    (∃ n, a ∈ (I.thin p n).val x) ↔ a ∈ (I.val x).radical := by
  simp_rw [mem_thin]
  refine ⟨fun ⟨n, h⟩ => ⟨_, h⟩, fun ⟨n, h⟩ => ?_⟩
  have hm := n.lt_pow_self (Fact.out (p := p.Prime)).one_lt
  exact ⟨n, Ideal.mem_of_dvd _ (pow_dvd_pow a hm.le) h⟩

end QIdeal
end OAI.NumberTheory.Langlands.AG
