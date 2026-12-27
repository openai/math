module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Eye
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MeasureCut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Wallet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rings
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs

/-!
# Ascent

How the mod p-power matrix tests combine to a length category test.
No coherence required: equations can be checked eventually.

`Visa` is the interface for this process. We implement by a length
ultralimit (`Takeoff`).
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
noncomputable section

open _root_.CategoryTheory CategoryTheory Log P2 Filter SharedCat
open scoped Topology

/-- Test index filter with cofinal precision. -/
structure Flight where
  I : Type
  u : Filter I
  ne : u.NeBot
  n : I → ℕ
  goes : Tendsto n u atTop

variable (R : Realization) (p : Nat.Primes)

/-- Matrices at one precision. -/
abbrev Chip (n : ℕ) :=
  Raw (End (R.Wmod (p.val ^ n)))

/-- Reduce to one precision. -/
abbrev press (n : ℕ) : Raw R.A ⥤ Chip R p n :=
  Raw.baseChange (R.reduce _)

namespace Flight

variable (q : Flight)

/-- Family arrows tested for the ascent. -/
abbrev Family (X Y : Raw R.A) :=
  ∀ i, (press R p (q.n i)).obj X ⟶ (press R p (q.n i)).obj Y

end Flight

attribute [local instance] Flight.ne
variable {R} {E : Type*} [Category* E] [Abelian E] [Length E]

abbrev Arrival (H : Wallet R.W ⥤ E) (X : Raw R.A) :=
  H.obj ((Wallet.add _).obj X)

/-- Promotion of families to arrows in a length category test,
extending an arithmetic realization H. -/
structure Visa (q : Flight) (H : Wallet R.W ⥤ E) where
  rank {X Y} (f : X ⟶ Y) : rk (H.map f) = ((Wallet.see _).map f).rank
  lift {X Y} : q.Family R p X Y → (Arrival H X ⟶ Arrival H Y)
  const {X Y} (f : X ⟶ Y) :
    H.map ((Wallet.add _).map f) = lift fun i => (press R p (q.n i)).map f
  congr {X Y} {f g : q.Family R p X Y} :
    (∀ᶠ i in q.u, f i = g i) → lift f = lift g
  plus {X Y} (f g : q.Family R p X Y) :
    lift f + lift g = lift fun i => f i + g i
  comp {X Y Z} (f : q.Family R p X Y) (g : q.Family R p Y Z) :
    lift f ≫ lift g = lift fun i => f i ≫ g i
  /-- A coherent family is determined by its lift at cofinal precision. -/
  distinct {X Y} (x : ∀ n : ℕ, (press R p n).obj X ⟶ (press R p n).obj Y)
    (h : ∀ {m n} (h : m ≤ n), (x m).matrix =
      (x n).matrix.map (R.red (pow_dvd_pow p.val h))) :
    lift (fun i => x (q.n i)) = 0 → ∀ n, x n = 0
  fieldAt (X) : ℚ_[p] →+* End (Arrival H X)
  center {X Y} (f : Arrival H X ⟶ Arrival H Y) (z : ℚ_[p]) :
    End.coeHom (fieldAt X z) ≫ f = f ≫ End.coeHom (fieldAt Y z)
  residue (X) (z : ℤ_[p]) :
    End.coeHom (fieldAt X (z : ℚ_[p])) = lift fun i => z.appr (q.n i) • 𝟙 _

def TakesOff (R : Realization) (q : Flight) : Prop :=
  ∃ (E : Type 1) (_ : Category.{1} E) (_ : Abelian E) (_ : Length E)
    (H : Wallet R.W ⥤ E), H.Additive ∧ H.Faithful ∧ Nonempty (Visa p q H)

namespace Visa

variable {p} {q : Flight} {H : Wallet R.W ⥤ E}
variable (v : Visa p q H)
variable {X Y : Raw R.A}

lemma identity (X : Raw R.A) :
    𝟙 (Arrival H X) = v.lift fun _ => 𝟙 _ := by
  rw [← H.map_id, ← (Wallet.add _).map_id, v.const]
  exact v.congr (.of_forall fun _ => (press ..).map_id X)

/-- Additive lift. -/
def add : q.Family R p X Y →+ (Arrival H X ⟶ Arrival H Y) :=
  AddMonoidHom.mk' v.lift fun a b => (v.plus a b).symm

lemma zero (X Y) : (0 : Arrival H X ⟶ Arrival H Y) = v.lift fun _ => 0 :=
  (map_zero (v.add (X:=X) (Y:=Y))).symm

lemma scale (n : ℕ) (f : q.Family R p X Y) :
    n • v.lift f = v.lift fun i => n • f i :=
  (map_nsmul v.add n f).symm

lemma sum {ι : Type*} (s : Finset ι) (f : ι → q.Family R p X Y) :
    ∑ j ∈ s, v.lift (f j) = v.lift fun i => ∑ j ∈ s, f j i :=
  (map_sum v.add f s).symm.trans (v.congr (.of_forall fun _ => Finset.sum_apply ..))

lemma lift_exists {P : (i : q.I) → ((press R p (q.n i)).obj X ⟶ (press R p (q.n i)).obj Y) → Prop}
    (h : ∀ᶠ i in q.u, ∃ f, P i f) :
    ∃ f : q.Family R p X Y, ∀ᶠ i in q.u, P i (f i) := by
  let f : q.Family R p X Y := fun i => Classical.epsilon (P i)
  exact ⟨f,h.mono fun _ he => Classical.epsilon_spec he⟩

include v

lemma divide (X) (n : ℕ) (hn : n ≠ 0) : IsIso (n • 𝟙 (Arrival H X)) := by
  have h := (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero (R := ℚ_[p]).mpr hn)).map (v.fieldAt X)
  rw [map_natCast, ← nsmul_one] at h
  exact (End.isUnit_iff _).mp h

/-- Multiplication by a nonzero integer on test homs is injective. -/
lemma cancel {n : ℕ} (hn : n ≠ 0) {Z : E} {f g : Arrival H X ⟶ Z}
    (e : n • f = n • g) : f = g := by
  have := v.divide X n hn
  rwa [← cancel_epi (n • 𝟙 _), Preadditive.nsmul_comp, Preadditive.nsmul_comp,
    Category.id_comp, Category.id_comp]

lemma exists_div (n : ℕ) (hn : n ≠ 0) {Z : E} (f : Arrival H X ⟶ Z) :
    ∃ g, n • g = f := by
  have := v.divide X n hn
  exact ⟨inv (n • 𝟙 _) ≫ f, by
    rw [← Category.id_comp (inv _ ≫ f), ← Preadditive.nsmul_comp, IsIso.hom_inv_id_assoc]⟩

/-- A stable cleared sequence can be divided. -/
lemma exists_limit (f : ℕ → (Arrival H X ⟶ Arrival H Y))
    (h : ∀ᶠ k in atTop, p.val • f k = f (k+1)) :
    ∃ g, ∀ᶠ k in atTop, (p.val ^ k) • g = f k := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  obtain ⟨g,hg⟩ := v.exists_div _ (pow_ne_zero k p.prop.ne_zero) (f k)
  refine ⟨g,(eventually_ge_atTop k).mono ?_⟩
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact hg
  | succ j hj ih => rw [pow_succ',mul_smul,ih,hk j hj]

lemma minus (f g : q.Family R p X Y) :
    v.lift f - v.lift g = v.lift fun i => f i - g i :=
  (map_sub v.add f g).symm

variable {Ω : Type*} [MeasurableSpace Ω]

abbrev MF (p) (q : Flight) (Ω : Type*) [MeasurableSpace Ω] (X : Raw R.A) :=
  ∀ i, MCut Ω ((press R p (q.n i)).obj X)

def mask (m : MF p q Ω X) : MCut Ω (Arrival H X) where
  cut U := v.lift fun i => (m i).cut U
  empty := by rw [v.zero]; exact v.congr (.of_forall fun i => (m i).empty)
  univ := by rw [v.identity]; exact v.congr (.of_forall fun i => (m i).univ)
  compl h := by
    rw [v.identity,v.minus]
    exact v.congr (.of_forall fun i => (m i).compl h)
  inter h g := by rw [v.comp]; exact v.congr (.of_forall fun i => (m i).inter h g)

lemma mask_cut (m : MF p q Ω X) (U) :
    (v.mask m).cut U = v.lift fun i => (m i).cut U := rfl

variable {m : MF p q Ω X} {m' : MF p q Ω Y}

lemma supported {A}
    (h : ∀ᶠ i in q.u, (m i).Supported A) : (v.mask m).Supported A := by
  intro U g t; rw [v.mask_cut,v.zero]
  exact v.congr (h.mono fun _ e => e g t)

lemma twine {f : q.Family R p X Y} (h : ∀ᶠ i in q.u, (m i).Twine (m' i) (f i)) :
    (v.mask m).Twine (v.mask m') (v.lift f) := by
  intro U g; rw [v.mask_cut,v.mask_cut,v.comp,v.comp]
  exact v.congr (h.mono fun _ e => e g)

end Visa

open Classical in
def dirac {Ω : Type*} [MeasurableSpace Ω]
    {C : Type*} [Category* C] [Preadditive C] (X : C) (w : Ω) : MCut Ω X where
  cut U := if w ∈ U then 𝟙 _ else 0
  empty := by simp
  univ := by simp
  compl {s} _ := by by_cases w ∈ s <;> simp [*]
  inter {s t} _ _ := by by_cases w ∈ s <;> by_cases w ∈ t <;> simp [*]

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
