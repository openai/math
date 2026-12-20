module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Good
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Exact
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Generate

/-!
# Resolutions and vanishing

A polarization yields embeddings into good acyclic bundles, and high twists
of any bundle have vanishing positive cohomology.
-/


@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}
variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]
variable {ι κ : Type}


namespace Bundle

/-- A retract of some finite sum of copies. -/
def SumRetract (V : Bundle X m) (W : Bundle X p) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (f : ι → Matrix p m X.Fn) (g : ι → Matrix m p X.Fn),
    (∀ i, f i ∈ V.hom W) ∧ (∀ i, g i ∈ W.hom V) ∧ ∑ i, g i * f i = 1

variable {V : Bundle X m} {W : Bundle X p}

lemma Hmap_resolve [Fintype ι] {f : ι → Matrix p m X.Fn} {g : ι → Matrix m p X.Fn}
    (hf : ∀ i, f i ∈ V.hom W) (hg : ∀ i, g i ∈ W.hom V)
    (e : ∑ i, g i * f i = 1) {n : ℕ} (x : V.H n) :
    ∑ i, Hmap (hg i) n (Hmap (hf i) n x) = x := by
  simp only [← Hmap_mul]
  rw [Hmap_sum _ V.one_mem e, Hmap_one]

lemma SumRetract.subsingleton (h : SumRetract V W) {n : ℕ} (hw : Subsingleton (W.H n)) :
    Subsingleton (V.H n) := by
  obtain ⟨ι,_,_,_,hf,hg,e⟩ := h
  constructor
  intro x y
  rw [← Hmap_resolve hf hg e x, ← Hmap_resolve hf hg e y]
  exact Finset.sum_congr rfl fun _ _ => congrArg _ (Subsingleton.elim ..)

lemma SumRetract.concentrated (h : SumRetract V W) {n : ℕ} (hw : W.Concentrated n) :
    V.Concentrated n :=
  fun _ hn => h.subsingleton (hw _ hn)

lemma SumRetract.good [X.Admissible] (h : SumRetract V W) (hw : W.GoodBaseChange) :
    V.GoodBaseChange := by
  obtain ⟨ι,_,f,g,hf,hg,e⟩ := h
  refine goodBaseChange_iff.mpr fun n => (Web.good_pi (fun _ : ι => hw.good n)).retract
    (Web.toPi fun i => HwebMap (hf i) n) (Web.fromPi fun i => HwebMap (hg i) n) ?_
  intro B _ φ x
  exact Hmap_resolve (fun i => extend_mem φ (hf i)) (fun i => extend_mem φ (hg i))
    (by
      simp only [← Matrix.map_mul]
      have := congrArg (fun z : Matrix m m X.Fn => z.map (X.extend φ)) e
      rw [Mat.map_one] at this
      rw [← this]
      ext a b : 1
      simp only [Matrix.sum_apply,Matrix.map_apply,map_sum]) x

lemma SumRetract.twist (h : SumRetract V W) (L : Line X) :
    SumRetract (V.twist L) (W.twist L) := by
  simpa only [SumRetract, hom_twist_twist] using h

lemma sumRetract_free : SumRetract (free X m) (free X Unit) := by
  let f (i : m) : Matrix Unit m X.Fn := Matrix.of fun _ j => if j = i then 1 else 0
  refine ⟨m, inferInstance, f, fun i => (f i).transpose,
    fun i => mem_free_free.mpr fun _ j => ?_,
    fun i => mem_free_free.mpr fun j _ => ?_, ?_⟩
  · by_cases e : j = i <;> simp [f,e]
  · by_cases e : j = i <;> simp [f,e]
  ext i j : 1
  simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, f]

lemma sumRetract_copies (L : Line X) : SumRetract ((free X m).twist L) L.bundle := by
  rw [← Line.free_twist]
  exact sumRetract_free.twist L

end Bundle

open Bundle
namespace Line
variable {L : Line X}

lemma Concentrated.copies {i : ℕ} (h : L.Concentrated i) :
    ((free X m).twist L).Concentrated i :=
  (sumRetract_copies L).concentrated h

lemma Acyclic.copies (h : L.Acyclic) : ((free X m).twist L).Acyclic :=
  Concentrated.copies h

lemma GoodBaseChange.copies [X.Admissible] (h : L.GoodBaseChange) :
    ((free X m).twist L).GoodBaseChange :=
  (sumRetract_copies L).good h

end Line

namespace Ex

variable {M N P : Type*} [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]
  {f : M →ₗ[A] N} {g : N →ₗ[A] P}

lemma inj (h : Exact f g) (hm : Subsingleton M) : Injective g := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x,rfl⟩ := (h _).mp hy
  rw [Subsingleton.elim x 0, map_zero]

lemma surj (h : Exact f g) (hp : Subsingleton P) : Surjective f :=
  fun _ => (h _).mp (Subsingleton.elim ..)

lemma subsing (h : Exact f g) (hm : Subsingleton M) (hp : Subsingleton P) :
    Subsingleton N :=
  (surj h hp).subsingleton

lemma subsing_bij (hf : Bijective f) : Subsingleton M ↔ Subsingleton N :=
  ⟨fun _ => hf.2.subsingleton, fun _ => hf.1.subsingleton⟩

end Ex

namespace Bundle

/-- Embedding resolution step. -/
structure Step (V : Bundle X m) (P : Bundle X p) (Q : Bundle X q) where
  i : Matrix p m X.Fn
  hi : i ∈ V.hom P
  j : Matrix q p X.Fn
  hj : j ∈ P.hom Q
  split : Mat.Split i j
  acyclic : P.Acyclic
  good : P.GoodBaseChange

lemma exists_step [hp : X.Projective] (V : Bundle X m) :
    ∃ k d : ℕ, ∃ P : Bundle X (Fin k), ∃ Q : Bundle X (Fin d), Nonempty (Step V P Q) := by
  obtain ⟨L,h⟩ := hp.exists_polar
  obtain ⟨N,hN⟩ := h.positive
  obtain ⟨n,hn,k,i,hi,e⟩ := ((Filter.eventually_ge_atTop N).and (h.ample.eventually_mono V)).exists
  obtain ⟨d,Q,j,hj,s⟩ := exists_coker hi e
  exact ⟨k,d,_,Q,⟨i,hi,j,hj,s,(hN n hn).1.copies,(hN n hn).2.copies⟩⟩

namespace Step
variable [X.Admissible] {V : Bundle X m} {P : Bundle X p} {Q : Bundle X q}
variable (s : Step V P Q)

def base (φ : A →+* B) : Step (V.base φ) (P.base φ) (Q.base φ) where
  i := s.i.map (X.extend φ)
  hi := extend_mem φ s.hi
  j := s.j.map (X.extend φ)
  hj := extend_mem φ s.hj
  split := s.split.map _
  acyclic := s.acyclic.base s.good φ
  good := s.good.base φ

lemma les : LES (Hmap s.hi) (Hmap s.hj) (delta s.hi s.hj) :=
  Bundle.les s.hi s.hj s.split

lemma surj (n : ℕ) : Surjective (delta s.hi s.hj n) :=
  Ex.surj (s.les.exact_a n) (s.acyclic _ (Nat.succ_ne_zero _))

lemma bij (n : ℕ) : Bijective (delta s.hi s.hj (n+1)) :=
  ⟨Ex.inj (s.les.exact_c _) (s.acyclic _ (Nat.succ_ne_zero _)), s.surj _⟩

end Step

lemma finite_H_field {F : Type} [Field F] {T : Space F} [T.Projective]
    (V : Bundle T m) (n : ℕ) : Module.Finite F (V.H n) := by
  induction n generalizing m with
  | zero =>
    obtain ⟨_,_,_,_,⟨s⟩⟩ := V.exists_step
    have := s.good.finite 0
    exact Module.Finite.of_injective _ s.les.inj_zero
  | succ n ih =>
    obtain ⟨_,_,_,Q,⟨s⟩⟩ := V.exists_step
    have := ih Q
    exact Module.Finite.of_surjective _ (s.surj n)

end Bundle

namespace Line.Polar
open Filter

variable {L : Line X}

private lemma step_acyclic (h : L.Polar) {T : ι → X.Sub} (a : Atlas T)
    (d : ℕ) (V : Bundle X m) :
    ∀ᶠ n : ℕ in atTop, ∀ i ≠ 0, Nat.card ι ≤ i + d →
      Subsingleton ((V.twist (n • L)).H i) := by
  have := a.admissible
  induction d generalizing m with
  | zero =>
    exact Eventually.of_forall fun _ _ _ hi => Bundle.H_subsingleton _ a hi
  | succ d ih =>
    obtain ⟨r,k,g,hg,e⟩ := (h.ample.eventually_epi V).exists
    obtain ⟨l,U,f,hf,s⟩ := exists_ker hg e
    obtain ⟨N,hN⟩ := h.positive
    refine ((ih U).and (eventually_ge_atTop (r+N))).mono fun n ⟨hu,hn⟩ i hi hd => ?_
    have van : (((free X (Fin k)).twist (-(r • L))).twist (n • L)).Acyclic := by
      have eq : -(r • L) + n • L = (n-r) • L := by
        rw [neg_add_eq_sub, sub_eq_iff_eq_add, ← add_smul, Nat.sub_add_cancel (by omega : r ≤ n)]
      rw [twist_twist, eq]
      exact (hN _ (by omega)).1.copies
    exact Ex.subsing
      ((Bundle.les (twist_mem (n • L) hf) (twist_mem (n • L) hg) s).exact_c i)
      (van i hi) (hu _ (Nat.succ_ne_zero _) (by omega))

/-- Serre vanishing for a polarized space. -/
lemma eventually_acyclic (h : L.Polar) (V : Bundle X m) :
    ∀ᶠ n : ℕ in atTop, (V.twist (n • L)).Acyclic := by
  obtain ⟨ι,_,a,_⟩ := h.ample
  exact (step_acyclic h a (Nat.card ι) V).mono fun _ hn i hi =>
    hn i hi (Nat.le_add_left _ _)

end Line.Polar
end OAI.NumberTheory.BSD.RADCOM.AG
