module

public import OAI.AlgebraicGeometry.Langlands.ArtinSchreierSheaves
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AdicBasic
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Spectrum
import Mathlib.Algebra.Field.GeomSum

/-!
# AS augmentation sheaf, stalk spectra calculation
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Chorus

open NumberTheory.Langlands.Extensions

set_option autoImplicit false
open Spell

abbrev Index (p : ℕ) := {i : ZMod p // i ≠ 0}

variable {p ℓ : ℕ}

def val {A : Type*} [Zero A] (x : Index p → A) (i : ZMod p) : A :=
  if h : i = 0 then 0 else x ⟨_,h⟩



variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def shift (i : ZMod p) : (Index p → A) →+ (Index p → A) :=
  .mk' (fun x j => val x (j+i) - val x i) (by
    intros; funext j; simp only [val,Pi.add_apply]; split_ifs <;> simp [add_sub_add_comm]; exact add_comm ..)

lemma val_shift (i : ZMod p) (x : Index p → A) (j : ZMod p) :
    val (shift i x) j = val x (j+i) - val x i := by
  rw [val]; split
  · subst j; simp
  · rfl

@[instance_reducible]
def band (p : ℕ) (A : Ab) : Band p where
  M := Ab.of (Index p → A)
  act := shift
  id x := by ext j; change val x (j+0) - val x 0 = _; simp [val,j.prop]
  add i k x := by
    funext j
    change val x (j+(i+k)) - val x (i+k) = val (shift k x) (j+i) - val (shift k x) i
    rw [val_shift,val_shift,add_assoc,sub_sub_sub_cancel_right]

def down (p : ℕ) (f : A →+ B) : (Index p → A) →+ (Index p → B) :=
  .mk' (fun x j => f (x j)) (by intros; funext; exact map_add ..)

lemma down_shift (f : A →+ B) (i : ZMod p) (x : Index p → A) :
    down p f (shift i x) = shift i (down p f x) := by
  funext j
  change f (val x _ - val x _) = val _ _ - val _ _
  rw [map_sub]
  unfold val; rw [apply_dite f, apply_dite f, map_zero]; rfl


open CategoryTheory
variable (V : Tower ℓ)

@[instance_reducible]
def stage (p : ℕ) : Tower ℓ where
  obj n := (band p (V.obj n)).M
  step n := down p (V.step n)
  killed n x := funext fun j => V.killed n (x j)

section
variable [Fact p.Prime] {X U : Spc} (s : Spell p X)

@[instance_reducible]
def sing : Adic ℓ etale X where
  obj n := s.sh (band p (V.obj n))
  step n := s.shMap _ _ _ (down_shift (V.step n))
  killed n _ := (stage V p).killed n

lemma lisse (h : V.FiniteLevels) (n) :
    ((sing V s).obj n).FinLisse :=
  have := h n
  have : Finite (band p (V.obj n)).M := inferInstanceAs (Finite (Index p → V.obj n))
  s.lisse _

lemma pt (x : etale.Pt X) : (sing V s).pt x = stage V p := rfl

def split {u : U ⟶ X} {b} (h : s.Root u b) :
    (Adic.const etale U (stage V p)).Hom ((sing V s).pull u) where
  app n := trivialize (band p (V.obj n)) h
  comm n := by
    ext y x : 3
    exact down_shift (V.step n) (s.phase u b y) x

lemma split_bij {u : U ⟶ X} {b} (h : s.Root u b) :
    (split V s h).Bijective :=
  fun n y => (band p (V.obj n)).bij (s.phase u b y)

end

def move (i : ZMod p) : (stage V p).Hom (stage V p) where
  app _ := shift i
  comm n := down_shift (V.step n) i



def get (j : Index p) : (stage V p).Hom V where
  app _ := .mk' (fun x => x j) (by intros; rfl)
  comm _ _ := rfl

def put (j : Index p) : V.Hom (stage V p) where
  app _ := .mk' (fun x k => if k = j then x else 0) (by
    intro x y; funext k; change (if _ then x+y else 0) = (if _ then x else 0) + (if _ then y else 0)
    split <;> simp)
  comm n x := by
    funext k
    change V.step _ (if _ then _ else _) = if _ then _ else _
    split <;> simp

lemma get_put (j : Index p) : (get V j).comp (put V j) = V.id := by
  ext n x; change (if j=j then x else 0) = x; simp

variable [Fact p.Prime]

lemma decomp : ∑ j : Index p, (put V j).comp (get V j) = (stage V p).id := by
  ext n x
  funext k
  let e : ((stage V p).Hom (stage V p)) →+ V.obj n :=
    .mk' (fun f => f.app n x k) (by intros; rfl)
  change e (∑ _, _) = x k
  rw [map_sum]
  change ∑ j : Index p, (if k = j then x j else 0) = _
  simp


lemma diagonal (i : ZMod p) (j : Index p) :
    (get V j).comp ((move V i).comp (put V j)) =
      (if i=0 then V.id else 0) + (if i=j then -V.id else 0) := by
  ext n x
  have h (k : ZMod p) : val ((put V j).app n x) k = if k = j then x else 0 := by
    rw [val]; split
    · subst k; simp [Ne.symm j.prop]
    · rename_i hk
      change (if (⟨k,hk⟩ : Index p) = j then x else 0) = _
      simp [Subtype.ext_iff]
  change val ((put V j).app n x) (j.val+i) - val ((put V j).app n x) i = _
  simp only [h, add_eq_left]
  split_ifs <;> simp

variable [Fact ℓ.Prime]

private def qmap (A B : Tower ℓ) : (A.Hom B) →+ (A.Q →ₗ[ℚ_[ℓ]] B.Q) :=
  .mk' Tower.Hom.Q Tower.Hom.add_Q

lemma decomp_Q : ∑ j : Index p, (put V j).Q.comp (get V j).Q = LinearMap.id := by
  have e := congrArg (qmap _ _) (decomp (p := p) V)
  rw [map_sum] at e
  simpa [qmap,Tower.Hom.comp_Q,Tower.id_Q] using e



variable [FiniteDimensional ℚ_[ℓ] V.Q]
  [FiniteDimensional ℚ_[ℓ] (stage V p).Q]

open LinearMap in
lemma trace_move (hr : Module.finrank ℚ_[ℓ] V.Q = 1) (i : ZMod p) :
    trace ℚ_[ℓ] _ (move V i).Q = (if i=0 then (p:ℚ_[ℓ]) else 0) - 1 := by
  have d : (move V i).Q = ∑ j : Index p,
      ((move V i).Q.comp (put V j).Q).comp (get V j).Q := by
    conv => lhs; rw [← comp_id (move V i).Q, ← decomp_Q V]
    ext; simp
  have h (j : Index p) : trace ℚ_[ℓ] _ (((move V i).Q.comp (put V j).Q).comp (get V j).Q) =
      (if i=0 then 1 else 0) + (if i=j then -1 else 0) := by
    rw [trace_comp_comm', ← Tower.Hom.comp_Q, ← Tower.Hom.comp_Q, diagonal]
    change trace ℚ_[ℓ] _ (qmap _ _ (_ + _)) = _
    simp only [map_add, apply_ite (qmap _ _), apply_ite (trace _ _), map_neg, map_zero]
    simp [qmap, Tower.id_Q, trace_id, hr]
  rw [d,map_sum]
  simp_rw [h]
  by_cases hi : i = 0
  · have hp := (Fact.out (p := p.Prime)).one_lt
    have hne (j : Index p) : 0 ≠ j.val := Ne.symm j.prop
    simp [hi,hne,Index,Fintype.card_subtype_compl,ZMod.card,Nat.cast_sub hp.le]
  · have h' (j : Index p) : i = j.val ↔ (⟨i,hi⟩ : Index p) = j := by rw [Subtype.ext_iff]
    simp [hi,h']


lemma spectral (hr : Module.finrank ℚ_[ℓ] V.Q = 1) (i : ZMod p)
    (ι : ℚ_[ℓ] →+* ℂ) :
    ∀ z ∈ spectrum ι (move V i).Q, z^p = 1 ∧ (z = 1 ↔ i = 0) := by
  have zero : (move V (0 : ZMod p)).Q = 1 := by
    have : move V (0 : ZMod p) = (stage V p).id := by
      ext n x; exact (band _ _).id x
    rw [this,Tower.id_Q]; rfl
  by_cases hi : i = 0
  · rw [hi,zero,spectrum_one]
    intro z hz; simp [(Multiset.mem_replicate.mp hz).2]
  have pow (n : ℕ) : (move V i).Q^n = (move V (n • i)).Q := by
    induction n with
    | zero => rw [pow_zero,zero_smul,zero]
    | succ n ih =>
      rw [pow_succ,ih,succ_nsmul,Module.End.mul_eq_comp, ← Tower.Hom.comp_Q]
      congr 1
      ext m x; exact ((band _ _).add _ _ x).symm
  let S := spectrum ι (move V i).Q
  have root (z : ℂ) (hz : z ∈ S) : z^p = 1 := by
    have e : z^p ∈ spectrum ι ((move V i).Q^p) := by
      rw [spectrum_pow, Multiset.mem_map]; exact ⟨_,hz,rfl⟩
    rw [pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,zero,spectrum_one] at e
    exact (Multiset.mem_replicate.mp e).2

  classical
  have count (U : Multiset ℂ) (h : ∀ z ∈ U, z^p = 1) :
      ∑ n ∈ Finset.range p, U.powerSum n = U.count 1 * (p:ℂ) := by
    induction U using Multiset.induction with
    | empty => simp [Multiset.powerSum]
    | cons z U ih =>
      simp only [Multiset.mem_cons, forall_eq_or_imp] at h
      simp only [Multiset.powerSum,Multiset.map_cons,Multiset.sum_cons,Finset.sum_add_distrib]
      unfold Multiset.powerSum at ih
      rw [ih h.2]
      by_cases hz : z = 1
      · subst z; simp; ring
      · rw [geom_sum_eq hz,h.1,Multiset.count_cons_of_ne (Ne.symm hz)]; ring
  have hp : 0 < p := (Fact.out (p := p.Prime)).pos
  have eq (n) (hn : n ∈ Finset.range p) :
      S.powerSum n = (if n=0 then (p:ℂ) else 0)-1 := by
    rw [spectrum_powerSum,pow,trace_move V hr]
    have e : n • i = 0 ↔ n = 0 := by
      rw [nsmul_eq_mul, mul_eq_zero, or_iff_left hi, CharP.cast_eq_zero_iff _ p]
      exact ⟨fun h => Nat.eq_zero_of_dvd_of_lt h (Finset.mem_range.mp hn), by rintro rfl; exact dvd_zero _⟩
    simp only [e]; split <;> simp

  have e0 : (S.count 1 : ℂ)*p = 0 := by
    rw [← count S root, Finset.sum_congr rfl eq, Finset.sum_sub_distrib]; simp [hp]
  have e1 : 1 ∉ S := by
    rw [← Multiset.count_eq_zero]
    exact_mod_cast (mul_eq_zero.mp e0).resolve_right (by exact_mod_cast hp.ne')
  exact fun z hz => ⟨root _ hz, iff_of_false (by rintro rfl; exact e1 hz) hi⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Chorus
