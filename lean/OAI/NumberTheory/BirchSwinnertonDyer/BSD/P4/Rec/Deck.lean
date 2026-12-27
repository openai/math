module
import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Flight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.IdemSplit
public import Mathlib.Algebra.Homology.Homotopy


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Rec

variable {C : Type*} [Category C] [Preadditive C]


open Category Preadditive SharedCat

/-- Physical log cutoffs in the recurrence. `T` is the horizon;
`o` the base at which we have propagation through the fixed
scripts and probes. -/
structure Radii where
  T : ℝ
  o : ℝ
  large : 100 ≤ T

namespace Radii
variable (r : Radii)

def z : ℝ := r.o - 4*r.T
def ν : ℝ := r.o + 7*r.T
def φ : ℝ := r.ν - r.T
def a : ℝ := r.ν + 7*r.T
def ell : ℝ := r.ν + 20*r.T

end Radii

/-- Linear inequalities among the cutoffs. -/
macro "radii " r:term:max : tactic =>
  `(tactic| (have := Radii.large $r
             simp only [Radii.z,Radii.φ,Radii.ν,Radii.a,Radii.ell] at *
             linarith))

/-- The terms scanned, with their germ complex. -/
structure Deck (r : Radii) (X K : CochainComplex C ℤ) where
  s (i) : Scan (X.X i) (K.X i)
  gain i : (s i).Gain (s (i+1)) (X.d i (i+1)) r.o 0 (7*r.T)
  germ i : (s i).Link (s (i+1)) (X.d i (i+1)) (K.d i (i+1))
  high i : IdemSplit ((s i).tail r.ν)

namespace Deck
variable {r : Radii} {X K : CochainComplex C ℤ} (D : Deck r X K)

abbrev A (i) := (D.s i).A

def m (i) : D.A i ⟶ D.A (i+1) :=
  (D.s i).matrix (D.s _) (X.d i (i+1)) r.o

lemma flight (i) : (D.s i).Flight (D.s _).toTrim (D.m i) 0 (7*r.T) :=
  (D.gain i).flight

@[reassoc]
lemma p_m (i) :
    (D.s i).p ≫ D.m i = X.d i (i+1) ≫ (D.s (i+1)).p ≫ (D.s (i+1)).tail r.o :=
  (D.gain i).matrix

@[reassoc]
lemma sq_tail (i) : D.m i ≫ D.m (i+1) ≫ (D.s _).tail r.ν = 0 := by
  rw [← cancel_epi (D.s i).p, D.p_m_assoc, (D.flight _).tail (by radii r), D.p_m_assoc]
  simp

lemma ι_from (i) : (D.s i).From r.ν (D.high i).ι :=
  (D.high i).ι_e

def d (i) : (D.high i).obj ⟶ (D.high (i+1)).obj :=
  (D.high i).map (D.high _) (D.m i)

@[reassoc]
lemma d_ι (i) : D.d i ≫ (D.high _).ι = (D.high i).ι ≫ D.m i := by
  have h := ((D.flight i).high (D.ι_from i)).tail
  rw [add_zero] at h
  simpa [d, IdemSplit.map, IdemSplit.π_ι] using h

@[reassoc]
lemma sq (i) : D.d i ≫ D.d (i+1) = 0 := by
  rw [← cancel_mono (D.high _).ι, ← (D.ι_from (i+1+1)).tail,
      assoc, d_ι_assoc, d_ι_assoc, sq_tail, comp_zero, zero_comp]

@[instance_reducible]
def Y : CochainComplex C ℤ :=
  .of (fun i => (D.high i).obj) D.d D.sq

lemma Y_d (i) : D.Y.d i (i+1) = D.d i := CochainComplex.of_d _ D.d i

def ins (i) : K.X i ⟶ D.Y.X i :=
  (D.s i).germ.j ≫ (D.high i).π

@[reassoc]
lemma ins_ι (i) : D.ins i ≫ (D.high _).ι = (D.s i).germ.j := by
  simp [ins, IdemSplit.π_ι]

instance (i) : Mono (D.ins i) := mono_of_mono_fac (D.ins_ι i)

@[reassoc]
lemma ins_d (i) : D.ins i ≫ D.d i = K.d i (i+1) ≫ D.ins (i+1) := by
  erw [← cancel_mono (D.high _).ι, assoc, d_ι, ins_ι_assoc, assoc, ins_ι]
  exact (D.gain i).matrix_germ (D.germ i)

def includeK : K ⟶ D.Y :=
  CochainComplex.ofHom D.ins (by simp [D.Y_d,D.ins_d])

/-- A family of rays out of compact cochains, indexed by where we
start the tier-1 probes. These need not be chain maps. -/
structure Optic (Cpt : CochainComplex C ℤ) where
  ray (t : ℝ) (i : ℤ) : Cpt.X i ⟶ D.A i
  ray_from t i : (D.s i).From t (ray t i)
  ray_below {t u} (h : t ≤ u) i : (D.s i).Below (u + 4*r.T) (ray t i - ray u i)

namespace Optic
variable {D} {Cpt : CochainComplex C ℤ} (P : D.Optic Cpt)

def part (t u : ℝ) (i : ℤ) := P.ray t i - P.ray u i

lemma part_join (t u v) (i) : P.part t u i + P.part u v i = P.part t v i := by
  simp [part]

def aim (i) : Cpt.X i ⟶ D.Y.X i :=
  P.ray r.ν i ≫ (D.high i).π

@[reassoc]
lemma aim_ι (i) : P.aim i ≫ (D.high i).ι = P.ray r.ν i := by
  rw [aim,assoc,IdemSplit.π_ι,(P.ray_from ..).tail]

def err (t : ℝ) (i : ℤ) : Cpt.X i ⟶ D.A (i+1) :=
  P.ray t i ≫ D.m i - Cpt.d i (i+1) ≫ P.ray t (i+1)

lemma err_from (t i) : (D.s _).From t (P.err t i) :=
  (((D.flight i).high (P.ray_from t i)).mono (by simp)).sub ((P.ray_from ..).pre _)

lemma err_part (t u i) :
    P.err t i - P.err u i =
      P.part t u i ≫ D.m i - Cpt.d i _ ≫ P.part t u _ := by
  rw [part, part, sub_comp, comp_sub, err, err]
  exact sub_sub_sub_comm ..

lemma err_below {t u} (h : t ≤ u) (i) :
    (D.s _).Below (u+11*r.T) (P.err t i - P.err u i) := by
  rw [err_part]
  exact (((D.flight i).low (P.ray_below h i)).mono (by linarith)).sub
    (((P.ray_below h _).mono (by linarith [r.large])).pre _)

@[reassoc]
lemma aim_err (i) :
    (P.aim i ≫ D.Y.d i (i+1) - Cpt.d i (i+1) ≫ P.aim (i+1)) ≫ (D.high _).ι =
      P.err r.ν i := by simp [err,Y_d,d_ι,aim_ι_assoc,aim_ι]

/-- Key identity implying the error is finite:
when starting at the early cut z, the tail error vanishes.
-/
def Clear : Prop := ∀ i, P.err r.z i ≫ (D.s _).tail r.ν = 0

namespace Clear
variable {P} (h : P.Clear)
include h

lemma below (i) : (D.s _).Below r.ell (P.err r.ν i) := by
  have e := ((P.err_below (show r.z ≤ r.ν by radii r) i).mono
    (show _ ≤ r.ell by radii r)).tail
  rwa [sub_comp, (D.s _).tail_zero _ (h i) (by radii r), zero_sub, neg_eq_zero] at e

lemma band (i) :
    P.err r.ν i ≫ (D.s _).band r.ν r.ell = P.err r.ν i := by
  rw [Trim.band, comp_sub, (h.below _).tail, sub_zero,
    (P.err_from ..).tail]

lemma via_low (i) :
    P.err r.ν i = - ((P.err r.z i - P.err r.ν i) ≫ (D.s _).tail r.ν) := by
  rw [sub_comp, h i, zero_sub, neg_neg, (P.err_from ..).tail]

lemma via_high (i) :
    P.err r.ν i = (P.err r.ν i - P.err r.ell i) ≫ (D.s _).band r.ν r.ell := by
  rw [sub_comp, h.band, (P.err_from ..).band (by radii r), sub_zero]

end Clear

variable {M G : CochainComplex C ℤ}

/-- On meromorphic input the early ray is read by recurrence projection
and then ordinary reading on terms. -/
def Reads (f : M ⟶ Cpt) (q : M ⟶ X) : Prop :=
  ∀ i, f.f i ≫ P.ray r.z i = q.f i ≫ (D.s i).p ≫ (D.s i).tail r.o

def Links (g : G ⟶ Cpt) (k : G ⟶ K) : Prop :=
  ∀ t i, g.f i ≫ P.ray t i = k.f i ≫ (D.s i).germ.j

variable {P} {f : M ⟶ Cpt} {q : M ⟶ X} {g : G ⟶ Cpt} {k : G ⟶ K}

@[reassoc]
lemma Reads.err (h : P.Reads f q) (i) :
    f.f i ≫ P.err r.z i ≫ (D.s _).tail r.ν = 0 := by
  rw [Optic.err, sub_comp, assoc, assoc, comp_sub, f.comm_assoc,
    reassoc_of% h, (D.flight _).tail (by radii r), D.p_m_assoc,
    q.comm_assoc, reassoc_of% h, sub_self]

@[reassoc]
lemma Reads.high (h : P.Reads f q) (i) :
    f.f i ≫ P.ray r.ν i ≫ (D.s _).tail r.a =
      q.f i ≫ (D.s i).p ≫ (D.s i).tail r.a := by
  have e := ((P.ray_below (show r.z ≤ r.ν by radii r) i).mono
    (show _ ≤ r.a by radii r)).tail
  rw [sub_comp, sub_eq_zero] at e
  rw [← e, reassoc_of% h, (D.s _).tail_tail (by radii r)]

@[reassoc]
lemma Links.err (h : P.Links g k) (t i) :
    g.f i ≫ P.err t i = 0 := by
  rw [Optic.err, comp_sub, g.comm_assoc, reassoc_of% h, m,
      (D.gain i).matrix_germ (D.germ i), k.comm_assoc, h, sub_self]

@[reassoc]
lemma Links.aim (h : P.Links g k) (i) :
    g.f i ≫ P.aim i = k.f i ≫ D.ins i := by
  rw [Optic.aim, reassoc_of% h, ins]

/-- Transfer the factorization of a ray difference across a quotient of
complexes. -/
lemma err_fac {t u} {B : CochainComplex C ℤ} (v : Cpt ⟶ B)
    (r : ∀ i, B.X i ⟶ D.A i) (fac : ∀ i, v.f i ≫ r i = P.part t u i) (i) :
    P.err t i - P.err u i = v.f i ≫ (r i ≫ D.m i - B.d i (i+1) ≫ r (i+1)) := by
  rw [err_part, comp_sub, reassoc_of% fac, v.comm_assoc, fac]

lemma row_part {u} (hu : r.ν ≤ u) (i) :
    P.err r.z i ≫ (D.s _).band u (u+r.T) =
      (P.err (u-11*r.T) i - P.err (u+r.T) i) ≫ (D.s _).band u (u+r.T) := by
  have le : u ≤ u+r.T := by radii r
  rw [sub_comp, (P.err_from (u+r.T) _).band le,
    sub_zero, ← sub_eq_zero, ← sub_comp]
  exact ((P.err_below (by radii r) _).mono (by radii r)).band le

def TestRow (P : D.Optic Cpt) (f : M ⟶ Cpt) (u : ℝ) : Prop :=
  ∃ (B : CochainComplex C ℤ) (v : Cpt ⟶ B),
    (∀ i, Epi (f.f i ≫ v.f i)) ∧
    (∀ i, ∃ b, v.f i ≫ b = P.part (u-11*r.T) (u+r.T) i)

lemma row_zero (h : P.Reads f q) {u} (hu : r.ν ≤ u)
    (test : P.TestRow f u) (i) :
    P.err r.z i ≫ (D.s _).band u (u+r.T) = 0 := by
  obtain ⟨B,v,e,hh⟩ := test
  choose b hb using hh
  have eq := P.row_part hu i
  rw [P.err_fac v b hb, assoc] at eq
  have epi := e i
  rw [eq]
  refine (congrArg (v.f i ≫ ·) (show _ = 0 from ?_)).trans (comp_zero ..)
  rw [← cancel_epi (f.f i ≫ v.f i), assoc, ← eq,
    ← (D.s _).tail_band hu (by radii r), h.err_assoc, zero_comp, comp_zero]

end Optic
end Deck

namespace Scan

variable {X K W : C} (S : Scan X K) (x : W ⟶ S.A)

lemma band_zero_bounded {a T} (h : ∀ u ≥ a, x ≫ S.band u (u+T) = 0)
    (ht : 0 < T) (b) (le : a ≤ b) :
    x ≫ S.band a b = 0 := by
  have loop (n : ℕ) : x ≫ S.band a (a+n*T) = 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc,
        ← S.join a (a+n*T), comp_add, ih, zero_add, h]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) ht.le)
  obtain ⟨n,hn⟩ := exists_nat_gt ((b - a) / T)
  exact S.band_zero _ (loop n) le_rfl le
    (sub_le_iff_le_add'.mp ((div_lt_iff₀ ht).mp hn).le)

end Scan

namespace Deck.Optic
variable {r : Radii} {X K : CochainComplex C ℤ} {D : Deck r X K}
  {Cpt M G : CochainComplex C ℤ} {P : D.Optic Cpt}
  {f : M ⟶ Cpt} {q : M ⟶ X} {g : G ⟶ Cpt} {k : G ⟶ K}

/-- Early ray error vanishes on the high tail: vanishing on the germ
lets us detect the error using finite bands; each finite band can be
tested after restriction to the meromorphic complex. -/
lemma clear (h : P.Reads f q) (l : P.Links g k)
    (sep : ∀ (i) (x : Cpt.X i ⟶ D.A (i+1)), g.f i ≫ x = 0 →
      (∀ u, x ≫ (D.s _).tail u = x) → x = 0)
    (test : ∀ u ≥ r.ν, P.TestRow f u) :
    P.Clear := by
  intro i
  refine sep i _ (by rw [l.err_assoc,zero_comp]) ?_
  exact (D.s _).tail_high _ _ ((D.s _).band_zero_bounded _
    (fun u hu => P.row_zero h hu (test _ hu) i) (by radii r))

end Deck.Optic
end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
