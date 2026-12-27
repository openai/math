module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Hang.Column
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Lower

/-!
# Fiber calculations (cells)
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Hang

open CategoryTheory Plate Common

open Dia Function
open scoped Common.Analytic

variable (k : ℕ) {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth) (x : R →+* Qbar)
variable {Y Z : QP R} {V W : QP ℚ}

abbrev localH (x : R →+* Qbar) (Y : QP R) := fiber x (of Y)
abbrev cup (x : R →+* Qbar) (Y : QP R) :
    DG.Pair (localH x Y) (localH x Y) (localH x Y) :=
  Sing.bCup (Y.pt (arch x)) ℚ

abbrev back (f : Y ⟶ Z) : (localH x Z).Hom (localH x Y) := side x (ofHom f)

lemma back_comp {T : QP R} (f : Y ⟶ Z) (g : Z ⟶ T) (z : localH x T) :
    back x (f ≫ g) z = back x f (back x g z) := by
  unfold back
  rw [ofHom_comp,side_post]

lemma back_cup (f : Y ⟶ Z) (z w) :
    back x f (cup x Z z w) = cup x Y (back x f z) (back x f w) :=
  Sing.bPull_bCup (f.pt (arch x)).hom.continuous _ _

abbrev descend (Y : QP R) : (Y.restrict a ha).BQ.Hom (localH x Y) :=
  lower a ha x (of Y)

lemma descend_cup (Y : QP R) (z w) :
    descend a ha x Y ((Y.restrict a ha).bqCup z w) =
      cup x Y (descend a ha x Y z) (descend a ha x Y w) :=
  Sing.bPull_bCup ((QP.ptIncl (.spec a archQ) (loomPoint a ha x)).app Y).hom.continuous _ _

lemma back_descend (f : Y ⟶ Z) (z) :
    back x f (descend a ha x Z z) =
      descend a ha x Y ((f.restrict a ha).BQ z) :=
  side_lower a ha x (ofHom f) z

abbrev ferry (V : QP ℚ) : V.BQ.Hom (localH x (V.bc a)) :=
  (descend a ha x _).comp (V.restrictCounit a ha).BQ

lemma ferry_eq_seam (V : QP ℚ) : ferry a ha x V = seam a x (of V) :=
  DFunLike.ext _ _ fun z => (seam_lower a ha x (of V) z).symm

lemma ferry_bij (V : QP ℚ) : Bijective (ferry a ha x V) := by
  rw [ferry_eq_seam]
  exact seam_bij _ _ _

lemma ferry_cup (V : QP ℚ) (z w) :
    ferry a ha x V (V.bqCup z w) =
      cup x _ (ferry a ha x V z) (ferry a ha x V w) := by
  change descend _ _ _ _ ((V.restrictCounit a ha).BQ _) = _
  rw [QP.Hom.BQ_bqCup,descend_cup]
  rfl

lemma ferry_nat (f : V ⟶ W) (z) :
    back x (f.bc a) (ferry a ha x W z) = ferry a ha x V (f.BQ z) := by
  have e := QP.restrictCounit_nat a ha f
  have t := congrArg (fun g => g.BQ z) e
  rw [QP.Hom.BQ_comp,QP.Hom.BQ_comp] at t
  exact (back_descend a ha x _ ((W.restrictCounit a ha).BQ z)).trans
    (congrArg (descend a ha x (V.bc a)) t)

variable {L : VB V} {K : VB W}

def shine (l : L.Rank 1) (i : ℕ) := ferry a ha x V (signal l i)

lemma deg_shine (l : L.Rank 1) (i : ℕ) :
    (localH x (V.bc a)).Deg (2*i) (shine a ha x l i) :=
  (ferry a ha x V).deg₀ (deg_signal l i)

lemma shine_eq (l : L.Rank 1) (i : ℕ) :
    shine a ha x l i =
      descend a ha x (V.bc a) (signal (l.pull (V.restrictCounit a ha)) i) := by
  rw [← pull_signal _ l (V.restrictCounit a ha) (.refl _)]
  rfl

lemma shine_pull (l : L.Rank 1) (m : K.Rank 1) (f : V.bc a ⟶ W.bc a)
    (e : L.pull (V.restrictCounit a ha) ≅
      (K.pull (W.restrictCounit a ha)).pull (f.restrict a ha)) (i : ℕ) :
    back x f (shine a ha x m i) = shine a ha x l i := by
  rw [shine_eq,shine_eq,back_descend,pull_signal _ _ _ e]

lemma shine_bc (l : L.Rank 1) (m : K.Rank 1) (f : V ⟶ W)
    (e : L ≅ K.pull f) (i : ℕ) :
    back x (f.bc a) (shine a ha x m i) = shine a ha x l i := by
  rw [shine,ferry_nat,pull_signal _ _ _ e]; rfl

lemma shine_span (l : L.Rank 1) (m : K.Rank 1) (f : Y ⟶ V.bc a) (g : Y ⟶ W.bc a)
    (e : (L.pull (V.restrictCounit a ha)).pull (f.restrict a ha) ≅
      (K.pull (W.restrictCounit a ha)).pull (g.restrict a ha)) (i : ℕ) :
    back x f (shine a ha x l i) = back x g (shine a ha x m i) := by
  rw [shine_eq,shine_eq,back_descend,back_descend]
  let q := (l.pull (V.restrictCounit a ha)).pull (f.restrict a ha)
  rw [pull_signal q _ _ (.refl _),pull_signal q _ _ e]

variable (E : VB V)

/-- Projective bundle column. -/
def beam (i : ℕ) :
    localH x (V.bc a) →ₗ[ℚ] localH x (E.proj.space.bc a) :=
  (cup x _).overQ (shine a ha x E.proj.line i) ∘ₗ (back x (E.proj.π.bc a)).overQ

lemma beam_ferry (i : ℕ) (z) :
    beam a ha x E i (ferry a ha x V z) = ferry a ha x _ (col E i z) := by
  rw [col_cup,ferry_cup,← ferry_nat]
  rfl

lemma beam_deg (i : ℕ) :
    (localH x (V.bc a)).OfDeg (localH x (E.proj.space.bc a)) (2*i) (beam a ha x E i) :=
  fun _ _ d => ((cup x _).deg (deg_shine a ha x E.proj.line i)
    ((back x (E.proj.π.bc a)).deg₀ d)).cast (add_comm ..)

lemma beam_bijective {r : ℕ} (e : E.Rank r) :
    Bijective (fun z : Fin r → _ => ∑ i, beam a ha x E i.val (z i)) := by
  let j := fun z : Fin r → V.BQ => fun i => ferry a ha x V (z i)
  have b : Bijective j :=
    (Equiv.piCongrRight (fun _ => Equiv.ofBijective _ (ferry_bij a ha x V))).bijective
  rw [← b.of_comp_iff]
  convert (ferry_bij a ha x _).comp (col_bijective E e) using 1
  funext z
  dsimp only [Function.comp_apply,j]
  simp only [beam_ferry,map_sum]

lemma shine_free (s : ℕ) (i : ℕ) (h : s ≤ i) :
    shine a ha x (trivialRank V s).proj.line i = 0 := by
  rw [shine,signal_free _ _ h,map_zero]

lemma shine_bank (l : L.Rank 1) (s : ℕ) (i : ℕ) :
    shine a ha x (bank s L).proj.line (s+i) =
      beam a ha x (bank s L) s (shine a ha x l i) := by
  rw [shine,shine,beam_ferry,signal_bank l]


open Character

abbrev fire (n i : ℕ) := shine a ha x (VB.ps_rank (Fin n)) i

lemma fire_eq (n i : ℕ) :
    fire a ha x n i = seam a x (of _) (Space.slice n i).eval := by
  rw [fire,shine,signal_ps,ferry_eq_seam]
  rfl

lemma fire_high {n i : ℕ} (h : n ≤ i) : fire a ha x n i = 0 := by
  rw [fire_eq,Space.slice_eq_zero h,M.eval_zero,map_zero]

lemma fire_ne {n i : ℕ} (h : i < n) : fire a ha x n i ≠ 0 := by
  rw [fire_eq]
  exact ((seam_bij a x _).1.ne (Space.eval_slice_ne h)).trans_eq (map_zero _)

lemma fire_basis (n : ℕ) :
    Bijective (fun z : Fin n → ℚ => ∑ i, z i • fire a ha x n i.val) := by
  let unit := Equiv.ofBijective _ QP.trivial_bqOne
  refine Eq.mpr (congrArg Bijective ?_) ((seam_bij a x (of (Space n))).comp
    ((Space.slice_pull_bij n).comp (Equiv.piCongrRight (fun _ => unit)).bijective))
  funext z
  change _ = seam a x _ (∑ i, (Space.slice n _).pull (z i • _))
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fire_eq,map_smul]
  exact (map_smul (seam a x _).overQ _ _).symm

/-! ## Losing a column -/

section
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module ℚ A] [Module ℚ B] [Module ℚ C]
variable (b : ℕ → A →ₗ[ℚ] B) (c : ℕ → A →ₗ[ℚ] C) {s : ℕ}

/-- Summing columns is bijective. -/
abbrev Full (s : ℕ) := Bijective (fun z : Fin s → A => ∑ i, b i.val (z i))

lemma Full.inj {b : ℕ → A →ₗ[ℚ] B} (hb : Full b s) (j : Fin s) :
    Injective (b j.val) := by
  have d (x : A) : (∑ i : Fin s, b i.val ((Pi.single j x : Fin s → A) i)) = b j.val x := by
    rw [Finset.sum_eq_single j,Pi.single_eq_same]
    · exact fun i _ h => by rw [Pi.single_eq_of_ne h,map_zero]
    · simp
  intro x y e
  rw [← d x, ← d y] at e
  simpa using congrFun (hb.1 e) j

lemma lose (hb : Full b (s+1)) (hc : Full c s) (f : B →ₗ[ℚ] C)
    (p : ∀ i x, f (b i x) = c i x)
    (z : ∀ x, c s x = 0) :
    Exact (b s) f ∧ Surjective f := by
  constructor
  · intro y
    constructor
    · intro e
      obtain ⟨t,rfl⟩ := hb.2 y
      dsimp only at e ⊢
      rw [Fin.sum_univ_castSucc] at e ⊢
      rw [map_add,p,Fin.val_last,z,add_zero,map_sum] at e
      simp only [p,Fin.val_castSucc] at e
      have h : (fun i : Fin s => t i.castSucc) = 0 :=
        hc.1 (e.trans (by simp))
      exact ⟨t (Fin.last _), by
        rw [Finset.sum_eq_zero (fun i _ => by rw [congrFun h i]; exact map_zero _),zero_add]
        rfl⟩
    · rintro ⟨x,rfl⟩
      rw [p,z]
  · intro x
    obtain ⟨t,rfl⟩ := hc.2 x
    exact ⟨∑ i, b i.val (t i), by rw [map_sum]; simp only [p]⟩

end

lemma beam_eq (i : ℕ) (z) :
    beam a ha x E i z =
      cup x _ (shine a ha x E.proj.line i) (back x (E.proj.π.bc a) z) := rfl

lemma beam_bank (s : ℕ) (l : L.Rank 1) :
    Full (beam a ha x (bank s L)) (s+1) :=
  beam_bijective a ha x _ ((trivialRank_ok V s).prod l)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Hang
