module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Hang.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Euler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VRep.Stock

/-!
# Absolute calculations on a projective bundle

In particular: $h^{s+i}=h^s x^i$ on P(1^s ⊕ L), x the Chern class of L.
Derived via the PB polynomial in Character.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Hang

open CategoryTheory Plate Common

open Character Dia

section
variable {C : Type} [Category C] {X : C ⥤ QP ℚ} {L : VRep X} (l : L.Rank 1) (D : Dia C)

lemma line_segre :
    l.segre D = (l.c D).helix := by
  rw [VRep.Rank.segre,Balcony.segre_eq _ (by decide),
    ← l.coef_val l (VRep.surj (𝟙 _))]
  simp [Diff.val, Balcony.last, VRep.Rank.coef]

lemma free_segre (s : ℕ) :
    (VRep.rank_freeFin X s).segre D = 1 := by
  have b := ((VRep.rank_freeFin X s).balcony D).segre_iso.hom_inv
  change _ ≫ᵐ ((VRep.rank_freeFin X s).cAsk D) = _ at b
  rw [VRep.Rank.cAsk_free _ _ (.refl _), M.comp_one] at b
  exact b

lemma tip_cAsk (s : ℕ) :
    ((VRep.rank_freeFin X s).prod l).cAsk D = 1 - l.c D := by
  apply (((VRep.rank_freeFin X s).prod l).balcony D).segre_iso.epi
  rw [VRep.Rank.cAsk,Balcony.cAsk,(Balcony.segre_iso _).hom_inv]
  change (1 : M _ _) = ((VRep.rank_freeFin X s).prod l).segre D * _
  rw [VRep.Rank.segre_prod (VRep.rank_freeFin X s) l,free_segre,line_segre,one_mul,M.helix_mul (l.pure_c D).nilpotent₂]
end

lemma rise_exp {A B : M.Obj} {s : ℕ} (b : Balcony A B (s+1))
    (x : M A A) (w : x.Wt 1) (h : b.cAsk = 1 - x)
    (i : ℕ) :
    (b.h ^ (s+i)) ≫ᵐ b.π = (b.h ^ s) ≫ᵐ b.π ≫ᵐ (x ^ i) := by
  have f : (b.h ^ (s+1)) ≫ᵐ b.π = (b.h ^ s) ≫ᵐ b.π ≫ᵐ x := by
    have z := b.cap_self
    rw [h, Balcony.cap,M.comp_sub,M.comp_sub,M.wt_sub,sub_eq_zero] at z
    rw [← b.cap_one]
    unfold Balcony.cap
    rw [z, ← M.assoc,w.wt_pre,show ((s+1:ℕ):ℤ) - 1 = s by omega,
      b.pure_π.weight.wt_pre₀,b.pure_h.wt_helix,_root_.ite_eq_right (by omega),
      Int.toNat_natCast, M.assoc]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.add_succ s i,pow_succ',M.mul_def,M.assoc,ih,pow_succ']
    rw [← M.assoc, ← M.mul_def, ← pow_succ', ← M.assoc, f,
      M.assoc,M.assoc,M.mul_def]

variable {X Y : QP ℚ} {L : VB X} {K : VB Y}

abbrev balcony {r : ℕ} (e : L.Rank r) :
    Balcony (of X) (of L.proj.space) r :=
  (e.fixed (Discrete Unit)).balcony click

lemma trivialRank_ok (X : QP ℚ) (s : ℕ) : (trivialRank X s).Rank s :=
  fun x => (VB.rank_free x).trans (Nat.card_fin _)

section
variable (l : L.Rank 1)

def signalM (i : ℕ) := (l.c ^ i) ≫ᵐ M.top X

lemma pure_signalM (i : ℕ) : (signalM l i).Pure (2*i) i :=
  ((l.pure_c.pow i).comp (M.pure_top _)).rez (by ext <;> simp [mul_comm])

lemma mult_signalM (i : ℕ) : (signalM l i).mult = l.c ^ i := by
  induction i with
  | zero => simp [signalM, M.one_def]
  | succ i ih =>
    rw [signalM,pow_succ', M.mul_def, M.assoc]
    change (l.c ≫ᵐ signalM l i).mult = l.c ≫ᵐ _
    nth_rw 1 [← l.mult_first]
    rw [M.mult_comp,M.mult_cup,l.mult_first,ih]

def signal (i : ℕ) : X.BQ := (signalM l i).eval

lemma deg_signal (i : ℕ) : X.BQ.Deg (2*i) (signal l i) :=
  (pure_signalM l i).eval_deg

lemma pull_signal (k : K.Rank 1) (f : X ⟶ Y) (e : L ≅ K.pull f) (i : ℕ) :
    f.BQ (signal k i) = signal l i := by
  rw [signal,signal,← M.pull_of, ← M.eval_comp]
  unfold signalM
  rw [((l.c_step k f e).pow i).after,M.of_top]

lemma signal_ps (s i : ℕ) : signal (VB.ps_rank (Fin s)) i = (Space.slice s i).eval := by
  rw [Space.slice,← VB.Rank.first_ps,VB.Rank.mult_first]
  rfl

end

variable (E : VB X)

def colM (i : ℕ) := (E.proj.line.c ^ i) ≫ᵐ M.of E.proj.π

def col (i : ℕ) : X.BQ →ₗ[ℚ] E.proj.space.BQ := (colM E i).pull

lemma col_deg (i : ℕ) : X.BQ.OfDeg E.proj.space.BQ (2*i) (col E i) :=
  (((E.proj.line.pure_c.pow i).comp (M.pure_of E.proj.π)).rez
    (show _ = (2*(i:ℤ), (i:ℤ)) by ext <;> simp [mul_comm])).pull_deg

lemma col_cup (i : ℕ) (x : X.BQ) :
    col E i x = E.proj.space.bqCup (signal E.proj.line i) (E.proj.π.BQ x) := by
  rw [col,colM,← mult_signalM,M.pull_comp,M.pull_of,M.pull_mult]
  rfl

lemma col_unit (i : ℕ) : col E i X.bqOne = signal E.proj.line i := by
  rw [col,← M.eval_top, ← M.eval_comp,colM,M.assoc,M.of_top]
  rfl

lemma col_bijective {r : ℕ} (e : E.Rank r) :
    Function.Bijective (fun x : Fin r → X.BQ => ∑ i, col E i.val (x i)) :=
  (balcony e).pb.pull_bijective

lemma signal_free (s : ℕ) (i : ℕ) (h : s ≤ i) :
    signal (trivialRank X s).proj.line i = 0 := by
  have z : (trivialRank X s).proj.line.c ^ s = 0 :=
    VRep.free_h ((Functor.const (Discrete Unit)).obj X) s click
  rw [signal,signalM,pow_eq_zero_of_le h z,M.zero_comp,M.eval_zero]

lemma signal_bank (l : L.Rank 1) (s : ℕ) (i : ℕ) :
    signal (bank s L).proj.line (s+i) =
      col (bank s L) s (signal l i) := by
  let X' := (Functor.const (Discrete Unit)).obj X
  let b := ((VRep.rank_freeFin X' s).prod (l.fixed (Discrete Unit))).balcony click
  have e : (b.h ^ (s+i)) ≫ᵐ b.π = (b.h ^ s) ≫ᵐ b.π ≫ᵐ (l.c ^ i) :=
    rise_exp b _ l.pure_c.weight (tip_cAsk (l.fixed (Discrete Unit)) click s) i
  change colM (bank s L) (s+i) =
    ((bank s L).proj.line.c ^ s) ≫ᵐ M.of (bank s L).proj.π ≫ᵐ (l.c ^ i) at e
  rw [← col_unit, col, e]
  rw [col, signal, ← M.eval_top, ← M.eval_comp, ← M.eval_comp]
  congr 1
  unfold colM signalM
  rw [M.assoc,M.assoc,M.assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Hang
