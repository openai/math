module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.AQFinite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.SpaceDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank

/-!
# The concrete operator system for Lie descent

Fixed denominator arithmetic operators (AQ), bounded towers F, and
all real endomorphisms. Costs and lengths measured on explicit products
of the reference objects.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open scoped ENNReal

namespace BSD.P2.Realization

open Probe P3.Vol P5.Lie

variable (R : Realization) (p : Nat.Primes) {a b : Type}

/-- Reduction as an arrow. -/
def vecRed [Finite b] (k : ℕ) :
    Matrix a b (R.Fi p) →+
      ((R.Wmod (p.val ^ k)).vec b ⟶ (R.Wmod (p.val ^ k)).vec a) :=
  RAb.vecMat.toAddMonoidHom.comp (R.redF p k).toAddMonoidHom.mapMatrix

def lieLenI [Finite b] (X : Matrix a b (R.Fi p)) (k : ℕ) : ℝ≥0∞ :=
  h (RAb.Part.image ⊤ (R.vecRed p k X)) ⊥

open Classical in
/-- Nonintegral extending value arbitrary. -/
def lieLen [Finite b] (X : Matrix a b (R.F p)) (k : ℕ) : ℝ≥0∞ :=
  if h : ∀ i j, X i j ∈ R.fi p then
    R.lieLenI p (Matrix.of fun i j => ⟨X i j,h i j⟩) k
  else ⊤


/-- System used for Lie approximation and descent. -/
@[instance_reducible]
def lie : Ops p where
  A := R.AQ
  F := R.F p
  R := End R.W.arch
  ai := R.W.iAQ
  fi := R.fi p
  af := R.af p
  ar := R.W.archAQ
  cost X := ocost (Ban.vecMat X)
  len := R.lieLen p
  rank X := Ban.rk (Ban.vecMat X)

theorem lie_rank [Finite a] [Finite b] (X : Matrix a b (R.lie p).R) :
    (R.lie p).rank X = Ban.rk (Ban.vecMat X) := rfl

theorem lie_cost [Finite a] [Finite b] (X : Matrix a b (R.lie p).R) :
    (R.lie p).cost X = ocost (Ban.vecMat X) := rfl

theorem lie_len [Finite a] [Finite b] (X : Matrix a b (R.Fi p)) (k : ℕ) :
    (R.lie p).len (X.map (R.fi p).subtype) k = R.lieLenI p X k := by
  change R.lieLen p _ _ = _
  rw [lieLen,_root_.dite_eq_left (by exact fun i j => (X i j).property)]
  rfl


/-! ### Integral matrices -/

theorem lie_FI {X : Matrix a b (R.F p)} :
    (R.lie p).FI X ↔ ∃ x : Matrix a b (R.Fi p), x.map (R.fi p).subtype = X := by
  constructor
  · exact fun h => ⟨Matrix.of (fun i j => ⟨X i j,h i j⟩),rfl⟩
  · rintro ⟨x,rfl⟩ i j; exact (x i j).property

theorem lie_AI {X : Matrix a b R.AQ} :
    (R.lie p).AI X ↔ ∃ x : Matrix a b R.A, x.map R.W.aAQ = X := by
  constructor
  · exact fun h => ⟨Matrix.of (fun i j => R.W.ofIAQ _ (h i j)),rfl⟩
  · rintro ⟨x,rfl⟩ i j; exact R.W.aAQ_mem (x i j)

theorem lie_Fm_int (x : Matrix a b R.A) :
    (R.lie p).Fm (x.map R.W.aAQ) = (x.map (R.afi p)).map (R.fi p).subtype := by
  ext i j
  exact R.af_aAQ p _

theorem lie_Rm_int (x : Matrix a b R.A) :
    (R.lie p).Rm (x.map R.W.aAQ) = x.map R.W.actArchA := rfl


open SharedCat

/-! ### Reductions and lengths -/

theorem vecRed_eq [Finite b] (X : Matrix a b (R.Fi p)) (k) :
    R.vecRed p k X = RAb.vecMat (X.map (R.redF p k)) := rfl

theorem vecRed_afi [Finite b] (X : Matrix a b R.A) (k) :
    R.vecRed p k (X.map (R.afi p)) =
      RAb.vecMat (X.map (R.reduce (p.val ^ k))) := by
  rw [vecRed_eq]
  congr 1
  ext i j
  exact R.redF_afi ..

@[simp] theorem vecRed_mul [Fintype b] {c : Type} [Finite c]
    (X : Matrix a b (R.Fi p)) (Y : Matrix b c (R.Fi p)) (k) :
    R.vecRed p k (X * Y) = R.vecRed p k Y ≫ R.vecRed p k X := by
  rw [vecRed_eq, Matrix.map_mul]
  exact RAb.vecMat_mul _ _

@[simp] theorem vecRed_one [Finite a] [DecidableEq a] (k) :
    R.vecRed p k (1 : Matrix a a (R.Fi p)) = 𝟙 _ := by
  rw [vecRed_eq, Matrix.map_one _ (map_zero _) (map_one _), RAb.vecMat_one]

@[reassoc] theorem vecRed_trans [Finite b] (X : Matrix a b (R.Fi p)) {k l : ℕ}
    (h : p.val ^ k ∣ p.val ^ l) :
    R.vecRed p l X ≫ RAb.vecMap _ (R.trans h) = RAb.vecMap _ (R.trans h) ≫ R.vecRed p k X :=
  RAb.vecMat_vecMap (R.trans h) fun _ _ =>
    (R.red_iff ..).mp (R.red_redF' p h _)


theorem vecRed_pow [Finite b] (X : Matrix a b (R.Fi p)) (k) :
    R.vecRed p k ((p.val ^ k : ℕ) • X) = 0 := by
  rw [vecRed_eq]
  have h : ((p.val ^ k : ℕ) • X).map (R.redF p k) = 0 := by
    ext
    rw [Matrix.map_apply, Matrix.smul_apply, map_nsmul,
      nsmul_eq_mul,R.Wmod_end_char,zero_mul]
    rfl
  rw [h,map_zero]

theorem lieLenI_erk [Finite b] (X : Matrix a b (R.Fi p)) (k : ℕ) :
    R.lieLenI p X k = erk (R.vecRed p k X) := (erk_eq _).symm

theorem lieLen_erk [Finite a] [Finite b] (X : Matrix a b (R.Fi p)) (k : ℕ) :
    (R.lie p).len (X.map (R.fi p).subtype) k = erk (R.vecRed p k X) := by
  rw [lie_len, lieLenI_erk]

theorem lie_len_mono [Finite a] [Finite b] {X : Matrix a b (R.F p)}
    (hx : (R.lie p).FI X) : Monotone ((R.lie p).len X) := by
  obtain ⟨X,rfl⟩ := (R.lie_FI p).mp hx
  intro k l h
  rw [lieLen_erk, lieLen_erk, ← erk_epi_comp (RAb.vecMap _
    (R.trans (pow_dvd_pow p.val h))), ← R.vecRed_trans]
  exact erk_comp_le_left ..


theorem lie_len_pow [Finite a] [Finite b] {X : Matrix a b (R.F p)}
    (hx : (R.lie p).FI X) (k : ℕ) :
    (R.lie p).len ((p.val ^ k : ℕ) • X) k = 0 := by
  obtain ⟨X,rfl⟩ := (R.lie_FI p).mp hx
  have h : (p.val ^ k : ℕ) • X.map (R.fi p).subtype =
      ((p.val ^ k : ℕ) • X).map (R.fi p).subtype :=
    Matrix.ext fun i j => (map_nsmul (R.fi p).subtype _ (X i j)).symm
  rw [h,lieLen_erk,vecRed_pow,erk_zero]

theorem lie_len_neg [Finite a] [Finite b] {X : Matrix a b (R.F p)}
    (hx : (R.lie p).FI X) (k : ℕ) :
    (R.lie p).len (-X) k = (R.lie p).len X k := by
  obtain ⟨X,rfl⟩ := (R.lie_FI p).mp hx
  change (R.lie p).len ((-X).map (R.fi p).subtype) k = _
  rw [lieLen_erk,lieLen_erk,map_neg,erk_neg]

theorem lie_len_add [Finite a] [Finite b] {X Y : Matrix a b (R.F p)}
    (hx : (R.lie p).FI X) (hy : (R.lie p).FI Y) (k : ℕ) :
    (R.lie p).len (X + Y) k ≤ (R.lie p).len X k + (R.lie p).len Y k := by
  obtain ⟨X,rfl⟩ := (R.lie_FI p).mp hx
  obtain ⟨Y,rfl⟩ := (R.lie_FI p).mp hy
  change (R.lie p).len ((X+Y).map (R.fi p).subtype) k ≤ _
  rw [lieLen_erk,lieLen_erk,lieLen_erk,map_add]
  exact erk_add_le ..

theorem lie_len_mul [Finite a] [Fintype b] {c : Type} [Finite c]
    {X : Matrix a b (R.F p)} {Y : Matrix b c (R.F p)}
    (hx : (R.lie p).FI X) (hy : (R.lie p).FI Y) (k : ℕ) :
    (R.lie p).len (X * Y) k ≤ min ((R.lie p).len X k) ((R.lie p).len Y k) := by
  obtain ⟨X,rfl⟩ := (R.lie_FI p).mp hx
  obtain ⟨Y,rfl⟩ := (R.lie_FI p).mp hy
  rw [← Matrix.map_mul,lieLen_erk,lieLen_erk,lieLen_erk,vecRed_mul]
  exact le_min (erk_comp_le_right ..) (erk_comp_le_left ..)


theorem lie_stable : (R.lie p).Stable ⊤ := by
  intro k _ _ X h _
  let T := R.tower p
  have hs : T.Saturated (fun _ => ⊤) := fun _ _ _ _ => trivial
  obtain ⟨Y,hY,_,h⟩ := T.neumann_rat hs X h fun i j =>
    T.mem_support_of_int (x := ⟨_,h i j⟩) (fun _ => trivial)
  exact ⟨Y,hY,fun _ _ => trivial,h⟩

attribute [-simp] End.one_def End.mul_def

theorem lie_cost_wire [Finite a] [Finite b] [DecidableEq b]
    {X : Matrix a b (End R.W.arch)} (h : (R.lie p).Wiring X) :
    (R.lie p).cost X 0 = 0 := by
  rw [lie_cost,Ban.ocost_eq_zero_iff_forall,Real.exp_zero]
  let := Fintype.ofFinite b
  intro U x hx i
  change R.W.arch.ball 1 ((Ban.vecMat X).hom x i)
  rw [Ban.vecMat_apply]
  rcases h i with h | ⟨k,h⟩
  · simp [h]
  · rw [Finset.sum_eq_single k]
    · rw [h, _root_.ite_eq_left rfl]; exact hx k
    · intro j _ hj
      rw [h,_root_.ite_eq_right hj]; rfl
    · simp


private theorem rk_nsmul {P : Probe} [P.Saturated] {S T : Ban ℝ P} (f : S ⟶ T)
    {d : ℕ} (hd : 0 < d) : Ban.rk (d • f) = Ban.rk f := by
  have h (f : S ⟶ T) (r : ℝ) : Ban.rk (r • f) ≤ Ban.rk f := by
    have hh := Ban.rk_comp_le_right (r • 𝟙 S) f
    rw [Linear.smul_comp, Category.id_comp] at hh
    exact hh
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  exact (h _ _).antisymm (by
    simpa only [inv_smul_smul₀ (show (d:ℝ) ≠ 0 by positivity)] using h ((d:ℝ) • f) (d:ℝ)⁻¹)

theorem lie_laws_of_round (round :
      ∀ {a b : Type} [Finite a] [Finite b]
        (X : Matrix a b R.A) (k : ℕ) (s t : ℝ),
        (Real.exp s + 1) * Real.exp t < (p.val : ℝ) ^ k →
          let f := Ban.vecMat (X.map R.W.actArchA)
          let g := RAb.vecMat (X.map (R.reduce (p.val ^ k)))
          Ban.rk f * ENNReal.ofReal s ≤ h (RAb.Part.image ⊤ g) ⊥ + ocost f t) :
    (R.lie p).Laws where
  af_inj := R.af_injective p
  ar_inj := R.W.archAQ_injective
  fi_unit := (R.tower p).inv_nat_mem
  stable_top := R.lie_stable p
  af_ai := R.af_mem p
  cost_mono X _ _ h := ocost_mono (Ban.vecMat X) h
  cost_zero t := by rw [lie_cost,map_zero,ocost_zero]
  cost_neg X t := by rw [lie_cost,map_neg,ocost_neg,lie_cost]
  cost_smul X t s r h := by
    rw [lie_cost,map_smul,lie_cost]
    exact ocost_smul _ _ h
  cost_add X Y _ _ _ h := by
    rw [lie_cost,map_add,lie_cost,lie_cost]
    exact ocost_add _ _ h
  cost_mul X Y s t := by
    rw [lie_cost,Ban.vecMat_mul,lie_cost,lie_cost,add_comm s t]
    exact (ocost_comp _ _ t s).trans_eq (add_comm ..)
  cost_wire := R.lie_cost_wire p
  len_mono := R.lie_len_mono p
  len_pow := R.lie_len_pow p
  len_neg := R.lie_len_neg p
  len_add := R.lie_len_add p
  len_mul := R.lie_len_mul p
  rank_nsmul X d hd := by
    rw [lie_rank, map_nsmul, lie_rank, rk_nsmul _ hd]
  cost_shrink X t r := by
    rw [lie_cost, lie_rank]
    simpa only [sub_add_cancel] using Ban.ocost_shrink (Ban.vecMat X) (t - r) r
  rank_round hx k s t h := by
    obtain ⟨X,rfl⟩ := (R.lie_AI p).mp hx
    rw [lie_Rm_int,lie_Fm_int,lie_len,lieLenI,vecRed_afi]
    exact round X k s t h

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
