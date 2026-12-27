module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CharacterSteps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ladder
public import Mathlib.RingTheory.Nilpotent.Exp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CupWeight

/-!
Algebra for split Segre classes.
Divided differences in a noncommutative ring.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

open BSD.Plate

namespace BSD.P6.PathMark.Character

namespace Diff

variable {R : Type*} [Ring R] {n : ℕ}

def val (a : Fin n → R) (x : R) := ∑ i, x ^ i.val * a i

theorem val_succ (a : Fin (n+1) → R) (x : R) :
    val a x = a 0 + x * val (Fin.tail a) x := by
  simp [val,Fin.sum_univ_succ,pow_succ',mul_assoc,Finset.mul_sum,Fin.tail]

theorem val_one (a : Fin 1 → R) (x : R) :
    val a x = a 0 := by simp [val]

theorem val_mul (a : Fin n → R) {x y : R} (h : Commute x y) :
    val (fun i => y * a i) x = y * val a x := by
  simp [val,Finset.mul_sum,h.pow_left _ |>.left_comm]

/-- Difference divided by x − u; coefficients in powers of x. -/
def cut (u : R) : ∀ {n : ℕ}, (Fin (n+1) → R) → Fin n → R
  | 0, _ => Fin.elim0
  | _+1, a => Fin.cons (val (Fin.tail a) u) (cut u (Fin.tail a))


theorem val_cut (a : Fin (n+1) → R) {x u : R} (h : Commute x u) :
    (x-u) * val (cut u a) x = val a x - val a u := by
  induction n with
  | zero => simp [val]
  | succ n ih =>
    rw [val_succ (cut u a),cut,Fin.cons_zero,Fin.tail_cons,val_succ a,val_succ a,
      mul_add,(Commute.sub_right (Commute.refl _) h).symm.left_comm,ih,sub_mul,mul_sub]
    abel

theorem cut_last (a : Fin (n+2) → R) (u : R) :
    cut u a (Fin.last n) = a (Fin.last (n+1)) := by
  induction n with
  | zero =>
    rw [cut,Fin.last_zero,Fin.cons_zero,val_one]
    rfl
  | succ n ih =>
    rw [cut,← Fin.succ_last,Fin.cons_succ,ih]
    rfl

theorem lower (a : Fin (n+1) → R) {x u : R} (h : Commute x u)
    (r : IsLeftRegular (x-u))
    (hx : (1-x) * val a x = 1) (hu : (1-u) * val a u = 1) :
    (1-x) * val (fun i => (1-u) * cut u a i) x = 1 := by
  have h1 := (Commute.one_right _).sub_right h
  have h2 := (Commute.refl x).sub_left h.symm
  have h3 := h.sub_left (Commute.refl u)
  apply r
  dsimp only
  rw [val_mul _ h1,((Commute.one_right _).sub_right h2).left_comm,
    ((Commute.one_right _).sub_right h3).left_comm,
    val_cut a h,mul_sub,mul_sub,hu,((Commute.one_left _).sub_left h1).left_comm,
    hx,mul_one,mul_one,mul_one]
  abel


variable {I : Type*}

/-- Read the leading coefficient of an inverse interpolant.
Any order of the factors is allowed. -/
theorem leading (x : I → R) (c : ∀ i j, Commute (x i) (x j))
    (r : ∀ i j, i ≠ j → IsLeftRegular (x i - x j))
    {L : List I} (hl : L.length = n+1) (hn : L.Nodup)
    (a : Fin (n+1) → R) (h : ∀ i ∈ L, (1-x i) * val a (x i) = 1) :
    ((L.map (fun i => 1 - x i)).reverse.prod) * a (Fin.last n) = 1 := by
  induction n generalizing L with
  | zero =>
    obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp hl
    simpa [val_one] using h i (by simp)
  | succ n ih =>
    cases L with
    | nil => simp at hl
    | cons j L =>
      obtain ⟨nj,nd⟩ := List.nodup_cons.mp hn
      rw [List.map_cons,List.reverse_cons,List.prod_append,List.prod_singleton,
        mul_assoc,← cut_last a (x j)]
      apply ih (by simpa using hl) nd (fun i => (1-x j) * cut (x j) a i)
      intro i hi
      exact lower a (c i j) (r i j (by rintro rfl; contradiction))
        (h i (.tail _ hi)) (h j (.head _))

end Diff


end BSD.P6.PathMark.Character

namespace BSD.Plate.M

variable {A B C D : Obj}

theorem Deg.nilpotent {f : M A A} (hf : f.CoGE 1) : IsNilpotent f :=
  hf.nilpotent_of_bounded A.bq_bddBelow.choose_spec A.bq_bddAbove.choose_spec

theorem Deg.nilpotent₂ {x : M A A} (h : x.Pure 2 1) : IsNilpotent x :=
  (h.co.coGE (by decide : (1:ℤ) ≤ 2)).nilpotent

variable {x : M A A} {y : M B B} {p : M A B}

theorem Moves.inv (h : Sync p x y) (hx : x.IsIso) (hy : y.IsIso) :
    Sync p x.inv y.inv := by
  apply hx.epi
  rw [hx.cancel_hom_inv,h.flip.after,hy.hom_inv,comp_id]

variable {z : M A A} {n : ℕ}

def helix (x : M A A) : M A A := (1-x).inv

theorem iso_one_sub (h : IsNilpotent x) : IsIso (1-x) := by
  obtain ⟨n,h⟩ := h
  refine ⟨∑ i ∈ Finset.range n, x ^ i,?_,?_⟩
  · rw [← mul_def,mul_neg_geom_sum,h,sub_zero,one_def]
  · rw [← mul_def,geom_sum_mul_neg,h,sub_zero,one_def]

theorem helix_eq (h : x^n = 0) :
    x.helix = ∑ i ∈ Finset.range n, x ^ i := by
  have t := iso_one_sub ⟨n,h⟩
  apply t.mono
  rw [helix,t.inv_hom,← mul_def,geom_sum_mul_neg,h,sub_zero,one_def]

theorem helix_mul (h : IsNilpotent x) : x.helix * (1-x) = 1 :=
  (iso_one_sub h).inv_hom

theorem mul_helix (h : IsNilpotent x) : (1-x) * x.helix = 1 :=
  (iso_one_sub h).hom_inv

theorem Moves.helix (h : Sync p x y) (hx : IsNilpotent x) (hy : IsNilpotent y) :
    Sync p x.helix y.helix :=
  ((Moves.one _).sub h).inv (iso_one_sub hx) (iso_one_sub hy)

theorem helix_comm (h : Commute x z) (hx : IsNilpotent x) :
    Commute x.helix z :=
  ((show Sync z x x from h.symm).helix hx hx).eq.symm

theorem Deg.helix {R : Type} [AddCommGroup R] {s : Scale R} (h : x.Deg s 0)
    (hx : IsNilpotent x) : x.helix.Deg s 0 := by
  obtain ⟨n,hx⟩ := hx
  rw [helix_eq hx]
  exact Deg.sum (fun i _ => (h.pow i).rez (smul_zero _))

theorem Deg.wt_helix (h : x.Pure 2 1) (i : ℤ) :
    x.helix.wt i = if i < 0 then 0 else x ^ i.toNat := by
  obtain ⟨n,hn⟩ := h.nilpotent₂
  let k := max n (i.toNat+1)
  rw [helix_eq (pow_eq_zero_of_le (n:=k) (le_max_left ..) hn), wt_sum]
  have w (j : ℕ) : (x^j).Wt j := (h.weight.pow j).rez (by simp)
  simp_rw [fun j => (w j).wt_if i]
  split
  · exact Finset.sum_eq_zero fun _ _ => _root_.ite_eq_right (by omega)
  · rw [Finset.sum_eq_single i.toNat]
    · exact _root_.ite_eq_left (by omega)
    · exact fun j _ ne => _root_.ite_eq_right (by omega)
    · intro h
      simp [k] at h

theorem Deg.δ_helix (h : x.Pure 2 1) :
    x.helix.δ = (x.helix - 1) * x.helix := by
  have h1 := congrArg M.δ (helix_mul h.nilpotent₂)
  have d : (1 - x).δ = -x := by simp [h.weight.δ_eq]
  rw [δ_mul,d,mul_neg] at h1
  apply (iso_one_sub h.nilpotent₂).mono
  rw [← mul_def,← mul_def,mul_assoc,helix_mul h.nilpotent₂,mul_one]
  have k := helix_mul h.nilpotent₂
  rw [mul_sub,mul_one] at k
  have hd : (1 : M A A).δ = 0 := by simp
  rw [hd,← sub_eq_add_neg,sub_eq_zero] at h1
  rw [h1]
  exact (sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp k)).symm

theorem iso_of_nil (h : IsNilpotent (1-x)) : x.IsIso := by simpa using iso_one_sub h

theorem inv_helix (x : M A A) : x.inv = (1-x).helix := by simp [helix]

def fact (i : ℤ) : ℚ := (i.toNat.factorial : ℚ)⁻¹

def wake (x : M A A) (r : ℕ) :=
  ((r : M A A) + x.δ * x.inv).scaleW fact

theorem Deg.helix_fact (h : x.Pure 2 1) :
    x.helix.scaleW fact = IsNilpotent.exp x := by
  obtain ⟨n,hx⟩ := h.nilpotent₂
  rw [helix_eq hx,IsNilpotent.exp_eq_sum hx,scaleW_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [(h.weight.pow i).scaleW_eq]
    simp [fact]

theorem Moves.scaleW (h : Sync p x y) (hp : p.Wt 0) (f) :
    Sync p (x.scaleW f) (y.scaleW f) := by
  rw [Sync,Moves,← hp.scaleW_comp,← hp.scaleW_pre,h.eq]

theorem Moves.δ (h : Sync p x y) (hp : p.Wt 0) : Sync p x.δ y.δ :=
  h.scaleW hp _

theorem Moves.wake (h : Sync p x y) (hp : p.Wt 0) (hx : x.IsIso) (hy : y.IsIso) (r) :
    Sync p (x.wake r) (y.wake r) := by
  have c (r : ℕ) : Sync p r r := by
    induction r with
    | zero => simp; exact Moves.zero
    | succ r ih => rw [Nat.cast_succ,Nat.cast_succ]; exact ih.add (Moves.one _)
  exact ((c r).add ((h.δ hp).mul (h.inv hx hy))).scaleW hp _


namespace Deg

variable {R : Type} [AddCommGroup R] {s : Scale R}

theorem cast_nat (r : ℕ) : Deg (r : M A A) s 0 := by
  induction r with
  | zero => rw [Nat.cast_zero]; exact .zero
  | succ r ih =>
    rw [Nat.cast_succ]
    exact ih.add Deg.one

theorem wake (h : x.Deg s 0) (hx : IsNilpotent (1-x)) (r) :
    (x.wake r).Deg s 0 := by
  rw [M.wake,inv_helix]
  exact ((cast_nat r).add
    ((h.δ.comp ((Deg.one.sub h).helix hx)).rez (zero_add _))).scaleW _

end Deg

section Spindle

variable {I : Type*}

def spindle (x : I → M A A) (L : List I) : M A A :=
  (L.map (fun i => (x i).helix)).prod

private def flutes (x : I → M A A) (L : List I) : M A A :=
  (L.map (fun i => (x i).helix - 1)).sum

variable {x : I → M A A} (h : ∀ i, (x i).Pure 2 1)
include h

theorem spindle_iso (L : List I) : (spindle x L).IsIso := by
  induction L with
  | nil => exact IsIso.id _
  | cons i L ih =>
    simpa [spindle,mul_def,helix] using (iso_one_sub (h i).nilpotent₂).inv.comp ih


theorem unwind (L : List I) :
    spindle x L * (L.map (fun i => 1-x i)).reverse.prod = 1 := by
  induction L with
  | nil => simp [spindle]
  | cons i L ih =>
    rw [spindle,List.map_cons,List.prod_cons,List.map_cons,List.reverse_cons,
      List.prod_append,List.prod_singleton,mul_assoc]
    rw [← spindle,← mul_assoc (spindle x L),ih,one_mul,helix_mul (h i).nilpotent₂]

variable (c : ∀ i j, Commute (x i) (x j))
include c

private theorem flutes_comm (L : List I) (i) :
    Commute (x i).helix (flutes x L) := by
  apply Commute.list_sum_right
  simp only [List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
  exact fun j _ => (helix_comm (helix_comm (c j i) (h j).nilpotent₂).symm
    (h i).nilpotent₂).sub_right (Commute.one_right _)

private theorem flutes_δ (L : List I) :
    (spindle x L).δ = flutes x L * spindle x L := by
  induction L with
  | nil => simp [spindle,flutes]
  | cons i L ih =>
    rw [spindle,List.map_cons,List.prod_cons,← spindle,
      flutes,List.map_cons,List.sum_cons,← flutes]
    rw [δ_mul,ih,(h i).δ_helix,add_mul,mul_assoc,(flutes_comm h c L i).left_comm]


theorem spindle_wake (L : List I) :
    (spindle x L).wake L.length = (L.map (fun i => IsNilpotent.exp (x i))).sum := by
  rw [wake,flutes_δ h c,mul_assoc,mul_def (spindle x L), (spindle_iso h L).hom_inv,
    ← one_def,mul_one]
  induction L with
  | nil => simp [flutes]
  | cons i L ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,flutes,List.map_cons,List.sum_cons,
      ← flutes, show (L.length:M A A) + 1 + ((x i).helix - 1 + flutes x L)
        = (x i).helix + (L.length + flutes x L) by abel,
      scaleW_add, ih, (h i).helix_fact,List.map_cons,List.sum_cons]

theorem spindle_wake_full [Fintype I] (L : List I) (nd : L.Nodup) (full : ∀ i, i ∈ L) :
    (spindle x L).wake L.length = ∑ i, IsNilpotent.exp (x i) := by
  classical
  rw [spindle_wake h c,← List.sum_toFinset _ nd]
  congr
  ext; simp [full]

end Spindle



theorem Moves.exp (h : Sync p x y) (hx : IsNilpotent x) (hy : IsNilpotent y) :
    Sync p (IsNilpotent.exp x) (IsNilpotent.exp y) := by
  let n := max hx.choose hy.choose
  rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (n:=n) (le_max_left ..) hx.choose_spec),
      IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (n:=n) (le_max_right ..) hy.choose_spec)]
  exact Moves.sum fun i _ => (h.pow i).smul _

theorem Moves.spindle {I : Type*} {x : I → M A A} {y : I → M B B}
    (h : ∀ i, Sync p (x i) (y i)) (hx : ∀ i, (x i).Pure 2 1)
    (hy : ∀ i, (y i).Pure 2 1) (L : List I) :
    Sync p (spindle x L) (spindle y L) := by
  induction L with
  | nil => exact Moves.one _
  | cons i L ih =>
    rw [M.spindle,M.spindle,List.map_cons,List.map_cons,List.prod_cons,List.prod_cons]
    exact ((h i).helix (hx i).nilpotent₂ (hy i).nilpotent₂).mul ih

end BSD.Plate.M

end OAI.NumberTheory.BirchSwinnertonDyer
