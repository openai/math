module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Cellar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MProducts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.PB
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Space.Post
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MCup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Extend

/-!
Compatible motivic hyperplane classes and their powers.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

open BSD.Plate

namespace BSD.P6.PathMark.Character

namespace Space
open Dia

abbrev dia (n : ℕ) := of (Space n)

private structure Seed {n} (x : M (dia n) M.point) : Prop where
  pure : x.Pure 2 1
  ne : 2 ≤ n → x.eval ≠ 0
  dbl : (sqr n).BQ x.eval = (2:ℤ) • x.eval
  start : ∀ e : n = 2, Normalized (e ▸ x)

variable {n : ℕ}

private theorem seed₀ (hn : n < 2) : Seed (n:=n) 0 :=
  ⟨M.Deg.zero,fun h => False.elim (hn.not_ge h),by simp,fun e => False.elim (hn.ne e)⟩

private theorem grow {x} (hx : Seed (n:=n) x) :
    ∃ y, Seed (n:=n+1) y ∧ M.of (last n) ≫ᵐ y = x := by
  by_cases hn : 2 ≤ n
  · obtain ⟨z,hz,ez⟩ := last_onto (by omega) hx.pure.eval_deg
    have good {t} (ht : (Space (n+1)).BQ.Deg 2 t)
        (et : (last n).BQ t = x.eval) :
        t ≠ 0 ∧ (sqr (n+1)).BQ t = (2:ℤ) • t := by
      constructor
      · exact fun h => hx.ne hn (by rw [← et,h,map_zero])
      · exact doubled_lift hn ht (by rw [et,hx.dbl])
    obtain ⟨nz,dz⟩ := good hz ez
    obtain ⟨y,hy,ey⟩ := M.extend_class (ofHom (last n)) (cut (n+1))
      (last_bij (by omega)) (gap n 1) (gap (n+1) 1)
      (cut_zero hz nz dz) (cut_bij hz nz dz) x hx.pure
    change M.of _ ≫ᵐ y = x at ey
    obtain ⟨ny,dy⟩ := good hy.eval_deg (by rw [← ey,M.eval_comp,M.pull_of])
    exact ⟨y,⟨hy,fun _ => ny,dy,fun e => by omega⟩,ey⟩
  · obtain ⟨y,hy⟩ : ∃ y, Seed (n:=n+1) y := by
      rcases show n=0 ∨ n=1 by omega with rfl|rfl
      · exact ⟨0,seed₀ (by decide)⟩
      · obtain ⟨y,p,h,d,s⟩ := base
        exact ⟨y,⟨p,fun _ => h,d,fun _ => s⟩⟩
    refine ⟨y,hy,sub_eq_zero.mp ?_⟩
    have py : (M.of (last n) ≫ᵐ y).Pure 2 1 :=
      (M.pure_of _).comp hy.pure
    exact (py.sub hx.pure).co.zero_of_high (le n) QP.single_trivialBQ.ge (by omega)

private def ladder : (n : ℕ) → {x // Seed (n:=n) x}
| 0 => ⟨0,seed₀ (by decide)⟩
| n+1 => ⟨(grow (ladder n).2).choose,(grow (ladder n).2).choose_spec.1⟩

/-- Family of hyperplane classes. -/
def hyper (n : ℕ) : M (dia n) M.point := (ladder n).1

theorem pure_hyper (n : ℕ) : (hyper n).Pure 2 1 :=
  (ladder n).2.pure

theorem eval_hyper_ne (hn : 2 ≤ n) : (hyper n).eval ≠ 0 :=
  (ladder n).2.ne hn

/-- Normalization by minus-winding in the overlap of the standard cover. -/
theorem hyper_shut : Normalized (hyper 2) :=
  (ladder 2).2.start rfl

theorem step_hyper (n : ℕ) :
    M.of (last n) ≫ᵐ hyper (n+1) = hyper n := by
  rw [hyper,ladder]
  exact (grow (ladder n).2).choose_spec.2

@[expose] def slice (n k : ℕ) : M (dia n) M.point :=
  ((hyper n).mult ^ k) ≫ᵐ M.top _

variable {k : ℕ}

theorem slice_zero (n : ℕ) : slice n 0 = M.top (Space n) := by
  rw [slice,pow_zero,M.one_def,M.id_comp]

theorem slice_succ (n k : ℕ) :
    slice n (k+1) = (hyper n).cup (slice n k) := by
  rw [slice,pow_succ',M.mul_def,M.assoc,M.mult_comp,slice]

theorem step_slice (n k : ℕ) :
    M.of (last n) ≫ᵐ slice (n+1) k = slice n k := by
  induction k with
  | zero => rw [slice_zero,M.of_top,slice_zero]
  | succ k ih => rw [slice_succ,M.of_cup,step_hyper,ih,slice_succ]

theorem pure_slice (n k : ℕ) : (slice n k).Pure (2*k) k := by
  apply (((pure_hyper n).mult.pow k).comp (M.pure_top _)).rez
  ext <;> simp [mul_comm]

theorem eval_slice (n k : ℕ) :
    (slice n k).eval = seq (hyper n).eval k := by
  induction k with
  | zero => rw [slice_zero,M.eval_top,seq]
  | succ k ih => rw [slice_succ,M.eval_cup,ih,seq]

theorem eval_slice_ne (hk : k < n) : (slice n k).eval ≠ 0 := by
  rw [eval_slice]
  exact seq_ne (pure_hyper _).eval_deg eval_hyper_ne hk

theorem slice_eq_zero (hk : n ≤ k) : slice n k = 0 :=
  (pure_slice n k).co.zero_of_high (le _) QP.single_trivialBQ.ge (by omega)

theorem step_top (n : ℕ) : M.of (last n) ≫ᵐ slice (n+1) n = 0 :=
  (step_slice n n).trans (slice_eq_zero le_rfl)

open Function

theorem slice_pull_inj (hk : k < n) : Injective (slice n k).pull := by
  rw [injective_iff_map_eq_zero]
  intro x e
  obtain ⟨r,rfl⟩ := QP.trivial_bqOne.2 x
  rw [map_smul] at e
  rw [(smul_eq_zero.mp e).resolve_right (eval_slice_ne hk)]
  exact zero_smul ..

theorem slice_pull_bij (n : ℕ) :
    Bijective (fun x : Fin n → M.point.BQ => ∑ i : Fin n, (slice n i).pull (x i)) := by
  constructor
  · intro x y e
    funext i
    apply slice_pull_inj i.isLt
    have part (z : Fin n → M.point.BQ) :
        ((dia n).BQ.part (2*i.val)) (∑ j : Fin n, (slice n j).pull (z j)) =
        (slice n i).pull (z i) := by
      have deg (j : Fin n) :=
        ((pure_slice n j).pull_deg (QP.single_trivialBQ (z j))).cast (zero_add _)
      rw [map_sum,Finset.sum_eq_single i]
      · exact deg i
      · intro j _ h
        exact (deg j).eq_zero (by omega)
      · simp
    rw [← part,← part]
    exact congrArg _ e
  · intro t
    induction t using DG.induction with
    | deg a t ht =>
      by_cases nt : t = 0
      · exact ⟨0,by simp [nt]⟩
      obtain ⟨k,hk,rfl⟩ := sparse ht nt
      obtain ⟨r,rfl⟩ := thin (pure_slice n k).eval_deg (eval_slice_ne hk) ht
      let i : Fin n := ⟨k,hk⟩
      refine ⟨Pi.single i (r • (QP.trivial ℚ).bqOne),?_⟩
      dsimp only
      rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same,map_smul]; rfl
      · intro j _ h
        rw [Pi.single_eq_of_ne h,map_zero]
      · simp
    | add t t' h h' =>
      obtain ⟨x,rfl⟩ := h
      obtain ⟨y,rfl⟩ := h'
      exact ⟨x+y,by simp [Finset.sum_add_distrib]⟩

abbrev slices (n : ℕ) (i : Fin n) := slice n i

theorem pb (n : ℕ) : ∃ q, M.PB (slices n) q := by
  obtain ⟨q,h,_⟩ := M.pb (slices n) (fun i => 2*i.val) (fun i => i.val)
    (fun i => pure_slice n i.val) (slice_pull_bij n)
  exact ⟨q,h⟩

/-- Point inclusion factors through multiplication by the highest hyperplane power. -/
theorem point_factor (n : ℕ) (u : QP.trivial ℚ ⟶ Space (n+1)) :
    ∃ q : M M.point (dia (n+1)),
      q ≫ᵐ ((hyper (n+1)).mult ^ n) = M.of u := by
  obtain ⟨q,h⟩ := pb (n+1)
  refine ⟨q (Fin.last n),h.coext fun i => ?_⟩
  rw [M.assoc]
  have e : ((hyper (n+1)).mult ^ n) ≫ᵐ slices (n+1) i = slice (n+1) (n+i.val) := by
    rw [slices,slice,slice,pow_add,M.mul_def,M.assoc]
  rw [e,slices]
  by_cases hi : i.val = 0
  · rw [hi,slice_zero,M.of_top,add_zero]
    refine (h.diag (Fin.last n)).trans ?_
    rw [M.top]
    refine (M.of_id (QP.trivial ℚ)).symm.trans ?_
    exact congrArg _ (Subsingleton.elim ..)
  rw [slice_eq_zero (by omega),M.comp_zero]
  exact Eq.symm (((M.pure_of u).co.comp (pure_slice _ _).co).zero_of_high
    QP.single_trivialBQ.le QP.single_trivialBQ.ge (by omega))

end Space

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character
