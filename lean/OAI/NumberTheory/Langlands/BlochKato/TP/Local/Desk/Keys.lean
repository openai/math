module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Orders

/-! # The globe and its exposed unary commands -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk


/-- A generous unary surcharge. -/
def bonus : ℝ := 20 + readFee 0

theorem bonus_lb : 20 ≤ bonus :=
  le_add_of_nonneg_right (readFee_nonneg _)
theorem bonus_nonneg : 0 ≤ bonus := (by norm_num : (0:ℝ) ≤ 20).trans bonus_lb

theorem put_rate : 25 ≤ inkRate bonus 1 := by
  rw [inkRate_one]; linarith [bonus_lb]

variable (D : Desk) [D.Cursor] [D.Supply] (x : Q)

open scoped Classical in
/-- Unary command on all ambient pages (put placement constrained to
the reference aperture for simplicity). -/
def pen : Nib Intpt → D.Pool
  | .read a t => D.seek (stamp x a) t
  | .put l t =>
    if h : FitsMark x.2 l t then (place x one_ne_zero h.1 h.2.1).solve D else 0

theorem pen_foot (n) : Foot {x} (D.pen x n) := by
  cases n with
  | read => exact Foot.seek (.stamp' (Set.mem_singleton x) _) _
  | put =>
    rw [pen]
    split
    next h => exact (place x one_ne_zero h.1 h.2.1).foot D
    · exact Foot.zero

theorem pen_tone (n) :
    Tone x.1 (D.pen x n) ((inkRate bonus n.center * aperture x.2) • Pin.H) := by
  cases n with
  | read a t =>
    rw [pen,Nib.center]
    by_cases h : a = 0
    · rw [h,(rates_inkRate bonus_nonneg).zero,zero_mul,zero_smul]
      exact Supply.cut x t
    rw [← Supply.width (D := D) x]
    exact (Supply.read x a t).mono (smul_le_smul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (readFee_le h bonus_nonneg) (D.ref_pos x).le) Pin.H_nonneg)
  | put l t =>
    rw [pen,Nib.center,inkRate_one]
    split
    next h =>
      refine (Orders.tone D (place x one_ne_zero h.1 h.2.1) (by rw [place.total]; exact h.2.2)).mono ?_
      rw [place.fee,readFee_one,pairFare_one_zero,
        ← add_smul (20:ℝ) _ Pin.H,smul_smul,add_mul 5 bonus,
        mul_comm (l+t),add_smul (5*aperture x.2) _ Pin.H]
      exact add_le_add le_rfl (smul_le_smul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h.2.2 bonus_nonneg) Pin.H_nonneg)
    · exact Tone.zero

theorem pen_mark (n) :
    Mark x.1 (D.pen x n) ((inkRate bonus n.center * aperture x.2) • Pin.H) :=
  ⟨D.pen_tone x n,_,Set.finite_singleton _,by simp,D.pen_foot x n⟩

variable (i : ℕ)

/-- Unary key on the reference aperture. -/
def key (x : ℕ) (n : Nib Intpt) : D.keyboard i := (D.pen_mark (i,x) n).key

theorem key_plays (x n) : Plays (D.key i x n) (D.pen (i,x) n) :=
  (D.pen_mark (i,x) n).plays

theorem read_plays (x a t) : Plays (D.key i x (.read a t)) (D.seek (stamp (i,x) a) t) :=
  D.key_plays i x (.read a t)

theorem cut_plays (x t) : Plays (D.key i x (.read 0 t)) (D.cut (i,x) t) :=
  D.read_plays i x 0 t

theorem clip_plays (x l t) :
    Plays (D.key i x (.read 0 t) - D.key i x (.read 0 l)) (D.strip (i,x) l t) :=
  (D.cut_plays i x t).sub (D.cut_plays i x l)

theorem put_plays {x l t} (h : FitsMark x l t) :
    Plays (D.key i x (.put l t)) ((place (i,x) one_ne_zero h.1 h.2.1).solve D) := by
  have := D.key_plays i x (.put l t)
  rwa [pen,dite_eq_left h] at this

variable [D.Mobile]

theorem penRel : PenRel (D.key i) where
  bot x a _ h := (D.read_plays i x a _).eq Plays.zero fun _ _ => seek_zero h
  top x a _ h := (D.read_plays i x a _).eq Plays.one fun _ v =>
    seek_fix.mpr (D.initial_mono (i,x) ((Supply.width (i,x)).trans_le h) (D.spine v _))
  nest x a s t :=
    ((D.read_plays i x a s).mul (D.read_plays i x a t)).eq (D.read_plays i x a _)
      fun _ _ => seek_nest
  cross x a b t :=
    ((D.read_plays i x a t).mul (D.read_plays i x b t)).eq (D.read_plays i x b t)
      fun _ v => seek_fix.mpr (D.seek_initial (stamp (i,x) b) t v.val)
  commute {x y} h m n :=
    ((D.key_plays i x m).mul (D.key_plays i y n)).eq
      ((D.key_plays i y n).mul (D.key_plays i x m))
      fun G v => (D.pen_foot (i,x) m).comm (D.pen_foot (i,y) n) (by simp [h]) G v.val
  bad {x l t} h :=
    (D.key_plays i x _).eq Plays.zero (by rw [pen,dite_eq_right h]; intros; rfl)
  clip_put {x l t} h :=
    ((D.clip_plays i x l (l+t)).mul (D.put_plays i h)).eq (D.put_plays i h)
      fun _ v => place.strip_solve D (i,x) one_ne_zero h.1 h.2.1 v.val
  read_put {x l t} h :=
    ((D.read_plays i x 1 t).mul (D.put_plays i h)).eq (D.read_plays i x 1 t)
      fun _ _ => (place (i,x) one_ne_zero h.1 h.2.1).seek_after_solve
  put_read_clip {x l t} h :=
    let c := D.clip_plays i x l (l+t)
    ((D.put_plays i h).mul ((D.read_plays i x 1 t).mul c)).eq c
      fun _ v => (place (i,x) one_ne_zero h.1 h.2.1).solve_after_seek.trans
        (place.solve_strip D (i,x) one_ne_zero h.1 h.2.1 v.val)

open Filter

theorem fresh (a : D.keyboard i) :
    ∀ᶠ x in atTop, ∀ n, Commute a (D.key i x n) := by
  obtain ⟨_,_,h,p⟩ := rep a
  obtain ⟨S,f,_,h⟩ := h.foot
  obtain ⟨m,hm⟩ := (f.image Prod.snd).bddAbove
  filter_upwards [eventually_gt_atTop m] with x hx n
  have hdis : Disjoint S {(i,x)} :=
    Set.disjoint_right.mpr (by
      rintro _ rfl he
      exact hx.not_ge (hm ⟨_,he,rfl⟩))
  exact (p.mul (D.key_plays i x n)).eq ((D.key_plays i x n).mul p)
    fun G v => h.comm (D.pen_foot (i,x) n) hdis G v.val

/-- The globe at an arithmetic axis. -/
@[instance_reducible] def orb : Globe where
  S := D.keyboard i
  pays := paidAt
  exists_pays a := a.prop
  pays_mono := PaidKey.mono
  pays_inf := PaidKey.inf
  pays_zero _ := PaidKey.zero
  pays_one := PaidKey.one
  pays_neg := PaidKey.neg
  pays_add := PaidKey.add
  pays_mul := PaidKey.mul
  op := D.key i
  penRel := D.penRel i
  rate := inkRate bonus
  penRates := rates_inkRate bonus_nonneg
  pays_op x n := (D.pen_mark (i,x) n).paid
  eventually_commute := D.fresh i

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
