module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Light
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Probe
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Terrain

/-!
# Euler bookkeeping and assembly, given estimates on rays
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


open DC
open scoped Classical

variable {E : Point} {X : Sys E.R Area} {D : Deck} {c : Run X D}

open Stage


def tilt (X : Sys E.R Area) :=
  ∑ i ∈ Finset.Icc 1 (3:ℤ), (alt i:ℝ) * (X.formal.betti i).toReal

def Deck.eraser (D : Deck) (t : ℝ) :=
  D.n * (D.n:ℝ) * (2 + 4*rounds D) * D.rate t

lemma Slow.eraser {t} (h : Slow t) : Slow (fun D => D.eraser (t D)) :=
  ((Slow.n.mul .n).mul ((Slow.const (by norm_num)).add
    ((Slow.const (by norm_num)).mul rounds_slow))).mul h.rate

namespace Run

variable (c) in
abbrev scoreBoard := c.concert (c.probe 0)

namespace Twilight

variable (g : c.Twilight)
include g

lemma calm : c.Calm where
  flood h := by
    induction h with
    | nil => rw [c.fade_self]; exact Board.Same.self
    | step h k o f ih =>
      rw [c.fade_comp o.le h.le]
      exact ih.comp ((Rise.exact ⟨o,f⟩).second (g.pool_clear _ f (h.last _) (k _)))
  tie h := by
    induction h with
    | nil => rw [c.fade_self]; exact Board.Same.self
    | step h k o f ih =>
      rw [c.fade_comp o.le h.le]
      exact ih.comp ((Knot.exact ⟨o,f⟩).first (g.seam_clear _ f.le (h.last _) (k _)))


lemma cohom (i) (l : i ≤ (D.n:ℤ)-3) :
    X.formal.betti i = c.scoreBoard.total.betti i :=
  (E.length_equiv (LinearEquiv.ofBijective _ (c.omission i (by omega)))).trans
    (E.length_equiv (LinearEquiv.ofBijective _ ((c.same_tune g.calm) i l)))

lemma tally : c.scoreBoard.Dry ∧
    |c.scoreBoard.total.euler| ≤ Fintype.card (Pack D) * (D.n * (2*c.dust)) := by
  have h := fun A => g.shell_light A (probe_zero D c.toll A)
  obtain ⟨d,e⟩ := c.concert_price (c.probe 0) (fun A => (h A).dry)
  refine ⟨d,?_⟩
  rw [scoreBoard,e]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun A _ => (h A).euler)

variable {S T : Stage D c.toll} {i : ℤ}

lemma charge {n} (h : Route Counting Seat.Flood S T n)
    (zero : (c.concert S).total.Van i) :
    (c.concert T).total.betti i ≤ ENNReal.ofReal (n * (4*c.dust)) := by
  induction h with
  | nil => rw [betti_zero zero]; exact bot_le
  | step h k o f ih =>
    have d := c.dust_nonneg
    rw [Nat.cast_add,Nat.cast_one, add_comm _ 1,add_mul,one_mul,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ((Rise.exact ⟨o,f⟩).short.betti_mid i).trans
      (add_le_add ((g.pool_light _ f (h.last _) (k _)).le i) ih)

lemma high (l : (D.n:ℤ)-3 < i) :
    c.scoreBoard.total.betti i ≤
      ENNReal.ofReal ((rounds D * (Fintype.card (Pack D):ℝ)) * (4*c.dust)) := by
  obtain ⟨V,v,h⟩ := Finset.exists_subset_card_eq
    (show 3 ≤ D.base.card from (by decide : 3 ≤ 100).trans D.many)
  rw [← Nat.cast_mul]
  refine g.charge (retire_route D c.toll h.le) ?_
  refine Board.total_far _ _ (fun j e => (c.part _ j).subsingleton_iff.mpr ?_)
  intro x _ A q hq
  have d := retire_start D c.toll (Seat.grid_x hq)
  have : j.face.card + V.card ≤ D.n := by
    rw [← Finset.card_union_of_disjoint d]
    exact Finset.card_le_card (Finset.union_subset j.sub v)
  omega

lemma finite (i : ℤ) (l : i ≤ 3) : X.formal.betti i ≠ ⊤ := by
  have : 100 ≤ D.n := D.many
  rw [g.cohom i (by omega)]
  exact g.tally.1.finite.finite _

lemma bound (van : ∀ i : ℤ, 3 < i → X.formal.betti i = 0) :
    |tilt X| ≤ D.eraser c.toll * (4/50)^D.n := by
  have : 100 ≤ D.n := D.many
  have d := c.dust_nonneg
  let N := (Fintype.card (Pack D):ℝ)
  have error : |c.scoreBoard.total.euler - tilt X| ≤
      D.n * ((rounds D * N) * (4*c.dust)) := by
    unfold tilt
    rw [Finset.sum_congr rfl (g:=fun i => (alt i:ℝ) * (c.scoreBoard.total.betti i).toReal)
      (fun i hi => by rw [g.cohom i (by have := Finset.mem_Icc.mp hi; omega)])]
    refine Board.off_cost (Finset.Icc_subset_Icc le_rfl (by omega)) (by unfold N; positivity) ?_
    intro i p n
    by_cases l : i ≤ (D.n:ℤ)-3
    · rw [← g.cohom i l,van i (lt_of_not_ge fun h => n (Finset.mem_Icc.mpr ⟨p,h⟩))]
      exact bot_le
    exact g.high (lt_of_not_ge l)
  calc
    _ ≤ |c.scoreBoard.total.euler| + |c.scoreBoard.total.euler - tilt X| := by
      simpa using abs_sub (c.scoreBoard.total.euler) (c.scoreBoard.total.euler - tilt X)
    _ ≤ N * (D.n * (2*c.dust)) + D.n * ((rounds D * N) * (4*c.dust)) :=
      add_le_add g.tally.2 error
    _ = N * (D.n * (2 + 4*(rounds D:ℝ)) * c.dust) := by ring
    _ ≤ (2^D.n * D.n) * (D.n * (2 + 4*(rounds D:ℝ)) * c.dust) :=
      mul_le_mul_of_nonneg_right (by unfold N; exact_mod_cast Pack.card_bound D) (by positivity)
    _ = _ := by
      rw [dust,Deck.eraser,show (4/50:ℝ)=2*2*(1/50) from by norm_num,mul_pow,mul_pow]
      ring

end Twilight
end Run

lemma balanced [SysAPI]
    (ray : ∀ {E : Point} {X : Sys E.R Area} {D} (c : Run X D), c.Twilight) :
    CellAPI := by
  refine ⟨scale,?_⟩
  intro E X b h span infi p S g van
  obtain ⟨t,slow,r⟩ := g.runnable p span
  have pick (n : ℕ) : ∃ (D : Deck) (c : Run X D), n ≤ D.n ∧ c.toll = t D := by
    obtain ⟨u,sub,e⟩ := infi.exists_subset_card_eq (max 100 n)
    let D : Deck := ⟨u,(le_max_left _ _).trans e.ge⟩
    obtain ⟨c,hc⟩ := r D (fun _ hi => sub hi)
    exact ⟨D,c,(le_max_right _ _).trans e.ge,hc⟩
  have eqn : tilt X = 0 := by
    by_contra ne
    obtain ⟨n,l⟩ := slow.eraser.beats_exp (r:=4/50) (by norm_num) (by norm_num)
      (abs_pos.mpr ne)
    obtain ⟨D,c,k,e⟩ := pick n
    have := (ray c).bound van
    rw [e] at this
    exact (l D k).not_ge this
  rw [tilt, show Finset.Icc 1 (3:ℤ) = {1,2,3} from by decide] at eqn
  norm_num [alt] at eqn
  obtain ⟨D,c,_⟩ := pick 0
  have a := (ray c).finite 1 (by decide)
  have b := (ray c).finite 2 (by decide)
  have d := (ray c).finite 3 (by decide)
  refine ⟨b,(ENNReal.toReal_eq_toReal_iff' b (ENNReal.add_ne_top.mpr ⟨a,d⟩)).mp ?_⟩
  rw [ENNReal.toReal_add a d]
  linarith

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
