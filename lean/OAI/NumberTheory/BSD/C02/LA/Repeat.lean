module
public import OAI.NumberTheory.BSD.C02.LA.Note
public import OAI.NumberTheory.BSD.C02.Spray.Basic

set_option autoImplicit false
@[expose] public noncomputable section
open scoped Classical OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.BSD.C02
namespace Silk

variable {S X K : Type}

/-- On a finite layout, the same-histogram condition implies
decomposability as a sum of local scores. -/
theorem score_view [Finite X] [Nonempty X] {L : Layout S X} {w : X → ℝ}
    (h : L.IsScore w) : L.view.Score w := by
  obtain ⟨b⟩ := ‹Nonempty X›
  let : Fintype L.supp := L.finite_supp.fintype
  -- Clone x at site i, with b everywhere else.
  choose g hg using fun (i : L.supp) (x : X) =>
    L.glue b (fun s => if i.val = s then x else b)
  have hi (i : L.supp) : L.view.Score (fun x => w (g i x)) := by
    apply ExtendedRiemannHypothesis.View.Score.site i.val
    intro x y hxy
    apply congrArg w
    refine L.separate fun s => L.trans (hg i x s) <|
      L.trans ?_ (L.symm (hg i y s))
    split_ifs with e
    · subst s; exact hxy
    · exact L.refl ..
  have e : w = fun x => (w b - ∑ _ : L.supp, w b) + ∑ i, w (g i x) := by
    funext x
    have eq : L.SameHist
        (fun o : Option L.supp => o.elim b (fun i => g i x))
        (fun o => o.elim x (fun _ => b)) := by
      intro s
      by_cases hs : s ∈ L.supp
      · refine ⟨Equiv.swap none (some ⟨s,hs⟩), ?_⟩
        rintro (_|i)
        · simp
        · by_cases hi : i.val = s
          · have r : i = ⟨s,hs⟩ := Subtype.ext hi
            subst i
            simpa using hg ⟨s,hs⟩ x s
          · have r : i ≠ ⟨s,hs⟩ := fun e => hi (congrArg Subtype.val e)
            rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [r])]
            simpa [hi] using hg i x s
      · exact ⟨Equiv.refl _, fun _ => L.rel_of_notMem hs _ _⟩
    have eq' := h eq
    simp only [Fintype.sum_option, Option.elim] at eq'
    linarith
  rw [e]
  exact (ExtendedRiemannHypothesis.View.Score.const _).add <| ExtendedRiemannHypothesis.View.Score.sum _ (fun i _ => hi i)

/-- Associated sparse format. -/
abbrev fmt (x : Silk S X) : Format S where
  slot := x.slot
  view := x.loc.view
  score := x.w
  sep := fun _ _ h => x.loc.separate h
  valid := score_view x.isScore

theorem isBox (x : Silk S X) : x.fmt.IsBox :=
  x.loc.glue (Classical.ofNonempty)

abbrev spit (A : Slot) (x : Silk Arena2 (A → K)) : Spit K A where
  fmt := x.fmt
  val i _ := x.val i

variable (A B : Slot)

lemma spit_reindex (x : Silk Arena2 (A → K)) (e : A ≃ B) :
    (x.reindex e).spit B = (x.spit A).reindex e := rfl

lemma spit_dilate (x : Silk Arena2 (A → K)) (r : ℝ) :
    (x.dilate r).spit A = (x.spit A).dilate r := rfl

lemma spit_kron [Mul K] (x : Silk Arena2 (A → K)) (y : Silk Arena2 (B → K)) :
    (x.kron y).spit (A*B) = (x.spit A).prod (y.spit B) := rfl

lemma fmt_cross [Mul K] [AddCommMonoid K] (x y : Silk Arena2 (A → K)) (H : ℝ) :
    (cross H x y).fmt = Spray.field H (x.spit A) (y.spit A) := rfl

lemma val_cross [Mul K] [AddCommMonoid K] (x y : Silk Arena2 (A → K)) (H : ℝ) :
    (cross H x y).val = Spit.contract H (x.spit A) (y.spit A) := rfl

end Silk

namespace Note
open RankCircuits (Cp)
open Filter Topology

variable {p : Nat.Primes} {A : Row ℕ+}

/-- Repetition in `N` batches, not rescaled. -/
@[implicit_reducible] def batch (x : Note p A) (g : Grid) (n N t : ℕ+) :
    Silk Arena2 (g.batch A n N → Cp p) :=
  Silk.kronPi fun r : (g n).Rep N => x n ((g n).d r.2.1) t

/-- Repetition, rescaled at `l`. -/
@[implicit_reducible] def play (x : Note p A) (g : Grid) (M : Scale) (l : ℝ) (i : Time) :
    Silk Arena2 (g.reprint A i → Cp p) :=
  (x.batch g i.n (batches i.n) i.t).dilate (l / feed g M i.n)

/-- Repetition as an internal tensor. -/
@[implicit_reducible] def stream (x : Note p A) (g : Grid) (M : Scale) (l : ℝ) :
    Stream (Cp p) 1 (g.reprint A) :=
  fun i => (x.play g M l i).spit _

lemma batch_dilate (x : Note p A) (g : Grid) (n N t : ℕ+) (r : ℝ) :
    (x.dilate r).batch g n N t = (x.batch g n N t).dilate r :=
  (Silk.dilate_kronPi ..).symm

lemma play_dilate (x : Note p A) (g : Grid) (M : Scale) (r l : ℝ) (i : Time) :
    (x.dilate r).play g M l i = (x.play g M l i).dilate r := by
  unfold play
  rw [batch_dilate, Silk.dilate_dilate, Silk.dilate_dilate, mul_comm]

lemma dilate_play (x : Note p A) (g : Grid) (M : Scale) (r l : ℝ) (i : Time) :
    (x.play g M l i).dilate r = x.play g M (r*l) i := by
  unfold play
  rw [Silk.dilate_dilate, mul_div_assoc]

variable {x : Note p A} (g : Grid) (M : Scale)

lemma Fits.free_batch (hx : x.Fits) (n N t : ℕ+) :
    (x.batch g n N t).Free :=
  Silk.Free.kronPi fun _ => hx.free _ _ _

lemma Fits.holds_batch (hx : x.Fits) (n N t : ℕ+) :
    (x.batch g n N t).Holds 0 :=
  Silk.Holds.kronPi fun _ => hx.holds _ _ _

lemma Fits.free_play (hx : x.Fits) (l : ℝ) (i : Time) :
    (x.play g M l i).Free :=
  (hx.free_batch _ _ _ _).dilate _

lemma Fits.holds_play (hx : x.Fits) (l : ℝ) (i : Time) :
    (x.play g M l i).Holds 0 := by
  simpa only [play, smul_zero] using (hx.holds_batch _ _ _ _).dilate _

/-- Placements in rescaled batches are uniformly small, even if
the number of batches varies. -/
lemma Fits.small_batch (hx : x.Fits) (l ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in divF, ∀ N t s,
      s ∈ ((x.batch g n N t).dilate (l / feed g M n)).loc.supp → ‖s‖ ≤ ε := by
  obtain ⟨C,hC⟩ := hx.small
  have h : Tendsto (fun n : ℕ+ => (|l| * C) * ((n : ℝ)^40 / feed g M n)) divF (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_div_feed g M (by decide : 40 ≤ 50)).const_mul (|l| * C)
  filter_upwards [hC, h.eventually (ge_mem_nhds hε)] with n hn h' N t s hs
  change s ∈ ((x.batch g n N t).loc.map _).supp at hs
  rw [Layout.supp_map] at hs
  obtain ⟨z,hz,rfl⟩ := hs
  obtain ⟨r,hr⟩ := Set.mem_iUnion.mp (Layout.supp_pi _ hz)
  rw [norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (hn _ _ _ hr) (abs_nonneg _)).trans ?_
  rw [abs_div, abs_of_pos (feed_pos ..)]
  convert h' using 1
  ring

lemma Fits.near (hx : x.Fits) (l : ℝ) : (x.stream g M l).Near timeUF := by
  intro ε hε
  filter_upwards [Time.tendsto_n.eventually (hx.small_batch g M l ε hε)] with i hi
  exact hi (batches i.n) i.t

end Note
end OAI.NumberTheory.BSD.C02
