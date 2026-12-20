module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Shots

/-!
# Presses; uniform trace for a show token

A press gives all the matrices over its coefficient field, determining
a cast for any burner.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery

open OAI.NumberTheory.RankCircuits Aero XCfg
open Filter Topology

open Corner OAI.NumberTheory.Transcendence.Tensor

variable {K U α : Type} [Field K] [Field U] {D : Deck}

variable (K U) in
structure Press where
  κ : K →+* U
  Z (q : XCfg.Script K) (j : q.q.I) (t : ℕ+) : (q.q.hit j).card.Mat U t

namespace Press

variable (p : Press K U)

def Honest : Prop :=
  ∀ q j t, p.Z q j t = ((q.q.hit j).card.Y t).map p.κ

def truePress (κ : K →+* U) : Press K U :=
  ⟨κ,fun q j t => ((q.q.hit j).card.Y t).map κ⟩

lemma honestTrue (κ : K →+* U) : (truePress κ).Honest := fun _ _ _ => rfl

def cast (t : ℕ+) (b : Burner U D.S.Site) : Casting K D b.P where
  fire q c s j :=
    let h := q.q.hit j
    let d := h.card.render t (p.Z q j t) (h.sym ∘ Prod.snd)
      (put D c s h.col) (put D c s h.row) s s
    b.burn _ d.isScore d.val + coin (-(s * h.card.meter t))

def jar (M : Mesh) (n : ℕ) (t : ℕ+) (b : Burner U D.S.Site) :
    Jar K D b.P :=
  ⟨b.ρ.comp p.κ,M,n,t,p.cast t b⟩

variable {θ : ℝ} {c s : Corner → ℝ}

lemma path_put (hc : affine θ c) (hs : affine θ s) (x) :
    path θ (fun k => put D (c k) (s k) x) := by
  simp only [path,put]
  rw [hc,hs,spot_mix]
  exact .apt ..

private lemma poly {f : ℕ+ → ℝ}
    (h : f =O[atTop] (fun t => Real.log (t : ℝ))) :
    ∃ C : ℝ, ∀ t, f t ≤ C * slow t := by
  obtain ⟨B,hB,h⟩ := h.exists_pos
  obtain ⟨t,ht⟩ := eventually_atTop.mp h.bound
  have ht' : (Set.Iic t).Finite :=
    (Set.finite_Iic (t:ℕ)).preimage Subtype.val_injective.injOn
  obtain ⟨M,hM⟩ := (ht'.image f).bddAbove
  have hm := le_max_left B M
  refine ⟨max B M, fun i => ?_⟩
  rcases le_total i t with hi|hi
  · exact le_trans ((hM ⟨_,hi,rfl⟩).trans (le_max_right ..))
      (le_mul_of_one_le_right (hB.le.trans hm) (slow_one _))
  · specialize ht i hi
    rw [Real.norm_of_nonneg (Real.log_natCast_nonneg _), Real.norm_eq_abs] at ht
    exact (le_abs_self _).trans (ht.trans ((mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) hB.le).trans
        (mul_le_mul_of_nonneg_right hm (slow_nn i))))

private lemma oscillation (h : Hit K α) (s : Corner → ℝ) :
    ∃ C : ℝ, ∀ k t i j, |s k * h.card.a t i + s k * h.card.m t j| ≤ C := by
  obtain ⟨B,hB⟩ := h.good.bounded
  obtain ⟨C,hC⟩ := (Set.finite_range (fun k => |s k| * (B + h.card.Δ))).bddAbove
  refine ⟨C, fun k t i j => le_trans ?_ (hC ⟨k,rfl⟩)⟩
  rw [← mul_add, abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (add_le_add (hB t i) ?_))
    (abs_nonneg _)
  simpa [abs_of_nonneg (h.good.range t j).1] using (h.good.range t j).2

variable [NumberField K]

lemma growth (h : Hit K α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (σ : Arch K) t j i, ‖σ (h.card.Y t j i)‖ ≤ Real.exp (t*B) := by
  choose b hb using h.good.growth
  obtain ⟨C,hC⟩ := (Set.finite_range b).bddAbove
  refine ⟨max 0 C, le_max_left .., fun σ t j i => (hb σ t j i).trans ?_⟩
  have hh : b σ ≤ max 0 C := (hC (Set.mem_range_self _)).trans (le_max_right ..)
  gcongr

def lev (h : Hit K α) := (growth h).choose

lemma lev_nn (h : Hit K α) : 0 ≤ lev h := (growth h).choose_spec.1

lemma exact_fire (q : XCfg.Script K) (j) (hc : affine θ c) (hs : affine θ s)
    {H : Prop} (hh : H → p.Honest) :
    Exact θ H (lev (q.q.hit j)) (D:=D)
      (fun t b d => (p.cast t b).fire q (d.s*c d.k) (d.s*s d.k) j) := by
  let h := q.q.hit j
  let W : Stage D θ := wings (path_put hc hs h.col) (path_put hc hs h.row)
  obtain ⟨B,hB⟩ := poly h.good.col_poly
  obtain ⟨B',hB'⟩ := poly h.good.row_poly
  obtain ⟨C,hC⟩ := oscillation h s
  refine ⟨W,max (max (B+B') 0) (C+C), fun t => ?_⟩
  let acc := h.card.meter t
  let A : Tape U (q.A × q.ξ) W :=
    { X := h.card.col t × h.card.row t
      N := pair false true
      a := fun x i => p.Z q j t x.2 (x.1,h.sym i.2)
      w := fun k x => s k * h.card.a t x.1 + s k * h.card.m t x.2 + -(s k * acc)
      score := fun k => ((Layout.isScore_atom false (fun i => s k * h.card.a t i)).prod
        (Layout.isScore_atom true (fun i => s k * h.card.m t i))).add (.const _ _)
      linear := by intro; simp only [affine]; rw [hs]; ring }
  refine ⟨A, ?_, fun b d => ?_⟩
  · constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_left ..)) (slow_nn _))
      simp only [A,mass_prod, add_mul]
      simpa [mass,Nat.card_eq_fintype_card] using add_le_add (hB t) (hB' t)
    · intro e; right; intro; cases e <;> exact ⟨_,rfl⟩
    · intro k x y
      refine le_trans ?_ (le_max_right ..)
      simp only [A, add_sub_add_right_eq_sub]
      rw [sub_eq_add_neg]
      exact add_le_add
        ((le_abs_self _).trans (hC ..)) ((neg_le_abs _).trans (hC ..))
    · intro ho x i
      simp only [A, hh ho q j t]
      exact (h.good.integral ..).map p.κ.toIntAlgHom
    · intro ho σ x i
      simp only [A, hh ho q j t]
      exact ((growth h).choose_spec.2 (σ.comp p.κ) ..).trans
        (Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity)))
  · simp only [A, Tape.render, cast, ← Burner.bonus]
    refine b.congr ?_ ?_ rfl
    · simp only [W, pair, Layout.map_prod, Layout.map_atom, put_scale _ d.nn]
      rfl
    · funext x
      dsimp only [Charge.Card.render, h, acc]
      ring

def levs (q : XCfg.Script K) := ∑ j, lev (q.q.hit j)

lemma levs_nn (q : XCfg.Script K) : 0 ≤ levs q :=
  Finset.sum_nonneg fun _ _ => lev_nn _

lemma exact_token (q : XCfg.Script K) (f : α → q.A)
    (hc : affine θ c) (hs : affine θ s) {H : Prop} (hh : H → p.Honest) :
    Exact θ H (levs q) (D:=D)
      (fun t b d => (p.cast t b).token q f (d.s*c d.k) (d.s*s d.k)) := by
  unfold Casting.token Casting.openShow
  refine (Exact.hidden ?_).pull f
  simp only [put_scale D (Dial.nn _)]
  rw [levs, ← add_zero (∑ _, _), show (0:ℝ) = ∑ _ : q.q.J, (0:ℝ) by simp]
  exact (Exact.sum (fun j => p.exact_fire q j hc hs hh)).add
    (Exact.sum (fun j => exact_stamp (path_put hc hs _) _ H))

end Press

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery
