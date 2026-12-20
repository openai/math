module
public import OAI.NumberTheory.HeckeWeil.Prism.Forge.Parts

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.HeckeWeil.Prism

/-! Exact triangle, by the stacked shear-and-face degeneration. -/
namespace Forge

open Feature Bell
open T Filter Topology
open scoped Classical

variable {K R S : Type} [Field K] {T : Tariff K} {P : Price Site T}
variable {F G : Packet K R} {m : R → ℝ} {n : S → ℝ}

namespace Tri

variable {H : Packet K R} {u : Finset Site}

def top (x : R → K) : Bool × R → K
  | (false, i) => x i
  | (true, _) => 0

def bot (x : R → K) : Bool × R → K
  | (false, _) => 0
  | (true, i) => x i

def anti (x : R → K) : Bool × R → K
  | (false, i) => -x i
  | (true, i) => x i

/-- Stack of packets (block diagonal). -/
abbrev diag (u : Finset Site) (F G : Packet K R) :=
  (F.map top).mux (G.map bot) u

lemma diag_local (hu : 0 ∈ u) (f : F.Local u) (g : G.Local u) : (diag u F G).Local u :=
  Local.mux hu f g

abbrev stacked (F : Packet K (Bool × R)) (J : ℝ) (w : R → ℝ) :=
  post F J (w ∘ Prod.snd)

variable [Quiet T] [SaleAPI]

lemma diag_sale (hu : 0 ∈ u) (f : F.Local u) (g : G.Local u) (J w) :
    sale P (stacked (diag u F G) J w) =
      sale P ((post F J w).mux (post G J w) (insert (hub J) u)) := by
  refine sale_match (Sum.elim (fun ix => ((false, ix.1), .inl ix.2))
      (fun ix => ((true, ix.1), .inr ix.2))) id ?_
  constructor
  · intro a x y
    by_cases ha : a ∈ insert (hub J) u
    · erw [mux_rel ha]
      rcases x with x | x <;> rcases y with y | y
      · exact and_congr (imp_congr_ctx Iff.rfl fun _ => Prod.mk.injEq .. |>.to_iff.trans
          (and_iff_right rfl)) mux_left
      · refine ⟨fun h => ?_, False.elim⟩
        rcases Finset.mem_insert.mp ha with e | e
        · cases h.1 e
        · exact (mux_rel (F := F.map top) (G := G.map bot) e).mp h.2
      · refine ⟨fun h => ?_, False.elim⟩
        rcases Finset.mem_insert.mp ha with e | e
        · cases h.1 e
        · exact (mux_rel (F := F.map top) (G := G.map bot) e).mp h.2
      · exact and_congr (imp_congr_ctx Iff.rfl fun _ => Prod.mk.injEq .. |>.to_iff.trans
          (and_iff_right rfl)) mux_right
    exact iff_of_true ((local_iff ..).mp (post_local (diag_local hu f g) J _) a ha _ _)
      ((local_iff ..).mp
        ((post_local f J w).mux (Finset.mem_insert_of_mem hu) (post_local g J w)) a ha _ _)
  · rintro ⟨⟨_ | _, i⟩, x | y⟩ h
    · exact ⟨.inl (i, x), rfl⟩
    · exact (h rfl).elim
    · exact (h rfl).elim
    · exact ⟨.inr (i, y), rfl⟩
  · exact fun _ _ => ⟨_, rfl⟩
  · rintro (_ | _) <;> rfl
  · rintro (_ | _) _ <;> rfl

/-- After folding: columns (f,0), (0,h), (−g,g). -/
abbrev forked (u : Finset Site) (F G H : Packet K R) :=
  (diag u F H).mux (G.map anti) u

section Fold
variable {X Y Z : Type}

abbrev Four (X Y Z : Type) := (X ⊕ Y) ⊕ (Y ⊕ Z)

def route : Four X Y Z → (X ⊕ Z) ⊕ Y
  | .inl (.inl x) => .inl (.inl x)
  | .inl (.inr y) => .inr y
  | .inr (.inl y) => .inr y
  | .inr (.inr z) => .inl (.inr z)

def coeff : Four X Y Z → K
  | .inl (.inr _) => -1
  | _ => 1

omit [Quiet T] [SaleAPI] in
lemma key : Function.Injective (fun x : Four X Y Z => (route x, x.isRight)) := by
  rintro ((_ | _) | (_ | _)) ((_ | _) | (_ | _)) e <;> cases e <;> rfl

end Fold

lemma fork_le (hu : 0 ∈ u) (f : F.Local u) (g : G.Local u) (h : H.Local u) :
    bell P (forked u F G H) ≤ bell P (diag u (F.mux G u) (G.mux H u)) := by
  let A := (F.mux G u).map top
  let B := (G.mux H u).map bot
  change _ ≤ bell P (A.mux B u)
  refine bell_push id route 0 coeff ?_
  constructor
  · exact Function.injective_id
  · exact fun _ _ _ => ⟨_, rfl⟩
  · intro a i j hij
    by_cases ha : a ∈ u
    · rcases i with i | i <;> rcases j with j | j
      · have z : (F.mux G u).v.rel a i j := mux_left.mp hij
        rw [mux_rel ha] at z
        cases i <;> cases j
        · exact mux_left.mpr (mux_left.mpr z)
        · cases z
        · cases z
        · exact mux_right.mpr z
      · cases mux_sep ha hij
      · cases mux_sep ha hij
      · have z : (G.mux H u).v.rel a i j := mux_right.mp hij
        rw [mux_rel ha] at z
        cases i <;> cases j
        · exact mux_right.mpr z
        · cases z
        · cases z
        · exact mux_left.mpr (mux_right.mpr z)
    exact (local_iff (forked u F G H) _).mp ((diag_local hu f h).mux hu g) a ha _ _
  · rintro (i | i) (j | j) hij
    · have z : i.isRight = j.isRight := mux_sep (F := F) (G := G) hu (mux_left.mp hij)
      cases i <;> cases j <;> cases z <;> rfl
    · cases mux_sep hu hij
    · cases mux_sep hu hij
    · rfl
  · intro y
    apply Set.finite_coe_iff.mp
    exact Finite.of_injective (fun i => Sum.isRight i.1)
      fun i j e => Subtype.ext (key (Prod.ext (i.2.1.trans j.2.1.symm) e))
  -- Columns after folding the two G copies together (with sign).
  · rintro ((x | z) | y)
    · refine Eq.trans ?_ (finsum_eq_single _ ⟨.inl (.inl x), rfl⟩ ?_).symm
      · exact (one_smul K (top (F.val x))).symm
      · rintro ⟨((_ | _) | (_ | _)), e⟩ n <;> cases e; exact (n rfl).elim
    · refine Eq.trans ?_ (finsum_eq_single _ ⟨.inr (.inr z), rfl⟩ ?_).symm
      · exact (one_smul K (bot (H.val z))).symm
      · rintro ⟨((_ | _) | (_ | _)), e⟩ n <;> cases e; exact (n rfl).elim
    · let pre : Bool → {i : Four F.X G.X H.X // route i = .inr y}
        | true => ⟨.inl (.inr y), rfl⟩
        | false => ⟨.inr (.inl y), rfl⟩
      have hb : Function.Bijective pre := by
        refine ⟨?_, ?_⟩
        · rintro (_ | _) (_ | _) e <;> cases e <;> rfl
        · rintro ⟨((_ | _) | (_ | _)), e⟩ <;> cases e
          · exact ⟨true, rfl⟩
          · exact ⟨false, rfl⟩
      refine Eq.trans ?_ (finsum_eq_of_bijective pre hb (fun _ => rfl))
      rw [finsum_eq_sum_of_fintype, Fintype.sum_bool]
      change anti (G.val y) = (-1 : K) • top (G.val y) + (1 : K) • bot (G.val y)
      ext ⟨_ | _, i⟩ <;> simp [top, bot, anti]
  · have z (i : (A.mux B u).X) : shade T (coeff i) = 0 := by
      rcases i with ((_ | _) | (_ | _)) <;> simp [shade, coeff]
    intro i _ _
    rw [z, add_zero, add_zero]
    rcases i with ((_ | _) | (_ | _)) <;> exact le_rfl

/-- Add bottom block onto top. -/
def stir (x : Bool × R → K) : Bool × R → K
  | (false, i) => x (false, i) + x (true, i)
  | (true, i) => x (true, i)

lemma stirred (B : Packet K (Bool × R)) (J w) :
    sale P (stacked (B.map stir) J w) ≤ sale P (stacked B J w) := by
  let e : ((R × B.X) × Bool) ≃ ((Bool × R) × B.X) :=
    ⟨fun p => ((p.2, p.1.1), p.1.2), fun p => ((p.1.2, p.2), p.1.1), fun _ => rfl, fun _ => rfl⟩
  rw [← scalar_le]
  refine gate_zero (hub J) e e (fun i j => if (j = false ∨ i = true) then 1 else 0)
    (fun _ _ _ _ _ _ _ h k => ⟨fun a => Prod.ext (k a) (Prod.mk.inj (h.1 a)).2, h.2⟩)
    (fun _ _ _ _ h => (Prod.mk.inj (h.1 rfl)).1) (fun _ _ => Set.toFinite _) ?_ ?_
  · intro x j
    rw [finsum_eq_sum_of_fintype, Fintype.sum_bool]
    change stir (B.val x.2) (j, x.1) = _ • B.val x.2 (true, x.1) + _ • B.val x.2 (false, x.1)
    cases j <;> simp [stir, add_comm]
  · intro x i j n _
    split at n
    · rename_i h
      rw [ite_eq_left h, shade_one, add_zero]
      exact le_rfl
    · exact (n rfl).elim

private def weight (x y : Bool) : ℝ :=
  (if x then 1 else 0) + (if y then -1 else 0)

/-- Face out residual off-diagonal entry. -/
lemma shed (J w) :
    sale P (stacked (diag u (F.mux H u) G) J w) ≤
      sale P (stacked ((forked u F G H).map stir) J w) := by
  let B := stacked ((forked u F G H).map stir) J w
  let d (x : B.X) := weight x.1.1 x.2.isRight
  have score : B.v.Score d := by
    unfold d weight
    refine OAI.NumberTheory.ExtendedRiemannHypothesis.View.Score.add (.site (hub J) ?_) (.site 0 ?_)
    · intro x y e
      exact congrArg (fun z : Bool × R => if z.1 then (1 : ℝ) else 0) (e.1 rfl)
    · intro x y e
      exact congrArg (fun z : Bool => if z then (-1 : ℝ) else 0) (mux_zero e.2)
  have nn : ∀ x, B.val x ≠ 0 → 0 ≤ d x := by
    rintro ⟨⟨_ | _, i⟩, x | x⟩ n
    · exact (show 0 ≤ weight false false by simp [weight])
    · exact (n (show -(G.val x i) + G.val x i = 0 by simp)).elim
    · exact (show 0 ≤ weight true false by simp [weight])
    · exact (show 0 ≤ weight true true by simp [weight])
  apply le_trans _ (sale_face score nn)
  apply le_of_eq
  refine sale_congr P id Function.surjective_id (fun _ _ _ => Iff.rfl)
    (fun _ => rfl) ?_
  rintro ⟨⟨_ | _, i⟩, (x | x) | x⟩
  · exact ((ite_eq_left (show weight false false = 0 by simp [weight])).trans
      (add_zero (F.val x i))).symm
  · exact ((ite_eq_left (show weight false false = 0 by simp [weight])).trans
      (zero_add (H.val x i))).symm
  · exact (ite_eq_right (show weight false true ≠ 0 by simp [weight])).symm
  · exact (ite_eq_right (show weight true false ≠ 0 by simp [weight])).symm
  · exact (ite_eq_right (show weight true false ≠ 0 by simp [weight])).symm
  · exact (ite_eq_left (show weight true true = 0 by simp [weight])).symm

lemma stack_triangle (hu : 0 ∈ u) (f : F.Local u) (g : G.Local u) (h : H.Local u) (J w) :
    sale P ((post (F.mux H u) J w).mux (post G J w) (insert (hub J) u)) ≤
      sale P ((post (F.mux G u) J w).mux (post (G.mux H u) J w) (insert (hub J) u)) := by
  rw [← diag_sale hu (f.mux hu h) g, ← diag_sale hu (f.mux hu g) (g.mux hu h)]
  exact (shed ..).trans ((stirred ..).trans (le_def.mp (fork_le hu f g h) _))

variable [WidthAPI] [Price.ScoreRules] [Finite R] [Nonempty R]

lemma diag_exp (hu : 0 ∈ u) (f : F.Local u) (g : G.Local u)
    (hf : F.Stock T) (hg : G.Stock T) (J w) {W}
    (e : width (insert (hub J) u) = W) (hw : 0 < W) :
    mass W (sale P ((post F J w).mux (post G J w) (insert (hub J) u))) =
    ENNReal.ofReal (Real.exp (F.fee P J w / W) + Real.exp (G.fee P J w / W)) := by
  subst W
  rw [mass_mux P (Finset.mem_insert_of_mem hu) hw (post_local f ..) (post_local g ..),
    sale_post hf, sale_post hg, mass_coe, mass_coe,
    ENNReal.ofReal_add (by positivity) (by positivity)]

lemma exp_limit (hf : F.Stock T) (hm : Gibbs m) {W : ℝ → ℝ} (hw : Tendsto W atTop atTop) :
    Tendsto (fun J => W J * (Real.exp (F.normFee P m J / W J) - 1))
      atTop (𝓝 (F.book P m)) := by
  have d := (continuousAt_dslope_same.mpr (@Real.differentiableAt_exp 0)).tendsto
  rw [dslope_same, Real.deriv_exp, Real.exp_zero] at d
  have l := book_limit (P := P) hf hm
  have t := l.mul (d.comp (l.div_atTop hw))
  rw [mul_one] at t
  refine t.congr' ?_
  filter_upwards [hw.eventually (eventually_gt_atTop 0)] with J h
  dsimp only [Function.comp_def]
  have z := sub_smul_dslope Real.exp 0 (F.normFee P m J / W J)
  rw [smul_eq_mul, sub_zero, Real.exp_zero] at z
  rw [← z, ← mul_assoc, mul_div_cancel₀ _ h.ne']

/-- Stack inequality survives the book limit; triangle at fixed lamps. -/
lemma dish_triangle (hu : 0 ∈ u) (f : F.Local u) (g : G.Local u) (h : H.Local u)
    (hf : F.Stock T) (hg : G.Stock T) (hh : H.Stock T) (hm : Gibbs m) :
    (F.mux H u).book P m + G.book P m ≤ (F.mux G u).book P m + (G.mux H u).book P m := by
  let W J := width (insert (hub J) u)
  have hw : Tendsto W atTop atTop := tendsto_atTop_mono (f := id) (fun J => by
    refine le_trans ?_ (width_mono (Finset.insert_subset_insert _
      (Finset.singleton_subset_iff.mpr hu)))
    rw [width_pair]; simpa [hub] using le_abs_self J) tendsto_id
  refine le_of_tendsto_of_tendsto ((exp_limit (hf.mux hh u) hm hw).add (exp_limit hg hm hw))
    ((exp_limit (hf.mux hg u) hm hw).add (exp_limit (hg.mux hh u) hm hw)) ?_
  filter_upwards [hw.eventually (eventually_gt_atTop 0)] with J hJ
  have e := (mass_strict hJ).monotone
    (stack_triangle (P := P) hu f g h J (fun i => J * Real.log (m i)))
  rw [diag_exp hu (f.mux hu h) g (hf.mux hh _) hg _ _ rfl hJ,
    diag_exp hu (f.mux hu g) (g.mux hu h) (hf.mux hg _) (hg.mux hh _) _ _ rfl hJ,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at e
  dsimp only [normFee]
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith) hJ.le

end Tri
end Forge
end OAI.NumberTheory.HeckeWeil.Prism
