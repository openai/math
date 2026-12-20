module
public import OAI.NumberTheory.BSD.RADCOM.EC.Sand.Projection

/-!
# Geometric bounds for projection
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sand

open C04 C04.Raster Curve Jet
open scoped Matrix

namespace Projects

variable {E : Curve} {g L N : ℕ}
  {b : WallId → Site E} {s t : Slot (Fin g)}
  {r : Chart g} {w : WI} {q : Ask E g} {a : Axis E g} {d : ℝ}
  {H : Header E r} {W : Mortar g L N b w} {pair : Pairing r s t}
  {M : Matrix s.idx t.idx KB} {v : t.idx → KB}

lemma dark (P : Projects H W pair M) (c) :
    Dark (part E s (M *ᵥ v) c) q (N * offset L b w q) :=
  fun x hx => ((W.high hx).mul_right _).assoc (P v c x).symm

lemma upper (P : Projects H W pair M)
    (hr : r.Valid) (h : q.Attached r a)
    (hv : ∀ c, Clears (part E t v c) a.active a.label d) (c) :
    Dark (part E s (M *ᵥ v) c) q (N * offset L b w q + d) :=
  fun x hx => High.assoc ((W.high hx).mul (High.sum (fun _ _ =>
    (hv _ _ ((reaches_iff hr h).mp hx)).mul_left _))) (P v c x).symm

private lemma adj {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι AR} {u : ι → AR} {loss : ℝ}
    (hl : Low A.det loss)
    (hh : ∀ i, High ((A *ᵥ u) i) d) (j) : High (u j) (d-loss) := by
  have hx : High ((A.adjugate *ᵥ (A *ᵥ u)) j) d :=
    High.sum fun i _ => (hh i).mul_left _
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at hx
  exact hx.cancel hl

variable [BandBasis] [BandAPI] [WidthRank] [CubeLaw]
  [Unary] [JetDivision] [JetRowThm]

lemma lower (P : Projects H W pair M)
    (hr : r.Valid) (hq : q.Valid) (h : q.Attached r a)
    (hv : ∀ c, Dark (part E s (M *ᵥ v) c) q d) (ct) :
    Clears (part E t v ct) a.active a.label
      (d - N * offset L b w q - g * (H.degree : ℝ)) := by
  obtain ⟨⟨j,c⟩,rfl⟩ := pair.surjective ct
  obtain ⟨J⟩ := twin hr
  let D := max H.degree (Finset.univ.sup t.deg)
  have hd i : t.deg i ≤ D := le_max_of_le_right (Finset.le_sup (Finset.mem_univ i))
  choose p hp using fun i => E.nsmul_surjective J.pos (a.label i)
  obtain ⟨z,hz⟩ := exists_spin a.active p D
  have hz' := hz.scale (Int.natCast_ne_zero.mpr J.pos.ne')
  rw [natCast_zsmul, natCast_zsmul,
    show J.d • p = a.label from funext hp] at hz'
  let u k := rd (J.d • z) (part E t v (pair (k,c)))
  have hi i : High ((H.table J z *ᵥ u) i) (d - N * offset L b w q) := by
    have hx : Reaches (H.move J z i) q := by
      rw [reaches_iff hr h, H.move_act]
      exact hz'.visits
    have hh := (hv c _ hx).assoc (P v c _)
    rw [H.move_act] at hh
    exact hh.cancel (W.low J h hq hx hz (H.p i) rfl)
  have hu := adj (H.low_table J hz (le_max_left ..)) hi j
  exact clears_make (fun _ hk => hu.le (hz'.low hd hk))

lemma full (P : Projects H W pair M) (hr : r.Valid) (ht : ∀ i, 0 < t.deg i) :
    Submodule.span KB (Set.range M.row) = ⊤ := by
  refine top_unique (killed_le (fun v h => ?_))
  have hv : M *ᵥ v = 0 := funext fun i => (killed_span _).mp h _ ⟨i,rfl⟩
  let a : Axis E g := .empty
  let q : Ask E g := .axis a
  have hz c : part E t v c = 0 := by
    by_contra hn
    obtain ⟨j,hj⟩ := stamp_exists hn a.label
    let cst := (mass a.active a.label j : ℝ)
    let d := (cst + 1) + g * (H.degree : ℝ) + N * offset L b w q
    have hd c : Dark (part E s (M *ᵥ v) c) q d := by
      intro x _
      rw [hv, part, show slice s 0 c = 0 from rfl, map_zero, map_zero]
      exact .zero
    have ha : q.Attached r a := .inl ⟨rfl,.inl rfl⟩
    have hi := P.lower hr (by trivial) ha hd c
    rw [part] at hi
    have hh := hi.mass hj
    dsimp only [d,cst] at hh
    linarith
  have : v = 0 := funext fun ⟨c,j⟩ => by
    have hv : slice t v c = 0 := make_inj (E := E) ht ((hz c).trans (map_zero _).symm)
    exact congrFun hv j
  intro _ _
  rw [this, dotProduct_zero]

end Projects

variable [BandBasis] [BandAPI] [WidthRank] [CubeLaw]
  [Unary] [JetDivision] [JetRowThm]
  {E : Curve} {g R L N copies : ℕ} {δ budget : ℝ}
  {sp : Spray E g} {b : WallId → Site E}
  {r : Chart g} {w : WI} {t : Slot (Fin g)}

local notation "S" => sourceSlot g R N copies

lemma stable (H : Header E r) (W : Mortar g L N b w) (pair : Pairing r S t)
    (mist : Mist sp R δ)
    (age : TracksAge N (8*H.m) t) (he : Even N)
    (loss : drag g 0 + (N*δ + g) + g * (H.degree : ℝ) + drag g (8*H.m) ≤ N * slack L)
    (fit : Fit H w N S t)
    (pay : Funds E (quote H w L N S t) budget) :
    ∃ M, sp.Stable E.adapt S t L b w r budget M := by
  have cheap : drag g 0 + drag g (8*H.m) ≤ N * slack L :=
    (add_le_add_left (le_trans (le_add_of_nonneg_right
      (show 0 ≤ N*δ + g by have := mist.small; positivity)) (le_add_of_nonneg_right
      (show 0 ≤ g * (H.degree : ℝ) by positivity))) _).trans loss
  obtain ⟨M,fin,P⟩ := projection H W pair fit pay
  refine ⟨M, P.full fit.valid fit.tpos, fin.integral, fin.field, fin.arch, ?_, ?_, ?_⟩
  · intro q hq d hd
    have hn := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg N)
    have ht : 0 ≤ drag g (8*H.m) := by unfold drag; positivity
    exact bot_unique (killed_le (fun _ _ =>
      (killed_map M).mpr (mist.killed age.pos hq (fun c x hx =>
        (P.dark c x hx).mono (by linarith only [hn, ht, cheap])))))
  · intro q hq d a ha
    refine killed_le (fun _ hv => age.killed (fun c x hx => ?_))
    exact (P.lower fit.valid hq ha
      (mist.dark age.pos he hq ((killed_map M).mp hv)) c x hx).mono (by linarith only [loss])
  · intro q hq d a ha
    exact killed_le (fun _ hv =>
      (killed_map M).mpr (mist.killed age.pos hq (fun c x hx =>
        (P.upper fit.valid ha (age.clears hv) c x hx).mono (by linarith only [cheap]))))

end OAI.NumberTheory.BSD.RADCOM.Sand
