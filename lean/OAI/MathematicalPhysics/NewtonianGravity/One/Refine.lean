module
public import OAI.MathematicalPhysics.NewtonianGravity.One.Cone
public import OAI.MathematicalPhysics.NewtonianGravity.One.Realize
import OAI.MathematicalPhysics.NewtonianGravity.One.Generic.Test
import OAI.MathematicalPhysics.NewtonianGravity.One.Clear
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
import OAI.MathematicalPhysics.NewtonianGravity.NC.Det

/-!
# Refining periods

Paper I §§B.3 and M. Suppose for each letter we have an aligned
period (same basis and desired rates in all letters), consisting
of two submersive chunks. Perturb the common basis, retaining
alignment. In two passes we can arrange generic clearance conditions
in both chunks, by the single-leg result `Generic.good`: hold one
chunk fixed to get its conditions, using submersivity on the other.
Then pass to computable data / germs.

This turns a pointwise alignment hypothesis into full half-mode
specs; finiteness of the alphabet matters here.
-/

noncomputable section
open Filter
open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox
    OAI.MathematicalPhysics.NewtonianGravity.FastBoxCLM
    OAI.MathematicalPhysics.NewtonianGravity.FastCoord
    OAI.MathematicalPhysics.NewtonianGravity.One.FastRow

namespace OAI.MathematicalPhysics.NewtonianGravity.One
open RowEnd SiteCone NC

variable {p : ℕ}

/-! ### Matrices -/

namespace RowEnd

variable {A B X Y : RowEnd p} {r : Fin p → ℝ} {χ a b : ℝ}

lemma Symplectic.neg (h : B.Symplectic) : (-B).Symplectic := by
  intro x y
  simp only [neg_apply, ContinuousLinearMap.map_neg, neg_neg]
  exact h x y

lemma target_neg (h : B.Symplectic) :
    (-B).target r χ = B.target r χ := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := h.neg.isInvertible.surjective x
  rw [target_apply h.neg.isInvertible, neg_apply, neg_apply, ContinuousLinearMap.map_neg,
      target_apply h.isInvertible]

-- Also used for changing cut.
public lemma target_mul (ha : A.IsInvertible) :
    (A * B).target r χ = A * (B.target r χ) * A.inverse := by
  rw [target, target, inverse_mul ha]
  simp only [mul_assoc]

lemma continuousAt_target (h : B.Symplectic) :
    ContinuousAt (fun C : RowEnd p => C.target r χ) B :=
  (continuousAt_id.clm_comp continuousAt_const).clm_comp
    (h.isInvertible.contDiffAt_map_inverse (n := 0)).continuousAt

lemma multiplies_target [NeZero p] (hr : Rates r) (h : B.Symplectic) :
    (B.target r χ).Multiplies χ := by
  have hd := multiplies_diag r (fun i => χ / r i) (fun i => mul_div_cancel₀ _ (hr.pos i).ne')
  simpa only [target, one_mul, mul_one] using
    (h.multiplies.mul hd).mul h.inverse.multiplies

lemma Multiplies.left (h : A.Multiplies (a*b)) (hy : Y.Multiplies b) (hb : b ≠ 0) :
    Multiplies (Y.inverse * A) a := by
  have h' := (hy.inverse hb).mul h
  rwa [mul_comm a b, inv_mul_cancel_left₀ hb] at h'

lemma Multiplies.right (h : A.Multiplies (a*b)) (hx : X.Multiplies a) (ha : a ≠ 0) :
    (A * X.inverse).Multiplies b := by
  have h' := h.mul (hx.inverse ha)
  rwa [mul_comm a b, mul_assoc, mul_inv_cancel₀ ha, mul_one] at h'

lemma nc_target {g : Gain} (P : ℕ) (hg : NCConst g)
    (hr : NCConst r) (h : NCConst B) :
    NCConst (B.target r (g.multiplier ^ P)) := by
  unfold target Gain.multiplier
  nc [hg, hr, h, h.inverse]

end RowEnd

/-! ### Generic near a given frame -/

namespace Generic

open Symp

def near (B : RowEnd p) :=
  𝓝 B ⊓ map Subtype.val (residual (Sp p))

variable {B : RowEnd p}

lemma near_le : near B ≤ 𝓝 B := inf_le_left

lemma near_neBot (h : B.Symplectic) : (near B).NeBot := by
  have := closed (p := p)
  rw [near, inf_neBot_iff]
  intro S hS T hT
  let b : Sp p := ⟨B, h⟩
  have hT' := mem_closure_iff_frequently.mp (dense_of_mem_residual (mem_map.mp hT) b)
  obtain ⟨c, ht, hs⟩ := (hT'.and_eventually
    ((continuous_subtype_val.tendsto b).eventually hS)).exists
  exact ⟨c, hs, ht⟩

lemma near_residual {P : RowEnd p → Prop} (h : ∀ᶠ C : Sp p in residual (Sp p), P C) :
    ∀ᶠ C in near B, P C :=
  (eventually_map.mpr h).filter_mono inf_le_right

lemma near_symplectic : ∀ᶠ C in near B, C.Symplectic :=
  near_residual (.of_forall fun C => C.property)

lemma near_strict [NeZero p] (h : Strict (B.col 0)) :
    ∀ᶠ C in near B, Strict (C.col 0) :=
  h.eventually (((continuous_col 0).tendsto B).mono_left near_le)

end Generic

/-! ### Route clearance -/

variable {P Q : ℕ} {r : Route p P} {s : Route p Q}
  {m : Mass (SplitIx p)} {g : Gain}
  {t : Fin P → ℝ} {u : Fin Q → ℝ}
  {rate : Fin p → ℝ} {B : RowEnd p}

namespace Route

def Clear (r : Route p P) (m : Mass (SplitIx p)) (g : Gain) (t : Fin P → ℝ)
    (x y : SiteRow (Fin p)) : Prop :=
  ∀ i, (r i).GoodTest m (t i) (r.pre m g t i.castSucc x) (r.pre m g t i.castSucc y)

variable {x y : SiteRow (Fin p)}

lemma Clear.smul (h : r.Clear m g t x y) {c : ℝ} (hc : c ≠ 0) :
    r.Clear m g t x (c • y) := by
  intro i
  rw [map_smul]
  simpa only [zero_smul, add_zero] using (h i).row hc 0

lemma Clear.append (h : r.Clear m g t x y)
    (h' : s.Clear m g u (r.total m g t x) (r.total m g t y)) :
    (r.append s).Clear m g (Fin.append t u) x y := by
  intro i
  cases i using Fin.addCases with
  | left i =>
    rw [append_left, Fin.append_left, ← left_castSucc, pre_left]
    exact h _
  | right i =>
    rw [append_right, Fin.append_right, ← right_castSucc, pre_right,
      mul_apply_eq_comp, mul_apply_eq_comp]
    exact h' _

variable [NeZero p]

def Tests (r : Route p P) (m : Mass (SplitIx p)) (g : Gain) (t : Fin P → ℝ)
    (B : RowEnd p) : Prop :=
  r.Clear m g t (B.col 0) (B.col 1)

lemma Tests.eventually {α : Type} {L : Filter α} {μ : α → Mass (SplitIx p)}
    {v : α → Fin P → ℝ} {C : α → RowEnd p}
    (h : r.Tests m g t B)
    (hm : m.Pos) (hg : g.Pos) (ht : Pos t)
    (hμ : Tendsto μ L (𝓝 m)) (hv : Tendsto v L (𝓝 t)) (hC : Tendsto C L (𝓝 B)) :
    ∀ᶠ a in L, r.Tests (μ a) g (v a) (C a) := by
  unfold Tests Clear
  refine eventually_all.mpr fun i => ?_
  have hc := (r.cd_pre (x := (m, t)) (n := 0) contDiffAt_fst contDiffAt_const contDiffAt_snd
    hm hg ht i.castSucc).continuousAt.tendsto.comp (hμ.prodMk_nhds hv)
  have hc' (j) := ((continuous_fst.clm_apply continuous_snd).tendsto _).comp
    (hc.prodMk_nhds (((continuous_col j).tendsto B).comp hC))
  exact (h i).eventually hm hμ ((tendsto_pi_nhds.mp hv) i) (hc' _) (hc' _)

open Generic (near)

attribute [local irreducible] Leg.S

lemma generic_clear (r : Route p P) (hp : 2 ≤ p) (hm : m.Pos) (hg : g.Pos) (ht : Pos t)
    {F : RowEnd p} (hf : F.IsInvertible) :
    ∀ᶠ C in near B, Strict (F (C.col 0)) →
      r.Clear m g t (F (C.col 0)) (F (C.col 1)) := by
  let W (C : RowEnd p) := Strict (F (C.col 0))
  suffices h : Generic.Test W (fun C => r.Clear m g t (F (C.col 0)) (F (C.col 1))) from
    Generic.near_residual h.global'
  unfold Clear
  refine Generic.Test.forall' fun i => ?_
  have hi := (r.isInvertible_pre hm hg ht i.castSucc).comp hf
  have ha := Generic.good (W := W) (r i) hm (ht i) hp hi.surjective
  simp only [ContinuousLinearMap.comp_apply] at ha
  refine ha ?_ ?_
  · intro C hc
    have h := r.bright_pre hm hg ht hc.nonneg hc.bright i.castSucc
    exact h
  · intro C hc
    have h := r.bright_S_pre hm hg ht hc.nonneg hc.bright i
    exact h

lemma generic_tests (r : Route p P) (hp : 2 ≤ p) (hm : m.Pos) (hg : g.Pos) (ht : Pos t) :
    ∀ᶠ C in near B, Strict (C.col 0) → r.Tests m g t C :=
  r.generic_clear hp hm hg ht symplectic_one.isInvertible

/-! ### Refinement for one letter -/

/-- Two-chunk alignment. -/
@[expose] public def Aligned (r : Route p P) (s : Route p Q) (m : Mass (SplitIx p)) (g : Gain)
    (rate : Fin p → ℝ) (B : RowEnd p) : Prop :=
  ∃ t u, r.Strong m g t ∧ s.Strong m g u ∧
    s.total m g u * r.total m g t = B.target rate (g.multiplier ^ (P+Q))

omit [NeZero p] in
lemma Aligned.neg (h : r.Aligned s m g rate B) (hb : B.Symplectic) :
    r.Aligned s m g rate (-B) := by
  unfold Aligned
  simp only [target_neg hb]
  exact h

def PrefixClean (r : Route p P) (s : Route p Q) (m : Mass (SplitIx p)) (g : Gain)
    (rate : Fin p → ℝ) (B : RowEnd p) : Prop :=
  ∃ t u, r.Strong m g t ∧ s.Strong m g u ∧
    s.total m g u * r.total m g t = B.target rate (g.multiplier ^ (P+Q)) ∧
    r.Tests m g t B

def Clean (r : Route p P) (m : Mass (SplitIx p)) (g : Gain)
    (rate : Fin p → ℝ) (B : RowEnd p) : Prop :=
  ∃ t, r.Strong m g t ∧
    r.total m g t = B.target rate (g.multiplier ^ P) ∧
    r.Tests m g t B

attribute [local irreducible] Route.total

lemma Aligned.prefix_clean (h : r.Aligned s m g rate B)
    (hp : 2 ≤ p) (hm : m.Pos) (hg : g.Pos) (hr : Rates rate)
    (hb : B.Symplectic) (hb' : Strict (B.col 0)) :
    ∀ᶠ C in near B, r.PrefixClean s m g rate C := by
  obtain ⟨t, u, ht, hu, e⟩ := h
  -- Fix the first chunk, solve with the second.
  let χ := g.multiplier ^ (P+Q)
  let X := r.total m g t
  have hi : X.IsInvertible := r.isInvertible_total hm hg ht.pos
  let A (C : RowEnd p) := C.target rate χ * X.inverse
  have ha : ContinuousAt A B := (continuousAt_target hb).clm_comp continuousAt_const
  have he : s.total m g u = A B := by
    change _ * X = B.target rate χ at e
    unfold A
    rw [← e, mul_assoc, self_inverse hi, mul_one]
  have hs := hu.realize hm hg he ha (Q := fun _ => True) (.of_forall fun _ => trivial)
  filter_upwards [hs.filter_mono Generic.near_le, Generic.near_symplectic,
      Generic.near_strict hb', r.generic_tests hp hm hg ht.pos]
    with C hs hc hc' htst
  have htarget : (C.target rate χ).Multiplies (g.multiplier ^ P * g.multiplier ^ Q) := by
    rw [← pow_add]
    exact multiplies_target hr hc
  obtain ⟨v, hv, ev, -⟩ := hs (htarget.right (r.multiplies_total hm ht.pos g)
    (pow_ne_zero _ hg.multiplier_pos.ne'))
  refine ⟨t, v, ht, hv, ?_, htst hc'⟩
  change s.total m g v * X = C.target rate χ
  rw [ev]
  unfold A
  rw [mul_assoc, inverse_self hi, mul_one]

lemma PrefixClean.clean (h : r.PrefixClean s m g rate B)
    (hp : 2 ≤ p) (hm : m.Pos) (hg : g.Pos) (hr : Rates rate)
    (hb : B.Symplectic) (hb' : Strict (B.col 0))
    (hvisit : ∀ j, r.Visits j) :
    ∀ᶠ C in near B, (r.append s).Clean m g rate C := by
  obtain ⟨t, u, ht, hu, e, hclean⟩ := h
  -- Fix the second chunk, solve with the first.
  let χ := g.multiplier ^ (P+Q)
  let Y := s.total m g u
  have hi : Y.IsInvertible := s.isInvertible_total hm hg hu.pos
  let A (C : RowEnd p) := Y.inverse * C.target rate χ
  have ha : ContinuousAt A B := continuousAt_const.clm_comp (continuousAt_target hb)
  have he : r.total m g t = A B := by
    change Y * _ = B.target rate χ at e
    unfold A
    rw [← e, inverse_self_mul hi]
  have hopen : ∀ᶠ q in 𝓝 (B, t), r.Tests m g q.2 q.1 :=
    hclean.eventually hm hg ht.pos tendsto_const_nhds continuousAt_snd continuousAt_fst
  have hs := ht.realize hm hg he ha hopen
  filter_upwards [hs.filter_mono Generic.near_le, Generic.near_symplectic,
      Generic.near_strict hb', s.generic_clear hp hm hg hu.pos hi.inverse]
    with C hs hc hc' htst
  have htarget : (C.target rate χ).Multiplies (g.multiplier ^ P * g.multiplier ^ Q) := by
    rw [← pow_add]
    exact multiplies_target hr hc
  obtain ⟨v, hv, ev, hclean⟩ := hs (htarget.left (s.multiplies_total hm hu.pos g)
    (pow_ne_zero _ hg.multiplier_pos.ne'))
  refine ⟨Fin.append v u, hv.append hm hg s hu.pos, ?_, ?_⟩
  · rw [total_append, ev]
    exact self_inverse_mul hi _
  -- The columns arriving at the second chunk are obtained from the
  -- target basis by fixed pullback and individual positive scaling.
  · have ecol (i) : r.total m g v (C.col i) = rate i • Y.inverse (C.col i) := by
      rw [ev]
      unfold A
      rw [mul_apply_eq_comp, target_col hc.isInvertible, map_smul]
    have e0 : r.total m g v (C.col 0) = Y.inverse (C.col 0) := by
      rw [ecol, hr.leading, one_smul]
    have hx : Strict (Y.inverse (C.col 0)) := by
      rw [← e0]
      unfold total
      exact r.strict_last hm hg hv.pos hvisit hc'.nonneg hc'.bright
    apply Clear.append hclean
    rw [e0, ecol]
    exact (htst hx).smul (hr.pos _).ne'

lemma Clean.eventually (h : r.Clean m g rate B)
    (hm : m.Pos) (hg : g.Pos) (hr : Rates rate) (hb : B.Symplectic) :
    ∀ᶠ C in 𝓝 B, C.Symplectic → r.Clean m g rate C := by
  obtain ⟨t, ht, he, hclean⟩ := h
  have hopen : ∀ᶠ q in 𝓝 (B, t), r.Tests m g q.2 q.1 :=
    hclean.eventually hm hg ht.pos tendsto_const_nhds continuousAt_snd continuousAt_fst
  have ha : ContinuousAt (fun C : RowEnd p => C.target rate (g.multiplier ^ P)) B :=
    continuousAt_target hb
  have hs := ht.realize (A := fun C => C.target rate (g.multiplier ^ P)) hm hg he ha hopen
  exact hs.mono fun _ hs hc => hs (multiplies_target hr hc)

end Route

/-! ### Finitely many letters -/

private lemma pick {B : RowEnd p} {A : Type} [Finite A] [NeZero p]
    {R : RowEnd p → A → Prop} (hb : B.Symplectic) (hb' : Strict (B.col 0))
    (h : ∀ a, ∀ᶠ C in Generic.near B, R C a) :
    ∃ C : RowEnd p, C.Symplectic ∧ Strict (C.col 0) ∧ ∀ a, R C a := by
  have := Generic.near_neBot hb
  exact (Generic.near_symplectic.and
    ((Generic.near_strict hb').and (eventually_all.mpr h))).exists

namespace Route

lemma Aligned.orientation [NeZero p] (h : r.Aligned s m g rate B)
    (hm : m.Pos) (hg : g.Pos) (hb : B.Symplectic) (hr : Rates rate)
    (hvisit : ∀ j, r.Visits j)
    (hgap : ∀ i, g.multiplier ^ (P+Q) < rate i ^ 2) :
    Strict (B.col 0) ∨ Strict (-(B.col 0)) := by
  obtain ⟨t, u, ht, hu, e⟩ := h
  have hd : Dominant ((r.append s).total m g (Fin.append t u)) B rate
      (g.multiplier ^ (P+Q)) := by
    rw [total_append]
    exact ⟨hr, hb.isInvertible, e, pow_pos hg.multiplier_pos _, hgap⟩
  exact ((r.append s).strict_projection hm hg (ht.pos.append hu.pos)
    (fun j => (hvisit j).left _) hd).orientation

variable [NeZero p] {A : Type} [Fintype A] {gain : A → Gain}

lemma halfModes_clean
    (hm : m.Pos) (hr : Rates rate) (hg : ∀ a, (gain a).Pos)
    (nr : NCConst rate) (ng : ∀ a, NCConst (gain a))
    (hgap : ∀ a i, (gain a).multiplier ^ P < rate i ^ 2)
    (hround : r.Round) (hvisit : ∀ j, r.Visits j)
    (hb : B.Symplectic) (h : ∀ a, r.Clean m (gain a) rate B) :
    ∃ M : HalfModes p P A,
      M.gain = gain ∧ M.rate = rate ∧ M.route = r ∧ M.Regular m := by
  -- Make basis NC.
  obtain ⟨C, ⟨hc, ncC⟩, hc'⟩ :=
    ((mem_closure_iff_frequently.mp hb.mem_closure_nc).and_eventually
      (eventually_all.mpr fun a => (h a).eventually hm (hg a) hr hb)).exists
  -- Make durations NC in masses.
  have hs (a) :
      ∃ v, NCAt v m ∧ ∀ᶠ μ in 𝓝 m, r.Strong μ (gain a) (v μ) ∧
        r.total μ (gain a) (v μ) = C.target rate ((gain a).multiplier ^ P) ∧
        r.Tests μ (gain a) (v μ) C := by
    obtain ⟨t, ht, he, hclean⟩ := hc' a hc
    exact ht.realize_nc hm (hg a) (ng a) (nc_target P (ng a) nr ncC) he
      (hclean.eventually hm (hg a) ht.pos continuousAt_fst continuousAt_snd tendsto_const_nhds)
  choose v hn hv using hs
  let M : HalfModes p P A := ⟨gain, r, fun μ a => v a μ, C, rate⟩
  refine ⟨M, rfl, rfl, rfl, ?_, ncC, nr, ng, hn⟩
  filter_upwards [eventually_all.mpr hv, Mass.isOpen_pos.mem_nhds hm] with μ hv hμ
  refine
    { round := hround
      visits := hvisit
      base_symplectic := hc
      gain_pos := hg
      duration_pos := fun a => (hv a).1.pos
      rate_zero := hr.leading
      rate_pos := hr.pos
      rate_anti := hr.anti
      gap := hgap
      return_eq := fun a => ?_
      tests := fun a => (hv a).2.2
      controllable := fun a => r.controllable hμ (hg a) (hv a).1.pos (hv a).1.full }
  simp only [HalfModes.cycle, pow_one]
  exact (hv a).2.1

/-- It suffices to achieve exact alignment at the given masses, on
two submersive chunks; no clearance or computability required of
their durations and basis. -/
public lemma halfModes_of_aligned [Nonempty A] (hp : 2 ≤ p)
    (hm : m.Pos) (hr : Rates rate) (hg : ∀ a, (gain a).Pos)
    (nr : NCConst rate) (ng : ∀ a, NCConst (gain a))
    (hgap : ∀ a i, (gain a).multiplier ^ (P+Q) < rate i ^ 2)
    (h₁ : r.Round) (h₂ : s.Round) (hvisit : ∀ j, r.Visits j)
    (hb : B.Symplectic) (h : ∀ a, r.Aligned s m (gain a) rate B) :
    ∃ M : HalfModes p (P+Q) A,
      M.gain = gain ∧ M.rate = rate ∧ M.route = r.append s ∧ M.Regular m := by
  obtain ⟨B₀, hb, hb', h⟩ : ∃ C : RowEnd p, C.Symplectic ∧ Strict (C.col 0) ∧
      ∀ a, r.Aligned s m (gain a) rate C := by
    let a := Classical.ofNonempty (α := A)
    rcases (h a).orientation hm (hg a) hb hr hvisit (hgap a) with hs | hs
    · exact ⟨B, hb, hs, h⟩
    · exact ⟨-B, hb.neg, hs, fun a => (h a).neg hb⟩
  obtain ⟨B₁, hb, hb', h⟩ := pick (R := fun C a => r.PrefixClean s m (gain a) rate C)
    hb hb' (fun a => (h a).prefix_clean hp hm (hg a) hr hb hb')
  obtain ⟨B₂, hb, -, h⟩ := pick (R := fun C a => (r.append s).Clean m (gain a) rate C)
    hb hb' (fun a => (h a).clean hp hm (hg a) hr hb hb' hvisit)
  exact halfModes_clean hm hr hg nr ng hgap (h₁.append h₂)
    (fun j => (hvisit j).left _) hb h

end Route
end OAI.MathematicalPhysics.NewtonianGravity.One
