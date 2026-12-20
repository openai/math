module

public import OAI.NumberTheory.BSD.C13.Conserve.Differential
public import OAI.NumberTheory.BSD.C13.Light.Lamp
public import OAI.NumberTheory.BSD.C06.Poly.TestAPI
import OAI.NumberTheory.BSD.C13.Frame.Good
import OAI.NumberTheory.BSD.C12.Test.Pos
import OAI.NumberTheory.BSD.AG.Widths.Row
import OAI.NumberTheory.BSD.C06.Poly.Calc

@[expose] public section
noncomputable section
set_option maxSynthPendingDepth 2

namespace OAI.NumberTheory.BSD.C13.Conserve

open EP Filter Topology
open scoped Quaternion RealInnerProductSpace

variable {J : Scope} {ι : ℕ → Type} [∀ n, Fintype (ι n)]

/-- The identities we ask of the leading energy `p` in each probe scope,
expressed using the ambient degree `d`, the lamp, the mask representatives,
and the corresponding masked packet rank polynomials.
-/
structure Shape (M U : Scope) (T : Width) (l : Lamp) (s : (n : ℕ) → ι n → ℍ)
    (p d : Poly) (R : (n : ℕ) → ι n → Poly) : Prop where
  bounds : Bounds M U T p d
  energy : ∀ ⦃A C⦄, Marker M T A → GoodWidthIn U C →
    Tendsto (fun n => ∑ i, R n i A * l.g (s n i) C) atTop (𝓝 ((D C • p) A))
  shift : ∀ ⦃A B C⦄, Marker M T A → Off M U B → GoodWidthIn U C →
    p (A + B + C) = ((D B)^2 • p) A / 2 + (D C • p) A

/-- Consistent families on adjoining any probes of color E. -/
structure Study (S : BSD.Split J) (T : Width) (l : Lamp) (s : (n : ℕ) → ι n → ℍ)
    (p d : Family) (R : (n : ℕ) → ι n → Family) : Prop where
  scope : l.scope = S.u
  packet : ∃ τ, IsXP τ {.E} J J p
  deg : ∃ τ, IsXP τ {.E} J J d
  rank (n : ℕ) (i : ι n) : ∃ τ, IsXP τ {.E} J J (R n i)
  shape : ∀ ⦃F⦄, OK {.E} J F →
    Shape (S.m ∪ axes F) S.u T l s (p F) (d F) (fun n i => R n i F)

variable {S : BSD.Split J} {T A : Width} {l : Lamp} {s : (n : ℕ) → ι n → ℍ}
variable {p d : Family} {R : (n : ℕ) → ι n → Family} {F : Finset Test}

namespace Study

variable (h : Study S T l s p d R)
include h

lemma base : Shape S.m S.u T l s (p ∅) (d ∅) (fun n i => R n i ∅) := by
  simpa using h.shape .empty

lemma lam : GoodRowIn S.u .E l.lam.row :=
  S.good_axis_u (h.scope ▸ l.lam_mem)

lemma ref_mark {m : Axis} (hm : m ∈ l.refs) : GoodRowIn S.u .E m.row :=
  S.good_axis_u (h.scope ▸ l.refs_sub hm)

lemma energy_conv (hF : OK {.E} J F)
    {C : Width} (hC : GoodWidthIn S.u C) (f : ℍ → ℝ)
    (hf : ∀ q, l.g q C = f q) :
    Conv (Marker (S.m ∪ axes F) T) (fun n => ∑ i, f (s n i) • R n i F) (D C • p F) := by
  intro A hA
  simp only [Poly.sum_apply, Poly.smul_apply]
  simpa only [hf, mul_comm _ (f _)] using (h.shape hF).energy hA hC

/-- The reference cross energy. -/
lemma ref_energy (hF : OK {.E} J F) {m : Axis} (hm : m ∈ l.refs) {b} (hb : l.mark m = b) :
    Conv (Marker (S.m ∪ axes F) T)
      (fun n => ∑ i, (-2 * ⟪qb b, s n i⟫) • R n i F)
      (e m.row l.lam.row • p F) := by
  rw [e, ← map_neg]
  refine h.energy_conv hF ((h.ref_mark hm).crossW h.lam).neg
    (fun q => -2 * ⟪qb b, q⟫) (fun q => ?_)
  rw [map_neg, Lamp.g_crossW_row, l.vec_ref _ hm, l.vec_lam, hb, neg_mul]

/-- Diagonal Hessian. -/
lemma diag_limit {k : Axis} (hA : Marker S.m T A)
    (hk : GoodRowIn S.u .E k.row) {v : MarkRow} (hv : GoodRowIn S.m .E v)
    (f : ℍ → ℝ) (hf : ∀ q, l.g q (FMat.outer k.row) = f q) :
    Tendsto (fun n => ∑ i, f (s n i) * (u v • R n i ∅) A) atTop
      (𝓝 (-((e v k.row)^2 • p ∅) A / 2)) := by
  have g := h.energy_conv .empty hk.outer f hf
  rw [axes_empty, Finset.union_empty] at g
  have lim := g.u_step (marker_steps hv) A hA
  have lim' : Tendsto (fun n => ∑ i, f (s n i) * (u v • R n i ∅) A) atTop
      (𝓝 (((u v * u k.row) • p ∅) A)) := by
    simpa only [Finset.smul_sum, smul_comm (u v) (f _), Poly.sum_apply, Poly.smul_apply,
      ← mul_smul (u v)] using! lim
  rw [e_sq hv.1.toRealRow hk.1.toRealRow, neg_mul, two_mul, neg_smul, add_smul,
    Poly.neg_apply, Poly.add_apply, neg_neg, add_self_div_two]
  exact lim'

end Study

/-- Mixed part of shifting y,z by unrestricted labels. -/
def turns (y z lam mu : Axis) (a c : ℚ) : Width :=
  a • (-crossW y.row lam.row) + c • (-crossW z.row mu.row)

/-- Pure unrestricted part. -/
def moves (lam mu : Axis) (a c : ℚ) : Width :=
  a • FMat.outer lam.row + c • FMat.outer mu.row

private lemma binomial (E F : Op) (a c : ℝ) (q : Poly) (W : Width) :
    ((a • E + c • F)^2 • q) W / 2 =
      -(a^2 * (-(E^2 • q) W / 2)) - c^2 * (-(F^2 • q) W / 2)
      + a*c*(((F*E) • q) W) := by
  rw [pow_two, add_mul, mul_add, mul_add]
  simp only [pow_two, smul_mul_assoc, mul_smul_comm, add_smul, smul_assoc,
    Poly.add_apply, Poly.smul_apply, mul_comm E F]
  ring

lemma d_turns (y z lam mu : Axis) (a c : ℚ) :
    D (turns y z lam mu a c) =
      (a : ℝ) • e y.row lam.row + (c : ℝ) • e z.row mu.row := by
  unfold turns e
  rw [← Rat.cast_smul_eq_qsmul ℝ, ← Rat.cast_smul_eq_qsmul ℝ,
    map_add, map_smul, map_smul, map_neg, map_neg]

lemma off_turns {y z lam mu : Axis} (hy : y ∈ S.m) (hz : z ∈ S.m)
    (hl : GoodRowIn S.u .E lam.row) (hm : GoodRowIn S.u .E mu.row) (a c : ℚ) :
    Off S.m S.u (turns y z lam mu a c) :=
  have d : AllDiv (S.m ∪ S.u) := S.union.symm ▸ S.allDiv
  ((Off.crossW S.disjoint (S.good_axis_m hy) hl).neg.smul d a).add
    ((Off.crossW S.disjoint (S.good_axis_m hz) hm).neg.smul d c)

lemma good_moves {lam mu : Axis} (hl : GoodRowIn S.u .E lam.row)
    (hm : GoodRowIn S.u .E mu.row) (a c : ℚ) :
    GoodWidthIn S.u (moves lam mu a c) :=
  (hl.smul_outer a).add (hm.smul_outer c)

variable {y z mu : Axis}

/-- Combine diagonal and off-diagonal limits for a pair of marker axes. -/
private lemma combine (h : Study S T l s p d R) (a c : ℚ) (hA : Marker S.m T A)
    (hy : y ∈ S.m) (hz : z ∈ S.m) (hm : mu ∈ l.refs)
    (X : (n : ℕ) → ι n → ℝ)
    (hx : Tendsto (fun n => ∑ i, X n i) atTop
      (𝓝 (((e z.row mu.row * e y.row l.lam.row) • p ∅) A)))
    (hr : ∀ n i, R n i ∅ A =
      a * (u y.row • R n i ∅) A + c * (u z.row • R n i ∅) A) :
    Tendsto (fun n => (a:ℝ)*c * ∑ i,
        ((u y.row • R n i ∅) A + ‖s n i‖^2 * (u z.row • R n i ∅) A + X n i))
      atTop (𝓝 (p ∅ (A + turns y z l.lam mu a c + moves l.lam mu a c))) := by
  have hB := off_turns hy hz h.lam (h.ref_mark hm) a c
  have hC := good_moves h.lam (h.ref_mark hm) a c
  have L := h.diag_limit hA h.lam (S.good_axis_m hy) _ l.g_outer_lam
  have M := h.diag_limit hA (h.ref_mark hm) (S.good_axis_m hz)
    (fun _ => 1) (fun q => l.g_outer_ref q hm)
  have C := h.base.energy hA hC
  rw [h.base.shift hA hB hC, d_turns, binomial]
  refine ((((L.const_mul _).neg.sub (M.const_mul _)).add (hx.const_mul _)).add C).congr
    (fun n => ?_)
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hr n i, moves, ← Rat.cast_smul_eq_qsmul ℝ, ← Rat.cast_smul_eq_qsmul ℝ,
    map_add, map_smul, map_smul, Lamp.g_outer_lam, l.g_outer_ref _ hm, smul_eq_mul, smul_eq_mul]
  ring

private lemma contract_limits {g : (n : ℕ) → ι n → ℍ} (L : Fin 4 → ℝ)
    (h : ∀ b, Tendsto (fun n => ∑ i, (-2 * ⟪qb b, s n i⟫) * (-2 * ⟪qb b, g n i⟫))
      atTop (𝓝 (L b))) :
    Tendsto (fun n => ∑ i, -2 * ⟪s n i, g n i⟫) atTop
      (𝓝 (-1 / 2 * ∑ b, L b)) := by
  refine ((tendsto_finsetSum Finset.univ (fun b _ => h b)).const_mul _).congr (fun n => ?_)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← qb.sum_inner_mul_inner (s n i), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [real_inner_comm (s n i)]
  ring

variable {b : Fin 4} {t r : Test} {τ : Family}

private abbrev Tuned (J : Scope) (b : Fin 4) (t : Test) :=
  t.Is {.E} J .E .E (qb b)

private lemma tuned_pair (J : Scope) (b : Fin 4) :
    ∃ r t, Tuned J b r ∧ Tuned J b t ∧ Disjoint r.scope t.scope := by
  have h : Color.E ∈ ({.E} : Set Color) := rfl
  obtain ⟨r, hr⟩ := fresh_qb h h J b
  obtain ⟨t, ht⟩ := fresh_qb h h (J ∪ r.scope) b
  exact ⟨r, t, hr, ht.weaken Finset.subset_union_left,
    ht.ok.disj_test.mono_left Finset.subset_union_right⟩

private lemma probe (xp : IsXP τ {.E} J J p) (ht : Tuned J b t) :
    Probed J t (p ∅) (p {t}) := by
  have hs := xp.split_singleton ht.ok
  have single := xp.qt.single t
  have hn := t.diag_in 1 1
  refine ⟨⟨ht.ok.disj_test, ht.src, ht.dst⟩, ?_, ?_, ?_⟩
  · intro L W hL hW
    rw [node, hs.op_left hL hW hn, single.diag, one_add_one_eq_two]
  · intro L W hL hW
    rw [node, hs.ops hL (.u t.good_a.2) hW hn, single.u_a, mul_one]
  · intro L W hL hW
    rw [node, hs.ops hL (.u t.good_b.2) hW hn, single.u_b, mul_one]

private lemma probe2 (xp : IsXP τ {.E} J J p)
    (hr : Tuned J b r) (ht : Tuned J b t) (dj : Disjoint r.scope t.scope) :
    Probed (J ∪ r.scope) t (p {r}) (p {r,t}) := by
  have ht' : Tuned (J ∪ r.scope) b t :=
    { ht with ok := ok_block_union.mpr ⟨ht.ok, by simpa only [axes_singleton]⟩ }
  exact probe (xp.insert hr.ok) ht'

variable [TestAPI]

private lemma reading (xp : IsXP τ {.E} J J p) (ht : Tuned J b t) (hA : A.In J)
    (hy : GoodRowIn J .E y.row) (hz : GoodRowIn J .E z.row) :
    (t.op z.row y.row • p {t}) A = -2 * ⟪qb b, (H J p A).entry y z⟫ := by
  rw [← xp.H_spec_is ht hz.toRealRowIn hy.toRealRowIn hA,
    Axis.toQ_row, Axis.toQ_row, QPair.entry, Quaternion.inner_def, QPair.herm]

private lemma diag (xp : IsXP τ {.E} J J p) (hy : GoodRowIn J .E y.row) (W : Width) :
    (H J p W).diag y.qrow = (u y.row • p ∅) W := by
  rw [← Axis.toQ_row, xp.H_diag hy.toRealRowIn]

def Aligned (g : QPair) (mu m : Axis) (b : Fin 4) : Prop :=
  ∃ r : ℝ, g.entry m mu = r • qb b ∧ g.entry m m = r ∧ g.entry mu mu = r

def Anchor (l : Lamp) (g : QPair) (mu : Axis) : Prop :=
  ∀ b, ∃ m ∈ l.refs, l.mark m = b ∧ Aligned g mu m b

private lemma defect (xp : IsXP τ {.E} J J d) (ht : Tuned J b t) (hA : A.In J)
    {m : Axis} (hx : GoodRowIn J .E mu.row) (hy : GoodRowIn J .E m.row)
    (cal : Aligned (H J d A) mu m b) :
    ((diff t mu.row m.row)^2 • d {t}) (A + node t) = 0 := by
  obtain ⟨c, hm, h₂, h₁⟩ := cal
  rw [(probe xp ht).sq hA hx hy, reading xp ht hA hy hx, hm, real_inner_smul_right,
    real_inner_self_eq_norm_sq, qb.norm_eq_one,
    ← diag xp hx, ← diag xp hy, QPair.diag, QPair.diag,
    ← QPair.entry, ← QPair.entry, h₁, h₂, Quaternion.re_coe]
  ring

namespace Study

variable (h : Study S T l s p d R)
  (hA : Marker S.m T A) (hy : y ∈ S.m) (hz : z ∈ S.m) (hm : mu ∈ l.refs)
  (cal : Anchor l (H J d A) mu)
include h hA hy hz hm cal

/-- Lift reference energy convergence using the radical comparison
(`via_pair`), then differentiate for the prior probe paired
against marker axes. Left side expresses the two readings on
rank polynomials; right side ready for contraction. -/
private lemma oriented (hr : Tuned J b r) (ht : Tuned J b t)
    (dj : Disjoint r.scope t.scope) :
    Tendsto (fun n => ∑ i, (-2 * ⟪qb b, s n i⟫) *
        (-2 * ⟪qb b, (H J (R n i) A).entry y z⟫))
      atTop (𝓝 (((r.op z.row y.row * t.op mu.row l.lam.row) • p {r,t}) A)) := by
  obtain ⟨_, hp⟩ := h.packet
  obtain ⟨_, hd⟩ := h.deg
  obtain ⟨v, hv, he, aligned⟩ := cal b
  have hz' := S.good_axis_m hz
  have hy' := S.good_axis_m hy
  have hx := h.ref_mark hm
  have hv' := h.ref_mark hv
  have a := hA.good.2.mono S.m_sub
  have probe₁ : Probed (S.m ∪ S.u ∪ r.scope) t (p {r}) (p {r,t}) := by
    rw [S.union]
    exact probe2 hp hr ht dj
  have probe₂ : Probed (S.m ∪ S.u ∪ t.scope) r (d {t}) (d {r,t}) := by
    rw [S.union, Finset.pair_comm]
    exact probe2 hd ht hr dj.symm
  have bound := (h.shape (hr.ok.pair ht.ok dj)).bounds
  rw [axes_insert, axes_singleton] at bound
  have lim := h.ref_energy hr.ok hv he
  rw [axes_singleton] at lim
  refine (via_pair probe₁ probe₂ hA (S.union.symm ▸ S.allDiv) S.disjoint
    hx hv' h.lam hz' hy' bound
    (defect hd ht a (hx.mono S.u_sub) (hv'.mono S.u_sub) aligned) lim).congr (fun n => ?_)
  rw [Finset.smul_sum, Poly.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  obtain ⟨_, xp⟩ := h.rank n i
  rw [smul_comm, Poly.smul_apply, reading xp hr a (hy'.mono S.m_sub) (hz'.mono S.m_sub)]

/-- Mixed Hessian via rank-four contraction. -/
lemma cross :
    Tendsto (fun n => ∑ i, -2 * ⟪s n i, (H J (R n i) A).entry y z⟫)
      atTop (𝓝 (((e z.row mu.row * e y.row l.lam.row) • p ∅) A)) := by
  choose r t hr ht dj using tuned_pair J
  obtain ⟨_, xp⟩ := h.packet
  rw [xp.contraction
    ((S.good_axis_m hz).mono S.m_sub).toRealRowIn
    ((h.ref_mark hm).mono S.u_sub).toRealRowIn
    ((S.good_axis_m hy).mono S.m_sub).toRealRowIn
    (h.lam.mono S.u_sub).toRealRowIn
    (hA.good.2.mono S.m_sub) hr ht dj]
  exact contract_limits _ (fun b => h.oriented hA hy hz hm cal (hr b) (ht b) (dj b))

/-- Leading coefficient center cancellation. -/
theorem cancel (a c : ℚ)
    (hr : ∀ n i, R n i ∅ A =
      a * (u y.row • R n i ∅) A + c * (u z.row • R n i ∅) A)
    (res : Tendsto (fun n => ∑ i, (H J (R n i) A).diag (y.qrow - s n i • z.qrow))
      atTop (𝓝 0)) :
    p ∅ (A + turns y z l.lam mu a c + moves l.lam mu a c) = 0 := by
  have k := combine h a c hA hy hz hm _ (h.cross hA hy hz hm cal) hr
  refine tendsto_nhds_unique k ?_
  rw [← mul_zero ((a:ℝ) * c)]
  refine (res.const_mul _).congr fun n => congrArg (_ * ·) (Finset.sum_congr rfl ?_)
  intro i _
  obtain ⟨_, xp⟩ := h.rank n i
  rw [QPair.diag_sub, QPair.diag_smul,
    diag xp ((S.good_axis_m hy).mono S.m_sub), diag xp ((S.good_axis_m hz).mono S.m_sub),
    QPair.smul_right, real_inner_comm, Quaternion.inner_def, QPair.entry,
    neg_mul, sub_eq_add_neg]

end Study

end OAI.NumberTheory.BSD.C13.Conserve
