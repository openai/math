module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Stream.Covered
import OAI.NumberTheory.Langlands.Paid.Shortfall
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Basic

/-! # Continuity up to singular tests -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open Filter Topology
open scoped Matrix.Norms.Elementwise

variable {I : Type*} {U : UFrame I}
  {L : I → Type*} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  {M : Type*} [CompleteLattice M] [Ranked M]
  {s : I → ℝ} {q : RankLimit U L s M}
  {ι : Type} [Fintype ι] {X Y : Test ι}

namespace Stream

variable (S : Stream q ι) [∀ i, CutOK (L i)] [U.CI] [CutOK M]

private theorem lift_charges (J : CutTilt M) (hj : J.Uses S.rest.reg) (Y : Test ι) :
    ∃ K : CutTilt (∀ i, L i), K.refMap q = J ∧
      (∀ᶠ i in U.f, (atCharge K i).Uses (S.c i).reg) ∧
      Tendsto (fun i => s i * (atCharge K i).receipt ((S.c i).d Y))
        U.f (𝓝 (J.receipt (S.rest.d Y))) := by
  induction J with
  | nil => exact ⟨[],rfl, by simp [atCharge], by simp [atCharge,CutTilt.receipt]⟩
  | cons r J ih =>
    obtain ⟨r,x⟩ := r
    rw [CutTilt.uses_cons] at hj
    obtain ⟨a,e,h⟩ := S.recover (y := x) hj.1
    subst x
    obtain ⟨K,k,u,v⟩ := ih hj.2
    refine ⟨(r,a)::K, by simp [k], ?_, ?_⟩
    · filter_upwards [h.regular,u] with i g ui
      simpa [atCharge,g] using ui
    · simp only [CutTilt.receipt,List.map_cons,List.sum_cons]
      refine (((h.tendsto Y).const_mul _).add v).congr ?_
      intro i
      simp [atCharge,CutTilt.receipt]
      ring

omit [U.CI] [CutOK M] in
private theorem bound_charges (hx : X ∈ tests ι) (J : CutTilt (∀ i, L i)) :
    ∃ C, ∀ᶠ i in U.f,
      s i * billRaw (S.c i).reg ((S.c i).d X + (atCharge J i).bonus) ≤ C := by
  obtain ⟨C,c⟩ := S.high_bill hx
  obtain ⟨R,r⟩ := (q.tendsto_rk ⊤).isBoundedUnder_le
  let N := J.weightSum
  refine ⟨2*N*((C+R)/2+N*R) + 2*C, ?_⟩
  filter_upwards [c,r] with i ci ri
  change s i * rk (⊤ : L i) ≤ R at ri
  apply le_trans (mul_le_mul_of_nonneg_left
    (((S.ax i).paid hx).tilt_bound (atCharge J i)) (S.scale i).le)
  rw [atCharge, CutTilt.weightSum_refMap]
  have hn := J.weightSum_nonneg
  unfold N
  linarith [mul_le_mul_of_nonneg_left ci hn, mul_le_mul_of_nonneg_left ri hn,
    mul_le_mul_of_nonneg_left ri (sq_nonneg J.weightSum)]

private theorem local_price {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {κ e} {c : Chart L ι} (h : AX c κ e)
    (hx : X ∈ tests ι) (hy : Y ∈ tests ι) (J : CutTilt L) (hj : J.Uses c.reg)
    {r : ℝ} (hr : r ∈ Set.Ioc (0:ℝ) 1) {x} (g : c.reg x) (t) :
    (1-r^2)*(c.d X x + J.bonus x - t*rk x) ≤
      price c (X + r^2 • Y) J t +
        r*(rk (⊤ : L) + (billRaw c.reg (c.d (X+Y) + J.bonus) -
          2*(e X Y + J.receipt (c.d Y))) / 2) := by
  have hz := (tests_cone ι).add hx hy
  have hm := (tests_cone ι).add hx ((tests_cone ι).smul (sq_nonneg r) hy)
  apply le_trans (mul_le_mul_of_nonneg_left (((c.raw hx).tilt J).net_le g t)
    (by nlinarith [hr.1,hr.2]))
  apply ((h.paid hx).tilt J).shortfall ((h.paid hz).tilt J) ((h.paid hm).tilt J) hr
  · intro x
    simp [Chart.d_add,Chart.d_smul]
    ring
  · linarith only [h.axial hx hy hj (sq_pos_of_pos hr.1)]

theorem covered (hx : X ∈ tests ι) : S.Covered X := by
  intro J hj t a z hz
  obtain ⟨Y,hy⟩ := (tests_cone ι).thick
  have ym := interior_subset hy
  obtain ⟨K,k,u,v⟩ := S.lift_charges J hj Y
  subst J
  obtain ⟨C,c⟩ := S.bound_charges ((tests_cone ι).add hx ym) K
  obtain ⟨E,hE⟩ := S.low X hx Y ym
  obtain ⟨B,b⟩ := S.rest.bounded _ ym
  let J := K.refMap q
  let D := rk (q ⊤) + (C - 2*(E + J.receipt (S.rest.d Y)))/2
  let w := z + J.bonus (q a) - t*rk (q a)
  let p := price S.rest X J t
  change w ≤ p
  have key (r : ℝ) (hr : r ∈ Set.Ioc (0:ℝ) 1) : (1-r^2)*w ≤ p + r^2*B + r*D := by
    have hm := (tests_cone ι).add_int hx ((tests_cone ι).smul_int (sq_pos_of_pos hr.1) hy)
    have hu : price S.rest (X+r^2 • Y) J t ≤ p + r^2*B := by
      apply ((S.rest.raw (interior_subset hm)).tilt J).profit_le
      intro x g
      have h : S.rest.d X x + J.bonus x - t*rk x ≤ p := ((S.rest.raw hx).tilt J).net_le g t
      have v : S.rest.d Y x ≤ B := b x g
      simp [Chart.d_add,Chart.d_smul]
      linarith only [h,mul_le_mul_of_nonneg_left v (sq_nonneg r)]
    apply le_trans _ (add_le_add hu le_rfl)
    have pl := S.covered_price (S.covered_int hm) (interior_subset hm) K hj t
    have wl := ((S.hit hz).add (tendsto_bonus q a K)).sub ((q.tendsto_rk a).const_mul t)
    have dl := (q.tendsto_rk ⊤).add ((((v.const_add E).const_mul 2).const_sub C).div_const 2)
    apply le_of_tendsto_of_tendsto (wl.const_mul (1-r^2)) (pl.add (dl.const_mul r))
    have ga := S.regularly (show S.val X a ≠ ⊥ by rw [hz]; simp)
    filter_upwards [ga,u,c,hE] with i gi ui ci ei
    simp only [atCut,Pi.top_apply]
    linarith only [mul_le_mul_of_nonneg_left
      (local_price (S.ax i) hx ym _ ui hr gi t) (S.scale i).le,
      mul_le_mul_of_nonneg_left ci hr.1.le,mul_le_mul_of_nonneg_left ei hr.1.le]
  have id : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa using le_of_tendsto_of_tendsto (((id.pow 2).const_sub 1).mul_const w)
    ((((id.pow 2).mul_const B).const_add p).add (id.mul_const D))
    (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) (fun r => key r))

end Stream
end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
