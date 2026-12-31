module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Portable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralFunctor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Hub.Packed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TilePrice

/-!
# Approximate payments

Here we define a notion of approximate payment additive across slabs, to
work on arbitrarily fine slabs. We also show how exact payments are obtained
from these by portability.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open Arith Filter
open scoped Topology

namespace Tile

theorem Advances.seq {C G : Ac} [Tensor C] [Tensor G]
    [Abel G] [Measured G] [TensorMeasured G]
    {F : TFun C G} {I : C → Type} {r : Plan I}
    {H K L : G} {s : Sheet F I H}
    {f : ∀ {A}, Cut F H A → Cut F K A}
    {g : ∀ {A}, Cut F K A → Cut F L A}
    (hf : Advances F r s f)
    (hg : Advances F r (fun i => f (s i)) g) :
    Advances F r s (fun p => g (f p)) where
  toRegular := hf.toRegular.seq hg.toRegular
  good := hg.good
  fits hp := hg.fits (hf.fits hp)

end Tile

namespace Hub

variable {O : Arith} {I : O.B → Type} {h : Hub O} {P : h.R.Bundle}

@[expose] section

/-- Approximate payment. Ranks, deviations, amounts are scaled by `r`.
We primarily work at scale 1, and normalize at the last step (to get
a spectator of rank 1). -/
structure Drawing (c : h.Account P) (x : Run I) (f : Tile.Sheet h.F I P.gen)
    (s : Slab) (ε r : ℝ) where
  Q : h.R.Bundle
  mass : Q.rank = h.mass P s * r
  dev : Q.dAbs 0 ≤ ε * r
  pay {A : O.B} : h.Cut P.gen A → h.Cut Q.gen A
  adv : Tile.Advances h.F x.plan f pay
  reach : Reach x h (fun i => pay (f i))
  rank {A : O.B} (p : h.Cut P.gen A) :
    rk (pay p) = h.cells P s p * r
  bound {A : O.B} (p : h.Cut P.gen A) (hp : h.Rat P p) :
    ↑((s.diff (c.reserve p) - ε * Bundle.rank A) * r) ≤ h.d Q (pay p)

abbrev Draw (c : h.Account P) (x : Run I) (f : Tile.Sheet h.F I P.gen)
    (s : Slab) (ε : ℝ) :=
  Nonempty (Drawing c x f s ε 1)

end

variable {c : h.Account P} {x : Run I} {f : Tile.Sheet h.F I P.gen}
  {s t : Slab} {ε η r : ℝ}

theorem Draw.mono (hs : Draw c x f s ε) (hle : ε ≤ η) : Draw c x f s η := by
  obtain ⟨D⟩ := hs
  exact ⟨{ D with
    dev := D.dev.trans (by simpa)
    bound {A} p hp := by
      apply le_trans _ (D.bound p hp)
      rw [EReal.coe_le_coe_iff, mul_one, mul_one]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right hle (O.rank_nonneg _)) _
  }⟩

theorem Draw.concat (hs : Draw c x f s ε) (ht : Draw c x f t η)
    (e : s.b = t.a) : Draw c x f (s.concat t e) (ε + η) := by
  obtain ⟨D⟩ := hs
  obtain ⟨E⟩ := ht
  exact ⟨{
    Q := D.Q.bip E.Q
    mass := (show (D.Q.bip E.Q).rank = D.Q.rank + E.Q.rank from h.R.rank_bip ..).trans
      (by rw [D.mass, E.mass]; unfold mass; rw [Slab.diff_concat, add_mul])
    dev := by rw [Bundle.dAbs_bip, add_mul]; exact add_le_add D.dev E.dev
    pay p := Tile.merge h.F (D.pay p) (E.pay p)
    adv := D.adv.merge E.adv
    reach := D.reach.merge E.reach
    rank p := by rw [Tile.rk_merge, D.rank, E.rank]; unfold cells; rw [Slab.diff_concat, add_mul]
    bound p hp := by
      rw [Slab.diff_concat, add_mul, add_sub_add_comm, add_mul, EReal.coe_add, d, d_merge]
      exact add_le_add (D.bound p hp) (E.bound p hp)
  }⟩

private theorem Draw.scale [DeviationAPI] (res : Resources O)
    (hs : Draw c x f s ε) (hr : 0 < r) : Nonempty (Drawing c x f s ε r) := by
  obtain ⟨D⟩ := hs
  obtain ⟨B, hb, rb⟩ := res.ranks r hr
  have neutral := (h.strong.neutral_bundle_iff B).mpr hb
  have rank : (h.m.bundle B).rank = r := (h.m.rank_eq B.gen).trans rb
  refine ⟨{
    Q := h.obj D.Q B
    mass := (show _ = D.Q.rank * (h.m.bundle B).rank from h.R.rank_tensor ..).trans
      (by rw [D.mass, rank, mul_one])
    dev := ?_
    pay p := Tile.annex h.F B (D.pay p)
    adv := D.adv.seq (Tile.advances_annex D.adv.good B)
    reach := D.reach.annex B
    rank p := (Tile.rk_annex ..).trans
      (by rw [D.rank, mul_one, ← rank]; rfl)
    bound := ?_
  }⟩
  · have hde := D.Q.dAbs_tensor_le (h.m.bundle B) 0 0
    rw [add_zero, rank, (Bundle.neutral_iff_dAbs _).mp neutral, mul_zero, add_zero, mul_comm] at hde
    exact hde.trans (mul_le_mul_of_nonneg_right (by simpa using D.dev) hr.le)
  · intro A p hp
    have bound := D.bound p hp
    rw [mul_one] at bound
    have rat := Bundle.d_ne_bot.mp ((EReal.bot_lt_coe _).trans_le bound).ne'
    erw [d, d_annex _ _ rat, rank, neutral.d_top_zero, zero_mul, add_zero, EReal.coe_mul]
    exact mul_le_mul_of_nonneg_right bound (EReal.coe_nonneg.mpr hr.le)

theorem payment_of_draw [DeviationAPI] (res : Resources O)
    {Z : Zone O} (hc : Z.Portable) (zh : Z h)
    (hf : h.Bankable P x f) (hs : 0 < h.mass P s)
    (hd : ∀ ε : ℝ, 0 < ε → Draw c x f s ε) :
    ∃ k, Z k ∧ ∃ H, Nonempty (Payment c x f s k H) := by
  obtain ⟨u, -, pos, tu⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have tu := tu.mono_left UFrame.omega_le_atTop
  let r := (h.mass P s)⁻¹
  let D (n) : Drawing c x f s (u n) r :=
    ((hd _ (pos n)).scale res (inv_pos.mpr hs)).some
  have td : Tendsto (fun n => (D n).Q.dAbs 0) UFrame.omega.f (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tu.mul_const r)
      (fun n => (D n).Q.dAbs_nonneg 0) (fun n => (D n).dev)
  obtain ⟨k, zk, H, L, usc⟩ := hc UFrame.omega (fun _ => zh) (fun n => (D n).Q)
    (fun n => (D n).mass.trans (mul_inv_cancel₀ hs.ne')) td
  have obtain_grade (A : O.B) (p : h.Cut P.gen A) :
      ∃ q, h.Rat P p → L.rel (fun n => (D n).pay p) q ∧
        ↑(s.diff (c.reserve p) * r) ≤ k.d H.obj q := by
    by_cases hp : h.Rat P p
    · obtain ⟨q, rel, le, -⟩ := usc.obtain_lower (fun n => (D n).pay p)
        (fun n => (s.diff (c.reserve p) - u n * Bundle.rank A) * r)
        (c := s.diff (c.reserve p) * r)
        (by simpa using (((tu.mul_const (Bundle.rank A)).const_sub
          (s.diff (c.reserve p))).mul_const r))
        (fun n => (D n).bound p hp)
      exact ⟨q, fun _ => ⟨rel, le⟩⟩
    · exact ⟨⊥, fun h => (hp h).elim⟩
  choose g spec using obtain_grade
  have rel {A : O.B} {p : h.Cut P.gen A} (hp : h.Rat P p) := (spec A p hp).1
  have rat {A : O.B} (p : h.Cut P.gen A) (hp : h.Rat P p) :
      k.Rat H.obj (g A p) :=
    ((EReal.bot_lt_coe _).trans_le (spec _ _ hp).2).ne'
  have pass : L.Pass (fun n {_} i => (D n).pay (f i)) (fun i => g _ (f i)) :=
    fun i => rel (hf.seed_rat i)
  refine ⟨k, zk, H, ⟨{
    grade := g _
    reach := Reach.limit L (fun n => (D n).reach) pass
    fits _ hp hp' := L.fits pass (rel hp) (fun n => (D n).adv.fits hp')
    sends v _ _ hp hq le :=
      L.mono (L.map v (rel hp)) (rel hq) (fun n => (D n).adv.sends v le)
    cyl B p hp hq := L.eq (rel hq) (L.cyl B (rel hp)) (fun n => (D n).adv.cyl B p)
    rank := ?_
    rat := rat
    paid := ?_
  }⟩⟩
  · intro A p hp
    have e := tendsto_nhds_unique (L.rank (rel hp))
      (tendsto_const_nhds.congr fun n => ((D n).rank p).symm)
    rw [e, mul_left_comm, show _ * r = 1 from mul_inv_cancel₀ hs.ne', mul_one]
  · intro A p hp
    rw [mul_comm, ← div_le_iff₀ hs, div_eq_mul_inv, ← EReal.coe_le_coe_iff, coe_d (rat _ hp)]
    exact (spec _ _ hp).2

end Hub
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
