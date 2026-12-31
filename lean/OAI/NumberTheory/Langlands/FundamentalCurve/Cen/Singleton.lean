module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Box
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Eval

/-!
# Singleton high-query theorem

Only here is the alternative factorized out. Probe/alternative split leaves a
box on a tip and some spectator factors. Projection along alternative quotient
is asymptotically flat after rescaling degrees; the single tip then sees the
ordinary (no spectator) section identity.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac


variable {R : Arith}

lemma rank_tensor (A B : R.Bundle) :
    (A.tensor B).rank = A.rank * B.rank :=
  R.rank_tensor _ _

lemma quotient_rank {B : R.Bundle} {K : B.Cut} (hk : B.Rational K) :
    hk.quotBundle.rank = B.rank - rk K := by
  rw [hk.ses.rank]
  change _ = rk K + _ - rk K
  ring

variable [Ambient R] {G : Type}

lemma tendsto_box [ChargeTensorAPI] {A B : R.Bundle}
    (ha : A.Neutral) (hb : B.Neutral)
    {K : B.Cut} (hk : B.Rational K)
    (w : ℝ) (hw : 0 ≤ w) (X : TimeGroup G → A.Cut) (c : ℝ)
    (hx : ∀ z, cap z A (X z) w = c) :
    Tendsto (fun z => cap z (A.tensor B) ((X z).boxPlus K) w) (high G)
      (𝓝 ((B.rank - rk K)*c + A.rank * (w * rk K))) := by
  let d z := hk.quotBundle.dAbs 0 / scale (G := G) z
  have est (z) :
      cap z (A.tensor B) ((X z).boxPlus K) w - (B.rank - rk K)*c ∈
        Set.Icc (A.rank*(w*rk K - 2*d z))
          (A.rank*(cap z B K w + d z)) := by
    have h := box_estimate z ha hb (X z) hk w w hw (d := d z) (by simp [d])
    rw [quotient_rank, hx, show w * B.rank - (B.rank - rk K)*w = w*rk K by ring] at h
    exact h
  have hd : Tendsto d (high G) (𝓝 0) :=
    tendsto_const_nhds.div_atTop high_scale
  let m := (B.rank - rk K)*c
  have hlo : Tendsto (fun z => m + A.rank*(w*rk K - 2*d z)) (high G)
      (𝓝 (m + A.rank*(w*rk K))) := by
    simpa using (((hd.const_mul 2).const_sub (w*rk K)).const_mul A.rank).const_add m
  have hhi := (((tendsto_cap hb hk w).add hd).const_mul A.rank).const_add m
  rw [add_zero, max_eq_left hw] at hhi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
    (fun z => add_le_of_le_sub_left (est z).1)
    (fun z => sub_le_iff_le_add'.mp (est z).2)

variable [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] {p : PrimePlaces R} {s : Sample p G}

open Ctx
variable {T U V : Room R}

/-- Bring the last factor up just after the first. -/
def after (e : (U.pair V).Iso T) (W : Room R) :
    ((U.pair W).pair V).Iso (T.pair W) :=
  (((Iso.assoc ..).trans (.pair (.refl U) (.braid W V))).trans
    (Iso.assoc ..).symm).trans (e.pair (.refl W))

lemma Request.isolate (r : Request s T) (hn : T.Neutral) :
    ∃ V : Room R, V.Neutral ∧ ∃ L : Trace V,
      (∀ z w, cap z T.space ((Atom.ask r).opp z) w =
        cap z (r.tip.x.space.tensor V.space)
          ((r.tip.x.kernel (r.P.right z)).boxPlus L.val) w) ∧
      ∀ x, rk ((Atom.ask r).cut x) =
        rk ((diag x r.tip.x r.P).boxPlus L.val) := by
  let y := r.tip.x
  let spl := r.tip.port.split
  let V := spl.rest
  let e : (y.room.pair V).Iso T := spl.iso
  have he : (Emb.inl ..).trans e.emb = r.tip.port := Emb.ext spl.spec
  let v := (Emb.inr ..).trans e.emb
  have sub : r.a.Sub v := by
    intro i
    obtain ⟨j,hj⟩ := e.equiv.surjective (r.a i)
    rcases j with j|j
    · exact (r.sep j i (by rw [← he]; exact hj)).elim
    · exact ⟨j,hj⟩
  let L := r.mask.map (r.a.factor v sub)
  have side : cyl v L.val = r.side := by
    simp only [L, Trace.map, cyl_cyl, Emb.factor_trans, Request.side]
  refine ⟨V, hn.restrict v, L, ?_, ?_⟩
  · intro z w
    have hc : cyl e.emb ((y.kernel (r.P.right z)).boxPlus L.val) =
        (Atom.ask r).opp z := by
      rw [box_cyl, cyl_sup, cyl_cyl, cyl_cyl, he, side]
      rfl
    rw [← hc, cap_cyl_iso]
  · intro x
    let q := after e x.room
    let a := Emb.inl T x.room
    let b := Emb.inr T x.room
    have d : (r.tip.port.trans a).Disjoint b :=
      (Emb.disjoint_inl_inr _ _).trans_left _
    let l := Emb.inl (y.room.pair x.room) V
    let u := Emb.inr (y.room.pair x.room) V
    have hlo : l.trans q.emb = (r.tip.port.trans a).join b d := by
      apply Emb.ext
      rintro (i|i)
      · rw [Emb.join_inl, ← he]; rfl
      · rfl
    have hhi : u.trans q.emb = v.trans a := rfl
    have hc : cyl q.emb ((diag x y r.P).boxPlus L.val) =
        (Atom.ask r).cut x := by
      rw [box_cyl, cyl_sup, cyl_cyl, cyl_cyl, hlo, hhi, ← cyl_cyl v, side]
      simp only [Atom.cut, Atom.eval]
      rw [bond_eq _ _ _ d]
      rfl
    rw [← hc, rk_cyl_iso]

variable [T2Space G] [SecondCountableTopology G] [KernelAPI]

lemma Slot.cap_kernel_right (x : Slot s) (P : LProfile G) (z : TimeGroup G) (w : ℝ) :
    cap z x.space (x.kernel (P.right z)) w =
      x.space.degree.capacity (x.kernel P) w := by
  rw [cap, ← Slot.act_kernel, x.M.valid.sect.capacity_act (x.core_kernel P),
    mul_div_cancel_left₀ _ (scale_pos z).ne']

variable [ChargeTensorAPI]

lemma Atom.query (r : Atom s T) (hn : T.Neutral) (x : Slot s) (hw : 0 ≤ x.w) :
    Tendsto (fun z => cap z T.space (r.opp z) x.w) (high G)
      (𝓝 (rk (r.cut x) / x.mu)) := by
  cases r with
  | off L =>
    simp only [cut, eval, cyl_inl, opp]
    convert tendsto_cap hn.space L.rat x.w using 2
    rw [Sb.rk_tRight_sub]
    change rk L.val * x.space.rank / _ = _
    rw [Slot.rank, Slot.paid_eq x hw, max_eq_left hw, div_eq_iff x.mu_pos.ne']
    ring
  | ask r =>
    obtain ⟨V,hV,L,hopp,hcut⟩ := r.isolate hn
    let y := r.tip.x
    simp_rw [hopp, hcut]
    convert tendsto_box y.neutral.space hV.space L.rat x.w hw _ _
      (fun z => y.cap_kernel_right r.P z x.w) using 2
    rw [Sb.rk_boxPlus]
    let D := diag x y r.P
    change (rk D * V.space.rank + (y.space.tensor x.space).rank * rk L.val -
      rk D * rk L.val) / _ = _
    unfold D
    rw [rank_tensor, rk_diag_paid, x.rank, x.paid_eq hw, div_eq_iff x.mu_pos.ne']
    ring

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
