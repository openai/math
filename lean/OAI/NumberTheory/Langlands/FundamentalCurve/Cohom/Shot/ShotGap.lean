module

import Mathlib.Topology.Instances.ENNReal.Lemmas
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Shot
public import OAI.NumberTheory.Langlands.ELength
import OAI.NumberTheory.Langlands.Length.EGap
import OAI.NumberTheory.Langlands.AFExact

/-!
# Bounding gaps in presentations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Shot

open CategoryTheory.Langlands

universe u
variable [Serre.Available.{u}]
    {H : Ac.{u}} [Abel H] [Measured H]
    {W X Y Z : Prolongation H}
    {w : Shot W} {x : Shot X} {y : Shot Y} {z : Shot Z}
    {f : Mor X Y} {f' : ∀ n, Mor (x.atN n) (y.atN n)}
    {S : Sb X} {S' : ∀ n, Sb (x.atN n)}

private theorem q_gap {U : SeqA H} (S T : Sb U) :
    (length H).eGap ((Q H).sub S) ((Q H).sub T) =
    SeqA.length H (T.proj.push S).obj := by
  have eq : (Q H).sub T = ((Q H).map T.proj).pull ⊥ := by
    simpa using (Q_exact H).sub_ker T.proj
  rw [eq, ← Length.eGap_gc, Length.eGap_bot, ← (Q_exact H).sub_push]
  exact (length H).rk_monic ((Q_exact H).map_monic (T.proj.push S).incl_monic)

omit [Serre.Available.{u}] in
private theorem eval_gap {U : SeqA H} (S T : Sb U) (n) :
    len H (SeqA.ev n (T.proj.push S).obj) =
    (len H).sb ((SeqA.ev n).sub S) - (len H).sb ((SeqA.ev n).sub S ⊓ (SeqA.ev n).sub T) := by
  have eq : (SeqA.ev n).sub T = ((SeqA.ev n).map T.proj).ker := by
    simpa using (SeqA.shape.eval_exact n).sub_ker T.proj
  rw [eq, sub_eq_iff_eq_add.mpr
    ((len H).sb_push_add ((SeqA.ev n).map T.proj) _).symm,
    ← (SeqA.shape.eval_exact n).sub_push]
  exact ((len H).rk_monic ((SeqA.shape.eval_exact n).map_monic (T.proj.push S).incl_monic)).symm

namespace Veil

variable {T : Sb X} {T' : ∀ n, Sb (x.atN n)}

theorem gap (h : x.Veil S S') (k : x.Veil T T') {g : ℕ → ℝ} {r : ℝ}
    (hg : Tendsto g atTop (𝓝 r))
    (he : ∀ᶠ n in atTop, (len H).sb (S' n) - (len H).sb (S' n ⊓ T' n) ≤ g n) :
    (length H).eGap S T ≤ ENNReal.ofReal r := by
  obtain ⟨s,h1,rfl⟩ := h
  obtain ⟨t,k1,rfl⟩ := k
  refine (Length.eGap_push ..).trans ?_
  rw [q_gap,SeqA.length_eq]
  refine iSup_le fun i => ge_of_tendsto (ENNReal.tendsto_ofReal hg) ?_
  filter_upwards [eventually_ge_atTop i,he] with n hn hne
  refine (SeqA.live_monotone _ hn).trans ((SeqA.live_le_len _ n).trans
    (ENNReal.ofReal_le_ofReal ?_))
  rwa [eval_gap,h1,k1]

theorem gap_zero (h : x.Veil S S') (k : x.Veil T T') {g : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝 0))
    (he : ∀ᶠ n in atTop, (len H).sb (S' n) - (len H).sb (S' n ⊓ T' n) ≤ g n) :
    S ≤ T := by
  apply (faithful H).eGap_eq_zero.mp
  simpa using h.gap k hg he

theorem le (h : x.Veil S S') (k : x.Veil T T') (he : ∀ᶠ n in atTop, S' n ≤ T' n) :
    S ≤ T :=
  h.gap_zero k tendsto_const_nhds <| he.mono fun n hn => by
    rw [inf_eq_left.mpr hn, sub_self]

theorem eq (h : x.Veil S S') (k : x.Veil T T') (he : ∀ᶠ n in atTop, S' n = T' n) :
    S = T :=
  (h.le k (he.mono fun _ => Eq.le)).antisymm (k.le h (he.mono fun _ => Eq.ge))

theorem close (h : x.Veil S S') (k : x.Veil T T') {g : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝 0))
    (he : ∀ᶠ n in atTop, S' n ≤ T' n ∧ (len H).sb (T' n) - (len H).sb (S' n) = g n) :
    S = T :=
  (h.le k (he.mono fun _ => And.left)).antisymm <|
    k.gap_zero h hg <| he.mono fun _ hn => by rw [inf_eq_right.mpr hn.1,hn.2]

end Veil

theorem veil_exists (h : ∀ n, (SeqA.step x.seq n).push (S' n) ≤ S' (n+1)) :
    ∃ S, x.Veil S S' := by
  let d n := (S' (n+1)).lift ((S' n).incl ≫ₐ SeqA.step x.seq n)
    (by rw [Mor.range_seq,Sb.range_incl]; exact h n)
  let j : Mor (SeqA.mk _ d) x.seq := SeqA.shape.hom (fun n => (S' n).incl)
    (fun n => ((S' (n+1)).lift_incl ..).symm)
  refine ⟨_,j.range,fun n => ?_,rfl⟩
  rw [(SeqA.shape.eval_exact n).sub_range]
  exact (S' n).range_incl

theorem Pose.range (h : x.Pose y f f') : y.Veil f.range (fun n => (f' n).range) := by
  simpa using x.top.push h

theorem const_sub {A : H} (U : Sb A) :
    (const A).Veil ((inc H).sub U) (fun _ => U) := by
  have h : (const A).Veil ((inc H).sub U) (fun _ => U.incl.range) :=
    (const_map U.incl).range
  rwa [U.range_incl] at h

abbrev via (x : Shot X) (e : IsoA X Y) : Shot Y :=
  ⟨x.seq,x.iso.trans e⟩

theorem via_hom (x : Shot X) (e : IsoA X Y) :
    x.Pose (x.via e) e.hom (fun _ => aid _) :=
  ⟨aid _,fun _ => AF.map_aid .., by simp [via]⟩

theorem via_inv (x : Shot X) (e : IsoA X Y) :
    (x.via e).Pose x e.inv (fun _ => aid _) :=
  ⟨aid _,fun _ => AF.map_aid ..,by simp [via]⟩

end Shot
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
