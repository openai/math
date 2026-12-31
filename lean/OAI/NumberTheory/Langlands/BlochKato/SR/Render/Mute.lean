module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Visible
public import OAI.NumberTheory.Langlands.BlochKato.SR.Printed
import OAI.NumberTheory.Langlands.BlochKato.SR.Sizes
import OAI.NumberTheory.Langlands.BlochKato.SR.Stride

/-!
# Cost of muting one meter
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

namespace Render

open Probability.Langlands

variable (r : Render a) (i : T.I)

def mute : r.Tag → Decal r.outline i (r.full i).lab
| .inl (c,j) =>
  { axis := fun b (k : r.A.s.Ticket r.N) =>
      if (b,k) = ((c, .inl j) : Bool × r.A.s.Ticket r.N) then 0 else r.axis i b k
    leg := r.leg i }
| .inr (.inl j) =>
  { axis := r.axis i
    leg := fun (l : Option r.q.Id) => if (l : Option r.q.Id) = some j then 0 else r.leg i l }
| .inr (.inr _) => r.decal i

lemma mute_vac (d b c) : (r.mute i d).axis b (.inr c) = r.axis i b (.inr c) := by
  rcases d with ⟨_,_⟩|_|_ <;> simp [mute,decal]

lemma mute_axis (d b j) : (r.mute i d).axis b (.inl j) =
    if r.stake b j = d then 0 else r.axis i b (.inl j) := by
  rcases d with ⟨_,_⟩|_|_ <;> simp [mute,decal,stake]

lemma mute_none (d) : (r.mute i d).leg none = r.leg i none := by
  rcases d with ⟨_,_⟩|_|_ <;> simp [mute,decal]

lemma mute_some (d j) : (r.mute i d).leg (some j) =
    if r.priv j = d then 0 else r.leg i (some j) := by
  rcases d with ⟨_,_⟩|_|_ <;> simp [mute,decal,priv]

variable {r} (h : r.A.Good) (v : r.q.Valid)

include h v in
lemma Pick.cover {d} (p : r.Pick d) :
    ∃ u : Decal r.outline i (p.lesser i).lab, u.OK ∧ u.cover (p.skip i) = r.mute i d := by
  refine Decal.of_visible _ (decal_ok h v i).outline (fun b k l => ?_) (fun j l => ?_)
  · rcases k with j|c
    · rw [mute_axis]
      split
      · exact Tack.visible_zero _
      · rename_i ne
        exact p.visible_tint ne ((h.stake_limited _).good i l) (h.stake_fresh _ i l).nonneg
    · rw [mute_vac]
      cases c
      · exact Tack.visible_zero _
      cases b
      · exact p.visible_spread (v.axis.choose_spec.good i l)
      · exact Tack.visible_zero _
  · cases j with
    | none =>
      rw [mute_none]
      exact p.visible_spread (v.rel.choose_spec.good i l)
    | some j =>
      rw [mute_some]
      split
      · exact Tack.visible_zero _
      · rename_i ne
        exact p.visible_tint ne ((v.priv j).good i l) (v.gentle j i l)

def solo (r : Render a) (i : T.I) (b d x) :=
  (r.decal i).fire b x - (r.mute i d).fire b x

include h

lemma solo_priv (b j) :
    r.solo i b (r.priv j) = T.relative r.o i b (r.q.ages j) (r.leg i (some j)) := by
  funext x
  dsimp only [solo,Decal.fire,decal,priv,mute,outline]
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem (some j) (Finset.mem_univ _)]
  · rw [ite_eq_left rfl,h.toRunning.rel_silent,sub_zero]; rfl
  · intro k _ ne
    rw [ite_eq_right ne,sub_self]

lemma solo_stake (b c j) :
    r.solo i b (r.stake c j) =
      (fun y => (if b = c then r.A.s.P * (r.L b).w (.inl j) else 0) *
        r.A.axis (r.o ^^ b) i (r.axis i b (.inl j)) y) := by
  funext y
  dsimp only [solo,Decal.fire,decal,stake,mute,outline]
  rw [add_sub_add_left_eq_sub, ← Lottery.avg_sub, Lottery.avg,
    Finset.sum_eq_single_of_mem (.inl j) (Finset.mem_univ _)]
  · by_cases he : b = c
    · subst c
      rw [ite_eq_left rfl, ite_eq_left rfl,h.axis_silent]
      ring
    · rw [ite_eq_right (fun e => he (congrArg Prod.fst e)),ite_eq_right he,sub_self,mul_zero,zero_mul]
  · intro k _ ne
    rw [ite_eq_right (fun e => ne (congrArg Prod.snd e)),sub_self,mul_zero]

include v

lemma solo_speed (b d) : BoundSpeed (r.solo i b d)
    (r.charge (if b then 0 else 1) (if b then 1 else 0) d) := by
  rcases d with ⟨c,j⟩|j|j
  · change BoundSpeed (r.solo i b (r.stake c j)) (r.charge _ _ (r.stake c j))
    rw [solo_stake i h,charge_stake]
    have f : (r.plays b (.inl j)).Limited r.A.s.d :=
      r.limited_tint (h.stake_limited _) (fun i g => (h.stake_fresh _ i g).nonneg) _
    have z := (h.axis_speed (r.o ^^ b) (f.good i) (f.speed i)).mul
      (if b = c then r.A.s.P * (r.L b).w (.inl j) else 0)
    have p := mul_nonneg r.A.s.p_pos.le ((r.L b).nonneg (.inl j))
    cases b <;> cases c <;> simpa only [Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,
      abs_zero,abs_of_nonneg p,one_mul,zero_mul] using! z
  · change BoundSpeed (r.solo i b (r.priv j)) _
    rw [solo_priv i h,charge,mul_comm]
    have f : (r.pours (some j)).Limited (r.q.speed j) :=
      r.limited_tint (v.priv j) (v.gentle j) _
    have z := h.toRunning.rel_speed r.o b (v.nonneg (some j)) (v.short _)
      (f.good i) (f.speed i)
    cases b <;> simpa only [bill,Bool.false_eq_true,↓reduceIte,one_mul,zero_mul,
      zero_add,add_zero] using! z
  · intro x y; simp [solo,mute,charge]

theorem wired : ∀ᶠ i in T.U.f, r.Wired i := by
  have s : ∀ᶠ i in T.U.f, ∀ d b, (((r.E i).free _).side b).SlopeLe
      ((T.batch i).piece (r.meter d)) (T.dust i) :=
    eventually_all.mpr fun d => h.toRunning.side_slope r.o ((r.meter d).kit n)
      (Cov.diag (fun _ => (r.meter d).r))
  filter_upwards [s] with i si
  intro b d p
  obtain ⟨q,hq⟩ := p.hasRig i
  obtain ⟨u,hu,e⟩ := p.cover i h v
  let α : ℝ := if b then 0 else 1
  let β : ℝ := if b then 1 else 0
  have l := solo_speed i h v b d
  have eq : r.power i α β d = r.charge α β d + T.dust i := by
    have one : α + β = 1 := by cases b <;> simp [α,β]
    rw [power,one,one_mul]
  rw [eq]
  exact Decal.loss_of_cover (p.skip i) hu (decal_ok h v i) hq b (si d b)
    (fun x y => by rw [e]; exact le_of_abs_le (l x y))

theorem faithful_ok : r.Faithful :=
  faithful h.toRunning ((printed h v).and (wired h v))

end Render
end OAI.NumberTheory.Langlands.BlochKato.SR
