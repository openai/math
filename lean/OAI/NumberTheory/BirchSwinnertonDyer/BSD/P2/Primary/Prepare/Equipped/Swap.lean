module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare.Prune

/-!
# Point echoes

Swap at one axis, along the entire painted comparison, using
the contact list produced by the high-point construction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare
open Finset Filter Real
open scoped Classical Topology

variable {ι : Type} [Fintype ι]

open Showcase
variable [LinearOrder ι] {p : Problem ι} {A : Agenda p} {N : ℕ}

variable {s : Stock A N} {D : Stage s}

namespace Equipped
variable (q : Equipped D) {a : Blob D.ink}
variable {i : ι} {X : Tuple p}

private lemma swapped (i : ι) (dy : D.Dyed a X) :
    D.Dyed (D.booth.swap i a) (Function.update X i (D.Y i)) := by
  refine ⟨dy.tint,fun j ↦ ?_,fun j ↦ ?_⟩
  · by_cases h : j = i
    · subst j; rw [Function.update_self]; exact D.based i _ (.inr rfl)
    rw [Function.update_of_ne h]
    exact dy.based j
  · by_cases h : j = i
    · subst j
      simp only [Showcase.swap,Function.update_self]
      rfl
    simp only [Showcase.swap, Function.update_of_ne h, dy.paint]

private lemma contact (o : D.booth.Old i a) (dy : D.Dyed a X)
    {w : FPlace (D.E i)} {j} (prime : w.p ∈ D.S) (sig : (p.P i).Signal (X i) (D.Y i) w j)
    (c) (hc : c ∈ a.tint) :
    (D.μ.loom.reel i).Contact (p.scale D.F) (Level.restr (D.ef i) c • w) j
      (a.paint i c) ((D.booth.swap i a).paint i c) := by
  obtain ⟨g,rfl⟩ := D.F.surjective_res c
  rw [o.tint] at hc
  have unity := (D.res_star g).mp hc
  rw [dy.paint,(swapped i dy).paint,Function.update_self,Level.restr_res]
  have t := sig.turn (A.full i) (D.moves_res (dy.based i) unity)
    (D.moves_res (D.based i _ (.inr rfl)) unity)
  refine (D.μ.d i).contact _ ?_ j _ _ (fun v hv ↦
    ⟨t.all v (Pencil.origin_of_res hv),t.contact v hv⟩)
  rwa [FPlace.p_smul]

private lemma jump (o : D.booth.Old i a) (dy : D.Dyed a X)
    {w : FPlace (D.E i)} {j} (prime : w.p ∈ D.S) (sig : (p.P i).Signal (X i) (D.Y i) w j)
    (pos : 0 < j) (hk : 0 < a.k i) (sm : a.k i * a.B.h ≤ p.a i) :
    D.μ.loom.Jump (D.ef i) w a (D.booth.swap i a)
      (exp a.B.x * (p.a i / a.k i) * (j * logPeriod w.p)) :=
  Loom.Jump.change i j pos hk sm rfl rfl (fun _ ne ↦ (Function.update_of_ne ne ..).symm)
    (contact o dy prime sig)

private lemma time_bound (hx : D.booth.AtZone N a) :
    |exp a.B.x - exp D.zone| ≤ s.ε * exp D.zone := by
  have r : |a.B.x - D.zone| ≤ 2/N :=
    le_trans hx (div_le_div_of_nonneg_right (by norm_num) s.Npos.le)
  have f : exp a.B.x ≤ (1+s.ε)*exp D.zone := by
    rw [← div_le_iff₀ (exp_pos _), ← exp_sub]
    exact (exp_le_exp.mpr (abs_le.mp r).2).trans s.near
  have b : exp D.zone ≤ (1+s.ε)*exp a.B.x := by
    rw [← div_le_iff₀ (exp_pos _), ← exp_sub]
    rw [abs_sub_comm] at r
    exact (exp_le_exp.mpr (abs_le.mp r).2).trans s.near
  rw [abs_le]
  refine ⟨?_, by linarith only [f]⟩
  rcases le_total (exp D.zone) (exp a.B.x) with le|le
  · exact le_trans (neg_nonpos.mpr (mul_nonneg s.εpos.le (exp_pos _).le)) (sub_nonneg.mpr le)
  · linarith only [b,mul_le_mul_of_nonneg_left le s.εpos.le]

lemma echo_swap (hw : a.Wide p.W N) (hx : D.booth.AtZone N a) (o : D.booth.Old i a)
    (hk : 0 < a.k i) (sm : a.k i * a.B.h ≤ 1 / √N) :
    Echo q.g q.e N (save ι A.k) a (D.booth.M i / a.k i)
      (fun _ b ↦ b = D.booth.swap i a) := by
  obtain ⟨X,dy,pre⟩ := D.old o
  have step := D.step i
  have base := (step.old X pre).2.2
  have ra := dy.resolved (D.ef i) step.le base
  have rb : D.μ.loom.Resolved (D.ef i) (D.booth.swap i a) := by
    refine (swapped i dy).resolved (D.ef i) step.le fun j ↦ ?_
    by_cases h : j = i
    · subst j; rw [Function.update_self]; exact step.based
    rw [Function.update_of_ne h]
    exact base j
  obtain ⟨b,inS⟩ := D.echo i (X i) pre.own
  let k := p.a i / a.k i
  have kp : 0 < k := div_pos (aper p i) hk
  have sm' := sm.trans (s.slope i)
  have h := (p.P i).ht_nonneg' (D.Y i)
  refine q.prune hw (D.ef i) ra b.T (fun w ↦ b.j w * logPeriod w.p)
    (mul_pos (exp_pos a.B.x) kp) b.total ?_ ?_ ?_
  · have t : D.booth.M i / a.k i = exp D.zone * k * (p.P i).ht (D.Y i) := by
      change exp D.zone * value p i (D.Y i) / _ = _
      unfold value k; ring
    rw [t, ← sub_mul, ← sub_mul, abs_mul, abs_of_nonneg h, abs_mul, abs_of_pos kp,
      ← mul_assoc, ← mul_assoc s.ε]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (time_bound hx) kp.le) h
  · have kn : notch N ≤ k := hw.height.trans ((le_div_iff₀' hk).mpr sm')
    rw [mul_assoc (exp _) k, mul_left_comm s.fine]
    refine mul_le_mul_of_nonneg_left (D.point.trans ?_) (exp_pos _).le
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left step.tall s.unit_pos.le |>.trans
      (mul_le_mul_of_nonneg_right kn h)) s.fine_pos.le
  · intro w hw'
    obtain ⟨pos,_,un,sig⟩ := b.info w hw'
    exact ⟨mul_pos (Nat.cast_pos.mpr pos) (logPeriod_pos _),un,inS w hw',D.booth.swap i a,
      ⟨hw.usable,hw.nn⟩,rfl,rb,jump o dy (inS w hw') sig pos hk sm',fun _ _ ↦ rfl⟩

end Equipped
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare
