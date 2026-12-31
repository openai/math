module

public import OAI.NumberTheory.Langlands.BlochKato.ReplicaDegreeAPI
public import OAI.NumberTheory.Langlands.BlochKato.FlipAPI
import OAI.NumberTheory.Langlands.BlochKato.AddLemma
import OAI.NumberTheory.Langlands.BlochKato.Earn
import OAI.NumberTheory.Langlands.BlochKato.Both
import OAI.NumberTheory.Langlands.BlochKato.FamilyBasic
import OAI.NumberTheory.Langlands.UltraRealization.UltraTheory
import OAI.NumberTheory.Langlands.UltraRealization.RecoveryTheory
import OAI.NumberTheory.Langlands.Concave.MoreauMap
import OAI.NumberTheory.Langlands.Concave.MoreauSlope
import OAI.NumberTheory.Langlands.PairBasic
import OAI.NumberTheory.Langlands.EntropySplit

/-! # Replica grades -/

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab _root_.Filter UltraRealization Topology

variable {K : LabelKit} {G : Geo K} {A B : Lab K}

namespace Family

section Push

variable {f : Family G} (h : f.Law)
include h

theorem Law.gateCarries (e : Gate A B) : (f A).Carries (f B) (push e) :=
  ⟨fun _ _ => (dist_push ..).le, fun _ hx => (h.map_push e hx).1,
    fun _ hx => (h.map_push e hx).2.ge⟩

theorem Law.pushM (e : Gate A B) {t} (ht : 0 < t) (x) :
    (f B).M t (push e x) = (f A).M t x := by
  have k := (h.gateCarries e.symm).M_le ht (push e x)
  rw [push_symm_push] at k
  exact k.antisymm ((h.gateCarries e).M_le ht x)

theorem Law.pushSlope (e : Gate A B) {x s} (hx : (f A).SlopeLe x s) :
    (f B).SlopeLe (push e x) s := by
  obtain ⟨hm, he⟩ := h.map_push e hx.mem
  refine ⟨hm, hx.nonneg, ?_⟩
  intro y hy
  obtain ⟨k, l⟩ := h.map_push e.symm hy
  rw [he, ← l, ← dist_push e.symm, push_symm_push]
  exact hx.le k

end Push

variable [ReplicaAPI] {d : PosReal}

namespace Replicates

variable {f : Family G} {g : Family (replica d G)} (hr : f.Replicates g)
include hr

theorem pad (hp : f.PadM) : g.PadM := by
  intro A B x t ht
  apply tendsto_nhds_unique ((hr.recovers _).tendsto_M
    ((repTo_realizer x).tens (repTo_zero ..)) ht)
  simp only [repTens, hr.stageLaw.pushM _ ht, hp _ _ ht]
  exact (hr.recovers _).tendsto_M (repTo_realizer x) ht

theorem regular (hp : f.RegularAdds) : g.RegularAdds := by
  obtain ⟨C, hc, h⟩ := hp
  refine ⟨C, hc, ?_⟩
  intro A B x y s t hx hy
  obtain ⟨u, ux, k⟩ := (hr.recovers A).ur.exists_lift_slope hx.mem
  obtain ⟨v, vy, l⟩ := (hr.recovers B).ur.exists_lift_slope hy.mem
  obtain ⟨a, ha, ta⟩ := k hx.regular
  obtain ⟨b, hb, tb⟩ := l hy.regular
  let r := C * ((g A).ascSlope x + (g B).ascSlope y)
  have tr : Tendsto (fun n => (repUR d G (prod A B)).scale n * (C * (a n + b n)))
      UFrame.omega.f (𝓝 r) :=
    ((ta.add tb).const_mul C).congr fun n => by simp only [repUR_scale]; ring
  have hr' : ∀ᶠ n in UFrame.omega.f,
      (f _).SlopeLe (repTens (u n) (v n)) (C * (a n + b n)) ∧
        f _ (repTens (u n) (v n)) = f _ (u n) + f _ (v n) := by
    filter_upwards [ha, hb] with n hu hv
    obtain ⟨hs, he⟩ := h hu hv
    exact ⟨hr.stageLaw.pushSlope _ hs, (hr.stageLaw.map_push _ hs.mem).2.trans he⟩

  have hr'' := hr'.mono fun _ hn => hn.1
  have p := repUR_realizes.mpr ((repUR_realizes.mp ux.realizes).tens (repUR_realizes.mp vy.realizes))
  refine ⟨((hr.recovers _).ur.slopeLe p tr hr'').mono
    (mul_le_mul_of_nonneg_left (add_le_add hx.ascSlope_le hy.ascSlope_le) hc.le), ?_⟩
  apply tendsto_nhds_unique ((hr.recovers _).ur.lifts_of_slopeLe p tr hr'').tendsto
  refine (ux.tendsto.add vy.tendsto).congr' ?_
  filter_upwards [hr'] with n hn
  simp only [value, Pi.zero_apply, sub_zero, repUR_scale, hn.2, mul_add]

theorem dense [IsCone G] (hd : ∀ A, Dense (f A).dom) (A) : Dense (g A).dom := by
  intro y
  refine closure_minimal ?_ isClosed_closure ((ReplicaAPI.isReplica d G).dense A y)
  intro z hz
  obtain ⟨n, x, rfl⟩ := Set.mem_iUnion.mp hz
  have hc : Continuous (repEmbed d : State G (rep n A) → _) :=
    (LipschitzWith.of_dist_le_mul (K := ⟨_, (repScale_pos d n).le⟩)
      fun x y => (dist_repEmbed ..).le).continuous
  exact map_mem_closure hc (hd _ x) fun _ hx =>
    (hr.stageLaw.dominates (hr.recovers A) hx).1

omit [ReplicaAPI] in
theorem split [IsCone G] [FlipAPI] [ReplicaFamilyAPI] (h : Swap G) : g.SplitProx := by
  intro A B x y t ht
  have k := FlipAPI.improved h (g (A.prod B)) (fun z hz _ ha =>
    Eventually.of_forall fun n =>
      let p := ReplicaFamilyAPI.flip hr n hz
      ⟨p.1, ha.le.trans_eq p.2.symm⟩)
  refine ((g _).carries_geoProj_iff (geoConvex_isSplit _ A B)
      (isClosed_isSplit ..).isComplete ⟨_, isSplit_tens x y⟩).mp ?_ t ht _ (isSplit_tens x y)
  rw [← show splitProj = _ from funext (splitProj_eq_geoProj (A := A) (B := B) (G := replica d G))]
  exact ⟨dist_splitProj_le, fun z hz => (k z hz).1, fun z hz => (k z hz).2⟩

end Replicates
end Family

theorem recovers_ur [ReplicaAPI] {d : PosReal}
    {f : ∀ n, Concave (State G (rep n A))} {g} (h : (repUR d G A).Recovers g f 0) :
    RepRecovers f g where
  tendsto_M hx _ ht := by
    simpa only [repUR_scale, Pi.zero_apply, sub_zero] using h.tendsto_M (repUR_realizes.mpr hx) ht
  repTo_prox hx _ ht := repUR_realizes.mp (h.realizes_prox (repUR_realizes.mpr hx) ht)

namespace Grades.Law

variable [ReplicaAPI] [IsCone G] {D : Grades G} (h : D.Law) (d : PosReal)
include h

theorem pair (A) :
    (repUR d G A).RecoversPair (D.repl d A) (fun n => D (rep n A)) 0 0 := by
  have hh : (repUR d G A).Recovers (D.repl d A).h (fun n => (D (rep n A)).h) 0 :=
    (h.h.recovers d A).ur
  have hv : (repUR d G A).Recovers (D.repl d A).v (fun n => (D (rep n A)).v) 0 :=
    (h.v.recovers d A).ur
  refine ⟨hh, hv, ?_⟩
  intro a b ha hb
  have hm : (repUR d G A).Recovers ((D.mix a b).repl d A)
      (fun n => (D (rep n A)).mix a b)
      (fun n => a * (0 : ℕ → ℝ) n + b * (0 : ℕ → ℝ) n) := by
    simp only [Pi.zero_apply, mul_zero, add_zero]
    exact ((h.h.mix h.v ha hb).recovers d A).ur

  exact hm.same (Recovers.same_mix ha hb hm hh hv
    ⟨0, Eventually.of_forall fun n => ⟨0, DegreePair.reserve_zero.mp (h.reserve _),
      by rw [mul_zero]⟩⟩)

theorem mix_pos {a b} (ha : 0 < a) (hb : 0 < b) :
    (D.mix a b).Replicates ((D.repl d).mix a b) := by
  refine (h.h.mix h.v ha hb).replicates (fun A => recovers_ur ?_)
  have p := (h.pair d A).mix ha hb
  simp only [Pi.zero_apply, mul_zero, add_zero] at p
  exact p

open DegreePair in
theorem mix_all (a b) :
    (D.mix a b).Replicates ((D.repl d).mix a b) := by
  have e {J : Geo K} (F : Grades J) : F.mix a b = F.mix (pos a) (pos b) := by
    have i r : pos (pos r) = pos r := ite_eq_left (pos_pos _)
    simp only [Grades.mix, DegreePair.mix, i]
  rw [e D, e (D.repl d)]
  exact h.mix_pos d (pos_pos a) (pos_pos b)

theorem replicated : (D.repl d).Law where
  h := (h.h.replicated d).law
  v := (h.v.replicated d).law
  pad := (h.mix_all d 1 1).pad h.pad
  regular := (h.mix_all d 1 1).regular h.regular
  dense := (h.mix_all d 1 1).dense h.dense
  reserve A := (h.pair d A).hasReserve (χ := fun _ => 0)
    (by simp only [mul_zero]; exact tendsto_const_nhds)
    (Eventually.of_forall fun _ => h.reserve _)

end Grades.Law

public theorem grades_pf [ReplicaAPI] [FlipAPI] [ReplicaFamilyAPI] : ReplicaGradesAPI where
  repl_law h := h.replicated _
  mix h := h.mix_all _
  repl_adds hs _ h :=
    (h.replicated _).adds_of_split ((h.h.replicated _).split hs) ((h.v.replicated _).split hs)

end OAI.NumberTheory.Langlands.BlochKato
