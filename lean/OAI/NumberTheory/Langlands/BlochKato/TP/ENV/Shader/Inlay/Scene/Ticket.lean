module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay.Scene.Factor
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay.Scene.Verify

/-!
# Writing adjugate entries on sectors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay

open Local
open scoped LiftChain
open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R]
  {p : ℕ} [Fact p.Prime] {W : Warp R (Paint K)}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Venue p W} {S : Shader p ι} {I J : Gap p} {w : ℤ}


namespace Scene

variable (s : Scene p W ι)
  {n : ℕ} {D D' : Paint K}

def Can (u : s.Shift) : Prop :=
  ∀ i j, ∃ k, s.Adj i j u k

lemma gap_write (al : Aligned s.l s.h I J w)
    {ax cx ay cy} (fr : s.Frozen I J ax cx ay cy)
    {k} (via : s.S.Via w ax cx ay cy k)
    (hk : s.b/I.slow < (p:ℝ)^k) :
    s.Can (s.gapShift I J) := by
  obtain ⟨N⟩ := s.g.testable I J w al
  obtain ⟨a,M,ha,ha',q⟩ := s.price I s.g.pos N.toTrial via hk
  obtain ⟨f,hf⟩ := s.factor ha ha'.le
  intro i j
  let c := N.T.x (WittVector.teichmuller p a)
  refine ⟨(N.warpCap (fun n => s.over n s.d') (M i j)).comp f, ?_⟩
  intro n o D high z
  have hp := s.pass N n s.d'
  have eq : s.run N n s.d' c =
      s.gap I J n s.d' * s.X n s.d' (Light.teich a) :=
    (hp.x _).trans (((hp.left ..).symm.eq).trans (by rw [hp.one]; rfl))
  have e : (s.run N n s.d' c).f ((f.f n).f z) = (s.gapShift I J n).f z := by
    rw [eq,Hom.mul_f, LinearMap.comp_apply,hf]
    rfl
  have t := s.verify N o fr q i j ((s.V.up n high).f ((f.f n).f z))
  rw [← s.run_up,← s.run_up,e] at t
  exact t

lemma can_zero : s.Can 0 := by
  intro i j
  refine ⟨0,fun {n} o {D} h z => ?_⟩
  change (s.tag o D).f ((s.zine n D).due.f ((s.V.up n h).f 0)) =
    (s.tag o D).f (((s.zine n D).amount o.L i j).f ((s.V.up n h).f 0))
  simp

lemma can_unreal (no : ∀ i, ¬ Could s.l s.h I J i) : s.Can (s.gapShift I J) := by
  have e : s.gapShift I J = 0 := by
    funext n
    have h : s.gap I J n s.d' = 0 := s.g.gap n s.d' I J no
    rw [gapShift,h]; rfl
  rw [e]
  exact s.can_zero

lemma can_add {u v} (hu : s.Can u) (hv : s.Can v) : s.Can (u+v) := by
  intro i j
  obtain ⟨k,hk⟩ := hu i j
  obtain ⟨q,hq⟩ := hv i j
  refine ⟨k+q, fun {n} o {D} h z => ?_⟩
  change (s.tag o D).f ((s.zine n D).due.f ((s.V.up n h).f ((k.f n).f z + (q.f n).f z))) =
    (s.tag o D).f (((s.zine n D).amount o.L i j).f ((s.V.up n h).f ((u n).f z + (v n).f z)))
  simp only [map_add,hk o h z,hq o h z]

lemma can_join_x {A B : Gap p} (h : A.Join B I)
    (ha : s.Can (s.gapShift A J)) (hb : s.Can (s.gapShift B J)) :
    s.Can (s.gapShift I J) := by
  have e : s.gapShift I J = s.gapShift A J + s.gapShift B J := by
    funext n
    simp only [gapShift,gap,h.zone_ind,map_add,add_mul]
    rfl
  rw [e]
  exact s.can_add ha hb

lemma can_join_y {A B : Gap p} (h : A.Join B J)
    (ha : s.Can (s.gapShift I A)) (hb : s.Can (s.gapShift I B)) :
    s.Can (s.gapShift I J) := by
  have e : s.gapShift I J = s.gapShift I A + s.gapShift I B := by
    funext n
    simp only [gapShift,gap,h.zone_ind,map_add,mul_add]
    rfl
  rw [e]
  exact s.can_add ha hb

lemma can_top (h : ∀ I J : Gap p, s.Can (s.gapShift I J)) : s.Can s.up := by
  let I : Gap p := Near.Cell.full Ray.logFact.out
  have e : s.gapShift I I = s.up := by
    funext n
    simp only [gapShift,gap,I,Near.Cell.zone_full,Sector.ind_top,map_one,mul_one]
    rfl
  exact e ▸ h I I

end Scene
end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay
