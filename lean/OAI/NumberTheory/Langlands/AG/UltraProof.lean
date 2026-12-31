module

public import OAI.NumberTheory.Langlands.AG.UltraCharted
public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.UFrame.UltraFp
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.Space.Lift
import OAI.NumberTheory.Langlands.AG.EtaleVClosed

/-!
# Ultrapowers of charted spaces
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Filter

variable {k : Type} [Field k] {X Y : Space k}
  {I : Type} {Δ : UFrame I} {A : CommAlgCat.{0} k}

private lemma chart_fp [QP X] (c : Chart X) : Algebra.FinitePresentation k c.A := by
  have hc : IsChart (default : pt k (baseAlg k)) :=
    OpenImm.of_isIso (ptIso k).inv
  have h := (QP.finiteType X).locallyFiniteType.chart c.isChart hc
    (φ := fromBase c.A) rfl
  exact Algebra.FinitePresentation.of_finiteType.mp (RingHom.finiteType_algebraMap.mp h)

private lemma qp [QP X] (h : VClosed A) : Δ.RepExact A X := by
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (X := X.Pt)
    Chart.range Chart.isOpen_range (fun x _ => Set.mem_iUnion.mpr (Chart.cover x))
  refine .of_etale h (fun c : t => c.1.ι) (fun c => c.1.openImm.etale)
    (fun _ => quasiCompact _) ?_ ?_
  · intro x
    obtain ⟨c,hc,he⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact ⟨⟨c,hc⟩,(c.range_ptMap.symm ▸ he)⟩
  · intro c
    have := chart_fp c.1
    exact .affine ..

private lemma perfectqp (hx : PerfectQP X) (h : VClosed A) : Δ.RepExact A X := by
  obtain ⟨p, _, _, _, Y, _, ⟨e⟩⟩ := hx
  have u : VClosed (Δ.up A) := h.ultra Δ
  have perf (B : CommAlgCat.{0} k) (v : VClosed B) : PerfectRing B p := by
    have := v.domain
    have := charP_of_injective_algebraMap (algebraMap k B).injective p
    exact v.perfect p
  have := perf _ h
  have := perf _ u
  have : PerfectRing (UFrame.PowAlg I A) p := by
    have b := PerfectRing.bijective_frobenius (R := A) (p := p)
    refine ⟨fun _ _ he => funext fun i => b.1 (congrFun he i), fun y => ?_⟩
    choose x hx using fun i => b.2 (y i)
    exact ⟨x, funext hx⟩
  refine UFrame.RepExact.of_iso ?_ e
  exact (qp h).of_bijective (perfection.proj p Y)
    (perfection.proj_bijective p)
    (perfection.proj_bijective p)
    (perfection.proj_bijective p).surjective

variable [ChartedAPI k]

/-- Lift both sides of a putative equality through the étale cover.
Łoś equality on the atlas plus ultralift existence for the relation suffice;
we needn't first prove the atlas quasi-compact as a relative map. -/
private lemma rep (hx : Charted X) (h : VClosed A) : Δ.RepExact A X := by
  obtain ⟨Y,f,hf,hs⟩ := hx.atlas
  have surj (B : CommAlgCat.{0} k) (hb : VClosed B) (x : X B) : ∃ y, f.app y = x := by
    have := hb.isLocal
    obtain ⟨p,hp⟩ := hs (point x (IsLocalRing.closedPoint _))
    obtain ⟨y,hy,-⟩ := hf.etale.lift_vClosed hb x p hp
    exact ⟨y,hy⟩
  have u : VClosed (Δ.up A) := h.ultra Δ
  have e : Δ.RepExact A Y := perfectqp hf.domain h
  refine ⟨?_, ?_, ?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := surj _ u x
    obtain ⟨ys,hy⟩ := e.reps y
    exact ⟨_,hy.app f⟩
  · intro xs
    choose ys eq using fun i => surj _ h (xs i)
    obtain ⟨y,hy⟩ := e.realize ys
    exact ⟨_,(hy.app f).congr (.of_forall eq)⟩
  intro x x' xs xs' rx rx'
  have fp := (etale_iff.mp hf.etale).2.2
  have := u.isLocal
  obtain ⟨y,rfl⟩ := surj _ u x
  obtain ⟨ys,hy,ey⟩ := rx.lift fp
  constructor
  · rintro rfl
    obtain ⟨zs,hz,ez⟩ := rx'.lift fp
    filter_upwards [ey,ez,(e.eq_iff hy hz).mp rfl] with i e₁ e₂ e₃
    rw [← e₁, ← e₂, e₃]
  · intro he
    obtain ⟨z,rfl⟩ := surj _ u x'
    obtain ⟨zs,hz,ez⟩ := rx'.lift fp
    classical
    let ws : I → pb f f A := fun i =>
      if h : f.app (ys i) = f.app (zs i) then ⟨(ys i,zs i),h⟩ else ⟨(ys i,ys i),rfl⟩
    have ww : ∀ᶠ i in Δ.f, (ws i).1 = (ys i,zs i) := by
      filter_upwards [ey,ez,he] with i e₁ e₂ e₃
      have hi : f.app (ys i) = f.app (zs i) := by rw [e₁,e₂,e₃]
      simp [ws,hi]
    have rel : Δ.RepExact A (pb f f) :=
      perfectqp (((hf.domain.rep hx f).pb_snd f).domain hf.domain) h
    obtain ⟨w,hw⟩ := rel.realize ws
    have e₁ := (e.eq_iff (hw.app (pb.fst f f)) hy).mpr (ww.mono fun _ eq => congrArg Prod.fst eq)
    have e₂ := (e.eq_iff (hw.app (pb.snd f f)) hz).mpr (ww.mono fun _ eq => congrArg Prod.snd eq)
    rw [← e₁, ← e₂]
    exact w.2

theorem ultraCharted (k : Type) [Field k] [ChartedAPI k] : UltraCharted k where
  repExact hx _ _ _ h := rep hx h
  etale_chart hx p := by
    obtain ⟨Y,f,hf,hs⟩ := hx.atlas
    obtain ⟨q,rfl⟩ := hs p
    have := hf.domain.qcSepScheme
    obtain ⟨c,r,hr⟩ := Chart.cover q
    refine ⟨_, f.app c.x, ?_, r, ?_⟩
    · have hc : ofPoint (f.app c.x) = c.ι ≫ f := by
        ext _ a
        exact (f.naturality ..).symm
      rw [hc]
      exact ChartedAPI.etale_comp c.openImm.etale hf.etale
    · rw [← hr, ptMap_point]

end OAI.NumberTheory.Langlands.AG
