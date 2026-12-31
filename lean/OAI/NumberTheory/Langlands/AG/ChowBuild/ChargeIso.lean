module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.ChargeResult
public import OAI.NumberTheory.Langlands.AG.ChowBuild.QDuality
public import OAI.NumberTheory.Langlands.AG.ChowBuild.TowerHomeo
public import OAI.NumberTheory.Langlands.AG.ChargeIsoAPI.ChargeIso
public import OAI.NumberTheory.Langlands.AG.SupCharge
public import OAI.NumberTheory.Langlands.AG.ChowHomotopy

/-!
# Calibration of charge
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild
open Space SupOp

variable {k : Type} [Field k] [ChowField k]
variable [ChowBM k] [BMLibrary k] [Biv (Space k)]
variable {X : Space k}
variable {s : Set X.Pt}

lemma Tower.sup_bijective [AffineLimitLaw] (r : Tower X) (i) {t} (ht : IsClosed t)
    (e : ptMap (r.proj i) ⁻¹' t = s) :
    Function.Bijective (pull (r.proj i) e) := by
  have := r.limit.law.qcqs
  exact (r.pe i).homotopy.bhomotopy.bijective (Carries.of_closed ht).rep (EO.change _ e)

variable [ChowCharge k] [ChargeAPI k] [MatchCharge k]
variable [QDuality k] [RedAPI k] {d : ℕ}

lemma qp_ch [QP X] (h : Smooth (toPt X)) (hd : PureDim X d) (hs : IsClosed s) :
    Function.Bijective (ch s) := by
  have := RedAPI.qp hs
  have hi := Holds.red hs
  rw [hi.carries.ch_bijective_iff,show ⇑(charge _ _) = qCharge _ _ from
    funext (MatchCharge.charge_eq hi)]
  exact QDuality.iso hi h hd

variable [WK.ContinuityAPI k] [AffineLimitLaw]

lemma Tower.iso_ch (r : Tower X)
    (h : ∀ i, Smooth (toPt (r.sys.obj i))) (hd : ∀ i, PureDim (r.sys.obj i) d)
    (hs : IsClosed s) :
    Function.Bijective (ch s) := by
  constructor
  · apply (injective_iff_map_eq_zero (ch s)).mpr
    intro x hx
    obtain ⟨i,t,ht,e,y,rfl⟩ := r.wk_lift hs x
    rw [← pull_ch ht _ e] at hx
    have : y = 0 := by
      apply (qp_ch (h i) (hd i) ht).injective
      apply (r.sup_bijective i ht e).injective
      rwa [map_zero,map_zero]
    rw [this,map_zero]
  · intro o
    obtain ⟨i⟩ := r.ne
    obtain ⟨t,ht,e⟩ := r.closed hs i
    obtain ⟨a,rfl⟩ := (r.sup_bijective i ht e).surjective o
    obtain ⟨y,rfl⟩ := (qp_ch (h i) (hd i) ht).surjective a
    exact ⟨_,(pull_ch ht _ e y).symm⟩

variable [OrdinaryAPI k] [RootGeoAPI k]

lemma chargeIso : ChargeIsoAPI k where
  iso h hd _ _ hi := hi.ch_bijective_iff.mp (qp_ch h hd hi.closed)
  iso_perf := by
    rintro p _ _ _ X _ _ _ ⟨_,Y,_,hy,hd,m,hm⟩ _ _ hi
    obtain rfl := chow_char k p
    have := hm.isIso
    exact hi.ch_bijective_iff.mp (((twist Y).transport (inv m)).iso_ch
      (smooth_stage hy) (pure_stage hd) hi.closed)
  iso_limit := by
    intro p _ _ _ _ _ _ _ S _ _ π l pe qp h _ hd _ _ hi
    obtain rfl := chow_char k p
    exact hi.ch_bijective_iff.mp (Tower.iso_ch
      { Idx := _, sys := S, proj := π, limit := l, pe := pe, qp := qp } h hd hi.closed)

end ChowBuild
end OAI.NumberTheory.Langlands.AG
