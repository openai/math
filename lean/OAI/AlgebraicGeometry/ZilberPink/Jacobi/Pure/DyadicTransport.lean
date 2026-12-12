module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Pure.Prime
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.PeriodQuotientBasic
import OAI.AlgebraicGeometry.ZilberPink.AG.QDescent

/-!
# Dyadic transport exists for pure prime atoms
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Pure

open OAI.NumberTheory.Transcendence Pink PurePeriod AG Jacobi.Dyadic Set

variable {s : PureDomain} {U V : PeriodQuotient s} [QForm U.X] [QForm V.X]

lemma arrow_qmorph {g} (a : U.Arrow V g) (hg : g ∈ s.H)
    (hu : HasPeriodAtlas U) (hv : HasPeriodAtlas V) : QMorph a.map := by
  have d := U.dense_cm
  have z : zcl (U.p '' s.cm) = univ :=
    eq_univ_of_forall fun x => closure_minimal subset_zcl zc_zcl.isClosed (d x)
  apply qmorph_of_qpt_dense a.morph z
  rintro _ ⟨x,hx,rfl⟩
  rw [a.eqn]
  exact ⟨hu.cm _ hx, hv.cm _ (s.cm_stable _ hg hx)⟩

lemma knotted [PureDescent] (hv : HasPeriodAtlas V) (h : ∀ g ∈ s.H, CompleteHecke V g) : HeckeSpread V := by
  intro t
  obtain ⟨E,b,sat,f,-⟩ := h t.val t.property
  obtain ⟨_,hu⟩ := PureDescent.main E.U b
  exact ⟨{E with
    cm := hu.cm
    ql := arrow_qmorph E.fst (s.H.one_mem) hu hv
    qr := arrow_qmorph E.snd t.property hu hv
    sat := sat
    finite := ⟨f⟩ }⟩

variable {m : PointedDomain} [DomainLaws] [PureDomainLaws] [PureDescent]
    (hp : m.Prime) (S : System) {L : m.Level} (hc : m.IntegralNeat L)

theorem transport [QForm (hp.venue S hc).X] (small : L.val ≤ (blue m).val)
    (lit : HasPeriodAtlas (hp.venue S hc)) :
    Nonempty (Shell (hp.venue S hc) (dyadic m) (K m.P)) :=
  shell _ _ _ (knotted lit (fun _ => hp.hecke S hc)) (prime_crate hp S hc small)

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Pure
