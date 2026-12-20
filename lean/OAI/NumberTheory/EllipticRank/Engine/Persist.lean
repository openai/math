module
public import OAI.NumberTheory.EllipticRank.Engine.Validity

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX
variable {s : AlphabetH} {G : Scale} {B : Budget G s}
  {a : Target s} {M : Market B} {g h k : Guard s}
variable {o : Obs G}
variable {i j : Owner s} {D E : Board s}

namespace Market

/-- One-owner noninterference. -/
theorem Certified.persist (cj : M.Certified o j) (hg : B.Ok g) (hh : B.Ok h)
    (paid : j.parents.jobs ≤ g) (pg : g.On j.areaᶜ) (ph : h.On j.areaᶜ) :
    o.Vanish (M.delta (g ⊔ j.job) h - M.delta g h) := by
  have l := M.shrink (hg.sup cj.ok) hh le_sup_left
  have cap : M.cost j.localJob ≤ M.delta (g ⊔ h) j.job :=
    le_sub_iff_add_le'.mpr (M.triangle (hg.sup hh) cj.ok (Guard.on_sup.mpr ⟨pg,ph⟩))
  have u := M.shrink hg cj.ok paid
  have e : M.delta (g ⊔ h) j.job - M.delta g j.job =
      M.delta (g ⊔ j.job) h - M.delta g h := by
    unfold delta; rw [sup_right_comm]; ring
  rtrop only [l,cap,u,e,cj.fee]

namespace Valid

/-- Persist a test across a board extension, if the test
doesn't use the new memory. -/
theorem persist (p : M.Valid o D) (q : M.Valid o E) (l : D ≤ E)
    (hg : B.Ok g) (pg : ∀ j : Owner s, j ∈ E → j ∉ D → g.On j.areaᶜ) :
    o.Vanish (M.delta E.jobs g - M.delta D.jobs g) := by
  have ok (r : Board s) (k : r ≤ E) := q.ok.down (Board.jobs_mono (sup_le l k))
  have e := sweep o E q.light (opack Owner.level)
    (fun r k => M.pay _ ((ok r k).sup hg) - M.pay _ (ok r k)) (by
      intro r k j m n below above
      change o.Vanish (M.delta (D ⊔ (r ⊔ {j})).jobs g - M.delta (D ⊔ r).jobs g)
      rw [← sup_assoc]
      by_cases v : j ∈ D ⊔ r
      · rw [sup_eq_left.mpr (only_iff.mpr v),sub_self]; rtrop
      simp only [show ∀ j : Owner s, opack Owner.level j = j.level by standardize; intros; rfl]
        at below above
      have incl (i : Owner s) (w : i ∈ E) (a : i.level ≤ Owner.level j) :
          i.parents ≤ r :=
        fun t ht => below t (q.closed _ w ht) (((q.cert w).lower t ht).trans_le a)
      have closed : Board.Closed r := fun i w => incl i (k w) (above i w)
      have prior := p.sup (q.down closed k)
      rw [Board.jobs_sup,Board.jobs_only]
      exact (q.cert m).persist prior.ok hg
        (Board.jobs_mono ((incl _ m le_rfl).trans le_sup_right))
        (prior.place.mono (Board.area_miss v))
        (pg j m (fun hj => v (mem_sup.mpr (.inl hj)))))
  unfold pay at e
  rw [sup_eq_right.mpr l,sup_bot_eq] at e
  exact e

theorem descend (p : M.Valid o D) (q : M.Valid o E) (l : D ≤ E)
    (pg : g.On D.area) (k : M.Knows o E.jobs g) :
    M.Knows o D.jobs g :=
  ⟨p.ok,k.right,by
    rtrop only [k.bill,p.persist q l k.right (fun _ _ n => pg.mono (Board.area_miss n))]⟩
