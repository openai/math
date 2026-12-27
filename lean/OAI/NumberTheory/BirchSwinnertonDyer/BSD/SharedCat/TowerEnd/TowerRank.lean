module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEnd.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.JumpProbe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthInf.FiniteMetric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ProbeHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEndBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEnd.Sat

/-! # Rank completeness of towers

For a matrix sheaf and rank probe we show:
* T₂, closed embedding into measured arrows at all levels
* completeness
* continuity of actions on measured sections of any regular slot.

`Setting` collects the relevant properties of a matrix sheaf.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter Topology

namespace BSD.SharedCat.TowerEnd
open P2 QSlot
open scoped ERankMetric

variable {I : Type} [Finite I] [LinearOrder I]
  {W : Type} [AddCommGroup W] [PartialOrder W]
  {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {M : Type*} [Category* M] [Preadditive M]
  {A : Type*} [Category* A] [Abelian A] [LengthInf A]

structure Setting (r : RayData I W T) (P : Obj M ⥤ A) (X : Sh I T (Obj M)) : Prop where
  left : PreservesFiniteLimits P
  right : PreservesFiniteColimits P
  measures : PMatProbe P
  full : (reps M).Full
  mat {ps} : Regular X ps → IsPMat r (QSlot X ps)
  epi {ps} : Regular X ps → ∀ᶠ t in r.high, Epi ((Γmap (π X ps)).app t)
  regular_level {ps} : Regular X ps → ∀ n, Regular X (level ps n)


variable {P : Obj M ⥤ A} {r : RayData I W T} {X : Sh I T (Obj M)}
  {ps qs us : List (Cut T)}

omit [Finite I] [LinearOrder I] [AddCommGroup T] [IsOrderedAddMonoid T] in
private lemma Γmap_comp_app {Y Z : Sh I T (Obj M)} (f : X ⟶ Y) (g : Y ⟶ Z) (t : T) :
    (Γmap (f ≫ g)).app t = (Γmap f).app t ≫ (Γmap g).app t :=
  (sections I _).map_comp _ _

omit [LinearOrder I] in
@[reassoc] theorem res_gamma (a : TowerEnd X ps) (hq : Live X ps qs) (h : Restr X qs us) (t : T) :
    (Γmap (res X _ _ h)).app t ≫ (gamma us (hq.res h) t a).coeHom =
      (gamma qs hq t a).coeHom ≫ (Γmap (res X _ _ h)).app t := by
  rw [gamma_coeHom, gamma_coeHom, ← Γmap_comp_app, ← Γmap_comp_app]
  exact congrArg (fun f => (Γmap f).app t) (res_slot ..)

namespace Setting

variable (S : Setting r P X)
include S

theorem epi_res (hu : Regular X us) (h : Restr X qs us) :
    ∀ᶠ t in r.high, Epi ((Γmap (res X _ _ h)).app t) := by
  filter_upwards [S.epi hu] with t ht
  rw [← π_res X _ _ h, Γmap_comp_app] at ht
  exact epi_of_epi ((Γmap (π X qs)).app t) _

variable [IsDirectedOrder W]

theorem finite (hu : Regular X us) (t : T) : elen (P.obj ((Γ (QSlot X us)).obj t)) ≠ ⊤ :=
  have := S.left
  S.measures.finite_Γ (S.mat hu) t


variable [P.Additive]

/-- No regularity assumption on the tower itself is needed. -/
theorem continuous_probe (hu : Regular X us) (hl : Live X ps us) (t : T) :
    letI := rank P X ps
    Continuous (probe P us hl t) := by
  have := S.left
  have := S.right
  let := rank P X ps
  obtain ⟨n,hn⟩ := hl.exists_level
  rw [continuous_iff_continuousAt]
  intro a
  suffices ∀ᶠ t in r.high,
      Tendsto (fun b => P.map (gamma us hl t b).coeHom) (𝓝 a) (𝓝 (P.map (gamma us hl t a).coeHom)) from
    (S.mat hu).toIsWeak.tendsto_high (f := fun b => Γmap (slot us hl b).coeHom)
      (g := Γmap (slot us hl a).coeHom) this t
  filter_upwards [S.epi_res hu hn] with d hd
  rw [← ERankMetric.tendsto_pre_iff (P.map ((Γmap (res X _ _ hn)).app d))]
  simp_rw [← P.map_comp, res_gamma _ (.level X ps n) hn, P.map_comp]
  apply ERankMetric.tendsto_post
  exact (continuous_level P n d).tendsto a

theorem continuous_restrict (hq : Regular X qs) (h : ∀ rs, Live X qs rs → Live X ps rs) :
    letI := rank P X ps
    letI := rank P X qs
    Continuous (restrict h) := by
  let := rank P X ps
  let := rank P X qs
  apply continuous_iff_continuousAt.mpr
  intro a
  apply (tendsto_rank_iff P ..).mpr
  intro n t
  exact (S.continuous_probe (S.regular_level hq n) (h _ (.level X qs n)) t).tendsto a


theorem continuous_widen (hq : Regular X qs) (h : ps ⊆ qs) :
    letI := rank P X ps
    letI := rank P X qs
    Continuous (widen (F := X) h) :=
  S.continuous_restrict hq _

variable [IsOrderedAddMonoid W]

lemma slot_ext_high (hu : Regular X us) {hl : Live X ps us} {a b : TowerEnd X ps}
    (h : ∀ᶠ t in r.high, probe P us hl t a = probe P us hl t b) :
    slot us hl a = slot us hl b := by
  have := S.full
  exact S.measures.hom_ext (S.mat hu) (S.mat hu) h

variable (hp : Regular X ps)
include hp

theorem injective : Function.Injective (allLevels P X ps) :=
  fun _ _ h => TowerEnd.ext fun n =>
    S.slot_ext_high (S.regular_level hp n) (Eventually.of_forall fun t => congrFun h (n,t))


theorem closed_range : IsClosed (Set.range (allLevels P X ps)) := by
  have := S.left
  have := S.full
  rw [isClosed_iff_frequently]
  intro f hf
  let l := comap (allLevels P X ps) (𝓝 f)
  have : l.NeBot := comap_neBot_iff_frequently.mpr hf
  have ht (n : ℕ) (t : T) :
      Tendsto (fun a : TowerEnd X ps => P.map ((Γmap (atLevel n a).coeHom).app t)) l
        (𝓝 (f (n,t)).coeHom) :=
    tendsto_pi_nhds.mp (show Tendsto (allLevels P X ps) l (𝓝 f) from tendsto_comap) (n,t)
  have hm n := S.mat (S.regular_level hp n)
  choose g hg using fun n => S.measures.exists_of_tendsto (hm n) (hm n) l _ _ (ht n)
  suffices ∃ a : TowerEnd X ps, ∀ n, (atLevel n a).coeHom = g n by
    obtain ⟨a,ha⟩ := this
    refine ⟨a, funext (fun (n,t) => ?_)⟩
    change P.map ((Γmap (atLevel n a).coeHom).app t) = (f (n,t)).coeHom
    rw [ha,hg]
  apply exists_levels
  intro n m hnm
  rw [descend_eq_iff]
  apply S.measures.hom_ext (hm m) (hm n)
  filter_upwards with t
  rw [Γmap_comp_app, Γmap_comp_app, P.map_comp, P.map_comp, hg, hg]
  refine tendsto_nhds_unique_of_eventuallyEq (ERankMetric.tendsto_pre (ht n t) _)
    (ERankMetric.tendsto_post (ht m t) _) ?_
  filter_upwards with a
  rw [← P.map_comp, ← P.map_comp]
  exact congrArg _ (res_gamma a (.level X ps m) _ t)


theorem closedEmbedding :
    letI := rank P X ps
    IsClosedEmbedding (allLevels P X ps) := by
  let := rank P X ps
  exact ⟨⟨(inducing P).isInducing, S.injective hp⟩, S.closed_range hp⟩

theorem t2 :
    letI := rank P X ps
    T2Space (TowerEnd X ps) := by
  let := rank P X ps
  exact (S.closedEmbedding hp).isEmbedding.t2Space

theorem complete [Length.Complete (LengthInf.Fin A)] :
    letI := rank P X ps
    CompleteSpace (TowerEnd X ps) := by
  let := rank P X ps
  have aux (Y : A) (hy : elen Y ≠ ⊤) : CompleteSpace (End Y) := by
    have := LengthInf.complete_fin_iff.mp inferInstance (Y ⊞ Y) (by simp [hy])
    infer_instance
  have (nt : ℕ × T) :
      CompleteSpace (End (P.obj ((Γ (QSlot X (level ps nt.1))).obj nt.2))) :=
    aux _ (S.finite (S.regular_level hp nt.1) nt.2)
  exact (inducing P).completeSpace (S.closed_range hp).isComplete


private lemma commSat_iff {d : T} (f : Sat X X d) (a : TowerEnd X ps) :
    CommSat a f ↔ ∀ n t,
      P.map ((f.qslot (level ps n)).Γ.app t _ le_rfl) ≫
        (probe P _ (.level X ps n) (t+d) a).coeHom =
      (probe P _ (.level X ps n) t a).coeHom ≫
        P.map ((f.qslot (level ps n)).Γ.app t _ le_rfl) := by
  constructor
  · intro h n t
    have k := congrArg (fun g => P.map (g.Γ.app t _ le_rfl)) (h _ (.level X ps n))
    rw [Sat.Γ_append, Sat.Γ_prepend, Sat.append_app, Sat.prepend_app,
      P.map_comp, P.map_comp] at k
    exact k
  · intro h
    apply CommSat.of_levels
    intro n
    dsimp only
    have := S.full
    have hm := S.mat (S.regular_level hp n)
    apply S.measures.sat_ext hm hm
    filter_upwards with t
    rw [Sat.Γ_append, Sat.Γ_prepend, Sat.append_app, Sat.prepend_app,
      P.map_comp, P.map_comp]
    exact h n t

theorem isClosed_commSat {d : T} (f : Sat X X d) :
    letI := rank P X ps
    IsClosed {a : TowerEnd X ps | CommSat a f} := by
  let := rank P X ps
  simp_rw [S.commSat_iff hp, _root_.Set.ofPred_forall]
  exact isClosed_iInter fun n => isClosed_iInter fun t =>
    isClosed_eq
      ((ERankMetric.lipschitzWith_pre _).continuous.comp (continuous_level P n (t+d)))
      ((ERankMetric.lipschitzWith_post _).continuous.comp (continuous_level P n t))

omit hp


theorem isClosed_comm (hr : Regular X (ps ++ qs)) :
    letI := rank P X ps
    letI := rank P X qs
    IsClosed {a : TowerEnd X ps × TowerEnd X qs | Comm a.1 a.2} := by
  let := rank P X ps
  let := rank P X qs
  let := rank P X (ps ++ qs)
  have := S.t2 hr
  have l := S.continuous_widen hr (List.subset_append_left ps qs)
  have r := S.continuous_widen hr (List.subset_append_right ps qs)
  simp_rw [comm_iff_append]
  exact isClosed_eq ((l.comp continuous_fst).mul (r.comp continuous_snd))
    ((r.comp continuous_snd).mul (l.comp continuous_fst))

theorem isClosed_slot (hu : Regular X us) (hl : Live X ps us)
    (b : End (QSlot X us)) :
    letI := rank P X ps
    IsClosed {a | slot us hl a = b} := by
  let := rank P X ps
  have := S.full
  have (a : TowerEnd X ps) : slot us hl a = b ↔
      ∀ t, (probe P us hl t a).coeHom = P.map ((Γmap b.coeHom).app t) := by
    constructor
    · intro h t
      rw [← h]
      rfl
    · exact fun e => S.measures.hom_ext (S.mat hu) (S.mat hu) (Eventually.of_forall e)
  simp_rw [this, _root_.Set.ofPred_forall]
  exact isClosed_iInter fun t => isClosed_eq
    (show Continuous (fun a => (probe P us hl t a).coeHom) from S.continuous_probe hu hl t) continuous_const

end Setting
end BSD.SharedCat.TowerEnd

end OAI.NumberTheory.BirchSwinnertonDyer
