module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Graph

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

namespace Plan
variable (E : Plan a)

/-- Compress cold plan to stamp via two splits: see `Plan.depicts`. -/
def mint : Stamp a :=
  (E.load.sortK E.probe).batch.sortI E.read

@[legal] theorem legal_mint : Legal (@mint z) := by unfold mint; legal

theorem ready_mint : E.mint.Ready :=
  Batch.Ready.sortI (E.ready_load.sortK _) _

theorem sale_mint (ω : Oracle.Eye) :
    E.mint.batch.sale ω E.ready_mint = (Slice ω (cold z)).zone E := by
  unfold mint
  rw [Batch.sale_sortI _ _ _ (E.ready_load.sortK _), E.load.sale_sortK _ _ E.ready_load]
  exact (((E.load.shows _ _ E.ready_load).ker E.probe).image E.read).eq (E.depicts ω).shows

theorem zone_mint : E.mint.batch.zone E.ready_mint = (Lab.cold z).zone E :=
  sale_mint ..
end Plan

/-- Thus all cold zones by stamps, even on plots. -/
theorem present_stamp {P : Obj} [Testable P] {a : P → z.sig.Wire}
    {U : ∀ p, (C z).Zone (a p)} (ha : Legal a) (hu : Legal U) :
    ∃ (s : ∀ p, Stamp (a p)) (h : ∀ p, (s p).Ready), Legal s ∧
      U = fun p => (s p).batch.zone (h p) := by
  obtain ⟨E,e,rfl⟩ := (Lab.cold z).present hu
  exact ⟨_,fun p => (E p).ready_mint,by legal,funext fun p => (E p).zone_mint.symm⟩

theorem present_batch {P : Obj} [Testable P] {a : P → z.sig.Wire}
    {U : ∀ p, (C z).Zone (a p)} (ha : Legal a) (hu : Legal U) :
    ∃ (x : ∀ p, Batch (a p)) (h : ∀ p, (x p).Ready), Legal x ∧
      U = fun p => (x p).zone (h p) := by
  obtain ⟨s,h,hs,rfl⟩ := present_stamp ha hu
  exact ⟨_,h,by legal,rfl⟩

theorem rep_stamp (U : (C z).Zone a) :
    ∃ (s : Stamp a) (h : s.Ready), U = s.batch.zone h :=
  let ⟨E,e⟩ := (Lab.cold z).rep U
  ⟨_,E.ready_mint,e.trans E.zone_mint.symm⟩

def emblem (U : (C z).Zone a) := (rep_stamp U).choose

theorem emblem_ready (U : (C z).Zone a) : (emblem U).Ready :=
  (rep_stamp U).choose_spec.choose

@[simp] theorem zone_emblem (U : (C z).Zone a) :
    (emblem U).batch.zone (emblem_ready U) = U :=
  (rep_stamp U).choose_spec.choose_spec.symm

theorem rep (U : (C z).Zone a) :
    ∃ (x : Batch a) (h : x.Ready), U = x.zone h :=
  ⟨_,_,(zone_emblem U).symm⟩

theorem vol_bound (U : (C z).Zone a) : U.dim ≤ z.G.res (z.sz a) := by
  obtain ⟨x,h,rfl⟩ := rep U
  rw [Batch.zone,Batch.sale_dim]
  exact x.rate_le h _
