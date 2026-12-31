module

public import OAI.NumberTheory.Langlands.AG.Pearl.MixedAPI.Mixed
public import OAI.NumberTheory.Langlands.AG.ChowBuild.TowerProof
public import OAI.NumberTheory.Langlands.AG.ChowBuild.TowerHomeo
public import OAI.NumberTheory.Langlands.AG.SmoothModel.SmoothPD
public import OAI.NumberTheory.Langlands.AG.ChargeIsoAPI.ChargeIso

/-!
# Calibration on mixed smooth spaces by passage to a tower
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Pearl

open Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [ChowCharge k]
variable [Orientation k]
variable {X Y : Space k} {d e : ℕ}


open ChowBuild SupOp
variable [ChowField k]
local notation "p" => ringChar k

variable [QPFlatAPI k] [FlatAPI k] {s : Set Y.Pt}

section
variable [ChowModelAPI k] [CycleAPI k] [ChowPointAPI k] [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]

omit [ChowCharge k] in
lemma finite_parts (m : SmoothModel p Y d) (hs : IsClosed s) (a : SupOp s) :
    ∃ b : Finset ℤ, ∀ i ∉ b, a.part i = 0 := by
  have := m.good
  obtain ⟨x,hx⟩ := m.duality
  have h := (Carries.of_closed hs).rep
  have := h (.id_horiz _)
  obtain ⟨b,hb⟩ := (GradeLaw.split Y).finite_sum_part (GradeLaw.split _) a.eval x
  refine ⟨b,fun i hi => hx.ext ?_⟩
  have hf := hb (insert i b) (Finset.subset_insert ..)
  rw [Finset.sum_insert hi, hb b le_rfl] at hf
  rw [Op.eval, Op.eval, Op.zero_act, LinearMap.zero_apply, Op.part_act a h]
  exact add_right_cancel (hf.trans (zero_add _).symm)
end

variable [OrdinaryAPI k] [AffineLimitLaw] [ChargeIsoAPI k]

local instance {α : Type} [Preorder α] [IsDirectedOrder α] (i : α) :
    IsDirectedOrder (Set.Ici i) := ⟨fun j l => by
      obtain ⟨m,h,g⟩ := exists_ge_ge j.val l.val
      exact ⟨⟨m,(show i ≤ j.val from j.property).trans h⟩,h,g⟩⟩

lemma bij_tower {t : Tower X} (m : ∀ j, BSmooth (toPt (t.sys.obj j)) d)
    {f : Y ⟶ X} (a : t.Stage f) (g : BSmooth a.g e) (hs : IsClosed s) :
    Function.Bijective (ch s) := by
  obtain ⟨b⟩ := a.family
  have h (j) := (QPFlatAPI.smooth_pt (b.stage j).obj _).mp
    ((g.base (b.refine j).sq).comp (m _))
  exact ChargeIsoAPI.iso_limit («p» := p) b.limit (fun j => (b.stage j).pe)
    (fun j => (h j).1) (fun j => (h j).2.1) (fun j => (h j).2.2)
    (Carries.of_closed hs)

variable [RootGeoAPI k] [SmoothModelAPI k]

lemma bij_twist [QP X] (m : Smooth (toPt X)) (n : PureDim X d)
    {f : Y ⟶ X.perfection p} (g : BSmooth f e) (hs : IsClosed s) :
    Function.Bijective (ch s) := by
  obtain ⟨i,_,_,_,_,_,sq,-,h⟩ := SmoothModelAPI.descend g.flat
  exact bij_tower (t := twist X)
    (fun j => letI : QP (X.rootStage p j) := (twist X).qp j
              (smooth_stage m j).bsmooth_pt (pure_stage n j))
    { i := i, obj := _, g := _, q := _, sq := sq } (h g) hs

variable (k) [ChowModelAPI k] [CycleAPI k] [ChowPointAPI k]
  [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]

theorem mixedAPI : MixedAPI k where
  gold := by
    intro q _ _ _ _ _ _ _ _ m _ g _ hs
    obtain rfl := chow_char k q
    refine ⟨finite_parts (g.smoothModel m) hs,?_⟩
    obtain ⟨_,_,_,u,v,b,h⟩ := m
    have := h.isIso
    exact bij_twist u v (g.comp (.iso (inv b))) hs

end Pearl
end OAI.NumberTheory.Langlands.AG
