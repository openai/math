module

public import OAI.NumberTheory.Langlands.AR.Warehouse
public import OAI.NumberTheory.Langlands.GenerationSylv
public import OAI.NumberTheory.Langlands.GenerationAPI
import OAI.NumberTheory.Langlands.Panel.PanelRuleBasic
import OAI.NumberTheory.Langlands.AR.Tariff.TariffPort
import OAI.NumberTheory.Langlands.AbelRebase

/-!
# Realization of restriction maps (fixed window)

* `AR.warehouseThm`: realize the stabilized tariff rank, and extend panel
  operators/pricings from generators.
-/

namespace OAI.NumberTheory.Langlands.AR

open scoped Ac

section Extend

variable [GenerationAPI]
    {A A' C D : Ac.{0}}
    [Abel C] [Measured C] [Abel D] [Measured D]
    {M : AF A C} {N : AF A' D} {F : AF A A'} {J : AF C D}
    {Ω : Type} {L : Panel.Law Ω} {q : Panel.Action Ω F}

private theorem extend (hM : M.Generates) (hJ : J.Exact)
    (e : AI (F.seq N) (M.seq J))
    (hq : q.Algebraic)
    (hp : ∀ ⦃w r⦄, L.Prices w r → ∀ ⦃X Y⦄ (f : Mor X Y),
      (len D).rk (N.map (F.map f ≫ₐ (q.eval w).app Y)) = (len C).rk (M.map f) * r) :
    ∃ p : Panel.Action Ω J, p.Algebraic ∧ p.Prices L ∧
      ∀ g X, N.map ((q g).app X) ≫ₐ (e.app X).hom = (e.app X).hom ≫ₐ (p g).app (M X) := by
  choose p hp' using fun g => (hM.naturals D).lift hJ hJ
    (e.inv.seq (((q g).post N).seq e.hom))
  change Panel.Action Ω J at p
  have sq g X : N.map ((q g).app X) ≫ₐ (e.app X).hom = (e.app X).hom ≫ₐ (p g).app (M X) := by
    rw [hp', AT.seq_app]
    change _ = _ ≫ₐ (e.app X).inv ≫ₐ _
    rw [← Mor.seq_assoc, IsoA.hom_inv, Mor.aid_seq]
    rfl
  have word w X : N.map ((q.eval w).app X) ≫ₐ (e.app X).hom =
      (e.app X).hom ≫ₐ (p.eval w).app (M X) :=
    q.square p N (.id D) (e.app X).hom (fun g => sq g X) w
  have ha : p.Algebraic := by
    intro x y h
    refine (hM.naturals D).eq hJ hJ _ _ fun X => ?_
    apply (e.app X).hom_isIso.cancel_left.mp
    rw [← word, ← word, hq h]
  refine ⟨p, ha, ?_, sq⟩
  intro w r h
  let ℓ := (p.eval w).projLength (len D) hJ (ha.idem h)
  let ℓ' : Length C ℝ :=
    { toFun := fun X => len C X * r
      zero := by rw [Length.zero, zero_mul]
      add := fun s => by rw [(len C).add s, add_mul]
      nonneg := fun X => mul_nonneg ((len C).nonneg X) h.bounds.1 }
  suffices ℓ = ℓ' from fun X => congrArg (fun l : Length C ℝ => l X) this
  apply hM.eq_lengths
  intro X Y f
  have sqf : N.map (F.map f) ≫ₐ (e.app Y).hom =
      (e.app X).hom ≫ₐ J.map (M.map f) :=
    e.natural f
  unfold ℓ
  rw [AT.projLength_rk, ← Length.rk_epic_seq _ (e.app X).hom_epic,
    ← Mor.seq_assoc, ← sqf, Mor.seq_assoc, ← word, ← Mor.seq_assoc,
    ← N.map_seq, Length.rk_seq_monic _ _ (e.app Y).hom_monic, hp h]
  rfl

end Extend

public theorem warehouseThm [IsSylv.Realization.{0}] [HasRealizations.{0}] [GenerationAPI] :
    WarehouseThm := by
  intro I V Ω n _ p Z L h
  choose C ab meas M hg he using fun i => (p.stable h i).isSylv.exists_abel
  refine ⟨fun i => p.depot (M i), fun i => p.realizes h i (he i), fun i => ?_⟩
  let hv := h.tower.valid i
  obtain ⟨J, hJ, ⟨e⟩⟩ := (hg i).lift_one ((p.up hv).seq (M (i+1))) (by
    intro X Y f; rw [AF.seq_map, he, he, Tariff.rank_up])
  obtain ⟨a, ha, hp, sq⟩ := extend (L := L) (hg i) hJ.exact e.symm (p.play_algebraic hv) (by
    intro w r hw X Y f; rw [he, he, p.rank_play h i hw])
  exact ⟨_, p.portBridge_links hv a e.symm hJ ha hp sq⟩

end OAI.NumberTheory.Langlands.AR
