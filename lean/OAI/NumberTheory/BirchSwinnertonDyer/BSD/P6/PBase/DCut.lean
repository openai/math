module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Precision.Stable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Standard depth-D precision
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol

universe w w' v u₀

namespace BSD.P6

open Log SharedCat

namespace PBase

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C]
variable {I : Type*} {W : C} (b : PBase W I)

/-- Adjoin a natural depth/precision coordinate, counted logarithmically. -/
@[instance_reducible] def D : PBase W (I × ℕ) :=
  b.pull Prod.fst (fun p => |b.u p.1| + ell p.2) (by growth_bound)

instance [b.Simple] : b.D.Simple := by unfold D; infer_instance

lemma canD : b.CanReindex b.D Prod.fst := b.can_pull ..

@[simp] lemma D_u : b.D.u = fun p => |b.u p.1| + ell p.2 := rfl

/-- Standard depth. -/
def depth : PLevel b.D.u :=
  ⟨Prod.snd, by rw [D_u]; growth_bound⟩

@[simp] lemma depth_apply (p) : b.depth p = p.2 := rfl

/-- Standard precision (D), positive PM regime. -/
abbrev Pos : Precision b.D where
  prec p := p.2
  prec_nonneg _ := Nat.cast_nonneg _
  moderate := b.depth.moderate
  bi := false

/-- Standard precision (D), bilateral PM regime. -/
abbrev Bil : Precision b.D := { b.Pos with bi := true }

variable [CostLinear ℝ C]

lemma positive : b.Pos.Change b.Bil id :=
  .of_le (can_id _) (by simp) (fun _ => le_rfl)

abbrev toD : PCat b ⥤ PCat b.D := PCat.reindex b.canD


section
variable [b.Simple]

omit [CostLinear ℝ C] in
lemma depth_pays :
    ∃ c, 0 < c ∧ ∀ i, c * i.2 * b.D.rate i ≤ b.depth i := by
  obtain ⟨K,hK⟩ := b.D.bounded_rate
  let L := max 1 K
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L⁻¹, by positivity, fun i => ?_⟩
  rw [mul_assoc, depth_apply, ← div_eq_inv_mul, div_le_iff₀ hL]
  exact mul_le_mul_of_nonneg_left ((hK i).trans (le_max_right ..)) (by positivity)

lemma Pos_stable {X Y : PCat b.D} {f : X ⟶ Y} (hf : Forward f) :
    b.Pos.Stable b.depth b.depth f := by
  obtain ⟨_,hc,h⟩ := b.depth_pays
  exact Precision.stable_forward hf le_rfl hc h

/-- Cut a family at depth and precision D. -/
@[instance_reducible] def Dcut : FCat b ⥤ b.Pos.Cat where
  obj X := b.Pos.obj (b.toD.obj X.obj) b.depth
  map f := b.Pos.cut b.depth b.depth (b.toD.map f.hom)
    (b.Pos_stable (f.forward.map _)).ok
  map_id _ := rfl
  map_comp f g :=
    (b.Pos_stable (g.forward.map b.toD)).cut_comp (b.Pos_stable (f.forward.map b.toD)).ok

instance : b.Dcut.Additive where map_add := rfl

end


section

variable {b} {J : Type*} {c : PBase W J} {r : J → I}

omit [CostLinear ℝ C] in
lemma CanReindex.D (hr : b.CanReindex c r) :
    b.D.CanReindex c.D (Prod.map r id) := by
  obtain ⟨K,hK⟩ := hr.rate
  obtain ⟨L,hL⟩ := hr.roof
  refine ⟨?_, fun _ => hr.supp _, ⟨K,fun _ => hK _⟩, ⟨L,fun _ => hL _⟩⟩
  rw [PBase.D_u,PBase.D_u]
  have := hr.param
  simp only [Prod.map_fst, Prod.map_snd, id_eq]
  growth_bound

lemma CanReindex.pos (hr : b.CanReindex c r) :
    b.Pos.Change c.Pos (Prod.map r id) :=
  .of_le hr.D id (fun _ => le_rfl)

lemma CanReindex.bil (hr : b.CanReindex c r) :
    b.Bil.Change c.Bil (Prod.map r id) :=
  .of_le hr.D id (fun _ => le_rfl)

lemma reindex_Dcut [b.Simple] [c.Simple] (hr : b.CanReindex c r) :
    FCat.map (PCat.reindex hr) ⋙ c.Dcut = b.Dcut ⋙ hr.pos.functor := rfl

end

section

omit [CostLinear ℝ C] in
lemma can_succ : b.D.CanReindex b.D (Prod.map id Nat.succ) := by
  refine { can_id b.D with param := ?_ }
  rw [D_u]
  simp only [Prod.map_fst, Prod.map_snd, id_eq, Nat.cast_succ]
  growth_bound


lemma adj : b.Pos.Change b.Pos (Prod.map id Nat.succ) :=
  .of_le b.can_succ id (fun _ => Nat.cast_le.mpr (Nat.le_succ _))

abbrev nextDepth : PLevel b.D.u :=
  b.depth.reindex b.can_succ

/-- Projection from the next level. -/
def adjπ [b.Simple] : b.Dcut ⋙ b.adj.functor ⟶ b.Dcut where
  app X := b.Pos.π (b.toD.obj X.obj) b.nextDepth b.depth
  naturality _ _ f :=
    have s := b.Pos_stable (f.forward.map b.toD)
    have h : b.depth ≤ b.nextDepth := fun _ => Nat.le_succ _
    (b.Pos.cut_π (d := b.nextDepth) s.ok h).trans (s.stable _).symm

end

end PBase
end BSD.P6

end OAI.NumberTheory.BirchSwinnertonDyer
