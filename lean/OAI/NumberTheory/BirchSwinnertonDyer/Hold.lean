module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Presents
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound.Music

/-!
# Reduction of Laurent matrices for the inventory
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Preadditive

namespace BSDSpec.Ports

variable {Δ : Type*} [Category* Δ] [Preadditive Δ]
  {V : Type*} [Fintype V] {L : V → Δ} {M Y : Δ}
  {read : ∀ v, M ⟶ L v} {π : ∀ v, L v ⟶ Y}

theorem Presents.source (h : Presents read π) {N : Δ}
    {r : ∀ v, N ⟶ L v} (e : N ⟶ M) [Epi e]
    (he : ∀ v, e ≫ read v = r v) :
    Presents r π := by
  have transfer {U : Δ} (g : ∀ v, L v ⟶ U) :
      ∑ v, read v ≫ g v = 0 ↔ ∑ v, r v ≫ g v = 0 := by
    rw [← cancel_epi e, comp_sum, Limits.comp_zero]
    simp only [← Category.assoc, he]
  exact ⟨(transfer _).mp h.1, fun g hg => h.2 _ ((transfer g).mpr hg)⟩

theorem Presents.reindex (h : Presents read π) {W : Type*}
    [Fintype W] (e : W ≃ V) :
    Presents (L := L ∘ e) (fun w => read (e w)) (fun w => π (e w)) := by
  refine ⟨(e.sum_comp (fun v => read v ≫ π v)).trans h.1, ?_⟩
  intro U f hf
  obtain ⟨g,rfl⟩ : ∃ g : ∀ v, L v ⟶ U, (fun w => g (e w)) = f :=
    (Equiv.piCongrLeft' (fun v => L v ⟶ U) e.symm).surjective f
  apply (existsUnique_congr (fun k =>
    e.symm.forall_congr_left (p := fun v => π v ≫ k = g v))).mp
  exact h.2 g ((e.sum_comp _).symm.trans hf)

end BSDSpec.Ports

namespace BSD.P4.Spec.Hold

open Limits SharedCat Depth DSeq Sound Wide Laurent BSDSpec.Ports

variable {C : Type*} [Category* C] [Preadditive C] {V : Type}
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
  {X X' : Wide V C} {c : X.Coords} {c' : X'.Coords} {s : Finset V}
  (M : Model c s 0) (N : Model c' s 0)

def π (v : s) : (X.band v).LA ⟶ M.Y := σι (X.areas s) v ≫ M.proj

def σ (v : s) : M.Y ⟶ (X.band v).LA := M.sec ≫ σπ (X.areas s) v

theorem π_move (f : X ⟶ X') (hf : f.AllowsOff s 0 0) (v : s) :
    π M v ≫ M.actY N f =
      (f.localMap v).laurent (c.band v) (c'.band v) ≫ π N v := by
  rw [π, π, Category.assoc, M.proj_actY N hf, f.σι_LA_assoc]

private theorem contract {A B : DSeq C}
    (a : A ⟶ X.LA s) (b : X.LA s ⟶ B) :
    ∑ v : s, (a ≫ σπ (X.areas s) v) ≫ σι (X.areas s) v ≫ b = a ≫ b := by
  simp_rw [Category.assoc, ← Category.assoc (σπ (X.areas s) _)]
  rw [← comp_sum, ← sum_comp, sigma_total, Category.id_comp]

theorem split : ∑ v, σ M v ≫ π M v = 𝟙 _ :=
  (contract _ _).trans M.sec_proj

theorem complex : ∑ v : s, M.exp ↑v ≫ π M v = 0 := by
  simpa only [M.incl_σπ, π] using (contract _ _).trans M.incl_proj

section
variable {D : Type*} [Category* D] [Preadditive D]
  (G : DSeq C ⥤ D) [G.Additive]

theorem split_map : ∑ v, G.map (σ M v) ≫ G.map (π M v) = 𝟙 _ := by
  simp only [← G.map_comp, ← G.map_sum, split, G.map_id]

theorem presents_map : Presents (fun v : s => G.map (M.exp v)) (fun v => G.map (π M v)) := by
  constructor
  · simp only [← G.map_comp, ← G.map_sum, complex, G.map_zero]
  intro U g hg
  let b : G.obj (X.LA s) ⟶ U := ∑ v : s, G.map (σπ (X.areas s) v) ≫ g v
  have comp : G.map M.incl ≫ b = 0 := by
    simp only [b, comp_sum, ← G.map_comp_assoc, M.incl_σπ, hg]
  have factor : G.map M.proj ≫ G.map M.sec ≫ b = b := by
    have := (congrArg G.map M.total) =≫ b
    simpa only [G.map_add, G.map_comp, G.map_id, add_comp, Category.assoc, comp,
      Limits.comp_zero, zero_add, Category.id_comp] using this
  have eq (v : s) : G.map (π M v) ≫ G.map M.sec ≫ b = g v := by
    rw [π, G.map_comp, Category.assoc, factor]
    simp only [b, comp_sum, ← G.map_comp_assoc]
    rw [Finset.sum_eq_single v]
    · rw [σι_σπ, G.map_id, Category.id_comp]
    · intro w _ h
      rw [σι_σπ_ne _ h.symm, G.map_zero, zero_comp]
    · simp
  refine ⟨_, eq, fun h hh => ?_⟩
  rw [← Category.id_comp h, ← Category.id_comp (G.map M.sec ≫ b), ← split_map]
  simp only [sum_comp, Category.assoc, hh, eq]

end

open scoped ERankMetric

variable {D : Type*} [Category* D] [Abelian D]
  [LengthInf D] [HasLimitsOfSize.{0,0} D] [HasColimitsOfSize.{0,0} D]
  [AB5OfSize.{0,0} D] [SubobjectComplete D] [LengthInf.Continuous D]
  (F : C ⥤ D) [F.Additive]

def reduce : DSeq C ⥤ D where
  obj T := tape (T.map F.obj)
  map f := drum (f.map F)
  map_id _ := by rw [DSeq.Hom.map_id, drum_id]
  map_comp f g := by rw [DSeq.Hom.map_comp, drum_drum]

instance : (reduce F).Additive where
  map_add := by
    intro _ _ f g
    simp only [reduce, DSeq.Hom.map_add, drum_add]

variable (hX : X.CanPush F) (hY : X'.CanPush F)

theorem presents :
    Presents
      (fun v : s => (X.push F hX).loc s v ≫ (la ((c.push F hX).band v)).inv)
      (fun v => (reduce F).map (π M v)) := by
  refine (presents_map M (reduce F)).source (music (M.push F hX)).inv (fun v => ?_)
  erw [Iso.inv_comp_eq, music_loc_assoc, Iso.hom_inv_id, Category.comp_id, M.push_exp F hX]
  rfl

theorem square (f : X ⟶ X') (hf : f.AllowsOff s 0 0) (v : s) :
    (reduce F).map (π M v) ≫ (reduce F).map (M.actY N f) =
      (reduce F).map ((f.localMap v).laurent (c.band v) (c'.band v)) ≫
        (reduce F).map (π N v) := by
  rw [← Functor.map_comp, ← Functor.map_comp, π_move M N f hf]

theorem depth {B : Band D} (e : B.Coords) (k : ℤ) :
    Subobject.push (la e).inv (B.depth k) = imageSubobject (above B.LA k) := by
  rw [← above_la e, Subobject.image_comp, ← Subobject.push_comp,
    Iso.hom_inv_id, Subobject.push_id]

variable {B B' : Band C} (hB : B.CanPush F) (hB' : B'.CanPush F)
  (d : B.Coords) (d' : B'.Coords)

theorem move (m : B ⟶ B') :
    (la (d.push F hB)).inv ≫ drum ((m.laurent d d').map F) =
      (m.push F hB hB').mapL ≫ (la (d'.push F hB')).inv := by
  erw [Iso.eq_comp_inv, Category.assoc, Iso.inv_comp_eq,
    ← m.push_laurent F hB hB' d d', drum_la]

theorem melt (G : C ⥤ D) [G.Additive] (u : F ⟶ G) (hg : B.CanPush G) :
    (la (d.push F hB)).inv ≫ scale (S := B.LA.toShape) (fun i => u.app (B.LA.obj i)) =
      (Band.pushNat u hB hg).mapL ≫ (la (d.push G hg)).inv := by
  erw [Iso.eq_comp_inv, Category.assoc, Iso.inv_comp_eq, ← drum_diag]
  change drum (B.LA.mapNat u) ≫ _ = _
  erw [← Band.pushNat_laurent u hB hg d, drum_la]

end BSD.P4.Spec.Hold

end OAI.NumberTheory.BirchSwinnertonDyer
