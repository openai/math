module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowBasis

/-! Product formula for meadow charts. -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
    [FlatBasic k]
    {X Y Z U V W : Space k}
    {a : Z ⟶ X} {b : Z ⟶ Y} {c : W ⟶ U} {d : W ⟶ V}
    {h : W ⟶ Z}

lemma boxOp_flat {f : U ⟶ X} {g : V ⟶ Y} {i j : ℕ}
    (s : Rect a b) (t : Rect c d) (x : AbsOp X) (y : AbsOp Y)
    (hx : BRep (toPt X)) (hy : BRep (toPt Y))
    (hf : BFlat f i) (hg : BFlat g j)
    (ex : c ≫ f = h ≫ a) (ey : d ≫ g = h ≫ b) :
    boxOp t (x.chain (flatOp f)) (y.chain (flatOp g)) =
      (boxOp s x y).chain (flatOp h) := by
  obtain ⟨P,p,q,r⟩ := obtain_pb f a
  have s' : Rect p (q ≫ b) := r.paste_vert s
  obtain ⟨j,hp,hq⟩ := r.exists_lift c h ex
  have ev : d ≫ g = j ≫ (q ≫ b) := by rw [ey, ← Category.assoc,hq]
  have hu : BRep (toPt U) := hf.rep.comp hx
  have hv : BRep (toPt V) := hg.rep.comp hy
  have hz : BRep (toPt Z) := (hy.base s.flip).comp hx
  have r' := rect_factor s'.flip t.flip ev hp
  rw [← boxOp_flip t _ _ hu hv,
    boxOp_left s'.flip t.flip _ _ hy hu _ hg.rep ev hp,
    boxOp_flip s' _ _ hu hy,
    boxOp_left s s' _ _ hx hy _ hf.rep r.w rfl,
    Op.chain_assoc _ _ _ hz (hf.rep.base r) (hg.rep.base r') hq]
  congr 1
  rw [flatOp_base hf r, flatOp_base hg r']
  exact flatOp_thenAs (hf.base r) (hg.base r') hq

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground

open AG Space

variable (G : Ground) {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]
    [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k]
    [FlatBasic G.k] [G.Basis]
    {X Y Z : Space G.k}

lemma chart_split {u : ι → σ} {v : κ → σ} (e : Function.Bijective (Sum.elim u v))
    {a : Z ⟶ X} {b : Z ⟶ Y} (s : Rect a b)
    {f : X ⟶ G.meadow ι} {g : Y ⟶ G.meadow κ} {h : Z ⟶ G.meadow σ}
    (hf : OpenImm f) (hg : OpenImm g)
    (ex : a ≫ f = h ≫ meadow.reindex u) (ey : b ≫ g = h ≫ meadow.reindex v) :
    G.chartOp _ h = boxOp s (G.chartOp _ f) (G.chartOp _ g) := by
  unfold chartOp
  rw [G.meadow_split e]
  exact (boxOp_flat _ s _ _ (G.meadow_strong _).rep (G.meadow_strong _).rep
    hf.bsmooth.flat hg.bsmooth.flat ex ey).symm

lemma chart_comp {f : X ⟶ G.meadow ι} {g : Y ⟶ X}
    (hf : OpenImm f) (hg : OpenImm g) :
    (G.chartOp _ f).chain (flatOp g) = G.chartOp _ (g ≫ f) := by
  change ((G.meadowOp _).chain _).chain _ = _
  rw [Op.chain_assoc _ _ _ (G.meadow_strong _).rep hf.bsmooth.rep hg.bsmooth.rep rfl,
    flatOp_thenAs hf.bsmooth.flat hg.bsmooth.flat]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground
