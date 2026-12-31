module

public import OAI.NumberTheory.Langlands.AG.Op.Columns
public import OAI.NumberTheory.Langlands.AG.Op.OverProj

/-!
# Exterior products of columns built by capping
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Op

open Set _root_.CategoryTheory AG Space

variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)]
  {X Y : Space k} {f : Y ⟶ X}

lemma capOut_base {U V : Space k} {i : U ⟶ X} {j : V ⟶ Y} {g : V ⟶ U}
    (s : IsPullback j g f i) (rf : BRep f)
    (a : A Y) (x : Op f) :
    (capOut a _ x).base s = capOut (A.pull j a) _ (x.base s) :=
  thenAs_base x a rf (.id _) s (.id_vert j) rfl s

lemma outer_capOut {X' Y' : Space k} {f' : Y' ⟶ X'}
    (rf : BRep f) (rf' : BRep f') (a : A Y) (b : A Y')
    (x : Op f) (y : Op f') :
    (capOut a _ x).outer (capOut b _ y) =
      capOut (A.pull prod.fst a * A.pull prod.snd b) _ (x.outer y) := by
  rw [mul_comm]
  exact outer_thenAs x y a b rf rf' (.id _) (.id _) rfl rfl

lemma capOut_thenAs {Z : Space k} {g : Z ⟶ Y} {l : Z ⟶ X}
    (rf : BRep f) (rg : BRep g) (a : A Y) (x : Op f) (y : Op g)
    (e : g ≫ f = l) :
    (capOut a _ x).thenAs y e = capOut (A.pull g a) _ (x.thenAs y e) := by
  rw [← thenAs_capOut rf rg, ← capIn_eq_capOut rg]
  exact assoc x a y rf (.id _) rg rfl e rfl e

lemma capOut_one (rf : BRep f) (x : Op f) : capOut 1 _ x = x := thenAs_unit x rf

lemma ProjLaw.columns {r : ℕ} {o : Op f} {ξ : A Y}
    (h : ProjLaw o ξ r) :
    Columns (fun i : Fin r => capOut (ξ^i.val) _ o) where
  rep := h.proper.rep
  bij {U V} _ _ _ _ _ s := by
    simp only [capOut_act _ h.proper.rep]
    let v := projPut o ξ s
    change Function.Bijective (fun x : Fin r → CH U => ∑ i : Fin r, v i (x i))
    constructor
    · intro x y e
      dsimp only at e
      let lift (x : Fin r → CH U) (j : ℕ) := if h : j < r then x ⟨j,h⟩ else 0
      have d (x : Fin r → CH U) : (∑ i : Fin r, v i (x i)) = ∑ i ∈ Finset.range r, v i (lift x i) := by
        rw [← Fin.sum_univ_eq_sum_range]
        simp [lift]
      rw [d,d] at e
      funext i
      simpa [lift] using (h.basis s).injective e i i.isLt
    · intro x
      obtain ⟨a,e⟩ := (h.basis s).spanning x
      rw [← Fin.sum_univ_eq_sum_range] at e
      exact ⟨fun i => a i,e⟩

lemma Columns.equivCap {I : Type} [Fintype I]
    {o : Op f} {c : I → A Y}
    {Z : Space k} {g : Z ⟶ Y} {l : Z ⟶ X}
    (h : Columns (fun i => capOut (c i) _ o)) (e : g ≫ f = l)
    (hg : BEquiv g) :
    Columns (fun i => capOut (A.pull g (c i)) _ (o.thenAs hg.op e)) := by
  have := (h.comp (Columns.equiv (I := Unit) hg) e).reindex (Equiv.prodPUnit I).symm
  simp only [capOut_thenAs h.rep hg.proper.rep] at this
  exact this

end OAI.NumberTheory.Langlands.AG.Op
