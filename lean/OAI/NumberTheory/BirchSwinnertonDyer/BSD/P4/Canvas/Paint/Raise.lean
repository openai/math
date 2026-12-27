module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Paint.Paint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Port
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Paint.MarkAccessor


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Paint

open _root_.CategoryTheory CategoryTheory Category Limits SharedCat Rect

variable {p : Cfg} {M : Type} {C : Type*} [Category* C] [Abelian C] {s : Set ℝ}
  (X : Paint p M s C)
  {f g : Flooring p} (h : f ≤ g)

private lemma raise_mark (Z : Paint p M ∅ C) (m : M) (i : ℝ) :
    Z.mark (fl := f) m i ≫ ((Z.valid .main).raiseV h).app {i} = Z.mark (fl := g) m i := by
  have := (Z.inj_prj (fl := g) m {i}).mono
  have e : ((Z.valid .main).raiseV h).app {i} ≫ (Z.inj (fl := g) m).app {i} =
      (Z.inj (fl := f) m).app {i} ≫ ((Z.ext m).raiseV h).app {i} :=
    (Z.valid .main).raiseV_vmap (Z.ext m) h (Tunnel.id C) (Z.rawSeq m).f {i}
  rw [Z.mark_dot (fl := f), Z.mark_dot (fl := g), ← cancel_mono ((Z.inj (fl := g) m).app {i}),
    assoc, e, Z.dot_inj_assoc (fl := f), Z.dot_inj (fl := g), Preadditive.neg_comp, assoc,
    Valid.LV_raiseV_app]

/-- Raise on all unmarked face terms, compatible with marks. -/
noncomputable def raise (h : f ≤ g) :
    (X.sketch (fl := f)).Over (X.sketch (fl := g)) (𝟭 _) where
  v := (X.valid .main).raiseV h
  b := 𝟙 _
  square m i := (raise_mark h X.starve m i).trans (id_comp _).symm

lemma raise_b : (X.raise h).b = 𝟙 _ := by rfl

lemma raise_v_heq {N : Type} (Y : Paint p N s C)
    (e : X.ink.pigment .main = Y.ink.pigment .main) :
    (X.raise h).v ≍ (Y.raise h).v := by
  have go {A B : Raw p C} (a : Valid A) (b : Valid B) (e : A = B) :
      a.raiseV h ≍ b.raiseV h := by cases e; rfl
  exact go (X.valid _) (Y.valid _) e

variable [Finite M]

noncomputable abbrev raiseAt (h : f ≤ g) (t : Set ℝ) :
    (X.sketch (fl := f)).chain t ⟶ (X.sketch (fl := g)).chain t :=
  (X.raise h).chain (Set.Subset.refl t)

lemma raiseAt_self (t : Set ℝ) :
    X.raiseAt (le_refl f) t = 𝟙 _ := by
  have w : X.raise (le_refl f) = (X.sketch (fl := f)).identity :=
    Sketch.Over.ext (NatTrans.ext (funext fun i => (X.valid .main).raiseV_self i)) (X.raise_b _)
  rw [raiseAt, w]
  exact Sketch.Over.chain_identity

lemma raiseAt_trans {l : Flooring p} (k : g ≤ l) (t : Set ℝ) :
    X.raiseAt h t ≫ X.raiseAt k t = X.raiseAt (h.trans k) t :=
  (X.raise h).chain_comp (X.raise k) (X.raise (h.trans k))
    (Set.Subset.refl t) (Set.Subset.refl t)
    (id_comp _) ((X.valid .main).raiseV_trans h k)

variable {t : Set ℝ}

lemma raiseAt_iso (e : t ⊆ s) (eq : Set.EqOn f.level g.level t) :
    IsIso (X.raiseAt h t) := by
  exact (X.raise h).chain_iso t
    (inferInstanceAs (IsIso (𝟙 (X.sketch (fl := f)).base)))
    (fun i => ((X.restrict e).valid .main).raiseV_iso h i.val (eq.mono i.property.1))

omit [Finite M] in
private lemma co_quasi (e : t ⊆ s) (n : ℤ) (hn : Large t n) :
    QuasiIsoAt ((FaceBig.functor t).map ((X.valid .main).raiseV h)) n := by
  obtain ⟨r, hr⟩ := X.sound
  obtain ⟨i, hi, lo⟩ := hn
  have hf : QuasiIsoAt (FaceBig.res ((X.valid .main).V (fl := f)) hi) n :=
    (X.restrict e).res_quasi (fl := f) hi n (large_finset _ lo)
  have hg : QuasiIsoAt (FaceBig.res ((X.valid .main).V (fl := g)) hi) n :=
    (X.restrict e).res_quasi (fl := g) hi n (large_finset _ lo)
  rw [← quasiIsoAt_iff_comp_right _ (FaceBig.res ((X.valid .main).V (fl := g)) hi),
    FaceBig.res_naturality, quasiIsoAt_iff_comp_left]
  exact (X.valid .main).raiseV_quasi h ((hr.stable .main).mono (hi.trans e)) (by omega) n (by omega)

attribute [local instance] Abelian.hasFiniteBiproducts in
private lemma chain_quasi [HasProducts.{0} C]
    {S T : Sketch ℝ M C} (a : S.Over T (𝟭 C))
    (n : ℤ) (hb : IsIso a.b)
    (hv : QuasiIsoAt ((FaceBig.functor t).map (a.v : S.V ⟶ T.V)) (max 1 n)) :
    QuasiIsoAt (a.chain (Set.Subset.refl t) : S.chain t ⟶ T.chain t) n := by
  refine Marked.quasi (X := S.marked t) (Y := T.marked t)
    _ _ (a.chain_incl (Set.Subset.refl t)) ?_ n ?_
  · -- Pad isomorphism.
    exact inferInstanceAs (IsIso ((𝟭 C).mapBiproduct (fun _ : M => S.base) ≪≫
      biproduct.mapIso (g := fun _ : M => T.base) (fun _ => @asIso _ _ _ _ a.b hb)).hom)
  · erw [FaceBig.over_id _ (a.v : S.V ⟶ T.V), FaceBig.res_id, id_comp]
    exact hv

lemma raiseAt_quasi (e : t ⊆ s) (n : ℤ) (hn : Large t n) :
    QuasiIsoAt (X.raiseAt h t) n :=
  chain_quasi (X.raise h) n
    (inferInstanceAs (IsIso (𝟙 (X.sketch (fl := f)).base)))
    (X.co_quasi h e _ hn.first)

universe v

/-- Comparison respects the change of coefficients over any tunnel, with restriction. -/
lemma raiseAt_over
    {A D : Type*} [Category.{v} A] [Category.{v} D] [Abelian A] [Abelian D]
    (U : Paint p M s A) (Y : Paint p M t D) (h : f ≤ g)
    (F : Tunnel A D) (m : U.ink.post F.base ⟶ Y.ink) (e : t ⊆ s) :
    (F.pip.mapHomologicalComplex _).map (U.raiseAt h s) ≫ U.over (fl := g) Y F m e =
      U.over (fl := f) Y F m e ≫ Y.raiseAt h t := by
  let a := (U.traceOver (fl := f) Y F m).comp (Y.raise h)
  refine ((U.raise h).chain_comp (U.traceOver (fl := g) Y F m) a
    (Set.Subset.refl s) e ?_ ?_).trans
    ((U.traceOver (fl := f) Y F m).chain_comp (Y.raise h) a
      e (Set.Subset.refl t) rfl (fun _ => rfl)).symm
  · erw [raise_b, F.pip.map_id, id_comp]
    exact (comp_id _).symm
  · exact (U.valid .main).raiseV_vmap (Y.valid .main) h F (m.pigment .main)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Paint
