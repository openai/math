module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CutScheme
public import OAI.NumberTheory.Transcendence.Geo.Proj.Ample

/-!
# Very ample lines cut out points
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry Scheme CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {X Y : Scheme.{0}} {ι : Type}

theorem stalk_ker_of_cuts {L : X.Line} {s : ι → X.Raw}
    (hs : ∀ i, L.Reg (s i)) {f : Y ⟶ X}
    (zero : ∀ i, f.rawMap (s i) = 0)
    (lift : ∀ {Z : Scheme.{0}} (g : Z ⟶ X), (∀ i, g.rawMap (s i) = 0) → ∃ j, j ≫ f = g)
    (x : X) :
    f.ker.stalk x = Ideal.span (Set.range fun i => s i x) := by
  let I := ⨆ i, (X.cutι (s i)).ker
  have hI : f.ker = I := by
    obtain ⟨j,e⟩ := lift I.subschemeι fun i =>
      ((hs i).cut.le_ker_iff _).mp
        (by rw [I.ker_subschemeι]; exact le_iSup (fun i => (X.cutι (s i)).ker) i)
    apply le_antisymm
    · rw [← I.ker_subschemeι, ← e]
      exact j.le_ker_comp f
    · exact iSup_le (fun i => ((hs i).cut.le_ker_iff _).mpr (zero i))
  rw [hI, Ideal.span_range_eq_iSup, IdealSheafData.stalk_iSup]
  exact iSup_congr fun i => (hs i).cut.stalk x

theorem IsVeryAmple.cuts_section {L : X.Line} {f : X ⟶ Y}
    (h : L.IsVeryAmple f) (b : Y ⟶ X) (sec : b ≫ f = 𝟙 _) :
    ∃ (σ : Type) (_ : Finite σ) (t : σ → X.Raw),
      (∀ i, (L * f.lineMap (b.lineMap L)).Reg (t i)) ∧
      ∀ x, b.ker.stalk x = Ideal.span (Set.range fun i => t i x) := by
  obtain ⟨σ, _, s, hs, _⟩ := isVeryAmple_iff.mp h
  let t : σ × σ → X.Raw := fun (i,j) =>
    s i * (f ≫ b).rawMap (s j) - s j * (f ≫ b).rawMap (s i)
  have rt (ij) : (L * f.lineMap (b.lineMap L)).Reg (t ij) := by
    rw [← MonoidHom.comp_apply, ← Hom.comp_lineMap]
    exact ((hs.reg _).mul ((hs.reg _).pull _)).sub ((hs.reg _).mul ((hs.reg _).pull _))
  refine ⟨_, inferInstance, t, rt, stalk_ker_of_cuts rt ?_ ?_⟩
  · rintro ⟨i,j⟩
    have e (a) : b.rawMap ((f ≫ b).rawMap a) = b.rawMap a := by
      rw [← RingHom.comp_apply, ← Hom.comp_rawMap, ← Category.assoc, sec, Category.id_comp]
    simp only [t, map_sub, map_mul, e]
    exact sub_eq_zero.mpr (mul_comm _ _)
  · intro Z g hg
    refine ⟨g ≫ f, (cancel_mono (prod.lift f hs.hom)).mp ?_⟩
    ext
    · simp only [Category.assoc, prod.lift_fst, sec, Category.comp_id]
    · rw [Category.assoc, prod.lift_snd, Category.assoc g (prod.lift ..), prod.lift_snd,
        Category.assoc g f b]
      refine Eq.symm (((hs.hasCoords.comp g).eq_iff_cross (hs.hasCoords.comp _)).mpr ?_)
      intro i j
      have e := hg (i,j)
      simp only [t, map_sub, map_mul, sub_eq_zero] at e
      rw [Hom.comp_rawMap]
      exact e

theorem eq_one_discrete [DiscreteTopology X] (L : X.Line) : L = 1 := by
  apply ext_frame
  intro x
  obtain ⟨u,hu⟩ := L.exists_frame x
  refine ⟨u,hu,?_⟩
  obtain ⟨v,hv,vx⟩ := X.exists_regAt (u.val x)
  exact hv.line.congr (by rw [nhds_discrete X]; exact Filter.eventually_pure.mpr vx)

end OAI.NumberTheory.Transcendence.LineBundle
