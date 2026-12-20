module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.EchoTube

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


namespace Deformation.Echo

variable {X Y Z D E V : Scheme.{0}} {S : Set X} {i : D ⟶ X} {n : ℕ}

def On (n : ℕ) (i : D ⟶ X) (S : Set X) (U : X.Opens) :=
  ∀ {Y E : Scheme} {f : Y ⟶ X} [IsOpenImmersion f] {e : E ⟶ Y} {k : E ⟶ D},
    Set.range f = U → IsPullback k e i f → Echo n e (f ⁻¹' S)


private lemma glue {f : Y ⟶ X} {g : Z ⟶ X} [IsOpenImmersion f] [IsOpenImmersion g]
    (cov : ∀ x, x ∈ Set.range f ∨ x ∈ Set.range g)
    {F} {a : E ⟶ D} {b : F ⟶ D} {e : E ⟶ Y} {d : F ⟶ Z}
    (sq : IsPullback a e i f) (sq' : IsPullback b d i g)
    (hs : IsClosed S)
    (ef : Echo n e (f ⁻¹' S)) (eg : Echo n d (g ⁻¹' S))
    {j : V ⟶ Z} [IsOpenImmersion j] (r : Set.range j = g ⁻¹' Set.range f)
    (ev : Echo n (pullback.snd d j) (j ⁻¹' (g ⁻¹' S))) : Echo n i S := by
  rw [← outside_iff sq hs ef, open_iff sq' (hs.sdiff f.isOpenEmbedding.isOpen_range)
    (fun x hx => (cov x).resolve_left hx.2),
    Set.preimage_sdiff, ← r,
    outside_iff (.of_hasPullback d j) (hs.preimage g.continuous) ev]
  exact eg

private lemma On.rep {U : X.Opens} (h : On n i S U) {f : Y ⟶ X} [IsOpenImmersion f]
    {a : E ⟶ D} {e : E ⟶ Y} (sq : IsPullback a e i f)
    {g : Z ⟶ Y} [IsOpenImmersion g] (r : Set.range (g ≫ f) = U) :
    Echo n (pullback.snd e g) (g ⁻¹' (f ⁻¹' S)) := by
  rw [← pre_comp]
  exact h r ((IsPullback.of_hasPullback _ _).paste_horiz sq)

private lemma intersect (f : Y ⟶ X) (U : X.Opens) :
    Set.range ((f ⁻¹ᵁ U).ι ≫ f) = (U : Set X) ∩ Set.range f :=
  (Set.range_comp f (f ⁻¹ᵁ U).ι).trans (by rw [Scheme.Opens.range_ι]; exact Set.image_preimage_eq_inter_range ..)

lemma On.sup {U V : X.Opens} (hs : IsClosed S) (h : On n i S U)
    (k : On n i S V) (l : On n i S (U ⊓ V)) : On n i S (U ⊔ V) := by
  intro Y E f _ e a r sq
  rw [TopologicalSpace.Opens.coe_sup] at r
  let u := (f ⁻¹ᵁ U).ι
  let v := (f ⁻¹ᵁ V).ι
  have rv : Set.range (v ≫ f) = V := by rw [intersect,r,Set.inter_eq_self_of_subset_left Set.subset_union_right]
  let j := ((v ≫ f) ⁻¹ᵁ U).ι
  have t := IsPullback.of_hasPullback e v
  refine glue (fun y => ?_) (.of_hasPullback e u) t (hs.preimage f.continuous)
    (h.rep sq (by rw [intersect,r,Set.inter_eq_self_of_subset_left Set.subset_union_left]))
    (k.rep sq rv)
    (j := j) (by rw [Scheme.Opens.range_ι,Scheme.Opens.range_ι]; rfl) ?_
  · rw [Scheme.Opens.range_ι,Scheme.Opens.range_ι]; exact r.le ⟨y,rfl⟩
  · rw [← pre_comp v]
    exact l.rep (t.paste_horiz sq) (by rw [intersect,rv]; rfl)

lemma On.echo (h : On n i S ⊤) : Echo n i S := by
  have r : Set.range (𝟙 X) = (⊤ : X.Opens) := by simp
  simpa using h (e := i) (k := 𝟙 D) r (.of_horiz_isIso ⟨by simp⟩)

end Deformation.Echo
end OAI.AlgebraicGeometry.FunctionFieldBSD
