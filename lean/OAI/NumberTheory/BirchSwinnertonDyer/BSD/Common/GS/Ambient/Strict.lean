module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient.Local

/-!
# Strictness of Lie realization
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient

open _root_.CategoryTheory CategoryTheory P4 Pool Log Module

variable {K : Type} [Field K] [NumberField K]
  {G H : GS K} (a : Ambient ℚ G) (b : Ambient ℚ H)
  {C : Context} (P : Pool C) (j : K →ₐ[ℚ] AlgebraicClosure ℚ)

    [G.IsSplitSemiAV]
    {L : Type} [Field L] [Algebra ℚ L]
    {D : Type*} [Category* D] [Preadditive D]
    {S : Sound L} {F : Raw C.R.W.AQ ⥤ D} [F.Additive]

namespace Playback
variable {P j}
    (r : Playback P j S F)
    (σ : K →ₐ[ℚ] L)

/-- Classical Lie columns on realized quotient. -/
def key : Inlet (r.tone σ) (G.bc σ.toRingHom).Lie (F.obj (a.quotient P j).rational) :=
  let d := Module.finBasis K G.Lie
  Inlet.basis (G.lieBasisBC σ.toRingHom d) _
    (fun i => F.map ((a.window P j).col (d i)))

lemma map_pane_ext {X : D} {f g : X ⟶ F.obj (a.quotient P j).rational}
    (h : ∀ u, f ≫ F.map (a.pane P j u) = g ≫ F.map (a.pane P j u)) :
    f = g := by
  let d := Module.finBasis K G.Lie
  have e : ∑ i, a.pane P j (d.coord i) ≫ (a.window P j).col (d i) = 𝟙 _ :=
    (a.window_full P j).total d
  rw [← Category.comp_id f,← Category.comp_id g,← F.map_id,← e]
  simp only [F.map_sum,Preadditive.comp_sum,F.map_comp,← Category.assoc,h]


omit [F.Additive] in
lemma key_pane (x u) :
    (r.key a σ).col x ≫ F.map (a.pane P j u) =
      (r.tone σ).scalar (G.lieDualBC σ.toRingHom u x) := by
  let d := Module.finBasis K G.Lie
  refine Inlet.from_basis (F := (r.key a σ).comp _) (G := Inlet.covector _ (G.lieDualBC _ u))
    (G.lieBasisBC σ.toRingHom d) ?_ x
  intro i
  change (r.key a σ).col _ ≫ _ =
    (r.tone σ).scalar (G.lieDualBC σ.toRingHom u (G.lieBasisBC σ.toRingHom d i))
  simp only [key]
  rw [Inlet.basis_basis,Category.assoc,← F.map_comp,col_pane,scale,
      one_mul,lieBasisBC_apply,lieDualBC_baseChange]
  rfl

lemma key_extend (x) :
    (r.key a σ).col (G.lieBaseChange σ.toRingHom x) =
      (r.tone σ).scalar 1 ≫ F.map ((a.window P j).col x) := by
  apply map_pane_ext a
  intro u
  rw [key_pane,lieDualBC_baseChange,Category.assoc,← F.map_comp,col_pane,scale,one_mul]
  rfl

theorem bell_proj (x) :
    (r.bell a σ).col x ≫ F.map (a.proj P j).rational =
      (r.key a σ).col (S.period _ x) := by
  apply map_pane_ext a
  intro u; rw [key_pane,Category.assoc,lie]


theorem key_free
    (orth : ∀ s t, s ≠ t → (r.tone s).scalar 1 ≫ (r.tone t).scalar 1 = 0) :
    Inlet.Free (r.key a) := by
  let d := Module.finBasis K G.Lie
  refine Inlet.free_frame _ (fun t => G.lieBasisBC _ d)
    (fun i => F.map ((a.window P j).col (d i)))
    (fun i => F.map (a.pane P j (d.coord i))) ?_ ?_ orth
  · intro t i; rw [lieBasisBC_apply,key_extend]
  · intro m n
    rw [← F.map_comp,col_pane]
    by_cases m=n
    · subst n; simp [color_one]
    · simp [*]

theorem key_spans (hc : r.Complete) : Inlet.Spans (r.key a) := by
  intro Y f g h
  have e : F.map (a.proj P j).rational ≫ f = F.map (a.proj P j).rational ≫ g := by
    refine r.bell_spans a hc fun t x => ?_
    rw [← Category.assoc,← Category.assoc,bell_proj,h]
  have sp := congrArg (F.map (a.sec P j).rational ≫ ·) e
  rw [← Category.assoc,← Category.assoc,← F.map_comp,← rat_comp,sec_proj] at sp
  simpa [Proj.Hom.rational] using sp


end Playback

def filtration : SplitK (a.proj P j) :=
  .raw _ (a.sec P j) (by rw [sec_proj,Category.comp_id])

omit [G.IsSplitSemiAV] in
lemma shown_filtration : SplitK.Shown C.R.W.plotA (.basic 0) Pool.support
    (fun P : Pool C => a.filtration P j) :=
  SplitK.shown_raw (a.shown_dKer C j).obj (a.shows_proj C j) (a.shows_sec C j) _

abbrev filK (F : Raw C.R.W.AQ ⥤ D) [F.Additive] :=
  (a.filtration P j).map (Raw.baseChange C.R.W.aAQ ⋙ F)

namespace Playback
variable {P j} (r : Playback P j S F) (σ : K →ₐ[ℚ] L)

def hush : Inlet (r.tone σ) (S.period (G.bc σ.toRingHom)).ker (a.filK P j F).X :=
  (a.filK P j F).inlet (r.bell a σ) (S.period _).ker.subtype

lemma hush_i (x) :
    (r.hush a σ).col x ≫ F.map (a.filtration P j).i.rational =
      (r.bell a σ).col x.val :=
  (a.filK P j F).inlet_i (r.bell_proj a σ) (fun x => x.property) x

theorem hush_free : Inlet.Free (r.hush a) :=
  (r.bell_free a).restrict (a.filK P j F).i (fun _ => (S.period _).ker.subtype)
    (fun _ => r.hush_i a _) (fun _ => Subtype.val_injective)

theorem hush_spans (hc : r.Complete) (hf : Inlet.Free (r.key a)) :
    Inlet.Spans (r.hush a) :=

  (r.bell_spans a hc).restrict (a.filK P j F).i
    (fun _ => (S.period _).ker.subtype) (fun _ => r.hush_i a _) hf
    (a.filK P j F).p (a.filK P j F).ip _ (a.filK P j F).zero
    (fun _ => S.period _) (fun _ => r.bell_proj a _)
    (fun _ x h => ⟨⟨x,h⟩,rfl⟩)

structure Strict (complete : Prop) : Prop where
  scale (σ : K →ₐ[ℚ] L) (x : L) (k : K) :
    (r.tone σ).scalar x ≫ F.map ((color P j).scalar k) = (r.tone σ).scalar (x * σ k)
  orth (s t) : s ≠ t → (r.tone s).scalar 1 ≫ (r.tone t).scalar 1 = 0
  total (h : complete) : ∑ s, (r.tone s).scalar 1 = 𝟙 _
  free : Inlet.Free (r.bell a)
  spans (h : complete) : Inlet.Spans (r.bell a)
  key_free : Inlet.Free (r.key a)
  key_spans (h : complete) : Inlet.Spans (r.key a)
  fil_free : Inlet.Free (r.hush a)
  fil_spans (h : complete) : Inlet.Spans (r.hush a)
  lift (σ x) :
    (r.key a σ).col (G.lieBaseChange σ.toRingHom x) =
      (r.tone σ).scalar 1 ≫ F.map ((a.window P j).col x)
  proj (σ x) :
    (r.bell a σ).col x ≫ F.map (a.proj P j).rational =
      (r.key a σ).col (S.period _ x)

  sub (σ x) :
    (r.hush a σ).col x ≫ F.map (a.filtration P j).i.rational =
      (r.bell a σ).col x.val
  onto (σ : K →ₐ[ℚ] L) : Function.Surjective (S.period (G.bc σ.toRingHom))
  lie (σ x u) :
    (r.bell a σ).col x ≫ F.map (a.proj P j).rational ≫ F.map (a.pane P j u) =
      (r.tone σ).scalar (G.lieDualBC σ.toRingHom u (S.period _ x))

theorem strict {B : Prop} (hc : B → r.Complete)
    (orth : ∀ s t, s ≠ t → (r.tone s).scalar 1 ≫ (r.tone t).scalar 1 = 0)
    (total : B → ∑ s, (r.tone s).scalar 1 = 𝟙 _)
    (onto : ∀ (V : GS L) [V.IsSplitSemiAV], Function.Surjective (S.period V)) :
    r.Strict a B where
  scale := r.scale
  orth := orth
  total := total
  free := r.bell_free a
  spans h := r.bell_spans a (hc h)
  key_free := r.key_free a orth
  key_spans h := r.key_spans a (hc h)
  fil_free := r.hush_free a
  fil_spans h := r.hush_spans a (hc h) (r.key_free a orth)
  lift := r.key_extend a
  proj := r.bell_proj a
  sub := r.hush_i a
  onto _ := onto _
  lie := r.lie a

end Playback
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient
