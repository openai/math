module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ScalarCore.FrameFamily
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rename99
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site

/-!
# Restricting scalar frames

Transfer through axis embeddings, or through the inclusion of
ordinary poles. More generally, wide diagrams after renaming can be
identified if the in-window twist map matches global renaming.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open CategoryTheory Log

section
variable {A P S A' P' S' : Type*}
  [AddCommGroup P] [PartialOrder P] [AddCommGroup S] [PartialOrder S] [SeamFlip S]
  [AddCommGroup P'] [PartialOrder P'] [AddCommGroup S'] [PartialOrder S'] [SeamFlip S']
  {r : P} {r' : P'} {G : Layout A P S r} {G' : Layout A' P' S' r'}
variable (ρ : Layout.Rename G G')

private def renameAt (s : Set A) : G.At s ⥤ G'.At (ρ.axes '' s) :=
  @Monotone.functor _ _ _ _ (fun d => ⟨_, ρ.on d.2⟩)
    (fun a b h => ρ.mono a.2.good b.2.good h)

private def renameWindow {ι : Type} (b : Budget ι) (s : ι → Set A) :
    G.Window b s ⥤ G'.Window b (fun i => ρ.axes '' s i) :=
  @Monotone.functor _ _ _ _ (fun d => ⟨_, ρ.fits d.2⟩)
    (fun a b h i => ρ.mono (a.2.good i) (b.2.good i) (h i))

end

namespace ScalarCore

section
variable {A A' I : Type} [Finite I] {P Q S R : Type*} [Ring R]
  [AddCommGroup P] [PartialOrder P] [Controls P] [Mass P ℝ]
  [AddCommGroup Q] [PartialOrder Q] [Controls Q] [Mass Q ℝ]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
  [Apart S] [Nulls S] [Controls S] [Mass S ℝ]
variable {r : P} {r' : Q} {hr : 0 ≤ mass r} {hr' : 0 ≤ mass r'}
  {M : Support A R} {M' : Support A' R} {L : Plot R}
variable (W : ScalarCore (WideLayout A' S hr') L M')
  (ρ : Layout.Rename (WideLayout A S hr) (WideLayout A' S hr'))
  (m : ρ.Admits M M')

theorem rename_wide (B : AxBlock A I) (F : WideTwist P S (0 : I → ℝ) ⥤ WideTwist Q S (0 : I → ℝ))
    (h : ∀ d, ρ (d.val.inflate r B.k) = (F.obj d).val.inflate r' (B.map ρ.axes).k) :
    (W.rename ρ m).wide B =
      F ⋙ W.wide (B.map ρ.axes) ⋙ RawOver.enlarge
        (show M' (B.map ρ.axes).s ≤ _ from m B.s) := by
  have e : B.wideWindow hr ⋙ renameAt ρ B.s =
      F ⋙ (B.map ρ.axes).wideWindow hr' :=
    CategoryTheory.Functor.ext (fun d => Subtype.ext (h d))
      (fun _ _ _ => Subsingleton.elim _ _)
  have t := congrArg (fun G => G ⋙ W.localDiagram _ ⋙ RawOver.enlarge (m B.s)) e
  exact t

variable [ControlsMass P] [ControlsMass Q] [ControlsMass S] [ControlsFlip S]

theorem rename_fwide {ι : Type} (b : Budget ι) (B : ι → AxBlock A I)
    (F : WideTwist (Ctrl b.u P) (Ctrl b.u S) (0 : I → Ctrl b.u ℝ) ⥤
      WideTwist (Ctrl b.u Q) (Ctrl b.u S) (0 : I → Ctrl b.u ℝ))
    (h : ∀ d i, ρ ((d.val.eval i).inflate r (B i).k) =
      ((F.obj d).val.eval i).inflate r' ((B i).map ρ.axes).k) :
    (W.rename ρ m).fwide b B =
      F ⋙ W.fwide b (fun i => (B i).map ρ.axes) ⋙
        VP.enlarge (fun i => show M' ((B i).map ρ.axes).s ≤ _ from m (B i).s) := by
  have e : AxBlock.fwideWindow b B hr ⋙ renameWindow ρ b _ =
      F ⋙ AxBlock.fwideWindow b (fun i => (B i).map ρ.axes) hr' :=
    CategoryTheory.Functor.ext (fun d => Subtype.ext (funext (h d)))
      (fun _ _ _ => Subsingleton.elim _ _)
  have t := congrArg (fun G => G ⋙ W.diagram b _ ⋙ VP.enlarge (fun i => m (B i).s)) e
  exact t
end

section Axes
variable {A I A₀ : Type} [Finite I]
variable {P S R : Type*} [Ring R]
  [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
  [Apart S] [Nulls S] [Mass P ℝ] [Mass S ℝ]
  [Controls P] [Controls S] [ControlsMass P] [ControlsMass S] [ControlsFlip S]
variable {r : P} {hr : 0 ≤ mass r} {L : Plot R} {M : Support A R}
variable (W : ScalarCore (WideLayout A S hr) L M)
variable {N : Support A₀ R} (k : A₀ ↪ A) (m : ∀ s, M (k '' s) ≤ N s)

omit [ControlsMass P] [ControlsMass S] [ControlsFlip S] in
theorem projFrame_renameAxes (B : AxBlock A₀ I) {G : Rules (Twist I P S)}
    (h : IsProjectiveFrame 0 0 G (W.wide (B.map k))) :
    IsProjectiveFrame 0 0 G ((W.rename (renameAxes k hr) m).wide B) := by
  rw [W.rename_wide _ _ _ (𝟭 _) (fun _ => Twist.inflate_inflate ..)]
  have t := h.map_same (RawOver.enlarge (show M (B.map k).s ≤ _ from m B.s))
  exact t

theorem projFrame_frenameAxes {ι : Type} (b : Budget ι) (B : ι → AxBlock A₀ I)
    {G : Rules (Twist I (Ctrl b.u P) (Ctrl b.u S))}
    (h : IsProjectiveFrame 0 0 G (W.fwide b (fun i => (B i).map k))) :
    IsProjectiveFrame 0 0 G ((W.rename (renameAxes k hr) m).fwide b B) := by
  rw [W.rename_fwide _ _ _ _ (𝟭 _) (fun _ _ => Twist.inflate_inflate ..)]
  have t := h.map_same (VP.enlarge (fun i => show M ((B i).map k).s ≤ _ from m (B i).s))
  exact t

theorem framed_renameAxes [W.Framed] : (W.rename (renameAxes k hr) m).Framed where
  point B := W.projFrame_renameAxes k m B (W.isProjectiveFrame_min _)
  family b B := W.projFrame_frenameAxes k m b B (W.fisProjectiveFrame_min b _)

variable [Edges S] [Triangles S] [GuardSite P S]
  [∀ {ι : Type} (u : ι → ℝ), Edges (Ctrl u S)]
  [∀ {ι : Type} (u : ι → ℝ), Triangles (Ctrl u S)]
  [∀ {ι : Type} (u : ι → ℝ), GuardSite (Ctrl u P) (Ctrl u S)]

theorem goodFrame_renameAxes [W.GoodFrame] : (W.rename (renameAxes k hr) m).GoodFrame where
  point B := W.projFrame_renameAxes k m B (W.isProjectiveFrame _)
  family b B := W.projFrame_frenameAxes k m b B (W.fisProjectiveFrame b _)

end Axes
end ScalarCore

variable (P : Type*) [AddCommGroup P] [Lattice P] [Apart P] [Controls P] [Mass P ℝ]
  [HasOrdinary P] [RefinesPole P]

section Geo
variable {S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S] [Nulls S] [Apart S]

abbrev ordGeo [Mass S ℝ] : GeoMap Pole S P S :=
  GeoMap.changePole S (ordinary P) (by simp)

theorem ordGeo_apart [Mass S ℝ] : (ordGeo (S := S) P).PreservesApart :=
  fun _ _ => RefinesPole.apart_ordinary

variable {ι : Type} (u : ι → ℝ) [ControlsMass P] [Mass S (Ctrl u ℝ)]

abbrev ordGeoCtrl : GeoMap (Ctrl u Pole) S (Ctrl u P) S :=
  GeoMap.changePole S (ordinaryCtrl P) (by simp)

theorem ordGeoCtrl_apart : (ordGeoCtrl (S := S) P u).PreservesApart :=
  fun _ _ h i => RefinesPole.apart_ordinary (h i)
end Geo

namespace ScalarCore

variable {P} [IsOrderedAddMonoid P]
variable {A I : Type} [Finite I] {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
variable {r : Pole} {hp : 0 ≤ mass (ordinary P r)}

section
variable {S : Type*} [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
  [Apart S] [Nulls S] [Mass S ℝ] [Controls S]
variable (W : ScalarCore (WideLayout A S hp) L M) (hr : 0 ≤ mass r)

theorem projFrame_renameOrd (B : AxBlock A I)
    {G : Rules (Twist I Pole S)} {G' : Rules (Twist I P S)}
    (pres : (ordGeo P).PreservesRules G G')
    (h : ∀ B' : AxBlock A I, IsProjectiveFrame 0 0 G' (W.wide B')) :
    IsProjectiveFrame 0 0 G
      ((W.rename (renameOrd P hr) (renameOrd_admits P hr M)).wide B) := by
  let φ := ordGeo (S := S) P
  rw [W.rename_wide _ _ _ (φ.wides φ.scale_zero) (fun _ => ordTw_inflate ..)]
  rw [← Functor.assoc]
  exact ((h _).precomp_zero φ (ordGeo_apart P) pres).map_same _

variable [ControlsMass P] [ControlsMass S] [ControlsFlip S]

theorem projFrame_frenameOrd {ι : Type} (b : Budget ι) (B : ι → AxBlock A I)
    {G : Rules (Twist I (Ctrl b.u Pole) (Ctrl b.u S))}
    {G' : Rules (Twist I (Ctrl b.u P) (Ctrl b.u S))}
    (pres : (ordGeoCtrl P b.u).PreservesRules G G')
    (h : ∀ B' : ι → AxBlock A I, IsProjectiveFrame 0 0 G' (W.fwide b B')) :
    IsProjectiveFrame 0 0 G
      ((W.rename (renameOrd P hr) (renameOrd_admits P hr M)).fwide b B) := by
  let φ := ordGeoCtrl (S := Ctrl b.u S) P b.u
  rw [W.rename_fwide _ _ _ _ (φ.wides φ.scale_zero) (fun _ _ => ordTw_inflate ..),
    ← Functor.assoc]
  exact ((h _).precomp_zero φ (ordGeoCtrl_apart P b.u) pres).map_same _

theorem framed_renameOrd [W.Framed] :
    (W.rename (renameOrd P hr) (renameOrd_admits P hr M)).Framed where
  point B := W.projFrame_renameOrd hr B (fun _ _ _ h => h) (W.isProjectiveFrame_min)
  family b B := W.projFrame_frenameOrd hr b B (fun _ _ _ h => h) (W.fisProjectiveFrame_min b)
end

variable [ControlsMass P] [Nulls Seam] [Mass Seam ℝ] [ControlsMass Seam]
variable (W : ScalarCore (WideLayout A Seam hp) L M) (hr : 0 ≤ mass r)

theorem goodFrame_renameOrd [W.GoodFrame] :
    (W.rename (renameOrd P hr) (renameOrd_admits P hr M)).GoodFrame where
  point B := W.projFrame_renameOrd hr B
    ((ordGeo P).preservesFrameRule (PreservesSite.ordinary P)) W.isProjectiveFrame
  family b B := W.projFrame_frenameOrd hr b B
    ((ordGeoCtrl P b.u).preservesFrameRule
      ((PreservesSite.ordinary P).ctrl (ordinaryCtrl P) (fun _ _ => rfl)))
    (W.fisProjectiveFrame b)

end ScalarCore
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
