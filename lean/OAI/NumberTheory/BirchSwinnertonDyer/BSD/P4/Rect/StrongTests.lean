module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Strong
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tests
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.StrongCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.FrameTests
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Guard.Map
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TestsCochain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Alias.Alias
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.SightLaw.Split

/-!
# Testing strong and stability criteria
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect

open _root_.CategoryTheory CategoryTheory Limits
open SharedCat P3.Stars Tail

variable {p : Cfg} {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {r : Rate p} {X : Raw p C} {A : Set ℝ}

attribute [local instance] Abelian.hasFiniteBiproducts

section Post

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

theorem Strong.post (s : Strong X r) : Strong (X.post F) r where
  toFrameLaw := s.toFrameLaw.post F
  epi_skim g := by
    have := s.epi_skim g
    exact inferInstanceAs (Epi (F.map (X.sight.skim g)))
  split g a e := by
    obtain ⟨k, hk⟩ := s.split g a e
    have h := congrArg F.map hk
    rw [F.map_comp, F.map_comp, F.map_comp, s.toSightLaw.map_inset F
      (s.toFrameLaw.post F).toSightLaw] at h
    exact ⟨F.map k, h⟩
  shrink q _ _ _ ha _ e n hn :=
    by have step := (cubeFr _).exactAt_post F n (s.shrink q ha e n hn); exact step
  guard q _ _ _ ha b w :=
    by have step := (s.guard q ha b w).map F; exact step

theorem StableOn.post (s : StableOn X r A) : StableOn (X.post F) r A where
  toStrong := s.toStrong.post F
  insert_upper q _ h _ _ ha _ e big n hn :=
    by have step := (cubeFr _).exactAt_post F n (s.insert_upper q h ha e big n hn); exact step
  insert_strip q _ h v k l _ e big n hn :=
    by have step := (cubeFr _).exactAt_post F n (s.insert_strip q h v k l e big n hn); exact step
  insert_slice q _ h I _ e big n hn :=
    by have step := (cubeFr _).exactAt_post F n (s.insert_slice q h I e big n hn); exact step
  pane_exact h _ hi n hn lt :=
    by have step := (simplex _).exactAt_post F n (s.pane_exact h hi n hn lt); exact step
  pane_quasi {J K} h k many {I Z} hi hz le := by
    refine ((simplexFaceMap k).quasiIsoAt_post (X := s.toSightLaw.pane J I)
      (s.toSightLaw.narrow K le) F 1).mpr ?_
    have := s.pane_quasi h k many hi hz le
    change QuasiIsoAt ((F.mapHomologicalComplex _).map (s.toSightLaw.paneRes k le)) 1
    infer_instance

end Post

variable {ι : Type*} {P : ObjectProperty C} {T : ι → C ⥤ D}
  [∀ i, (T i).Additive] [∀ i, PreservesFiniteLimits (T i)]
  [∀ i, PreservesFiniteColimits (T i)]

open Guard

omit [∀ i, PreservesFiniteColimits (T i)] in
private theorem defects_closed (t : Tests P T) (S : Square C)
    (top : P (kernel S.f₁₂)) (bot : P (kernel S.f₃₄))
    (h : ∀ i, Mono (k ((T i).mapSquare.obj S))) :
    P (defectK.obj S) ∧ P (defectC.obj S) := by
  have : Mono (k S) := t.mono_reflect _ top bot (fun i ↦ by
    let e := (kIso (T i)).app S
    have comm : e.hom.left ≫ k ((T i).mapSquare.obj S) =
        (T i).map (k S) ≫ e.hom.right := e.hom.w
    have : Mono (e.hom.left ≫ k ((T i).mapSquare.obj S)) :=
      @mono_comp _ _ _ _ _ e.hom.left _ (k _) (h i)
    rw [comm] at this
    exact @mono_of_mono _ _ _ _ _ _ _ this)
  exact ⟨t.iso (kernel.ofMono (k S)).symm t.zero, t.cokernel_mono (k S) top bot⟩

private theorem guard_reflect (t : Tests P T) {S U : Square C}
    (hs : P (defectK.obj S) ∧ P (defectC.obj S))
    (hu : P (defectK.obj U) ∧ P (defectC.obj U))
    (f : S ⟶ U) (h : ∀ i, Guard ((T i).mapSquare.map f)) :
    Guard f :=
  (Guard.iff_defects f).mpr
    ⟨t.map_zero_reflect _ hs.1 hu.1 fun i ↦ ((Guard.map_iff _ f).mp (h i)).1,
     t.map_zero_reflect _ hs.2 hu.2 fun i ↦ ((Guard.map_iff _ f).mp (h i)).2⟩

theorem Strong.reflect (t : Tests P T) (hx : ∀ a, P (X.obj a))
    (h : ∀ i, Strong (X.post (T i)) r) : Strong X r := by
  have y := FrameLaw.reflect t hx fun i ↦ (h i).toFrameLaw
  have shrink (q : Spot p) [Finite q.Stars] {c a} (ha : q.Paid r c a) :
      AcyclicShrink (y.upper ha) := by
    intro J e n hn
    exact t.cochain_reflect _ (fun _ ↦ hx _) n fun i ↦ (h i).shrink q ha e n hn
  have epi {s : p.Plays} {A : Plate} (g : Gen s A) : Epi (X.sight.skim g) :=
    t.epi_reflect _ (hx _) (hx _) fun i => (h i).epi_skim g
  refine ⟨y,@epi,?_,@shrink,?_⟩
  · intro s A B g a e
    have := epi g
    refine t.epi_factor _ _ (hx _) (hx _) (hx _) fun i => ?_
    rw [Functor.map_comp, Functor.map_comp, y.toSightLaw.map_inset _ (h i).toSightLaw]
    exact (h i).split g a e
  intro q _ c a ha b w
  have ok {a} (ha : q.Paid r c a) :
      P (defectK.obj (cutSquare b w (y.upper ha))) ∧
      P (defectC.obj (cutSquare b w (y.upper ha))) := by
    obtain ⟨_,_⟩ := epic_cut (shrink q ha) b w
    exact defects_closed t _ (t.kernel_epi _ (hx _) (hx _)) (t.kernel_epi _ (hx _) (hx _))
      fun i ↦ (h i).mono_k q ha b w
  exact guard_reflect t (ok ha) (ok _) _ fun i ↦ (h i).guard q ha b w

theorem StableOn.reflect (t : Tests P T) (hx : ∀ a, P (X.obj a))
    (h : ∀ i, StableOn (X.post (T i)) r A) : StableOn X r A where
  toStrong := Strong.reflect t hx fun i ↦ (h i).toStrong
  insert_upper q _ g _ _ ha _ e big n hn :=
    t.cochain_reflect _ (fun _ ↦ hx _) n fun i ↦ (h i).insert_upper q g ha e big n hn
  insert_strip q _ g v k l _ e big n hn :=
    t.cochain_reflect _ (fun _ ↦ hx _) n fun i ↦ (h i).insert_strip q g v k l e big n hn
  insert_slice q _ g I _ e big n hn :=
    t.cochain_reflect _ (fun _ ↦ hx _) n fun i ↦ (h i).insert_slice q g I e big n hn
  pane_exact g _ hi n hn lt :=
    t.cochain_reflect _ (fun _ ↦ hx _) n fun i ↦ (h i).pane_exact g hi n hn lt
  pane_quasi {J K} g k many {I Z} hi hz le := by
    have s := Strong.reflect t hx fun i ↦ (h i).toStrong
    -- Reflect H¹ of the unaugmented pane (empty face).
    have lift {L : Finset ℝ} (g : ↑L ⊆ A) {I} (hi : p.Broad I) (many : 3 ≤ L.card) :
        P (((simplex L).cochain (s.toSightLaw.pane L I)).homology 1) := by
      refine t.first_lift _ (t.toSumClosed.cochain _ fun _ => hx _) ?_ ?_
      · exact (simplex L).isZero_cochain_X _ _ fun u e => by
          change (u.val.card : ℤ) = 0 at e
          have := u.2.2.card_pos
          omega
      · intro i
        exact (exactAt_iff_of_quasiIsoAt
          ((simplex L).cochainIso (T i) _).hom 2).mpr
          ((h i).pane_exact g hi 2 (by decide) (by lia))
    exact t.quasiIsoAt_reflect
      (lift g hi (many.trans (Finset.card_le_card k)))
      (lift ((Finset.coe_subset.mpr k).trans g) hz many) fun i =>
        ((simplexFaceMap k).quasiIsoAt_post (X := s.toSightLaw.pane J I)
          (s.toSightLaw.narrow K le) (T i) 1).mp ((h i).pane_quasi g k many hi hz le)

variable {Y : Raw p C}

theorem Strong.iso (s : Strong X r) (e : X ≅ Y) : Strong Y r :=
  (Strong.reflect (X := Alias.pack e) (Alias.tests C false)
    (fun _ ↦ trivial) fun _ ↦ s).post (Alias.proj C true)

theorem StableOn.iso (s : StableOn X r A) (e : X ≅ Y) : StableOn Y r A :=
  (StableOn.reflect (X := Alias.pack e) (Alias.tests C false)
    (fun _ ↦ trivial) fun _ ↦ s).post (Alias.proj C true)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
