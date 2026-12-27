module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Band
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Cohomology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RLayer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RDisplay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RQI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Collapse

/-!
# Purity from a prism
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace Sheaf

open Function
open scoped ComplexConjugate

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : CMap Y X}
  {A B : Sheaf X} {A' B' : Sheaf Y} {x : X} {y : Y}
  {i j r p : ℤ}

theorem Sub.qi_RΓComparison (s : A.Sub) : s.RΓComparison.QI :=
  s.RΓComparison.qi_of_bijective s.RΓComparison_bijective

theorem Map.Maps.qi_restrict_RΓ {u : A.Hom B i} {s : A.Sub} {t : B.Sub}
    (m : u.Maps s t) (h : (u.subMap s t m).QI) :
    (u.RΓ.restrict s.RΓ t.RΓ m.RΓ).QI := by
  have q := t.qi_RΓComparison.composeLeft h.RΓ
  rw [show t.RΓComparison.composeLeft _ =
    (u.RΓ.restrict s.RΓ t.RΓ m.RΓ).composeRight s.RΓComparison
    from DG.Hom.ext m.RΓComparison] at q
  exact s.qi_RΓComparison.compose_right_iff.mp ((DG.Hom.qi_cast (zero_add i)).mp q)

theorem Map.QI.along_RΓ {u : A.Hom B i} {s : A.Sub} {t : B.Sub}
    (q : u.QI) (m : u.Maps s t) (h : (u.subMap s t m).QI) :
    s.RΓ.Along t.RΓ u.RΓ.H :=
  q.RΓ.along m.RΓ (m.qi_restrict_RΓ h)

theorem Map.involutive_RΓ {v : A.Hom A}
    (h : ∀ x, Involutive (v x)) :
    Involutive v.RΓ := by
  intro a
  rw [← DG.Hom.comp_apply, ← RΓ_comp, show v.comp v = A.id from Map.ext fun x => DG.Hom.ext (h x), RΓ_id]
  rfl

theorem Map.along_RΓ {v : A.Hom A} (h : ∀ x, Involutive (v x))
    {s t : A.Sub} (m : v.Maps s t) (n : v.Maps t s) :
    s.RΓ.Along t.RΓ v.RΓ.H :=
  DG.along_of_bijective (involutive_RΓ h).bijective fun a =>
    ⟨fun ha => involutive_RΓ h a ▸ n.RΓ _ ha, m.RΓ a⟩

variable {I : Type} {Z : I → Type} [∀ i, TopologicalSpace (Z i)]
  {g : ∀ i, CMap (Z i) X}
  {C C₀ : ∀ i, Sheaf (Z i)}

theorem DisplayQI.through [Finite I] {u : ∀ i, A.Map (g i) (C i) r}
    (h : DisplayQI u) (c : ∀ i, Topology.IsClosedEmbedding (g i))
    {s : A.Sub} {t : ∀ i, (C i).Sub}
    (m : ∀ i, (u i).Maps s (t i))
    (d : DisplayQI (fun i => (u i).subMap _ _ (m i))) :
    s.RΓ.Through (fun i => (t i).RΓ) (fun i => (u i).RΓ.H) :=
  .restrict (h.RΓ c) (fun i => (m i).RΓ) <|
    (d.RΓ c).change _ _ s.qi_RΓComparison.bijective (fun i => (t i).qi_RΓComparison.bijective)
      (fun i => DG.Hom.H_comm ((m i).RΓComparison))

abbrev Band.Pure (T : Band A) (r : ℤ) : Prop :=
  A.RΓ.Pure r (fun p => (T.F p).RΓ) (fun p => (T.G p).RΓ)

theorem Beam.Prism.pure [Finite I] {b : Beam A B}
    {T : ∀ i, Band (C i)}
    {u : ∀ i, (b.grA r).Map (g i) (C i) (-r)}
    (w : b.Prism T u) (c : b.Clear)
    (pure : ∀ i, (T i).Pure 0) :
    (b.band r).Pure r :=
  DG.Pure.of_prism pure (b.ray r).RΓ.H
    (fun i => (u i).RΓ.H) (b.mirror r).RΓ.H (fun i => ((T i).shade r).RΓ.H)
    (fun p => Map.QI.along_RΓ (c.qi_ray r) (b.ray_f r p) (c.qi_ray_f r p))
    (fun p => w.display.through w.closed (fun i => w.maps i p) (w.steps p))
    (fun p => Map.along_RΓ (b.mirror_invol r) (b.mirror_fg r p) (b.mirror_gf r p))
    (fun i p => Map.along_RΓ ((T i).shade_invol r) ((T i).shade_fg r p) ((T i).shade_gf r p))
    (fun i => Focused.lift_square (c.spotA r) (c.spot r) (w.spot i)
      _ _ (add_neg_cancel r) (c.qi_ray r) _ _ (w.agrees i))

theorem Sub.mem_RΓLayer (s t u : A.Sub) (z) :
    s.RΓLayer t z ∈ s.RΓ.layerSub t.RΓ u.RΓ ↔ z ∈ (s.layerSub t u).RΓ := by
  rw [layerSub, RΓ_map, RΓ_comap]
  constructor
  · rintro ⟨w,h,e⟩
    obtain ⟨a,rfl⟩ := s.RΓComparison_bijective.2 w
    exact ⟨a,h,(s.RΓLayer_bijective t).1 ((s.RΓLayer_π t a).trans e)⟩
  · rintro ⟨a,h,rfl⟩
    exact ⟨s.RΓComparison a,h,(s.RΓLayer_π t a).symm⟩

namespace Beam

variable [∀ x, Module ℂ (A.stalk x)] [A.Linear ℂ]
  [∀ x, Module ℂ (B.stalk x)] [B.Linear ℂ]
  (b : Beam A B) [b.Chromatic]

/-- The candidate mixed Hodge complex filtrations. -/
def rayMH : B.RΓ.MH where
  W r := (b.W r).RΓ
  F p := (b.F p).RΓ
  G p := (b.G p).RΓ

theorem pure_iff (r) :
    (b.band r).Pure r ↔ (b.rayMH.gr r).Pure r (b.rayMH.grF r) (b.rayMH.grG r) :=
  DG.Pure.transfer_bijective _ ((b.W r).RΓLayer_bijective (b.W (r-1)))
    (fun p => (b.W r).mem_RΓLayer (b.W (r-1)) (b.F p))
    (fun p => (b.W r).mem_RΓLayer (b.W (r-1)) (b.G p))

theorem isMHC (h : b.Regular) (pure : ∀ r, (b.band r).Pure r) :
    b.rayMH.IsMHC where
  w_mono _ _ e := Sub.RΓ_mono (h.w_mono e)
  f_anti _ _ e := Sub.RΓ_mono (b.f_anti e)
  g_anti _ _ e := Sub.RΓ_mono (b.g_anti e)
  w_bot := ⟨-1,by change (b.W (-1)).RΓ = ⊥; rw [h.w_bot (by decide),Sub.RΓ_bot]⟩
  w_top := h.w_top.imp fun _ e => (congrArg Sub.RΓ e).trans Sub.RΓ_top
  f_bot := h.f_bot.imp fun _ e => (congrArg Sub.RΓ e).trans Sub.RΓ_bot
  f_top := ⟨0,(congrArg Sub.RΓ (b.f_top le_rfl)).trans Sub.RΓ_top⟩
  g_bot := h.g_bot.imp fun _ e => (congrArg Sub.RΓ e).trans Sub.RΓ_bot
  g_top := ⟨0,(congrArg Sub.RΓ (b.g_top le_rfl)).trans Sub.RΓ_top⟩
  pure r := (b.pure_iff r).mp (pure r)

end Beam

end Sheaf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
