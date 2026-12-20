module

public import OAI.NumberTheory.EllipticRank.Ambient.Radio.DepthChart
public import OAI.NumberTheory.EllipticRank.Ambient.Lighthouse.ChannelBuoy

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Run
open Filter
variable [PrismAPI] (z : Run) {p : HPrime}

section
variable {I : NSA.Obj.{0}} [HFinite I] (mi : z.G.Mod (z.cfg.multiple I))
    {R : z.feed.sig.Wire} (M : z.H.Zone R)
    (hot : z.cfg.Land p I → z.H.Zone R)
    (color : ∀ {o}, z.H.Pin o R → ∀ ω : z.Dot p o, z.cfg.vec ω.cell I)
    (under : ∀ X, hot X ≤ M)
    (vol : ∀ X, z.cfg.sea ≤ X →
      ((hot X).dim/z.base.unit).val =ₐ[z.G.v] z.cfg.vol z.cfg.sea (X ⊓ z.cfg.earth))
    (truth : ∀ {o} {i : z.H.Pin o R}, i ∈ₕ M → ∀ {X}, z.cfg.sea ≤ X →
      (i ∈ₕ hot X ↔ ∀ᶠ ω in z.sonar p o, color i ω ∈ₗ X))
include mi under vol truth

private lemma sound_through (hp : z.cfg.Has p) {o} {i : z.H.Pin o R}
    (m : i ∈ₕ M) {X} (h : z.cfg.sea ≤ X) :
    i ∈ₕ hot X ↔ ∀ᶠ ω in z.deep p o, color i ω ∈ₗ X := by
  refine ⟨fun e => ((truth m h).mp e).filter_mono (z.deep_sonar ..),?_⟩
  rintro ⟨f,d,seen⟩
  let Y := z.cfg.widen X f
  have l : X ≤ Y := z.cfg.le_widen ..
  have h' := h.trans l

  have eq : hot X = hot Y := by
    apply Zone.eq_of_le_of_dim_ge
    · intro _ _ k
      have a := under X k
      exact (truth a h').mpr (((truth a h).mp k).mono (fun _ b => b.mono l))
    · apply (div_le_div_iff_of_pos_right z.unit_pos).mp
      have b : z.cfg.vol z.cfg.sea (Y ⊓ z.cfg.earth) ≤ₐ[z.G.v]
          z.cfg.vol z.cfg.sea (X ⊓ z.cfg.earth) := z.cfg.dry_widen hp mi d X
      rtrop only [vol X h,vol Y h',b]
  rw [eq,truth m h']
  exact seen.mono (fun _ => z.cfg.holds_widen)

end

variable [z.toPlayhouse.OffBook] [z.Starry] [Spectrum.WAPI]
    (g : Provisions z.p) (hp : z.cfg.Has p) {o : Obs z.G} {i j : z.Bit o}
include g hp

lemma deep_raft (m : i ∈ₕ z.fleet p)
    {X : z.cfg.soil p} (h : z.cfg.sea ≤ X) :
    i ∈ₕ z.raft X ↔
      ∀ᶠ ω in z.deep p o, ω.color i ∈ₗ X :=
  z.sound_through z.cfg.modL _ z.raft (fun i ω => ω.color i) z.raft_le
    (fun _ => z.raft_dim g hp) (fun n => z.sonar_raft hp n) hp m h

lemma deep_raft₂ (m : i ∈ₕ z.fleet p) (n : j ∈ₕ z.fleet p)
    {X : z.cfg.ground p} (h : z.cfg.sea ≤ X) :
    i.pair j ∈ₕ z.raft₂ X ↔
      ∀ᶠ ω in z.deep p o, z.cfg.zip (ω.color i) (ω.color j) ∈ₗ X := by
  have a : i.pair j ∈ₕ (z.fleet p).prod (z.fleet p) := by simp [m,n]
  have s := z.sound_through z.cfg.modTwin _ z.raft₂
    (fun k ω => z.cfg.zip (ω.color k.fst) (ω.color k.snd)) z.raft₂_le
    (fun _ => z.raft₂_dim g hp) (by
      intro _ k mk Y l
      obtain ⟨x,y⟩ := Zone.mem_prod.mp mk
      simpa using z.sonar_raft₂ hp x y l)
    hp a h
  simpa using s

end Run

end OAI.NumberTheory.EllipticRank.Casting
