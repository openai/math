module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Stripe.Whole
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Radial
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Rect

/-!
# Into a model space
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
namespace Oven.Stripe

open Studio Filter Function
open scoped _root_.Topology Classical
open Finset Octave.Tile

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K]
  {F : Oven K} [F.Oiled] {O : Octave K F.v} (S : Stripe O)
  {s s' : F.Axis → ℝ} {t t' : F.Axis → WithTop ℝ}
  {i j k l : F.Axis} {a b r u : ℝ}

variable (X : Type) [AddCommGroup X] [Module F.target.R X]

structure Mirror where
  incl : X →ₗ[F.target.R] F.Y
  inj : Injective incl
  image : incl.range = S.whole

def border (s : F.Axis → ℝ) (t : F.Axis → WithTop ℝ) :=
  {p : F.Axis → ℝ | ∀ i, s i ≤ p i ∧ (p i : WithTop ℝ) < t i}

structure Vision extends S.Mirror X where
  film : Screen F.target X (F.Axis → ℝ)
  frame (s t x) : film.On x (border s t) ↔ incl x ∈ S.cell s t

def native : S.Mirror S.whole :=
  ⟨S.whole.subtype,Subtype.val_injective,Submodule.range_subtype _⟩

namespace Mirror

variable {S X} (M : S.Mirror X) {p q : F.Site} {x : X}

theorem landed (x) : M.incl x ∈ S.whole := M.image ▸ M.incl.mem_range_self x

abbrev panel (p) := Submodule.comap M.incl p

theorem map_on (h : p ≤ S.whole) : (M.panel p).map M.incl = p := by
  rw [Mirror.panel,Submodule.map_comap_eq,M.image,inf_eq_right.mpr h]

theorem solid (h : p ≤ S.whole) (g : Solid p) : Solid (M.panel p) :=
  solid_of_map M.incl M.inj (by rwa [M.map_on h])

theorem card (h : p ≤ S.whole) : wt (M.panel p) = wt p := by
  rw [← wt_map _ M.incl, M.map_on h]
  rw [LinearMap.ker_eq_bot.mpr M.inj]
  exact disjoint_bot_right

theorem zero (h : M.incl x = 0) : x = 0 := M.inj (h.trans (map_zero _).symm)

theorem divide (p : F.Site) {q : F.Site} (g : q ≤ S.whole)
    (h : M.incl x ∈ p ⊔ q) :
    ∃ y z, M.incl y ∈ p ∧ M.incl z ∈ q ∧ y+z=x := by
  obtain ⟨u,a,v,b,e⟩ := Submodule.mem_sup.mp h
  obtain ⟨z,rfl⟩ := (M.image.ge (g b))
  exact ⟨x-z,z, by rwa [map_sub,←e,add_sub_cancel_right], b, sub_add_cancel ..⟩

theorem both (g : q ≤ S.whole) : M.panel (p ⊔ q) = M.panel p ⊔ M.panel q := by
  refine le_antisymm ?_ (sup_le (Submodule.comap_mono le_sup_left)
    (Submodule.comap_mono le_sup_right))
  intro x h
  obtain ⟨_,_,a,b,rfl⟩ := M.divide p g h
  exact Submodule.add_mem_sup a b

private def rect : Rect F.target X F.Axis where
  cell s t := M.panel (S.cell s t)
  zero _ _ _ y := le_bot_iff.mp <| by
    rw [S.cell_zero (fun h => y.not_gt (h _))]
    exact fun _ x => M.zero x
  mono f g := Submodule.comap_mono (S.cell_mono f g)
  split _ _ _ _ f g := by
    obtain ⟨x,y⟩ := S.cell_split f g
    rw [← M.both (S.cell_le.trans (S.whole_sub ..)), x]
    exact ⟨rfl,disjoint_iff_inf_le.mpr fun _ z => M.zero (disjoint_iff_inf_le.mp y z)⟩
  cover x := by
    obtain ⟨s,h⟩ := S.cover (M.landed x)
    exact ⟨s,by rw [S.cell_top]; exact h⟩
  solid _ _ := M.solid (S.cell_le.trans (S.whole_sub ..)) S.cell_solid
  finite s t y := (M.card (S.cell_le.trans (S.whole_sub s t))).trans_lt (S.cell_finite y)
  thin _ _ _ _ _ p e h := M.zero (S.thin p e h)
  tail _ _ _ h := M.zero (S.tail (fun _ => by rw [← S.cell_top]; exact h _))

include M

theorem loc : Loc F.target X := M.rect.loc

theorem vision : Nonempty (S.Vision X) := by
  let := M.loc
  obtain ⟨D,f⟩ := M.rect.screen
  exact ⟨M,D,fun s t x => by rw [←Screen.mem_part,border,←f]; rfl⟩

end Mirror

section
omit [F.Oiled] [Stabilizers K]

theorem border_top : border s ⊤ = quad s := by ext; simp [border,quad]

theorem border_half (i : F.Axis) (b : ℝ) :
    border s (update ⊤ i b) = quad s ∩ low (axis i) b := by
  ext x
  constructor
  · intro h; exact ⟨fun j => (h j).1, by simpa using (h i).2⟩
  · rintro ⟨l,r⟩ j
    exact ⟨l j,by by_cases e : j = i <;> simp [e,show x i < b from r]⟩

theorem raise :
    quad s ∩ high (axis i) a ⊆ quad (update s i a) := by
  rintro p ⟨l,r⟩ j
  by_cases e : j = i
  · simpa [e] using r
  simpa [e] using l j

end

namespace Vision

variable {S X} (V : S.Vision X) {x : X}

theorem quarter : V.film.On x (quad s) ↔ V.incl x ∈ S.quarter s := by
  rw [←border_top,V.frame,S.cell_top]

theorem frame_live (h : Live s t) :
    V.film.On x (border s t) ↔ V.incl x ∈ S.block s t := by
  rw [V.frame,cell,ite_eq_left h]

theorem cover (x : X) : ∃ s, V.film.On x (quad s) := by
  simp only [quarter]
  exact S.cover (V.landed x)

theorem gate_iff (rp : 0 < r) :
    V.film.On x (quad s ∩ gate i (s i) r) ↔
      V.incl x ∈ S.block s (update ⊤ i (↑(s i+r))) := by
  have y : quad s ∩ gate i (s i) r = quad s ∩ low (axis i) (s i+r) :=
    Set.ext (fun _ => ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,h.1 i,h.2⟩⟩)
  rw [y,←border_half]
  exact V.frame_live (live_top.lo (lt_add_of_pos_right _ rp))

theorem solid : Solid (V.film.part (quad s)) := by
  have e : V.film.part (quad s) = V.panel (S.quarter s) :=
    Submodule.ext (fun _ => V.film.mem_part.trans V.quarter)
  rw [e]
  exact V.toMirror.solid (S.whole_sub ..) (S.block_solid live_top)

theorem finite : wt (V.film.part (quad s ∩ low total b)) < ⊤ := by
  let t := fun i => ((s i + (b-total s) : ℝ) : WithTop ℝ)
  have e : V.film.part (border s t) = V.panel (S.cell s t) :=
    Submodule.ext (fun _ => V.film.mem_part.trans (V.frame ..))
  have q : quad s ∩ low total b ⊆ border s t :=
    fun _ x i => ⟨x.1 i,WithTop.coe_lt_coe.mpr ((window_total s b i) x).2⟩
  apply (wt_mono (V.film.part_mono q)).trans_lt
  rw [e,V.card (S.cell_le.trans (S.whole_sub ..))]
  exact S.cell_finite (fun _ => WithTop.coe_ne_top)

end Vision

end Oven.Stripe
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
