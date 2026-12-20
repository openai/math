module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.NetBasic
import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.Map
import OAI.NumberTheory.BSD.RADCOM.Rank.On.Window
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Map

/-!
# Transporting net laws

A `ScaleOn` map (lattice hom on the window multiplying all lengths by
a common factor), preserving generators, transports all the net laws
and cuts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Net

variable {Λ L M : Type*}

/-- Intertwining windows, boxes and packets. -/
structure Carries (n : Net Λ L) (n' : Net Λ M) (B : Box) (sh : Shape) (f : L → M) : Prop
    extends n.toGrid.Carries n'.toGrid B f where
  y ⦃i : ℕ⦄ : i ∈ sh.Y → ∀ g d, f (n.y i g d) = n'.y i g d
  z ⦃i : ℕ⦄ : i ∈ sh.Z → ∀ g d, f (n.z i g d) = n'.z i g d

def map (n : Net Λ L) (f : L → M) : Net Λ M where
  lo := f n.lo
  hi := f n.hi
  box b := f (n.box b)
  y i g d := f (n.y i g d)
  z i g d := f (n.z i g d)

theorem carries_map (n : Net Λ L) (B : Box) (sh : Shape) (f : L → M) :
    n.Carries (n.map f) B sh f :=
  ⟨⟨rfl, rfl, fun _ _ => rfl⟩, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

variable {n : Net Λ L} {n' : Net Λ M} {B A : Box} {sh : Shape}
  {f : L → M} {p : Pairing Λ}

namespace Carries

theorem id (n : Net Λ L) (B : Box) (sh : Shape) : n.Carries n B sh id :=
  n.carries_map B sh _root_.id

theorem comp {P : Type*} {n'' : Net Λ P} {g : M → P}
    (hg : n'.Carries n'' B sh g) (hf : n.Carries n' B sh f) :
    n.Carries n'' B sh (g ∘ f) where
  lo := (congrArg g hf.lo).trans hg.lo
  hi := (congrArg g hf.hi).trans hg.hi
  box _ hb := (congrArg g (hf.box hb)).trans (hg.box hb)
  y _ hi l d := (congrArg g (hf.y hi l d)).trans (hg.y hi l d)
  z _ hi l d := (congrArg g (hf.z hi l d)).trans (hg.z hi l d)

theorem packet (hf : n.Carries n' B sh f) (k) (hk : k ∈ sh.axes) (l d) :
    f (n.packet k l d) = n'.packet k l d := by
  cases k with
  | inl => exact hf.y (Shape.inl_axes.mp hk) l d
  | inr => exact hf.z (Shape.inr_axes.mp hk) l d

theorem frame (hf : n.Carries n' B sh f) {i : ℕ}
    (hp : p.Valid sh.Y sh.Z) (hi : i ∈ p.s) :
    (n.frame p i).Carries (n'.frame p i) B f :=
  ⟨hf.toCarries, hf.y (hp.left hi), fun _ => hf.z (hp.right _ hi) _⟩

end Carries

variable [Lattice L] [Lattice M]

namespace Basic

theorem map (h : n.Basic B sh) (c : n.Carries n' B sh f)
    (hf : LatMapOn n.lo n.hi n'.lo n'.hi f) :
    n'.Basic B sh where
  grid := h.grid.map c.toCarries hf
  fans := h.fans.map hf c.packet
  stable _ hb := by rw [← c.box hb]; exact h.fans.map_stable hf c.packet (h.stable hb)

theorem map_anyRect (h : n.Basic B sh) (c : n.Carries n' B sh f)
    (hf : LatMapOn n.lo n.hi n'.lo n'.hi f)
    {R : Rect Λ} (hr : R.Valid B sh.axes) :
    f (n.anyRect R) = n'.anyRect R := by
  rw [anyRect, h.fans.map_packetRect hf c.packet (h.grid.bound hr.sub) hr.axes, c.box hr.sub]
  rfl

theorem map_rect (h : n.Basic B sh) (c : n.Carries n' B sh f)
    (hf : LatMapOn n.lo n.hi n'.lo n'.hi f)
    (hp : p.Valid sh.Y sh.Z) {s : Finset ℕ} {r : Grant Λ}
    (hs : s ⊆ p.s) (hr : r.Valid B s) :
    f (n.rect p s r) = n'.rect p s r := by
  rw [← anyRect_toRect hp hs, h.map_anyRect c hf (hr.toRect hp hs), anyRect_toRect hp hs]

theorem map_invariant (h : n.Basic B sh) (c : n.Carries n' B sh f)
    (hf : LatMapOn n.lo n.hi n'.lo n'.hi f)
    (hp : p.Valid sh.Y sh.Z) {s : Finset ℕ} (hs : s ⊆ p.s)
    {w : L} (hw : n.Invariant B sh p s w) :
    n'.Invariant B sh p s (f w) where
  band := by
    refine ⟨hf.mem hw.band.mem, ?_⟩
    intro a b hb
    rw [← c.box hb.left, ← c.box hb.right]
    exact (hw.band.splits hb).map hf (h.grid.bound hb.left) (h.grid.bound hb.right)
  vert _ hi :=
    (h.fan_y (hp.left (hs hi))).map_stable hf (c.y (hp.left (hs hi))) (hw.vert hi)
  horiz _ hi :=
    (h.fan_z (hp.right _ (hs hi))).map_stable hf (c.z (hp.right _ (hs hi))) (hw.horiz hi)

end Basic

variable [InfSet L] [SupSet L] [InfSet M] [SupSet M]
  {rank : L → ℝ} {rank' : M → ℝ} {m k : ℝ}

theorem Uniform.map (h : n.Uniform B sh rank m) (c : n.Carries n' B sh f)
    (hf : ScaleOn n.lo n.hi rank n'.lo n'.hi rank' f k)
    (hr : IsRankOn n'.lo n'.hi rank') :
    n'.Uniform B sh rank' (k * m) where
  toBasic := h.toBasic.map c hf.toLatMapOn
  isRank := hr
  mass := h.mass.map h.grid c.toCarries hf

namespace Law

variable (h : n.Law B sh rank m p) (c : n.Carries n' B sh f)
  (hf : ScaleOn n.lo n.hi rank n'.lo n'.hi rank' f k)
  (hr : IsRankOn n'.lo n'.hi rank')
include h c hf hr

/-- A scale map transports net laws, given completeness of the target rank interval. -/
theorem map : n'.Law B sh rank' (k * m) p where
  toUniform := h.toUniform.map c hf hr
  pairing := h.pairing
  bij := h.bij
  single _ hi := Single.Frame.Transfer.law
    ⟨h.regular hi, c.frame h.pairing hi, hf, hr⟩ (h.single hi)

theorem map_span {s : Finset ℕ} {ok : Grant Λ → Prop} (hs : s ⊆ p.s)
    (ho : ∀ r, ok r → r.Valid B s) :
    f (n.span p s ok) = n'.span p s ok := by
  rw [span, hf.map_sInf h.isRank hr (Set.insert_nonempty ..) (h.span_subset hs ho),
    Set.image_insert_eq, c.hi, Set.image_image]
  rw [Set.image_congr (s := {r | ok r}) (g := n'.rect p s)
    (fun r hr => h.map_rect c hf.toLatMapOn h.pairing hs (ho r hr))]
  rfl

theorem map_cone {t : Test} (hA : A ≤ B) (ht : t.s ⊆ p.s) :
    f (n.cone A p t) = n'.cone A p t :=
  h.map_span c hf hr ht fun _ ha => ha.1.mono_box hA

theorem map_event {e : Event} (he : e.Valid B p.s) :
    f (n.event B p e) = n'.event B p e := by
  induction e with
  | var a =>
    cases a with
    | cone => exact h.map_cone c hf hr le_rfl (Event.valid_cone.mp he).sub
    | box => exact c.box (Event.valid_box.mp he)
  | top => exact c.box le_rfl
  | bot => exact c.hi
  | sup _ _ ih jh =>
    obtain ⟨h₁,h₂⟩ := Event.valid_sup.mp he
    rw [event_sup, event_sup, hf.inf (h.event_mem h₁) (h.event_mem h₂), ih h₁, jh h₂]
  | inf _ _ ih jh =>
    obtain ⟨h₁,h₂⟩ := Event.valid_inf.mp he
    rw [event_inf, event_inf, hf.sup (h.event_mem h₁) (h.event_mem h₂), ih h₁, jh h₂]

end Law
end OAI.NumberTheory.BSD.RADCOM.Cones.Net
