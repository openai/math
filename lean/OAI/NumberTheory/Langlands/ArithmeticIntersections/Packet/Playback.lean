module

public import OAI.NumberTheory.Langlands.PacketSat

/-!
# Operations and rank tests in playback
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Filter
open scoped Topology

namespace Playback

variable {S : Space} {p : Playback S}
variable {f g : ZIdx → Cut S} {x y : Cut S}

namespace Plays

variable (hx : p.Plays f x) (hy : p.Plays g y)
include hx

lemma len : Tendsto (fun i => (f i).rk) thinU.f (𝓝 x.rk) := p.rk hx

lemma diag : p.Plays (fun i => (f i).diag) x.diag :=
  p.op .diag hx hx

lemma rev : p.Plays (fun i => (f i).rev) x.rev :=
  p.op .rev hx hx

lemma dom : p.Plays (fun i => (f i).dom) x.dom :=
  p.op .dom hx hx

lemma ran : p.Plays (fun i => (f i).ran) x.ran :=
  p.op .ran hx hx

lemma ker : p.Plays (fun i => (f i).ker) x.ker :=
  p.op .ker hx hx

lemma mulVal : p.Plays (fun i => (f i).mulVal) x.mulVal :=
  p.op .mulVal hx hx

include hy

lemma inf : p.Plays (fun i => f i ⊓ g i) (x ⊓ y) :=
  p.op .inf hx hy

lemma sup : p.Plays (fun i => f i ⊔ g i) (x ⊔ y) :=
  p.op .sup hx hy

lemma prod : p.Plays (fun i => (f i).prod (g i)) (x.prod y) :=
  p.op .prod hx hy

lemma seq : p.Plays (fun i => f i ≫ₖ g i) (x ≫ₖ y) :=
  p.op .seq hx hy

lemma image : p.Plays (fun i => (f i).image (g i)) (x.image y) :=
  p.op .image hx hy

lemma add : p.Plays (fun i => f i + g i) (x + y) :=
  p.op .add hx hy

lemma tensor : p.Plays (fun i => f i ⊗ᵤ g i) (x ⊗ᵤ y) :=
  p.op .tensor hx hy

lemma gap : Tendsto (fun i => (f i).gap (g i)) thinU.f (𝓝 (x.gap y)) :=
  hx.len.sub (hx.inf hy).len

lemma le_of_gap (h : Tendsto (fun i => (f i).gap (g i)) thinU.f (𝓝 0)) : x ≤ y := by
  have e := tendsto_nhds_unique (hx.gap hy) h
  exact gap_eq_zero.mp e

lemma le (h : ∀ᶠ i in thinU.f, f i ≤ g i) : x ≤ y :=
  hx.le_of_gap hy (tendsto_const_nhds.congr' (h.mono fun _ h => (gap_eq_zero.mpr h).symm))

lemma eq (h : ∀ᶠ i in thinU.f, f i = g i) : x = y :=
  le_antisymm (hx.le hy (h.mono fun _ => Eq.le)) (hy.le hx (h.mono fun _ => Eq.ge))

end Plays

lemma unique (hx : p.Plays f x) (hy : p.Plays f y) : x = y :=
  hx.eq hy (Eventually.of_forall fun _ => rfl)

/-- Interval playback by endpoints. -/
structure PlaysI (p : Playback S) (a : ZIdx → Ivl S) (I : Ivl S) : Prop where
  lo : p.Plays (fun i => (a i).lo) I.lo
  hi : p.Plays (fun i => (a i).hi) I.hi

variable {a b : ZIdx → Ivl S} {I J : Ivl S}

namespace PlaysI

variable (ha : p.PlaysI a I)
include ha

lemma prod (hb : p.PlaysI b J) :
    p.PlaysI (fun i => (a i).prod (b i)) (I.prod J) :=
  ⟨ha.lo.prod hb.lo, ha.hi.prod hb.hi⟩

lemma ident : p.Plays (fun i => (a i).ident) I.ident := by
  simp only [Ivl.ident_eq]
  exact ha.hi.diag.sup (ha.lo.prod ha.lo)

lemma clamp (hx : p.Plays f x) : p.Plays (fun i => (a i).clamp (f i)) (I.clamp x) :=
  (hx.inf ha.hi).sup ha.lo

lemma len : Tendsto (fun i => (a i).rk) thinU.f (𝓝 I.rk) :=
  ha.hi.len.sub ha.lo.len

lemma size (hx : p.Plays f x) :
    Tendsto (fun i => (a i).size (f i)) thinU.f (𝓝 (I.size x)) :=
  hx.len.sub ha.lo.len

end PlaysI

namespace Plays

variable (hx : p.Plays f x) (ha : p.PlaysI a I) (hb : p.PlaysI b J)
include hx ha

lemma has (h : ∀ᶠ i in thinU.f, (a i).Has (f i)) : I.Has x :=
  ⟨ha.lo.le hx (h.mono fun _ => And.left), hx.le ha.hi (h.mono fun _ => And.right)⟩

include hb

lemma rel (h : ∀ᶠ i in thinU.f, (f i).Rel (a i) (b i)) : x.Rel I J :=
  hx.has (ha.prod hb) h

lemma hom (h : ∀ᶠ i in thinU.f, (f i).Hom (a i) (b i)) : x.Hom I J where
  rel := hx.rel ha hb (h.mono fun _ => Cut.Hom.rel)
  dom := hx.dom.eq ha.hi (h.mono fun _ => Cut.Hom.dom)
  mulVal := hx.mulVal.eq hb.lo (h.mono fun _ => Cut.Hom.mulVal)

lemma iso (h : ∀ᶠ i in thinU.f, (f i).Iso (a i) (b i)) : x.Iso I J where
  hom := hx.hom ha hb (h.mono fun _ => Cut.Iso.hom)
  rev_hom := hx.rev.hom hb ha (h.mono fun _ => Cut.Iso.rev_hom)

end Plays

end Playback

variable {S : Space}

lemma PlayFilter.ev_constI (F : PlayFilter S) (I : Ivl S) :
    ∀ᶠ p in F.f, p.PlaysI (fun _ => I) I := by
  filter_upwards [F.ev_const I.lo, F.ev_const I.hi] with p lo hi using ⟨lo, hi⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
