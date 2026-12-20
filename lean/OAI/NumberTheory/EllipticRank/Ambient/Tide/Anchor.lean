module

public import OAI.NumberTheory.EllipticRank.Ambient.Tide.Mast

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

section
variable {G : Scale} {sigX : Sig G} {H : HX G sigX} {o : Obs G}
  {A B C D : sigX.Wire}

structure SpanIso (X : H.Zone A) (f : sigX.Arr A B) (Y : H.Zone B) : Prop where
  onto : X.image f = Y
  dim : Y.dim = X.dim

namespace SpanIso
variable {X : H.Zone A} {f : sigX.Arr A B} {Y : H.Zone B}
  (h : SpanIso X f Y)

include h

lemma act {x : H.Pin o A} (m : x ∈ₕ X) : H.act f x ∈ₕ Y := by
  rw [← h.onto]; exact Zone.act_mem_image _ m

lemma lift {y : H.Pin o B} (m : y ∈ₕ Y) : ∃ x ∈ₕ X, H.act f x = y := by
  rw [← h.onto] at m; exact Zone.mem_image.mp m

lemma inj {x y : H.Pin o A} (m : x ∈ₕ X) (n : y ∈ₕ X)
    (e : H.act f x = H.act f y) : x = y := by
  have b : X.ker f = ⊥ := by
    have := X.dim_ker_add_image f
    rw [h.onto,h.dim] at this
    exact Zone.dim_eq_zero.mp (by simpa using this)
  have a : x-y ∈ₕ X.ker f :=
    Zone.mem_ker.mpr ⟨X.sub_mem m n, by simp [e]⟩
  rw [b,Zone.mem_bot] at a
  exact sub_eq_zero.mp a

lemma dim_image {U} (l : U ≤ X) : (U.image f).dim = U.dim :=
  Zone.dim_image_of_inj fun _ m e => h.inj (l m) X.zero_mem (by simp [e])

lemma mem {U} (l : U ≤ X) {x : H.Pin o A} (m : x ∈ₕ X) :
    H.act f x ∈ₕ U.image f ↔ x ∈ₕ U := by
  refine ⟨fun a => ?_,Zone.act_mem_image f⟩
  obtain ⟨y,n,e⟩ := Zone.mem_image.mp a
  exact h.inj (l n) m e ▸ n

lemma prod {U : H.Zone C} {g : sigX.Arr C D} {V : H.Zone D}
    (k : SpanIso U g V) : SpanIso (X.prod U) (f.prod g) (Y.prod V) := by
  constructor
  · rw [Zone.image_prod,h.onto,k.onto]
  · rw [Zone.dim_prod,Zone.dim_prod,h.dim,k.dim]

end SpanIso
end

namespace Run
variable (z : Run)

abbrev draws := z.pull.prod z.pull

variable [PrismAPI] [z.toPlayhouse.OffBook]

/-- Master hot zone. -/
abbrev fleet (p : HPrime) := z.base.red₂ p (z.axis z.master)

@[legal] lemma legal_fleet : Legal z.fleet := by unfold fleet; legal

variable [z.Starry]

lemma sail_iso (p) {x} (hx : z.Size x) :
    SpanIso (z.flood p (z.sail x)) z.pull (z.base.red₂ p (z.axis x)) := by
  have h := z.tapped_axis hx
  rw [axis,h.redImage]
  exact ⟨rfl,(h.red p).dim⟩

lemma anchor (p) : SpanIso (z.flood p z.mast) z.pull (z.fleet p) :=
  z.sail_iso p z.size_master

lemma anchors (p) :
    SpanIso (z.flood p z.masts) z.draws ((z.fleet p).prod (z.fleet p)) := by
  rw [masts,z.flood_combine p z.aboard.toFeed z.aboard.toFeed]
  exact (z.anchor p).prod (z.anchor p)

lemma aboard_fleet (p) {x} (hx : z.Size x) :
    z.base.red₂ p (z.axis x) ≤ z.fleet p :=
  z.base.Q.red_mono _ (z.widen hx z.size_master (by trop only [hx]))

end Run

end OAI.NumberTheory.EllipticRank.Casting
