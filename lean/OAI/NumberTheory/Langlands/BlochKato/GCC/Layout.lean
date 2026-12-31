module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Gallery

/-! # Properties of displays: inverse limit and determination -/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] [TopologicalSpace G]
variable {F : Type} [Field F] [NumberField F]


open scoped RoomTopology
open Window

variable [PeriodRings] {ι : QpBar p ≃+* ℂ}


namespace Window
variable (w : Window ι)

abbrev sum (v : Window ι) : Window ι :=
  ⟨w.I ⊕ v.I, Sum.elim w.x v.x⟩

abbrev pull {I : Type} [Finite I] (f : I → w.I) : Window ι :=
  ⟨I, w.x ∘ f⟩

abbrev single (s : Slot ι ℚ) : Window ι :=
  ⟨Unit, fun _ => s⟩

variable {w} {v : Window ι}

lemma Good.left (h : w.Good) (v : Window ι) : (w.sum v).Good := by
  obtain ⟨j,h⟩ := h
  exact ⟨Sum.inl j,h⟩

lemma Good.right (h : v.Good) (w : Window ι) : (w.sum v).Good := by
  obtain ⟨j,h⟩ := h
  exact ⟨Sum.inr j,h⟩

end Window

/-- Literal indexing category for the inverse limit: good finite windows
with injective reindexing. A compatible family of elements here. -/
def Compatible (y : (w : Window ι) → w.Good → w.Room) : Prop :=
  ∀ {I : Type} [Finite I] (w : Window ι) (h : w.Good)
    (f : I → w.I), Function.Injective f → ∀ (hf : (w.pull f).Good) (i : I),
    y (w.pull f) hf i = y w h (f i)

namespace Display


variable (D : Display ι G)

lemma act_ext {g g' : G} (h : ∀ s, D.act s g = D.act s g') : g = g' :=
  div_eq_one.mp (D.separates _ fun s => by rw [map_div,div_eq_one]; exact h _)

/-- Full matrices indexed by slots. -/
def matrices (g : G) (s : Slot ι ℚ) : Box s := D.act s g

lemma embedding [CompactSpace G] : Topology.IsEmbedding D.matrices :=
  (Continuous.isClosedEmbedding
    (continuous_pi fun s => (D.act s).continuous)
    (fun _ _ e => D.act_ext (congrFun e))).isEmbedding

lemma pack_apply (w) (g : G) (i) : D.pack w g i = D.act (w.x i) g := rfl

/-- Topological assertion in the inverse limit property. -/
lemma window_embedding [CompactSpace G] (hne : ∃ w : Window ι, w.Good) :
    Topology.IsEmbedding
      (fun g : G => fun w : {w : Window ι // w.Good} => D.pack w.val g) :=
  (Continuous.isClosedEmbedding (continuous_pi fun _ => (D.pack _).continuous) (by
    intro _ _ e
    refine D.act_ext fun s => ?_
    obtain ⟨_,h⟩ := hne
    exact congrFun (congrFun e ⟨_,h.left (single s)⟩) (Sum.inr ())
    )).isEmbedding

variable {b : Weighting}

/-- A framed display specifies compatible compact groups. -/
def toFolio (h : D.Framed b) : Folio ι b where
  H w _ := (D.pack w).range
  form w hw := h w hw
  restrict _ _ _ _ _ := by
    rintro _ ⟨g,rfl⟩
    exact ⟨g,rfl⟩

lemma models_toFolio (h : D.Framed b) : D.Models (D.toFolio h) :=
  fun _ _ => rfl

variable {D} {P : Folio ι b} (m : D.Models P)
include m

lemma Models.framed : D.Framed b := by
  intro w hw
  rw [m w hw]
  exact P.form ..

lemma Models.family (g : G) :
    (∀ w hw, D.pack w g ∈ P.H w hw) ∧ Compatible (fun w _ => D.pack w g) :=
  ⟨fun w hw => m w hw ▸ ⟨g,rfl⟩, fun _ _ _ _ _ _ => rfl⟩

variable [CompactSpace G] (hne : ∃ w : Window ι, w.Good)
include hne

/-- Literal inverse limit: any compatible family arises uniquely. -/
theorem Models.lim (y : (w : Window ι) → w.Good → w.Room)
    (hy : ∀ w hw, y w hw ∈ P.H w hw) (hc : Compatible y) :
    ∃! g, ∀ w hw, D.pack w g = y w hw := by
  let S := fun w : {w : Window ι // w.Good} => {g | D.pack w.val g = y w.val w.property}
  have : Nonempty {w : Window ι // w.Good} := nonempty_subtype.mpr hne
  have closed : ∀ w, IsClosed (S w) := fun _ => isClosed_eq (D.pack _).continuous continuous_const
  have dir : Directed (· ⊇ ·) S := by
    rintro ⟨w,h⟩ ⟨v,k⟩
    refine ⟨⟨w.sum v, h.left _⟩, fun g hg => funext fun i => ?_, fun g hg => funext fun i => ?_⟩
    · exact (congrFun hg (Sum.inl i)).trans
        (hc _ (h.left v) Sum.inl Sum.inl_injective h i).symm
    · exact (congrFun hg (Sum.inr i)).trans
        (hc _ (h.left v) Sum.inr Sum.inr_injective k i).symm
  obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S dir
    (fun w => show y _ w.prop ∈ (D.pack w.val).range by rw [m _ w.prop]; apply hy)
    (fun w => (closed w).isCompact) closed

  have hg' : ∀ w hw, D.pack w g = y w hw :=
    fun w hw => Set.mem_iInter.mp hg ⟨w,hw⟩
  refine ⟨g,hg',fun x hx => D.act_ext fun s => ?_⟩
  obtain ⟨w,h⟩ := hne
  exact congrFun ((hx _ (h.left (single s))).trans (hg' _ _).symm) (Sum.inr ())

/-- Version for a slot tuple (no window repetition). -/
theorem Models.tracks (f : (s : Slot ι ℚ) → Box s)
    (hf : ∀ w hw, (fun i => f (w.x i)) ∈ P.H w hw) :
    ∃! g, D.matrices g = f := by
  obtain ⟨g,hg,_⟩ := m.lim hne _ hf (fun _ _ _ _ _ _ => rfl)
  obtain ⟨w,h⟩ := hne
  have e : D.matrices g = f :=
    funext fun s => congrFun (hg _ (h.left (single s))) (Sum.inr ())
  exact ⟨g,e,fun _ h' => D.embedding.injective (h'.trans e.symm)⟩


variable {H : Type} [Group H] [TopologicalSpace H] [CompactSpace H] {E : Display ι H}

theorem Models.determined (n : E.Models P) :
    ∃! e : G ≃ₜ* H, ∀ s g, E.act s (e g) = D.act s g := by
  choose f hf _ using fun g => n.tracks hne (D.matrices g) (m.family g).1
  choose i hi _ using fun h => m.tracks hne (E.matrices h) (n.family h).1
  have key (s) (g : G) : E.act s (f g) = D.act s g := congrFun (hf g) s
  let e : G ≃ₜ* H :=
   { toFun := f
     invFun := i
     left_inv g := D.embedding.injective ((hi _).trans (hf g))
     right_inv h := E.embedding.injective ((hf _).trans (hi h))
     map_mul' x y := E.act_ext fun s => by rw [map_mul, key, key, key, map_mul]
     continuous_toFun := E.embedding.continuous_iff.mpr
        (D.embedding.continuous.congr (fun g => (hf g).symm))
     continuous_invFun := D.embedding.continuous_iff.mpr
        (E.embedding.continuous.congr (fun h => (hi h).symm)) }
  refine ⟨e,key, fun e' h => ?_⟩
  ext g
  exact E.act_ext (fun s => (h s g).trans (key s g).symm)

end Display
