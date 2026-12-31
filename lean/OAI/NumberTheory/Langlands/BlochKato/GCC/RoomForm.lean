module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Projection
import OAI.NumberTheory.Langlands.FRep.FRepRestriction
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion

/-! # Compact subgroups in their own closure -/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {p : ℕ} [Fact p.Prime]

open scoped RoomTopology
open Window

variable [PeriodRings] {ι : QpBar p ≃+* ℂ}


open LAG FRep Set

namespace Window

variable {w : Window ι} {H : Subgroup w.Room}

/-- Complexification. -/
abbrev cx (H : Subgroup w.Room) := zClosureGroup ℂ H

lemma le_cx (H : Subgroup w.Room) : H ≤ cx H := subset_zClosure
lemma cx_closed (H : Subgroup w.Room) : ZClosed ℂ (cx H : Set w.Room) := zClosed_zClosure

lemma cx_reductive (h : IsCompact (H : Set w.Room)) :
    HasSemisimpleEmbedding ℂ (cx H) := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp h
  have d : ZDense ℂ (range (Subgroup.inclusion (le_cx H))) := by
    rw [zDense_subtype_iff, ← range_comp]
    change _ ⊆ zClosure ℂ (range (@Subtype.val _ (· ∈ H)))
    rw [Subtype.range_val]
    exact subset_rfl
  refine .of_pi_taut _ (.subgroup_subtype _) fun i =>
    ((w.algebraic_canvas (cx H) i).semisimple_comp_iff d).mp ?_
  exact (w.algebraic_canvas H i).continuous.unitary.semisimple

variable [CompactAPI]

lemma cx_form (h : IsCompact (H : Set w.Room)) :
    CompactForm (H.subgroupOf (cx H)) := by
  have := (cx_closed H).affine
  apply MaximalCompact.form _ (cx_reductive h)
  refine ⟨compact_of (le_cx H) h, ?_⟩
  intro L c l
  apply Subgroup.map_le_iff_le_comap.mp
  exact saturated (fun x hx => ⟨⟨x,le_cx H hx⟩,l hx,rfl⟩)
    h (c.image continuous_subtype_val) (Subgroup.map_subtype_le L)


lemma cx_controls (h : IsCompact (H : Set w.Room)) {x z : w.Room}
    (hx : x ∈ H) (hz : z ∈ cx H) (hx' : z * x * z⁻¹ ∈ H) :
    ∃ u ∈ H, u * x * u⁻¹ = z * x * z⁻¹ := by
  obtain ⟨u,hu,f⟩ := (cx_form h).controls ⟨z,hz⟩
  exact ⟨u,hu,congrArg Subtype.val (f ⟨x,le_cx H hx⟩ hx hx')⟩

lemma cx_conjugates (h : IsCompact (H : Set w.Room)) {K : Subgroup w.Room}
    (le : K ≤ cx H) (c : IsCompact (K : Set w.Room)) :
    ∃ z ∈ cx H, ∀ x ∈ K, z * x * z⁻¹ ∈ H := by
  obtain ⟨z,hz⟩ := (cx_form h).conjugates (compact_of le c)
  exact ⟨z,z.property,fun x hx => hz ⟨x,le hx⟩ hx⟩

lemma cx_element (h : IsCompact (H : Set w.Room)) {x : w.Room}
    (hx : x ∈ cx H) (c : CompactElement x) :
    ∃ z ∈ cx H, z * x * z⁻¹ ∈ H := by
  obtain ⟨L,k,l⟩ := c
  obtain ⟨z,hz,f⟩ := cx_conjugates h (K := L ⊓ cx H)
    inf_le_right (k.inter_right (cx_closed H).isClosed)
  exact ⟨z,hz,f _ ⟨l,hx⟩⟩

variable {N : Subgroup w.Room} [n : N.Normal]

lemma cx_inf (h : IsCompact (H : Set w.Room)) (c : ZClosed ℂ (N : Set w.Room)) :
    cx (H ⊓ N) = cx H ⊓ N := by
  refine le_antisymm (le_inf (zClosure_mono inf_le_left) (zClosure_minimal inf_le_right c)) ?_
  let J := N.subgroupOf (cx H)
  have := (cx_closed H).affine
  have : Affine ℂ J := (c.preimage regular_subtype_val).affine
  have red : HasSemisimpleEmbedding ℂ J := by
    obtain ⟨X,s,e⟩ := cx_reductive h
    exact ⟨_, s.res_normal J, e.comp (.subgroup_subtype _)⟩
  obtain ⟨L,k⟩ := CompactAPI.exists_form red
  obtain ⟨t,a⟩ := (cx_form h).conjugates (L := L.map J.subtype)
    (k.isCompact.image continuous_subtype_val)
  have r : Regular ℂ (fun x : J => t.val * x.val.val * t.val⁻¹) :=
    (regular_const.mul (regular_subtype_val.comp regular_subtype_val)).mul regular_const
  have mem (x : J) : t.val * x.val.val * t.val⁻¹ ∈ cx (H ⊓ N) :=
    r.mapsTo_zClosure (u := ((H ⊓ N : Subgroup w.Room) : Set w.Room)) (by
      intro y hy
      exact ⟨a y.val ⟨y,hy,rfl⟩, n.conj_mem _ y.property _⟩)
      (k.zDense.mem_zClosure x)
  rintro x ⟨hx,hx'⟩
  have := mem ⟨t⁻¹ * ⟨x,hx⟩ * t⁻¹⁻¹,n.conj_mem _ hx' _⟩
  simpa [mul_assoc] using this

/-! ## Tate kernel -/

variable {i j : w.I}

def kernel (w : Window ι) (i : w.I) : Subgroup w.Room :=
  (Pi.evalMonoidHom _ i).ker

local instance : (w.kernel i).Normal := by unfold kernel; infer_instance

omit [CompactAPI] in
lemma kernel_closed : ZClosed ℂ (w.kernel i : Set w.Room) :=
  zClosed_eq (regular_apply i) regular_const

omit [CompactAPI] in
lemma kernel_iso (e : (w.x i).val.Iso (w.x j).val)
    {x : w.Room} (hx : x ∈ w.monodromy) (h : x i = 1) :
    x j = 1 := by
  have a : (Project.atSlot w i).send x = 1 := funext fun _ => h
  have b : (Project.atSlot w j).send x = 1 :=
    (Project.uniq _ ((Project.iso e.some).comp (Project.atSlot w i)) hx).trans
      ((congrArg (Project.iso e.some).send a).trans (map_one _))
  exact congrFun b ()

omit [CompactAPI] in
lemma host_bare (hi : Cyclo (w.x i)) :
    w.host .bare = w.monodromy ⊓ w.kernel i := by
  ext x
  simp only [host,Subgroup.mem_inf,Subgroup.mem_iInf]
  exact ⟨fun ⟨hx,h⟩ => ⟨hx,h _ hi⟩, fun ⟨hx,h⟩ =>
    ⟨hx,fun j hj => kernel_iso (hi.trans hj.symm) hx h⟩⟩

lemma MaxForm.cx_eq (h : w.MaxForm .weighted H) : cx H = w.monodromy :=
  SetLike.coe_injective h.closure

lemma MaxForm.kernel_cx (h : w.MaxForm .weighted H) (hi : Cyclo (w.x i)) :
    cx (H ⊓ w.kernel i) = w.host .bare := by
  rw [cx_inf h.compact kernel_closed,h.cx_eq,host_bare hi]

lemma MaxForm.bare (h : w.MaxForm .weighted H) (hi : Cyclo (w.x i)) :
    w.MaxForm .bare (H ⊓ w.kernel i) := by
  apply max_of_closure
  · rw [← h.kernel_cx hi]
    exact le_cx _
  · exact h.compact.inter_right kernel_closed.isClosed
  · rw [← h.kernel_cx hi]
    exact subset_rfl

end Window

namespace Display

variable {G : Type} [Group G] [TopologicalSpace G] (D : Display ι G)

def Dark (g : G) : Prop := ∀ t, Cyclo t → D.act t g = 1

variable {D}

lemma dark_iff [CompactAPI] [GeoAPI] (h : D.Framed .weighted)
    (g : G) {s : Slot ι ℚ} (hs : Cyclo s) :
    D.Dark g ↔ D.act s g = 1 := by
  refine ⟨fun d => d _ hs, fun hs' t ht => ?_⟩
  let w := (single s).sum (single t)
  exact kernel_iso (w := w) (i := .inl ()) (j := .inr ())
    (hs.trans ht.symm) ((h.all w).le_mono ⟨g,rfl⟩) hs'

end Display
