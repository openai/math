module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Original
public import OAI.NumberTheory.Langlands.LAG.CompactAPI
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Palette
import OAI.NumberTheory.Langlands.LAG.Dominant

/-! # Compact forms in monodromy -/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {p : ℕ} [Fact p.Prime]

open scoped RoomTopology
open Window

variable [PeriodRings] {ι : QpBar p ≃+* ℂ}


namespace Window

open LAG FRep
variable (w : Window ι)

lemma orbit_apply (σ : AbsGal ℚ) (i : w.I) :
    (w.orbit σ i).val = (w.x i).1.ρ σ := rfl

lemma monodromy_eq : (w.monodromy : Set w.Room) =
    zClosure ℂ (Set.range w.orbit) := rfl

lemma orbit_mem (σ) : w.orbit σ ∈ w.monodromy :=
  subset_zClosure ⟨σ,rfl⟩

def denseOrbit : AbsGal ℚ →* w.monodromy :=
  w.orbit.codRestrict _ w.orbit_mem

/-- Slot projection from a subgroup. -/
abbrev canvas (H : Subgroup w.Room) (i : w.I) : FRep ℂ H :=
  (taut ℂ (w.x i).1).comp ((Pi.evalMonoidHom _ i).comp H.subtype)

lemma algebraic_canvas (H : Subgroup w.Room) (i : w.I) :
    (w.canvas H i).Algebraic := by
  apply (algebraic_taut _).comp
  exact (regular_apply i).comp regular_subtype_val


lemma zDense : ZDense ℂ (Set.range w.denseOrbit) := by
  apply zDense_subtype_iff.mpr
  rw [← Set.range_comp]
  exact fun _ h => h

instance : Affine ℂ w.monodromy :=
  (show ZClosed ℂ (w.monodromy : Set w.Room) from zClosed_zClosure).affine

lemma reductive :
    HasSemisimpleEmbedding ℂ w.monodromy := by
  refine .of_pi_taut w.monodromy.subtype (.subgroup_subtype _) (fun i => ?_)
  apply ((w.algebraic_canvas _ i).semisimple_comp_iff w.zDense).mp
  exact (w.x i).2.semisimple

lemma palette (H : Subgroup w.Room) :
    Palette (FRep.Algebraic : FRep ℂ H → Prop) where
  cont h x a := (h x a).continuous
  separates _ h := Subtype.ext (funext fun i => Units.ext (h _ (w.algebraic_canvas H i)))
  one := algebraic_one
  prod := Algebraic.prod
  tensor := Algebraic.tensor
  dual := Algebraic.dual

variable {w} {H K : Subgroup w.Room}

/-- Compact groups in a room are saturated relative to compact ambient groups. -/
lemma saturated (le : H ≤ K) (h : IsCompact (H : Set w.Room))
    (k : IsCompact (K : Set w.Room))
    (d : (K : Set w.Room) ⊆ zClosure ℂ (H : Set w.Room)) :
    K ≤ H := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp h
  have : CompactSpace K := isCompact_iff_compactSpace.mp k
  have s : Function.Surjective (Subgroup.inclusion le) := by
    apply (w.palette K).surjective _ (by exact continuous_subtype_val.subtype_mk _)
    intro X hX a hh g x
    have rel := zDense_subtype_of_subset le d
    exact (hX x a).eqOn_zClosure regular_const

      (fun t ht => hh ⟨t.val,ht⟩ x) (rel.mem_zClosure g)
  intro x hx
  obtain ⟨y,e⟩ := s ⟨x,hx⟩
  have e' : y.val = x := congrArg Subtype.val e
  exact e' ▸ y.property

variable {b : Weighting}

lemma max_of_closure (h : H ≤ w.host b)
    (c : IsCompact (H : Set w.Room))
    (d : (w.host b : Set w.Room) ⊆ zClosure ℂ (H : Set w.Room)) :
    w.MaxForm b H :=
  ⟨⟨h,c⟩, fun _ hk le => saturated le c hk.2 (fun _ hx => d (hk.1 hx))⟩

lemma MaxForm.le (h : w.MaxForm b H) : H ≤ w.host b := h.1.1

lemma MaxForm.le_mono (h : w.MaxForm b H) : H ≤ w.monodromy :=
  h.le.trans (by cases b; exact le_rfl; exact inf_le_left)

lemma MaxForm.compact (h : w.MaxForm b H) : IsCompact (H : Set w.Room) := h.1.2

lemma compact_of (h : H ≤ K) (c : IsCompact (H : Set w.Room)) :
    IsCompact (H.subgroupOf K : Set K) := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  change IsCompact ((H.subgroupOf K).map K.subtype : Set w.Room)
  rwa [Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr h]

variable [CompactAPI]

lemma MaxForm.form (h : w.MaxForm .weighted H) :
    CompactForm (H.subgroupOf w.monodromy) := by
  apply MaximalCompact.form _ w.reductive
  refine ⟨compact_of h.le_mono h.compact, ?_⟩
  intro L c le
  apply Subgroup.map_le_iff_le_comap.mp
  exact h.2 ⟨Subgroup.map_subtype_le L, c.image continuous_subtype_val⟩
    (fun x hx => ⟨⟨x,h.le_mono hx⟩, le hx,rfl⟩)

lemma MaxForm.conjugates (h : w.MaxForm .weighted H)
    (le : K ≤ w.monodromy) (c : IsCompact (K : Set w.Room)) :
    ∃ t ∈ w.monodromy, ∀ x ∈ K, t * x * t⁻¹ ∈ H := by
  obtain ⟨t,ht⟩ := h.form.conjugates (compact_of le c)
  exact ⟨_,t.property,fun x hx => ht ⟨x,le hx⟩ hx⟩

lemma MaxForm.closure (h : w.MaxForm .weighted H) :
    zClosure ℂ (H : Set w.Room) = (w.monodromy : Set w.Room) := by
  apply Set.Subset.antisymm
  · exact zClosure_minimal h.le_mono zClosed_zClosure
  · have d := zDense_subtype_iff.mp h.form.zDense
    exact d.trans (zClosure_mono (by rintro _ ⟨x,hx,rfl⟩; exact hx))

lemma exists_max (w : Window ι) : ∃ H, w.MaxForm .weighted H := by
  obtain ⟨H,h⟩ := CompactAPI.exists_form w.reductive
  exact ⟨_, max_of_closure (Subgroup.map_subtype_le H)
    (h.isCompact.image continuous_subtype_val)
    (zDense_subtype_iff.mp h.zDense)⟩

/-- Compact forms map forward along algebraic projections. -/
lemma MaxForm.map (h : w.MaxForm .weighted H) {v : Window ι}
    (f : w.Room →* v.Room) (hf : Regular ℂ f)
    (e : w.monodromy.map f = v.monodromy) :
    v.MaxForm .weighted (H.map f) := by
  refine max_of_closure ((Subgroup.map_mono h.le_mono).trans_eq e)
    (h.compact.image hf.continuous) ?_
  change (v.monodromy : Set v.Room) ⊆ zClosure ℂ (f '' (H : Set w.Room))
  rw [← e, ← hf.zClosure_image, h.closure]
  exact subset_zClosure

omit [CompactAPI] in
lemma onto {v : Window ι}
    (f : w.Room →* v.Room) (hf : Regular ℂ f)
    (e : ∀ σ, f (w.orbit σ) = v.orbit σ) :
    w.monodromy.map f = v.monodromy := by
  have h : Set.MapsTo f w.monodromy v.monodromy := by
    apply hf.mapsTo_zClosure
    rintro _ ⟨σ,rfl⟩
    exact ⟨σ,(e _).symm⟩
  let j := (f.comp w.monodromy.subtype).codRestrict v.monodromy (fun x => h x.property)
  have sur : Function.Surjective j := by
    apply surjective_of_dominant (k := ℂ)
    · exact (CoordEmbedding.subgroup_subtype v.monodromy).regular_iff.mpr
        (hf.comp regular_subtype_val)
    · apply v.zDense.mono
      rintro _ ⟨σ,rfl⟩
      exact ⟨w.denseOrbit σ,Subtype.ext (e _)⟩

  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact h hx
  · intro x hx
    obtain ⟨y,hy⟩ := sur ⟨x,hx⟩
    exact ⟨_,y.property, congrArg Subtype.val hy⟩

/-- We can extend any given compact form downstairs. -/
lemma MaxForm.lift {v : Window ι} {L : Subgroup v.Room}
    (h : v.MaxForm .weighted L)
    (f : w.Room →* v.Room) (hf : Regular ℂ f)
    (e : w.monodromy.map f = v.monodromy) :
    ∃ H, w.MaxForm .weighted H ∧ H.map f = L := by
  obtain ⟨H,k⟩ := w.exists_max
  have l := k.map f hf e
  obtain ⟨t,ht,hc⟩ := h.conjugates l.le_mono l.compact
  rw [← e] at ht
  obtain ⟨s,hs,rfl⟩ := ht
  let c := (MulAut.conj s).toMonoidHom
  have m : w.MaxForm .weighted (H.map c) := by
    apply k.map c ((regular_const.mul regular_id).mul regular_const)
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact mul_mem (mul_mem hs hx) (inv_mem hs)
    · intro x hx
      exact ⟨_,mul_mem (mul_mem (inv_mem hs) hx) hs,
        show s * (s⁻¹ * x * s) * s⁻¹ = x by simp [mul_assoc]⟩
  refine ⟨_,m, ((m.map f hf e).eq_of_ge h.1 ?_).symm⟩
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  change f (s * x * s⁻¹) ∈ _
  simpa using hc (f x) ⟨x,hx,rfl⟩
