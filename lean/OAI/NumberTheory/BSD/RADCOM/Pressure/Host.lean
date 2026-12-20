module
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Defs
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Ops

/-!
# Host transfer for degrees

Bridging a degree on framework cuts and on the rank lattice of cuts
under an object, for example.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open Set OAI.NumberTheory.HeckeWeil.AR

variable {L M V : Type*}

section Law
variable [Lattice L] [OrderBot L] [Add V] [Zero V] [LE V] {d : Deg L V} {x : L}

lemma Law.comap_Iic (hd : d.Law) (x : L) :
    (d.comap (Subtype.val : Iic x → _)).Law :=
  hd.comap _ rfl (fun _ _ => rfl) (fun _ _ => rfl)

lemma law_comap_Iic_iff (h : ∀ ⦃y⦄, d.Reg y → y ≤ x) :
    (d.comap (Subtype.val : Iic x → _)).Law ↔ d.Law := by
  refine ⟨fun hd => ?_, fun hd => hd.comap_Iic x⟩
  have lift ⦃u⦄ (hu : d.Reg u) : (d.comap (Subtype.val : Iic x → _)).Reg ⟨u,h hu⟩ := hu
  exact {
    sup := fun hu hv => hd.sup (lift hu) (lift hv)
    inf := fun hu hv => hd.inf (lift hu) (lift hv)
    bot := hd.bot
    deg_bot := hd.deg_bot
    supermod := fun hu hv => hd.supermod (lift hu) (lift hv)
  }

end Law

section Weak
variable [Lattice L] [OrderBot L] [TopologicalSpace L] {d : Deg L ℝ} {x : L}

lemma Weak.comap [Lattice M] [OrderBot M] [OrderTop M] [TopologicalSpace M]
    (h : d.Weak) (f : M → L) (bot : f ⊥ = ⊥)
    (sup : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (inf : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (cont : Continuous f) : (d.comap f).Weak where
  toLaw := h.toLaw.comap f bot sup inf
  usc := h.usc.comp cont.continuousOn (fun _ hx => hx)
  bdd := h.bdd.imp fun _ hb _ hy => hb hy
  host := ⟨⊤,fun _ _ => le_top⟩

lemma Weak.comap_Iic (hd : d.Weak) (x : L) :
    (d.comap (Subtype.val : Iic x → _)).Weak :=
  hd.comap _ rfl (fun _ _ => rfl) (fun _ _ => rfl) continuous_subtype_val

lemma weak_comap_Iic_iff (h : ∀ ⦃y⦄, d.Reg y → y ≤ x) :
    (d.comap (Subtype.val : Iic x → _)).Weak ↔ d.Weak := by
  refine ⟨fun hd => ⟨(law_comap_Iic_iff h).mp hd.toLaw, ?_, ?_, ⟨x,h⟩⟩, fun hd => hd.comap_Iic x⟩
  · rw [← upperSemicontinuousOn_iff_restrict]
    let f : {y | d.Reg y} → Iic x := fun y => ⟨y,h y.property⟩
    have cf : Continuous f := continuous_subtype_val.subtype_mk _
    exact (upperSemicontinuousOn_iff_restrict.mpr hd.usc).comp
      (cf.subtype_mk fun y => y.property)
  · obtain ⟨c,hc⟩ := hd.bdd
    exact ⟨c, fun y hy => hc (x := ⟨y,h hy⟩) hy⟩

lemma Same.weak {e} (h : d.Same e) (hd : d.Weak) : e.Weak where
  toLaw := h.law hd.toLaw
  usc := by
    have r : {x | d.Reg x} = {x | e.Reg x} := Set.ext h.iff
    rw [← r, ← upperSemicontinuousOn_iff_restrict]
    convert upperSemicontinuousOn_iff_restrict.mpr hd.usc using 1
    exact funext fun x => (h.eq x.property).symm
  bdd := by
    exact hd.bdd.imp fun _ hb _ hx => (h.symm.eq hx).trans_le (hb ((h.iff _).mpr hx))
  host := hd.host.imp fun _ hb _ hx => hb ((h.iff _).mpr hx)

lemma Good.comap_Iic (hd : d.Good) (x : L) :
    (d.comap (Subtype.val : Iic x → _)).Good :=
  hd.comap _ rfl (fun _ _ => rfl) (fun _ _ => rfl) continuous_subtype_val

lemma good_comap_Iic_iff (hc : IsClosed (Iic x)) (h : ∀ ⦃y⦄, d.Reg y → y ≤ x) :
    (d.comap (Subtype.val : Iic x → _)).Good ↔ d.Good := by
  refine ⟨fun hd => ⟨(law_comap_Iic_iff h).mp hd.toLaw, ?_, ?_, ⟨x,h⟩⟩, fun hd => hd.comap_Iic x⟩
  · convert (hc.isClosedEmbedding_subtypeVal.prodMap .id).isClosedMap _ hd.closed
    ext ⟨y,s⟩
    constructor
    · exact fun hy => ⟨(⟨y,h hy.1⟩,s),hy,rfl⟩
    · rintro ⟨⟨z,t⟩,hz,e⟩
      rw [← e]
      exact hz
  · obtain ⟨b,hb⟩ := hd.bdd
    exact ⟨b, fun y hy => hb (x := ⟨y,h hy⟩) hy⟩

end Weak

section H
variable [Preorder L] [Len L] {d : Deg L ℝ} {x : L} [Len (Iic x)]

lemma H_comap_Iic (h : ∀ ⦃y⦄, d.Reg y → y ≤ x) (hl : ∀ y : Iic x, len y = len (y : L)) :
    (d.comap (Subtype.val : Iic x → _)).H = d.H := by
  funext t
  unfold H
  congr 1
  have hs (y : Iic x) : (d.comap Subtype.val).score t y = d.score t y := by
    unfold score; rw [hl]; rfl
  ext s
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y,hy,(hs _).symm⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨⟨y,h hy⟩,hy,hs _⟩

lemma slope_comap_Iic (h : ∀ ⦃y⦄, d.Reg y → y ≤ x)
    (hl : ∀ y : Iic x, len y = len (y : L)) :
    (d.comap (Subtype.val : Iic x → _)).slope = d.slope := by
  unfold slope
  rw [H_comap_Iic h hl]

end H
end OAI.NumberTheory.BSD.RADCOM.Deg
