module
public import OAI.NumberTheory.RankCircuits.HX.Weight

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX

open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

variable {A B D H : kx.Wire}

namespace Zone
open Knobs

theorem image_comp (U : C.Zone A) (g : kx.Arr B D) (f : kx.Arr A B) :
    U.image (g.comp f) = (U.image f).image g := by
  ext; simp [hx_mem]

@[simp] theorem image_id (U : C.Zone A) : U.image (Knobs.id _) = U := by
  ext; simp [hx_mem]

theorem image_prod (U : C.Zone A) (V : C.Zone B) (f : kx.Arr A D) (g : kx.Arr B H) :
    (U.prod V).image (f.prod g) = (U.image f).prod (V.image g) := by
  ext z
  simp only [mem_image,mem_prod,act_prod]
  constructor
  · rintro ⟨x,⟨hx,hy⟩,rfl⟩
    exact ⟨⟨_,hx,by simp⟩,⟨_,hy,by simp⟩⟩
  · rintro ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩
    exact ⟨x.pair y, by simp [hx,hy,ex,ey]⟩

end Zone

theorem IsWeight.image_retract {w : ∀ {A}, C.Zone A → G.R} (hw : IsWeight (@w))
    (U : C.Zone A) (f : kx.Arr A B) (g : kx.Arr B A)
    (h : g.comp f = Knobs.id _) : w (U.image f) = w U := by
  apply le_antisymm (hw.image_le ..)
  simpa only [←Zone.image_comp,h,Zone.image_id] using hw.image_le (U.image f) g

namespace Zone

variable [G.Small I] {W Z : I → kx.Wire}
  (U : ∀ i, C.Zone (W i)) (f : ∀ i, kx.Arr (W i) (Z i))

theorem ker_block (hW : Legal W := by legal) (hZ : Legal Z := by legal)
    (hU : Legal U := by legal) (hf : Legal f := by legal) :
    (pi U).ker (Knobs.block f) = pi (fun i => (U i).ker (f i)) := by
  ext x
  simp (disch := licit)
  constructor
  · rintro ⟨hx,e⟩ i
    have := congrArg (fun p => p.eval i) e
    exact ⟨hx i,by simpa (disch := licit) using this⟩
  · exact fun h => ⟨fun i => (h i).1, Pin.pi_ext fun i => by simpa (disch := licit) using (h i).2⟩

/-- Simultaneous image formula. Easy inclusion plus dimension gives the other,
  avoiding simultaneous choice of preimages. -/
theorem image_block (hW : Legal W := by legal) (hZ : Legal Z := by legal)
    (hU : Legal U := by legal) (hf : Legal f := by legal) :
    (pi U).image (Knobs.block f) = pi (fun i => (U i).image (f i)) := by
  apply eq_of_le_of_dim_ge
  · rw [image_le_iff]
    simp (disch := licit)
    exact fun x hx i => act_mem_image _ (hx i)
  · apply le_of_eq
    have ht := (pi U).dim_ker_add_image (Knobs.block f)
    rw [ker_block U f] at ht
    apply add_left_cancel (a := (pi fun i => (U i).ker (f i)).dim)
    rw [ht]
    simp (disch := licit) only [dim_pi]
    rw [←Scale.sum_add (by legal) (by legal)]
    simp [dim_ker_add_image]
