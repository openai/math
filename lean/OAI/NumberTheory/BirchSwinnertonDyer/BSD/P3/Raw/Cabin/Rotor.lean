module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Camera
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reroot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Place
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Components

/-!
# Slots in the actual studio

Regular forest facts for a spoke slot. Use eligibility in both
directions, thus we can mark any axis whatsoever.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Raw.Cabin
open P2 SharedCat P4

variable {C : Context} {b : Cabin C}

def Fits (b : Cabin C) (a : Spokes) : Prop := ↑a.face ⊆ b.range

lemma Covers.fits {D a} (h : b.Covers D a) : b.Fits a := h.face
lemma Shot.fits (x : b.Shot) : b.Fits x.a := x.face

namespace Fits
variable {a : Spokes} (h : b.Fits a)

abbrev shaft (b : Cabin C) (a : Spokes) :=
  (a.face.erase a.root).toList.map b.axis

abbrev budget (s : Cut Seam) := edge s.val

include h

lemma hub : a.root ∈ b.range := h a.root_mem

lemma not_shaft : b.axis a.root ∉ shaft b a := by
  intro m
  obtain ⟨i,hi,e⟩ := List.mem_map.mp m
  obtain ⟨n,v⟩ := Finset.mem_erase.mp (Finset.mem_toList.mp hi)
  exact n (b.axis_inj (h v) h.hub e)

lemma shaft_nodup : (shaft b a).Nodup :=
  (Finset.nodup_toList _).map_on (b.axis_inj.mono
    (fun _ hi => h (Finset.mem_of_mem_erase (Finset.mem_toList.mp hi))))

lemma free_rooted :
    Rooted ⊥ (BothWays (Twist.EdgePred budget)) (b.spokes a) (shaft b a) := by
  refine ⟨(fun i => if i = b.axis a.root then 0 else 1),
    .of_map _ _ _ h.shaft_nodup (fun i hi => ?_)⟩
  have n : b.axis i ≠ b.axis a.root :=
    ne_of_mem_of_not_mem (List.mem_map_of_mem hi) h.not_shaft
  exact .edge _ (by simp [n]) ⟨⟨_,(a.spoke i).compact,rfl⟩,
    ⟨_, (a.spoke i).compact.transpose, (seamCut_rev ..).symm⟩⟩

lemma free : FreeForest (Twist.EdgePred budget) (b.spokes a) := h.free_rooted.forest

lemma rooted : Twist.EdgeRooted budget (b.spokes a) (shaft b a) :=
  h.free_rooted.mono bot_le (fun _ _ _ x => x.1)

lemma forest_mark (i) (p) : Twist.EdgeForest budget (unaryCut i p :: b.spokes a) :=
  h.free.cons_mark (i := i) ⟨_,rfl⟩

end Fits

variable (M : ModuleCat.{0} ℤ)

lemma regular {ps} (f : Twist.EdgeForest Fits.budget ps) : QSlot.Regular (b.studio M) ps :=
  (C.R.studio_isSheaf _ _).regular ((C.R.studio_frame _ _).forest_clean .edgeFrame f)

namespace Fits
variable {a : Spokes} (h : b.Fits a)
include h

lemma regular : QSlot.Regular (b.studio M) (b.spokes a) :=
  Cabin.regular M h.rooted.forest

lemma regular_mark (i) (p) : QSlot.Regular (b.studio M) (unaryCut i p :: b.spokes a) :=
  Cabin.regular M (h.forest_mark i p)

end Fits

abbrev Rotor (b : Cabin C) (a : Spokes) := QSlot (b.studio M) (b.spokes a)

namespace Fits
variable {a : Spokes} (h : b.Fits a)
include h

lemma reg (i p) : QSlot.Reg (Rotor M b a) (unaryCut i p) :=
  h.regular_mark M i p _ _ (.refl _)

lemma reg_rect {p : Cut b.T} (e : p.val.seam = 0) : QSlot.Reg (Rotor M b a) p := by
  apply Twist.cut_of_components _ (QSlot.reg_zero _) (fun _ _ => QSlot.Reg.add)
    _ (fun i => h.reg M i _)
  intro i j _
  convert QSlot.reg_zero (Rotor M b a) using 1
  apply Subtype.ext
  change Twist.pair i j (p.val.seam i j) = 0
  simp [e]

lemma rotor_mono {d d' : b.T} (i : d ⟶ d') (e : d.seam = d'.seam) :
    Mono ((Γ (Rotor M b a)).map i) := by
  have q := h.reg_rect M (p := Cut.ofLE i.le) (by simp [Cut.ofLE,e])
  exact (q.map (sections ..)).mono_map i (by simp [Cut.ofLE])

lemma mono {d d' : b.T}
    (s : Folio.Sends (b.studio M) ⟨b.spokes a,d⟩ ⟨b.spokes a,d'⟩)
    (e : d.seam = d'.seam) : Mono s.res := by
  rw [s.res_of_deg]
  exact h.rotor_mono M _ e

end Fits

@[simp]
lemma top_seam (b : Cabin C) (D : Sheet C) (a : Spokes) p :
    (b.top D a p).seam = 0 := by simp [top,rise_apply,rect]

lemma higher {d e : b.T} (h : d.seam ≤ e.seam) :
    ∃ J : b.T, d ≤ J ∧ e ≤ J ∧ e.seam = J.seam :=
  ⟨⟨d.pole ⊔ e.pole,e.seam⟩, ⟨le_sup_left,h⟩, ⟨le_sup_right,le_rfl⟩, rfl⟩

namespace Shot

lemma upper_seam (x : b.Shot) p : (x.upper p).d.seam = 0 := top_seam ..

lemma higher_upper (x y : b.Shot) p q :
    ∃ J : b.T, (x.upper p).d ≤ J ∧ (y.upper q).d ≤ J ∧ (y.upper q).d.seam = J.seam :=
  higher (by rw [upper_seam,upper_seam])

end Shot

end BSD.P3.Raw.Cabin

end OAI.NumberTheory.BirchSwinnertonDyer
