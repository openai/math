module
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Map
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

open Filter MeasureTheory Set
open scoped Topology

variable {C D : Sheet} [C.Length] [D.Length] [C.Ranked] [D.Ranked]
variable {F : C.Map D} {X X' : C.Ob} {Y Y' : D.Ob}
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {L : Label X.End α} {L' : Label X'.End α} {M : Label Y.End α} {M' : Label Y'.End α}

variable {K : Label X.End β} {N : Label Y.End β}
variable {l : F.Link}

namespace Link.MapsLabel

variable {J : Label X.End (α × β)} {J' : Label Y.End (α × β)}

lemma fst (h : l.MapsLabel J J') : l.MapsLabel J.fst J'.fst := h.map measurable_fst

lemma snd (h : l.MapsLabel J J') : l.MapsLabel J.snd J'.snd := h.map measurable_snd

variable [F.PP] [F.LengthPreserving]

lemma pair_right (h : l.MapsLabel J.fst M) (h' : l.MapsLabel J.snd N) :
    l.MapsLabel J (M.pair N) := by
  obtain rfl := h.src; obtain rfl := h.tgt
  have hj := l.mapsLabel_post J
  rw [Label.pair_eq (hj.fst.same h).eq (hj.snd.same h').eq]
  exact hj

lemma of_fst_snd (h : l.MapsLabel J.fst J'.fst) (h' : l.MapsLabel J.snd J'.snd) :
    l.MapsLabel J J' := by
  have := h.pair_right h'
  rwa [Label.pair_eq (J := J') rfl rfl] at this

lemma pair [CompleteSpace X.End] [StandardBorelSpace α] [StandardBorelSpace β]
    (h : l.MapsLabel L M) (h' : l.MapsLabel K N) (hc : L.Commutes K) :
    l.MapsLabel (L.pair K) (M.pair N) :=
  pair_right (by rwa [Label.fst_pair hc]) (by rwa [Label.snd_pair hc])

end Link.MapsLabel

lemma label_pair (F : C.Map D) [F.PP] [F.LengthPreserving]
    [Nonempty α] [Nonempty β] [CompleteSpace X.End] [StandardBorelSpace α] [StandardBorelSpace β]
    (dx : F.Dom X) (hc : L.Commutes K) :
    F.label (L.pair K) = (F.label L).pair (F.label K) :=
  ((F.link_mapsLabel dx _).same ((F.link_mapsLabel dx L).pair (F.link_mapsLabel dx K) hc)).eq

variable [Nonempty α]
variable [C.Tensor] [C.Rectangle] [C.ProductLength]
variable [D.Tensor] [D.Rectangle] [D.ProductLength] [F.Sym]
variable {K' : Label X'.End β} {N' : Label Y'.End β}
variable {l' : F.Link}

namespace Link.MapsLabel

lemma tensorRight (h : l.MapsLabel L M) (hx : l'.src = X') (hy : l'.tgt = Y') :
    (l * l').MapsLabel (L.tensorRight X') (M.tensorRight Y') := by
  subst X'; subst Y'; obtain rfl := h.src; obtain rfl := h.tgt
  exact ⟨rfl, rfl, fun s ↦ by rwₒ [Label.proj_tensorRight, Label.proj_tensorRight,
    l.arr_mul _ _ _ (L.on_proj _), h.proj, arr_id]⟩

lemma tensorLeft (h : l.MapsLabel L M) (hx : l'.src = X') (hy : l'.tgt = Y') :
    (l' * l).MapsLabel (L.tensorLeft X') (M.tensorLeft Y') := by
  subst X'; subst Y'; obtain rfl := h.src; obtain rfl := h.tgt
  exact ⟨rfl, rfl, fun s ↦ by rwₒ [Label.proj_tensorLeft, Label.proj_tensorLeft,
    l'.arr_mul _ _ _ (by wt) (L.on_proj _), h.proj, arr_id]⟩

lemma tensor [F.PP] [F.LengthPreserving] [CompleteSpace (X * X').End] [Nonempty β]
    [StandardBorelSpace α] [StandardBorelSpace β]
    (h : l.MapsLabel L M) (h' : l'.MapsLabel K' N') :
    (l * l').MapsLabel (L.tensor K') (M.tensor N') :=
  (h.tensorRight h'.src h'.tgt).pair (h'.tensorLeft h.src h.tgt) (L.commutes_cylinders K')

end Link.MapsLabel

variable (F) [F.PP] [F.LengthPreserving]

lemma label_tensorRight_split (dx : F.Dom X) (dx' : F.Dom X') (L : Label X.End α) :
    (F.label (L.tensorRight X')).Intertwines
      ((F.label L).tensorRight (F.ob X')) (F.split X X') := by
  rw [← F.iso_mul_link dx dx']
  exact ((F.link_mapsLabel dx L).tensorRight (F.src_link dx') (F.tgt_link dx')).iso

lemma label_tensorLeft_split (dx : F.Dom X) (dx' : F.Dom X') (L : Label X.End α) :
    (F.label (L.tensorLeft X')).Intertwines
      ((F.label L).tensorLeft (F.ob X')) (F.split X' X) := by
  rw [← F.iso_mul_link dx' dx]
  exact ((F.link_mapsLabel dx L).tensorLeft (F.src_link dx') (F.tgt_link dx')).iso

lemma label_tensor_split [CompleteSpace (X * X').End] [Nonempty β]
    [StandardBorelSpace α] [StandardBorelSpace β] (dx : F.Dom X) (dx' : F.Dom X')
    (L : Label X.End α) (K' : Label X'.End β) :
    (F.label (L.tensor K')).Intertwines ((F.label L).tensor (F.label K')) (F.split X X') := by
  rw [← F.iso_mul_link dx dx']
  exact ((F.link_mapsLabel dx L).tensor (F.link_mapsLabel dx' K')).iso

variable [F.StrictMul]

lemma label_tensorRight (dx : F.Dom X) (dx' : F.Dom X') (L : Label X.End α) :
    (F.label (L.tensorRight X')).Same ((F.label L).tensorRight (F.ob X')) := by
  apply (F.link_mapsLabel (F.dom_mul dx dx') _).same
  rw [F.link_mul dx dx']
  exact (F.link_mapsLabel dx L).tensorRight (F.src_link dx') (F.tgt_link dx')

lemma label_tensorLeft (dx : F.Dom X) (dx' : F.Dom X') (L : Label X.End α) :
    (F.label (L.tensorLeft X')).Same ((F.label L).tensorLeft (F.ob X')) := by
  apply (F.link_mapsLabel (F.dom_mul dx' dx) _).same
  rw [F.link_mul dx' dx]
  exact (F.link_mapsLabel dx L).tensorLeft (F.src_link dx') (F.tgt_link dx')

lemma label_tensor [CompleteSpace (X * X').End] [Nonempty β]
    [StandardBorelSpace α] [StandardBorelSpace β] (dx : F.Dom X) (dx' : F.Dom X')
    (L : Label X.End α) (K' : Label X'.End β) :
    (F.label (L.tensor K')).Same ((F.label L).tensor (F.label K')) := by
  apply (F.link_mapsLabel (F.dom_mul dx dx') _).same
  rw [F.link_mul dx dx']
  exact (F.link_mapsLabel dx L).tensor (F.link_mapsLabel dx' K')

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
