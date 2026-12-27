module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Compare.Cross
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Cloud
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Loft

/-!
# From arithmetic vertical data to arch comparison kit
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Compare

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

variable {R : Realization}
open Shore Rec P3.Vol P3.Paired


abbrev ArchSea (R : Realization) := PropCat (Ban ℝ R.sat)

abbrev rayObj (A : Fog R) : ArchSea R := unmixObj ((veil R).obj A)

section
variable {A B D : Fog R}

abbrev rayMap (ha : Sunny A) (f : A ⟶ B) : rayObj A ⟶ rayObj B :=
  unmix (A := (veil R).obj A) ha ((veil R).map f)

lemma rayMap_comp (ha : Sunny A) (hb : Sunny B) (f : A ⟶ B) (g : B ⟶ D) :
    rayMap ha (f ≫ g) = rayMap ha f ≫ rayMap hb g :=
  congrArg (unmix _) ((veil R).map_comp f g)

abbrev rayFrame (ha : Sunny A) (hb : Sunny B) (hd : Sunny D) (s : SumFrame A B D) :
    SumFrame (rayObj A) (rayObj B) (rayObj D) :=
  unmixFrame ha hb hd (s.image (veil R))

end

section
variable {I : Type} {u : I → ℝ} {a : ℝ} {A B : I → Fog R} {f : ∀ i, A i ⟶ B i}

lemma veil_flow (h : ChargeAt u a f) : Flow _ _ u fun i => (veil R).map (f i) :=
  let ⟨_,_,h⟩ := h
  ⟨_,.const ..,R.W.visibleΛ.mixed (.const ..) h.toRWt⟩


lemma ray_clear (h : ChargeAt u a f) (ha : ∀ i, Sunny (A i)) :
    Returns.Clear _ _ u (fun _ => a) fun i => rayMap (ha i) (f i) :=
  let ⟨_,lo,h⟩ := h
  ⟨_,fun _ => lo,.const ..,(R.W.visibleΛ.mixed (.const ..) h.toRWt).toPWt ha⟩
end

section
variable {P : Slots (Fog R)}

lemma raySlotsClear (p : SunnySlots P) : ClearSlots (P.image (veil R)) := ⟨p.lane,p.term⟩

abbrev raySlots (p : SunnySlots P) := (raySlotsClear p).light

lemma ray_πecho (p : SunnySlots P) (i : ℤ) :
    rayMap (p.term _) (πecho P.sum i) = πecho (raySlots p).sum i :=
  (congrArg (unmix _) (image_πecho ..)).trans ((raySlotsClear p).πecho_eq i)
end

variable {S : Stack (Fog R)} {r : Reactor S} {L : Loft r}

/-- Package indexed by the given arithmetic data. -/
abbrev ArchKit (h : L.Outlay) (Y : Pair (ArchSea R) ℤ) :=
  ArchPackage (raySlots h.sunnyP) _ _
    (fun i => rayFrame (h.sunnyP.term i) ((h.reactor.sunny _).term i) (h.sunny.term i)
      (L.vert.rep i))
    (fun i => rayMap ((h.reactor.sunny _).term i) (r.d L.start i))
    (fun i => rayMap (h.sunny.term i) (L.vert.d i)) Y


/-- Lie coordinate of a marked column in a kit. -/
abbrev ArchKit.letter {h : L.Outlay} {Y : Pair (ArchSea R) ℤ} (K : ArchKit h Y)
    {U : Fog R} (hu : Sunny U) (mark : U ⟶ L.slot.term 1) :
    rayObj U ⟶ rayObj S.J :=
  rayMap hu mark ≫ (K.frame 1).snd ≫
    rayMap ((h.reactor.sunny _).term 1) (S.lieπ L.start)

abbrev cloudy (L : Loft r) := L.vert.image (veil R)
abbrev sofas (L : Loft r) : Seats (cloudy L).P := seats (L.P.image (veil R))

private lemma fst_d0 (L : Loft r) (i) :
    ((cloudy L).rep i).fst ≫ (sofas L).slots.d0 i =
    (cloudy L).slot.d0 i ≫ ((cloudy L).rep _).fst := by
  have e := congrArg (veil R).map (L.legs.d0_fst i)
  rw [Functor.map_comp,Functor.map_comp,Slots.map_d0,Slots.map_d0] at e
  exact e

private lemma strict (h : L.Outlay) :
    FastSlots _ _
      (fun i => unmix (A := (cloudy L).slot.term i) (h.sunny.term i)
        ((cloudy L).d i - (cloudy L).slot.d0 i)) := by
  refine ⟨1,zero_lt_one,(ray_clear h.dev h.sunny.term).congr fun i => ?_⟩
  refine congrArg (unmix _) ?_
  rw [Functor.map_sub,Slots.map_d0,Vertical.map_d]

  rfl

namespace Bridge

variable (B : Bridge (cloudy L))

lemma has_window (h : L.Outlay)
    (core : ∀ i y, ((S.slot L.start).term i).seq.d y = 0)
    (priced : Flow _ _ Returns.lane (B.G L.start)) :
    B.Window (sofas L) where
  port := raySlotsClear h.sunnyP
  pin := ray_clear h.P.easy.sum.inr h.sunnyP.lane
  echo := (ray_clear h.P.easy.πecho (fun _ => h.sunnyP.term _)).congr (ray_πecho h.sunnyP)
  shallow := h.sunny.term
  core := core
  low := (h.reactor.sunny _).term
  inl := ray_clear h.legs_term.inl h.sunnyP.term
  inr := ray_clear h.legs_term.inr (h.reactor.sunny _).term
  fst := ray_clear h.legs_term.fst h.sunny.term
  fst_d0 := Compare.fst_d0 L
  strict := Compare.strict h
  flow := (veil_flow h.seg_term.inr).comp priced

namespace Window

variable {B} (w : B.Window (sofas L))
    {Y : Pair (ArchSea R) ℤ} (f : Y ⟶ w.kernel)
    (ticket : Returns.Ticket _ _ (turn Y) (turn w.kernel) f.f)

lemma deq (i : ℤ) :
    rayMap (A := L.slot.term i) (w.shallow i) (L.vert.d i) =
    unmix (w.shallow i) ((cloudy L).d i) :=
  congrArg (unmix _) (Vertical.map_d ..)


def kit (h : L.Outlay) (f : Y ⟶ w.kernel)
    (ticket : Returns.Ticket _ _ (turn Y) (turn w.kernel) f.f) : ArchKit h Y :=
  { w.cross f ticket with
    π_chain := fun i => (congrArg (· ≫ _) (deq w i)).trans ((w.cross f ticket).π_chain i)
    kernel_chain := fun i => ((w.cross f ticket).kernel_chain i).trans
      (congrArg (_ ≫ ·) (deq w i).symm) }

lemma kit_snd (h : L.Outlay) (i : ℤ) :
    ((w.kit h f ticket).frame i).snd = unmix (w.shallow i) (B.π L.start i) :=
  cross_snd w f ticket i

lemma kit_letter (h : L.Outlay)
    {U : Fog R} (hu : Sunny U) (mark : U ⟶ L.slot.term 1) :
    (w.kit h f ticket).letter hu mark =
    unmix (A := (veil R).obj U) hu
      ((veil R).map mark ≫ B.π L.start 1 ≫ (veil R).map (S.lieπ L.start)) := by
  rw [ArchKit.letter,kit_snd]
  rfl

end Window
end Bridge

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Compare
