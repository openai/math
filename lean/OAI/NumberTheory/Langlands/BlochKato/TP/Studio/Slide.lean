module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Jacket

/-!
Twisting a signed-null rectangle. Apply arrow APIs after sliding
either or both objects, e.g. to extend an arrow charging a tuple of poles.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

variable {P : Packets K} {c : Catalog (Profile K) (Pole K)} {E : Point}

namespace Signed

variable (S : Signed P E)

def slide (d : Paint K) : Signed P E where
  A := S.A
  W a := S.W (d + a)
  t := S.weight d

theorem slide_weight (d a) :
    (S.slide d).weight a = S.weight (d+a) := (S.weight_add d a).symm

theorem slide_slice (d a) : (S.slide d).slice a = S.slice (d+a) := by
  unfold slice
  rw [slide_weight]
  simp only [slide,add_assoc]
  rfl

theorem slide_J (d i j te a) :
    (S.slide d).J i j te a = S.J i j te (d+a) := by
  simp only [J,slide,add_sub_assoc]
  rfl

variable {S}

theorem OK.slide (h : S.OK c) {a} (ha : P.Null a) : (S.slide a).OK c where
  slice hd := by rw [slide_slice]; exact h.slice (ha.add hd)
  mono hd he le := h.mono (ha.add hd) (ha.add he) (by gcongr)
  subtract hd _ _ ne p nn hp := by
    rw [slide_J,← h.subtract (ha.add hd) ne nn hp,add_sub_assoc]; rfl
  through hd he _ _ ne p nn le := by
    rw [slide_J]
    apply h.through (ha.add hd) (ha.add he) ne nn
    rw [add_sub_assoc]; gcongr
  meet {d e k} hd he hk box seam := by
    refine h.meet (ha.add hd) (ha.add he) (ha.add hk) ?_ ?_
    · rw [Prod.fst_add,Prod.fst_add,Prod.fst_add,← add_inf]
      gcongr
    · intro r z
      change (a.2 r z + d.2 r z) ⊓ (a.2 r z + e.2 r z) ≤ (a.2 r z + k.2 r z)
      rw [← add_inf]
      exact add_le_add le_rfl (seam r z)

theorem fills_slide (h : RR.Fills S.stage) {a} (ha : P.Null a) :
    RR.Fills (S.slide a).stage := by
  intro x
  obtain ⟨⟨d,hd⟩,hx⟩ := h x
  refine ⟨⟨_,ha.neg.add hd⟩, ?_⟩
  change x ∈ S.W (a + (-a+d))
  rw [← add_assoc,add_neg_cancel,zero_add]
  exact hx

end Signed

namespace Jacket

variable {X : Rectangular K E}

def slide (J : Jacket P X) (b) : Jacket P (X.slide b) where
  S := J.S.slide (rect b)
  ink := J.ink

theorem OK.slide {J : Jacket P X} (h : J.OK c) (b) :
    (J.slide b).OK c := by
  have eq (d) : (J.slide b).S.bare.W d = J.S.bare.W (b+d) :=
    congrArg J.S.W (map_add (Studio.rect (S := Seam K)) b d).symm
  refine ⟨h.rect.slide b,h.signed.slide (P.null_rect b),?_,?_,J.S.fills_slide h.fills (P.null_rect b)⟩
  · change J.S.weight (Studio.rect b) = X.weight b
    unfold Signed.weight Rectangular.weight
    rw [Bed.shift_rect,h.weight]
    rfl
  · exact {
      draws := fun d => by rw [eq]; exact h.iso.draws _
      inj := fun d => h.iso.inj _
      surj := fun d => by rw [eq]; exact h.iso.surj _ }

end Jacket

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
