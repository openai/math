module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Slide.DivisorSlide
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SecantTheory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DivisorTheory

/-!
# Lattice via secants, value on packets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable {A : Slots G ι S}
variable {P Q R T : Chart G ι} {a b : Cut S}
variable {D E : A.Divisor}

lemma Invariant.inf {d W V} (hw : A.Invariant d W) (hv : A.Invariant d V) :
    A.Invariant d (fun P => W P ⊓ V P) where
  has e := (hw.has e).inf (hv.has e)
  smul e g := by rw [Cut.smul_inf,hw.smul e,hv.smul e]
  image e f hu := by rw [hu.iso.image_inf (hw.has e),hw.image e f hu,hv.image e f hu]

namespace Divisor

variable [T2Space G] [SecondCountableTopology G]
variable [Zoom] [ZoomGeometry]
variable [A.SecantLaws]
variable [Uncountable ι] [A.DetectionLaws] [A.ArrowLaws] (h : A.Scene)
include h

lemma wide_meet (hd : D.deg < P.width / 2) (he : E.deg < P.width / 2) :
    ∃ F : A.Divisor, IsGLB {D,E} F ∧ F P = D P ⊓ E P := by
  have ht : P.width / 2 < P.width := by linarith [D.nonneg]
  obtain ⟨F,hfd,hf⟩ := h.secant_under ((D.invariant P.width).inf (E.invariant _))
    (fun _ _ => inf_le_left) hd (by linarith)
  obtain ⟨Q,hq⟩ := Chart.exists_width G ι (P.width / 2)
  have hfe : F ≤ E :=
    (le_iff h (he.trans_eq hq.symm)).mpr <| hf.least hq <| h.carrier_divisor
      (fun _ _ => inf_le_right) (he.trans_eq hq.symm) (hq.trans_lt ht)
  refine ⟨F, ⟨?_,?_⟩,
    le_antisymm (le_inf (hfd.2 P) (hfe.2 P)) (hf.contains rfl)⟩
  · rintro _ (rfl|rfl)
    · exact hfd
    · exact hfe
  · intro C hc
    exact (le_iff h (hf.lt.trans ht)).mpr <| le_trans (le_inf
      ((hc (Set.mem_insert ..)).2 P)
      ((hc (Set.mem_insert_of_mem _ rfl)).2 P)) (hf.contains rfl)

lemma exists_meet (D E : A.Divisor) : ∃ F, IsGLB {D,E} F := by
  obtain ⟨P,hp⟩ := Chart.exists_width G ι ((max D.deg E.deg + 1)*2)
  have hde : max D.deg E.deg < P.width / 2 := by linarith
  obtain ⟨hd,he⟩ := max_lt_iff.mp hde
  obtain ⟨F,hf,-⟩ := wide_meet h hd he
  exact ⟨F,hf⟩

lemma wide_inf (hd : D.deg < P.width / 2) (he : E.deg < P.width / 2) :
    (D ⊓ E : A.Divisor) P = D P ⊓ E P := by
  obtain ⟨F,hf,eq⟩ := wide_meet h hd he
  rw [← hf.unique (isGLB_inf (exists_meet h D E)),eq]

variable [A.DivisorAlgebra]

lemma wide_sup (hd : D.deg < P.width / 2) (he : E.deg < P.width / 2) :
    (D ⊔ E : A.Divisor) P = D P ⊔ E P := by
  have ht : P.width / 2 ≤ P.width := by linarith [D.nonneg]
  have hlo : (D ⊓ E : A.Divisor).deg ≤ P.width :=
    (deg_mono inf_le_left).trans (hd.le.trans ht)
  have size := (A.obj P).size_sup_add_size_inf (D P) (E P)
  rw [← wide_inf h hd he,size_eq_deg _ h.mds hlo,size_eq_deg _ h.mds (hd.le.trans ht),
    size_eq_deg _ h.mds (he.le.trans ht),← deg_add D E,← sup_add_inf D E,deg_add] at size
  symm
  refine Ivl.eq_of_le_of_size_ge (I := A.obj P)
    (sup_le (monotone P le_sup_left) (monotone P le_sup_right)) ?_
  rw [add_right_cancel size,Divisor.size _ h.mds]
  exact min_le_left ..

lemma eval_sup (s : A.Slide) (D E : A.Divisor) (P : Chart G ι) :
    (D ⊔ E : A.Divisor) P = D P ⊔ E P := by
  obtain ⟨Q,hq⟩ := Chart.exists_width G ι (max P.width ((max D.deg E.deg + 1)*2))
  have hde : max D.deg E.deg < Q.width / 2 :=
    (lt_div_iff₀ (by norm_num)).mpr (hq ▸ lt_max_of_lt_right (by linarith))
  obtain ⟨hd,he⟩ := max_lt_iff.mp hde
  obtain ⟨a,ha,ea⟩ := (D ⊔ E : A.Divisor).exists_good h ((le_max_left ..).trans_eq hq.symm)
  refine le_antisymm ?_ (sup_le (monotone P le_sup_left) (monotone P le_sup_right))
  rw [← ea,wide_sup h hd he,ha.hom.image_sup (D.has Q)]
  exact sup_le_sup (s.natural h D ha.horizontal) (s.natural h E ha.horizontal)

end Divisor

variable [T2Space G] [SecondCountableTopology G]
variable [Zoom] [ZoomGeometry] [Uncountable ι]
variable [A.SecantLaws] [A.ArrowLaws] [A.DetectionLaws]

lemma mkDivisorLaws (s : A.Scene → A.Slide) : A.DivisorLaws where
  divisorAlgebra h := (s h).algebra h (Divisor.exists_meet h)
  divisor_le_iff h := Divisor.le_iff h
  sup_apply D E h := by
    let := (s h).algebra h (Divisor.exists_meet h)
    exact Divisor.eval_sup h (s h) D E
  natural D h := (s h).natural h D
  descend h he := (s h).descend h he

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
