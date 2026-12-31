module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.GoodLimit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Slide
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.CarrierLayer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorMaker

/-!
# Attaining the secant kernel
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable [T2Space G] [SecondCountableTopology G]
variable [Zoom] [ZoomGeometry]
variable {A : Slots G ι S} {e t : ℝ} {W : Chart G ι → Cut S}
variable {P Q R T : Chart G ι} {a b : Cut S}
variable {D E : A.Divisor} {x y : Cut S}

/-- Kill W with a kernel of the expected degree. -/
def Killed (A : Slots G ι S) (P : Chart G ι) (x : Cut S) (d : ℝ) : Prop :=
  ∃ Q a, Q.width = P.width - d ∧ A.Good P Q a ∧ x ≤ a.ker

variable [Uncountable ι] [A.DetectionLaws] [A.ArrowLaws] (h : A.Scene)
include h

omit [Zoom] [ZoomGeometry] [T2Space G] [SecondCountableTopology G] in
lemma Killed.limit {d} (hp : 0 < P.width) (hd : d < P.width)
    (hk : ∀ b > d, ∃ r, d ≤ r ∧ r < b ∧ A.Killed P x r) : A.Killed P x d := by
  obtain ⟨Q,hq⟩ := Chart.exists_width G ι (P.width - d)
  have hq' : 0 < Q.width := by linarith
  obtain ⟨a,ha,hx⟩ := h.good_limit hp hq' (X := x) fun b hb => by
    obtain ⟨r,hdr,hr,R,a,hR,ha,hx⟩ := hk (P.width - b) (by linarith)
    exact ⟨R,a,by linarith,by linarith,ha,hx⟩
  exact ⟨Q,a,hq,ha,hx⟩

namespace Synth

variable (sy : A.Synth) (hw : A.Invariant e W)
variable (ht : 0 < t) (he : t < e)
include sy hw ht he

omit [Uncountable ι] in
lemma kill [Infinite ι] (F : MP G ι) (hf : F.mass < t - A.carryInf e W t)
    (hv : A.Avoids e W t F) (hp : P.width = e) :
    A.Killed P (W P) (t - F.mass) := by
  obtain ⟨R,c,hr,hc,hx,hq⟩ := sy hw ht he F hf hp
  have hg := h.mds.good_proj P F
  obtain ⟨b,hb,rfl⟩ := (hg.ker_le h.toSeams hc.horizontal).mp (by rwa [A.ker_proj])
  obtain ⟨Q,hQ⟩ := Chart.exists_width G ι (e - t + F.mass)
  have hRQ : R.width = (Q.cut F).width := by rw [Chart.width_cut,hQ,add_sub_cancel_right,hr]
  obtain ⟨u,hu⟩ := h.exists_iso hRQ
  have hp' : F.mass < P.width := by linarith [A.carryInf_nonneg e W t]
  have hq' : F.mass < Q.width := by linarith
  obtain ⟨a,ha,ea⟩ := h.extensible.lift_good hp' hq'
    ((hc.right hg.horizontal hb).seq_hiso hu)
  have ha' : W P ≤ (a ≫ₖ A.proj Q F).ker := by
    rw [← ha.horizontal.proj_res h.mds, ea, ← Cut.seq_assoc]
    exact hx.trans (Cut.ker_le_seq ..)
  rw [Cut.ker_seq,A.ker_proj,← ha.hom.image_le_iff (hw.has hp) (h.mds.has_slot Q F)] at ha'
  have hzero := hv hp hQ ha
  rw [inf_eq_left.mpr ha',ha.hom.image_le_iff (hw.has hp) (A.obj Q).has_lo,
    ha.hom.rel.rev.image_lo,Cut.mulVal_rev] at hzero
  exact ⟨Q,a,by linarith,ha,hzero⟩

lemma kill_floor (hk : A.carryInf e W t < t)
    (ha : ∀ l < t - A.carryInf e W t, ∃ F : MP G ι,
      l < F.mass ∧ F.mass < t - A.carryInf e W t ∧ A.Avoids e W t F)
    (hp : P.width = e) :
    A.Killed P (W P) (A.carryInf e W t) := by
  refine Killed.limit h (by linarith) (by linarith) fun b hb => ?_
  obtain ⟨F,hf,hf',hv⟩ := ha (t - b) (by linarith)
  exact ⟨_,by linarith,by linarith,sy.kill h hw ht he F hf' hv hp⟩

end Synth

omit [Zoom] [ZoomGeometry] [Uncountable ι] [A.ArrowLaws]
  [T2Space G] [SecondCountableTopology G] in
lemma Invariant.le_divisor (hw : A.Invariant e W) (hp : P.width = e)
    (hle : W P ≤ D P) (hq : Q.width = e) : W Q ≤ D Q := by
  obtain ⟨u,hu⟩ := h.exists_iso (hp.trans hq.symm)
  rw [← hw.image hp hq hu,← D.image h.mds hu]
  exact Cut.image_mono_right hle

lemma Synth.support_criterion (sy : A.Synth)
    (hw : A.Invariant e W)
    {c : ℝ} (hc : 0 ≤ c) (he : c < e)
    (hs : ∀ P : Chart G ι, P.width = e → (A.obj P).size (W P) = c)
    (ht : ∀ b > c, ∃ t, c < t ∧ t < b ∧ t < e ∧ A.carryInf e W t < t) :
    ∃ D : A.Divisor, D.deg = c ∧ ∀ P : Chart G ι, P.width = e → D P = W P := by
  obtain ⟨P,rfl⟩ := Chart.exists_width G ι e
  have hk : A.Killed P (W P) c := by
    refine Killed.limit h (hc.trans_lt he) he fun b hb => ?_
    obtain ⟨t,hct,htb,hte,hk⟩ := ht b hb
    obtain ⟨Q,a,hq,ha,hx,-⟩ := sy hw (hc.trans_lt hct) hte 0 (by simpa) rfl
    exact ⟨t,hct.le,htb,Q,a,hq,ha,hx⟩
  obtain ⟨Q,a,hq,ha,hle⟩ := hk
  have ha' : A.Represents c P Q a.ker a := ⟨ha,by rwa [hq,sub_pos],hq,rfl⟩
  have ee := Ivl.eq_of_le_of_size_ge hle ((ha'.size h.mds).trans (hs P rfl).symm).le
  rw [← ee] at ha'
  obtain ⟨D,hD,heq⟩ := ha'.exists_divisor h (hw.inv rfl)
  refine ⟨D,hD,fun R hr => ?_⟩
  obtain ⟨u,hu⟩ := h.exists_iso hr.symm
  rw [← hw.image rfl hr hu, ← D.image h.mds hu, heq]

namespace CLayer

variable (cl : A.CLayer) (sy : A.Synth)
include cl sy

lemma secant (hw : A.Invariant e W)
    (ht : 0 < t) (he : t < e)
    (hk : A.carryInf e W t < t)
    (ha : ∀ l < t - A.carryInf e W t, ∃ F : MP G ι,
      l < F.mass ∧ F.mass < t - A.carryInf e W t ∧ A.Avoids e W t F) :
    ∃ D, A.Hull e W t D := by
  have g := cl.grid hw ht he
  obtain ⟨P,hp⟩ := Chart.exists_width G ι e
  obtain ⟨Q,b,hQ,hb,hx⟩ := sy.kill_floor h hw ht he hk ha hp
  obtain ⟨X,hX⟩ := MP.exists_mass G ι (sub_nonneg.mpr he.le)
  have hQ' : X.mass < Q.width := by linarith
  have ht' : (P.cut X).width = t := by rw [Chart.width_cut,hX,hp,sub_sub_cancel]
  have hc := g.res_ker hb hp hx ht' hQ'
  have hb' : A.Represents (A.carryInf e W t) P Q b.ker b := ⟨hb,by linarith,hQ,rfl⟩
  have hr := hb'.raw_res h.mds (F := X) (by rwa [Chart.width_cut,sub_pos])
  obtain ⟨D,hD,ee⟩ := hr.exists_divisor h (g.inv h.mobile ht' hc (hr.size h.mds).le)
  have hd : D.Rep P Q b :=
    Represents.unres h hb.horizontal (F := X) (by rwa [Divisor.Rep,hD,ee])
  have hle R := hw.le_divisor h hp (hx.trans_eq hd.ker) (Q := R)
  have hdt := hD.trans_lt hk
  have hcar {R : Chart G ι} (hr : R.width = t) :=
    cl.divisor hle (hdt.trans_eq hr.symm) (hr.trans_lt he)
  exact ⟨D,hdt,fun e => hle _ e,hcar,fun hr _ hy =>
    g.least hr (hcar hr) ((D.size_eq_deg h.mds (hdt.le.trans_eq hr.symm)).trans hD).le hy,hD⟩

lemma under (s : A.Slide) (hw : A.Invariant e W)
    (hle : ∀ P : Chart G ι, P.width = e → W P ≤ D P)
    (ht : D.deg < t) (hr : D.deg < e - t) :
    ∃ D', D' ≤ D ∧ A.Hull e W t D' := by
  have he : t < e := sub_pos.mp (D.nonneg.trans_lt hr)
  obtain ⟨Q,rfl⟩ := Chart.exists_width G ι t
  have hc := cl.divisor hle ht he
  have hk := hc.bound.trans_lt ((D.size_eq_deg h.mds ht.le).trans_lt ht)
  obtain ⟨E,hE⟩ := cl.secant h sy hw (D.nonneg.trans_lt ht) he hk
    (approaches hk fun m hm _ => by
      obtain ⟨F,hf,hc⟩ := D.exists_cut h hm.le
      refine ⟨F,hf,?_⟩
      intro P R hp hR a ha
      refine (inf_le_inf_right _ ((Cut.image_mono_right (hle P hp)).trans
        (s.natural h D ha.horizontal))).trans ?_
      exact (Divisor.Clean.inf h.mds hc (by rw [Chart.width_cut,hR,add_sub_cancel_right]; exact hr.le)).le)
  exact ⟨E,hE.le_of_carrier h rfl ht hc,hE⟩

end CLayer

omit h in
lemma mkSecantLaws (cl : A.Scene → A.CLayer) (sy : A.Scene → A.Synth)
    (s : A.Scene → A.Slide) : A.SecantLaws where
  carrier_of_carried h _ _ hw _ _ _ _ hy hq he := ((cl h).grid hw hq he).from_test hy rfl
  carrier_divisor h _ _ _ hle := (cl h).divisor hle
  secant h _ _ hw _ ht := (cl h).secant h (sy h) hw ht
  secant_under h _ _ hw _ hle _ ht := (cl h).under h (sy h) (s h) hw hle ht
  support_criterion h _ _ hw _ hc := (sy h).support_criterion h hw hc

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
