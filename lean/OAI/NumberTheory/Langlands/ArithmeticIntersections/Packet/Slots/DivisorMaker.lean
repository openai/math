module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Compatible
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.HorizontalSmul

/-!
# Extending an invariant kernel to a divisor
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
variable {x y : Cut S}

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
lemma Compatible.smul (e : A.Compatible P x Q y) (h : A.Mobile) (g : Sym) :
    A.Compatible (g • P) (g • x) (g • Q) (g • y) where
  left := by rw [← h.smul_obj]; exact e.left.smul g
  right := by rw [← h.smul_obj]; exact e.right.smul g
  exists_iso := e.exists_iso.elim fun _ hu => ⟨_,hu.smul h g⟩
  image {u} hu := by
    have hu' : A.HIso P Q (g⁻¹ • u) := by simpa using hu.smul h g⁻¹
    rw [← e.image hu',Cut.smul_image,smul_inv_smul]

section
variable [A.DetectionLaws] (h : A.Scene)
include h

lemma Inv.compatible_smul (hx : A.Inv P x) (g : Sym) :
    A.Compatible P x (g • P) (g • x) where
  left := hx.has
  right := by rw [← h.mobile.smul_obj]; exact hx.has.smul g
  exists_iso := h.exists_iso rfl
  image := hx.image g

lemma Inv.self (hx : A.Inv P x) : A.Compatible P x P x := by
  simpa using hx.compatible_smul h 1

lemma Inv.of_compatible (hx : A.Inv P x) (e : A.Compatible P x Q y) : A.Inv Q y :=
  ⟨e.right, fun g =>
    (e.symm.trans ((hx.compatible_smul h g).trans (e.smul h.mobile g))).image⟩

lemma Inv.map (hx : A.Inv P x) (hu : A.HIso P Q a) : A.Inv Q (a.image x) :=
  hx.of_compatible h ((hx.self h).map hu)

lemma Inv.extend (hx : A.Inv P x) :
    ∃ W, A.Invariant P.width W ∧ W P = x := by
  have pick (Q : Chart G ι) (e : Q.width = P.width) :
      ∃ y, A.Compatible P x Q y := by
    obtain ⟨u,hu⟩ := h.exists_iso e.symm
    exact ⟨_,(hx.self h).map hu⟩
  let : Nonempty (Cut S) := ⟨x⟩
  choose! W hW using pick
  refine ⟨W, ⟨fun e => (hW _ e).right, ?_, ?_⟩, ((hW P rfl).eq h.mds).symm⟩
  · intro Q e g
    exact (((hx.compatible_smul h g).trans ((hW Q e).smul h.mobile g)).symm.trans
      (hW (g • Q) e)).eq h.mds
  · intro Q R u e f hu
    exact ((hW Q e).symm.trans (hW R f)).image hu

end

lemma Tag.smul (e : A.Tag P Q a R T b) (h : A.Mobile) (g : Sym) :
    A.Tag (g • P) (g • Q) (g • a) (g • R) (g • T) (g • b) := by
  intro d F X hd hf hx
  rw [← h.smul_res,← h.smul_res,← Cut.smul_ker,← Cut.smul_ker]
  exact (e F X hd hf hx).smul h g

lemma Represents.smul {c} (ha : A.Represents c P Q x a) (h : A.Mobile) (g : Sym) :
    A.Represents c (g • P) (g • Q) (g • x) (g • a) :=
  ⟨ha.good.smul h g,ha.pos,ha.width,by rw [← Cut.smul_ker,ha.ker]⟩

lemma Represents.smul_rep {D : A.Divisor} (ha : D.Rep P Q a) (h : A.Mobile) (g : Sym) :
    D.Rep (g • P) (g • Q) (g • a) := by
  simpa only [D.smul, Divisor.Rep] using ha.smul h g

lemma Represents.raw_res {c} (ha : A.Represents c P Q x a) (h : A.MDS)
    {F} (hf : 0 < (Q.cut F).width) :
    A.Represents c (P.cut F) (Q.cut F) (A.res Q F a).ker (A.res Q F a) :=
  ⟨ha.good.res h F,hf,
    by rw [Chart.width_cut,Chart.width_cut,ha.width]; ring,rfl⟩

variable [Infinite ι] [A.DetectionLaws] [A.ArrowLaws] (h : A.Scene)
include h

/-- A single representative with invariant kernel yields a divisor. -/
lemma Represents.exists_divisor {c} (ha : A.Represents c P Q x a) (hx : A.Inv P x) :
    ∃ D : A.Divisor, D.deg = c ∧ D P = x := by
  rw [← ha.ker] at hx
  let K (R : Chart G ι) y :=
    ∃ T b, A.Represents c R T y b ∧ A.Tag P Q a R T b
  have pick (R) :
      ∃ y, (R.width ≤ c → y = (A.obj R).hi) ∧ (c < R.width → K R y) := by
    rcases le_or_gt R.width c with hr|hr
    · exact ⟨_,fun _ => rfl, fun e => (hr.not_gt e).elim⟩
    obtain ⟨T,ht⟩ := Chart.exists_width G ι (R.width - c)
    have ht' : 0 < T.width := by rwa [ht,sub_pos]
    have he : R.width - T.width = P.width - Q.width := by rw [ht,sub_sub_cancel,← ha.degree]
    obtain ⟨b,hb,eb⟩ := Tag.exists_good h ha.good ha.pos (hx.self h) ht' he
    exact ⟨_,fun e => (hr.not_ge e).elim, fun _ => ⟨_,_,⟨hb,ht',ht,rfl⟩,eb⟩⟩
  choose W full rep using pick
  have comp {R R' y z} (hy : K R y) (hz : K R' z) (e : R.width = R'.width) :
      A.Compatible R y R' z := by
    obtain ⟨T,b,hb,eb⟩ := hy
    obtain ⟨U,u,hu,eu⟩ := hz
    rw [← hb.ker,← hu.ker]
    exact (eb.symm.trans h eu hb.good hu.good ha.pos).compatible
      hb.good.horizontal hu.good.horizontal (by rw [hb.width,hu.width,e]) hb.pos
  have eq {R y} (hy : K R y) : y = W R :=
    (comp hy (rep R (by obtain ⟨_,_,hb,-⟩ := hy; exact hb.lt)) rfl).eq h.mds
  refine ⟨⟨c,ha.nonneg h.mds,W,?_,fun e => full _ e,?_,?_⟩,rfl,
    (eq ⟨_,_,ha,Tag.of_compatible h ha.good ha.good rfl (hx.self h)⟩).symm⟩
  · intro d
    rcases le_or_gt d c with hd|hd
    · constructor
      · intro R e
        rw [full R (e.trans_le hd)]
        exact Ivl.has_hi _
      · intro R e g
        rw [full R (e.trans_le hd),full (g • R) (e.trans_le hd),← h.mobile.smul_obj]
        rfl
      · intro R T u e f hu
        rw [full R (e.trans_le hd),full T (f.trans_le hd),hu.iso.image_hi]
    · have hw (R) (e : R.width = d) : K R (W R) := rep R (e.symm ▸ hd)
      refine ⟨fun e => (comp (hw _ e) (hw _ e) rfl).left, ?_,
        fun e f hu => (comp (hw _ e) (hw _ f) (e.trans f.symm)).image hu⟩
      intro R e g
      obtain ⟨T,b,hb,eb⟩ := hw R e
      refine eq ⟨_,_,hb.smul h.mobile g,?_⟩
      have eg := Tag.of_compatible h ha.good (ha.good.smul h.mobile g) rfl
        (by rw [← Cut.smul_ker]; exact hx.compatible_smul h g)
      exact eg.trans h (eb.smul h.mobile g) ha.good (hb.good.smul h.mobile g) ha.pos
  · intro R hr
    obtain ⟨T,b,hb,-⟩ := rep R hr
    exact ⟨_,_,hb⟩
  · intro R T b F hb hf
    obtain ⟨U,u,hu,eu⟩ := rep R hb.lt
    have hf' : 0 < (U.cut F).width := by
      rwa [Chart.width_cut,hu.width,← hb.width,← Chart.width_cut]
    have eres := eq ⟨_,_,hu.raw_res h.mds hf', eu.res h.mds F⟩
    rw [Chart.width_cut,sub_pos] at hf hf'
    rw [← eres,hb.good.res_ker_eq h hu.good hf hf',hb.ker,hu.ker]

lemma Good.exists_divisor (ha : A.Good P Q a) (hq : 0 < Q.width) (hk : A.Inv P a.ker) :
    ∃ D : A.Divisor, D.Rep P Q a := by
  have ha' : A.Represents (P.width - Q.width) P Q a.ker a :=
    ⟨ha,hq,(sub_sub_cancel ..).symm,rfl⟩
  obtain ⟨D,ed,ek⟩ := ha'.exists_divisor h hk
  exact ⟨D,by rwa [Divisor.Rep,ed,ek]⟩

lemma Good.existsUnique_divisor (ha : A.Good P Q a) (hq : 0 < Q.width)
    (hk : A.Inv P a.ker) : ∃! D : A.Divisor, D.Rep P Q a := by
  obtain ⟨D,hd⟩ := ha.exists_divisor h hq hk
  refine ⟨D,hd,fun E (he : E.Rep P Q a) => ?_⟩
  exact Divisor.ext_val h he.lt (he.ker.symm.trans hd.ker)

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
