module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Scene.Local
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Fan.Mini
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Abundance

/-!
# The cocountable micro-test lemma
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Slots

variable {ι : Type} {S : Space} {A : Slots G ι S}
  {P Q R : Chart G ι} {F : MP G ι}

def Fan.SmallTests (_h : A.Fan P Q R F) : Prop :=
  ∀ (f : Profile G) (δ η : ℝ), 0 < δ → 0 < η →
    ∃ (v : Profile G) (s t : Strip G),
      Test v s t ∧ s.mass ≤ δ ∧ 0 < t.mass ∧ t.mass < δ ∧
      (A.knot f v P Q R).gap (A.row f P Q R F) ≤ η * t.mass

namespace Fan

open Langlands

variable (h : A.Fan P Q R F)

theorem typical (f v : Profile G) {κ b : ℝ} (hk : 0 < κ)
    (hb : b + b ≤ P.width - R.width)
    (he : (A.knot f v P Q R).gap (A.row f P Q R F) ≤ κ * b) :
    ∀ᶠ i in cocountable, ∀ x : Profile G, 0 < x.mass → x.mass ≤ b →
      h.meter f v (.single i x) ≤ κ * x.mass := by
  by_contra! hf
  have hh : ∃ᶠ i in cocountable, ∃ r > 0, ∃ x : Profile G, x.mass = r ∧ r ≤ b ∧
      κ * r ≤ h.meter f v (.single i x) := hf.mono <| by
    rintro i ⟨x,x0,xb,l⟩
    exact ⟨_,x0,x,rfl,xb,l.le⟩
  let B (y : ℝ) := ∃ X : MP G ι, X.mass = y ∧ κ*y ≤ h.meter f v X
  suffices ∃ y, B y ∧ b < y by
    obtain ⟨y,⟨X,_,hx⟩,by'⟩ := this
    exact (mul_lt_mul_of_pos_left by' hk).not_ge
      (hx.trans ((h.meter_le ..).trans he))
  refine Abundance.clear hh ⟨0,0,by simp,by simpa using h.meter_nonneg f v 0⟩ ?_
  rintro y ⟨X,rfl,l⟩ yb
  filter_upwards [Abundance.ev_notMem X.support.countable_toSet] with i hi
  rintro r _ ⟨x,rfl,xb,l'⟩
  have d := MP.disjoint_single hi x
  refine ⟨_, le_rfl, X ⊔ .single i x, ?_, ?_⟩
  · have eq := MP.mass_sup_add_mass_inf X (Finsupp.single i x)
    rw [d.eq_bot, show (⊥ : MP G ι) = 0 from rfl] at eq
    simpa using eq
  · rw [mul_add]
    exact (add_le_add l l').trans (h.meter_pair f v d
      ((add_le_add yb (by simpa)).trans hb))

variable [Infinite ι] [A.DetectionLaws] [A.DivisorAlgebra] [T2Space G]

theorem promote (small : h.SmallTests)
    {d e : ℝ} {K} (f : Profile G) {α β γ δ : ℝ}
    (hk : A.Invariant e K) (hq : Q.width = e)
    (hb : β < α) (hg : γ < 1) (hd : 0 < δ)
    (high : ∃ᶠ i in cocountable, ∃ x : Profile G, x.mass ≤ d-P.width ∧
      α*x.mass < A.corner f d e (A.cell (.single i x)) K) :
    ∃ p : ℝ, 0 < p ∧ p < δ ∧
      ∃ᶠ i in cocountable, ∃ g : Profile G, g.mass = p ∧
        β < (A.obj Q).size (A.seed (A.gain f R.width (.single i g)) (γ*p) Q (K Q)) := by
  let z := (P.width-R.width)/2
  have r := h.rp
  have c := h.room
  have zp : 0 < z := half_pos (sub_pos.mpr c)
  obtain ⟨v,s,t,test,hs,p,hp,err⟩ :=
    small f (min z (min R.width δ)) ((1-γ)*(α-β)*z) (by positivity)
      (mul_pos (mul_pos (sub_pos.mpr hg) (sub_pos.mpr hb)) zp)
  rw [lt_min_iff, lt_min_iff] at hp
  let l := γ*t.mass
  have hl : l < t.mass := (mul_lt_mul_of_pos_right hg p).trans_eq (one_mul _)
  have typ := h.typical f v (mul_pos (sub_pos.mpr hl) (sub_pos.mpr hb))
    (b := z) (by unfold z; linarith) (err.trans_eq (by unfold l; ring))
  refine ⟨_,p,hp.2.2,?_⟩
  refine (high.and_eventually (typ.and
    (Abundance.ev_notMem F.support.countable_toSet))).mono ?_
  rintro i ⟨⟨x,mx,hx⟩,ti,fi⟩
  have sz := hs.trans (min_le_left ..)
  obtain ⟨u,_,up,ru,s',t',h',lu,es,et⟩ :=
    h.local_test hk (r.trans c) mx hx test (sz.trans (by unfold z; linarith))
  have uz := (Profile.mass_le_mass lu).trans (es.trans_le sz)
  let X := Finsupp.single i u
  let T := Finsupp.single i t'.profile
  have tm : T.mass = t.mass := (MP.mass_single ..).trans et
  refine ⟨t'.profile,et,?_⟩
  let y := (A.obj Q).size (A.seed (A.gain f R.width T) l Q (K Q))
  suffices α - y < α - β by change β < y; linarith
  apply lt_of_mul_lt_mul_right _ up.le
  calc
    (α - y) * u.mass = α * u.mass - X.mass*y := by rw [MP.mass_single]; ring
    _ < A.corner f P.width e (A.cell X) K - X.mass*y := by gcongr
    _ ≤ (α - β) * u.mass := by
      apply le_of_mul_le_mul_left _ (sub_pos.mpr hl)
      rw [← mul_assoc _ (α-β)]
      refine le_trans ?_ (ti _ up uz)
      rw [← tm]
      apply h.charge hk hq (MP.disjoint_single fi u).symm
      · rw [MP.mass_single]
        exact uz.trans (by unfold z; linarith)
      · exact le_trans (Ivl.rect_mono _ _
          (h.mds.slot_mono P (Finsupp.single_le_single.mpr lu)) le_rfl)
          (A.tile_le_tri P R i h')
      · exact tm.trans_le hp.2.1.le
      · exact hl.le.trans tm.ge

end Fan

theorem Scene.micro_of_small [T2Space G] [Infinite ι] [A.DetectionLaws] [A.DivisorAlgebra]
    (h : A.Scene) (small : ∀ {P Q R F} (fan : A.Fan P Q R F), fan.SmallTests) :
    A.Micro := by
  intro d b e K f α β γ δ hb _ _ hk _ ha hg hd hi
  let prop (i : ι) (c : ℝ) := ∃ x : Profile G, x.mass ≤ d-c ∧
    α*x.mass < A.corner f d e (A.cell (.single i x)) K
  have h0 : ∃ᶠ i in cocountable, ∃ c > b, prop i c :=
    hi.mono <| by
      rintro i ⟨x,hx,l⟩
      exact ⟨d-x.mass,by linarith,x,by linarith,l⟩
  obtain ⟨c,hc,hfreq⟩ := Abundance.margin h0
  obtain ⟨Q,hq⟩ := Chart.exists_width G ι e
  obtain ⟨R,rfl,n⟩ := (Local.singleton Q.wire).exists_width G ι b
  obtain ⟨P,hp,dw⟩ := ((Local.singleton R.wire).insert Q.wire).exists_width G ι
    (min (R.width+1) c)
  simp at dw
  obtain ⟨F,hf⟩ := MP.exists_mass G ι hb.le
  have fan : A.Fan P Q R F := ⟨h, Chart.apart_iff.mpr dw.1,
    Chart.apart_iff.mpr dw.2, (Chart.apart_iff.mpr n).symm, hb, hf,
    by rw [hp]; exact lt_min (by linarith) hc, by
      linarith [hp.trans_le (min_le_left ..)]⟩
  have freq : ∃ᶠ i in cocountable, prop i P.width :=
    hfreq.mono <| by
      rintro i ⟨c',hc',x,hx,l⟩
      exact ⟨x,hx.trans (sub_le_sub le_rfl
        ((hp.trans_le (min_le_right ..)).trans hc'.le)),l⟩
  obtain ⟨p,hpos,hpd,fr⟩ := fan.promote (small fan) f hk hq ha hg hd freq
  refine ⟨p,hpos,hpd,fr.mono ?_⟩
  rintro i ⟨g,mg,l⟩
  exact ⟨g,mg,Q,hq,l⟩

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
