module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Wake
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.BandBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps

/-!
# Sun: visibility of growing covered parts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

open Langlands

open Langlands.TimeGroup _root_.Filter
open scoped Topology

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space} {A : Slots G ι S} {P Q R : Chart G ι} {z : TimeGroup G}
variable {X Y F : Profile G} {x y : Cut S}
variable [LinearOrder ι] {j : ι}

private lemma fill_ticket [NoMinOrder ι] {H : Profile G}
    (h : H.mass < Q.width) (j : ι) :
    ∃ (t : Ticket Q) (Z : MP G ι), Z j = 0 ∧
      t.G₀ = Finsupp.single j H + Z ∧
      ∀ i, ∃ W : MP G ι, W j = 0 ∧ t.trim i = Finsupp.single j H + W := by
  let R := Q.cut (Finsupp.single j H)
  have e : R.width = Q.width - H.mass := by simp [R,Chart.width_cut]
  have p : 0 < R.width := (sub_pos.mpr h).trans_eq e.symm
  obtain ⟨Z,m,w,_⟩ := MP.exists_fresh_mass_sup j (0 : MP G ι) p.le
  let u := ticket p m
  refine ⟨⟨Finsupp.single j H + Z, fun i => Finsupp.single j H + trim Z i, ?_, tendsto_const_nhds.add
    (tendsto_trim Z), ?_⟩, Z,w.zero,rfl,?_⟩
  · rw [MP.mass_add,MP.mass_single,m,e,add_sub_cancel]
  · filter_upwards [u.width] with i hi
    rwa [← Chart.cut_cut]
  · intro i
    exact ⟨trim Z i, le_antisymm ((trim_le Z i j).trans_eq w.zero) bot_le, rfl⟩

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] [LinearOrder ι] in
private lemma slip {Z : MP G ι} (e : Z j = 0) (le : X ≤ Y) :
    Finsupp.single j Y ⊔ (Finsupp.single j X + Z) = Finsupp.single j Y + Z := by
  rw [add_comm _ Z,MP.add_single_sup e,sup_comm Z,← sup_assoc,
    sup_of_le_left (Finsupp.single_le_single.mpr le), sup_comm,← MP.add_single_sup e,add_comm]

private lemma flank {C : Profile G} {Z : MP G ι}
    (m : A.MDS) (mob : A.Mobile) (hx : (A.obj P).Has x) (sx : Supports {P.wire} x)
    (le : X ≤ Y) (e : Z j = 0)
    (fit : (Y+C).mass + Z.mass ≤ P.width) :
    A.Flank P x (.single j Y) (.single j C) (.single j X + Z) := by
  refine Flank.make m mob hx sx Z (slip e le) ?_ ?_
  · rw [disjoint_iff, show (⊥ : MP G ι) = 0 from rfl]
    ext i
    by_cases ij : i = j
    · subst i; simp [e]
    · simp [Ne.symm ij]
  · rw [Chart.width_cut,MP.mass_single,MP.mass_single]
    rw [Profile.mass_add] at fit
    linarith

variable [NoMinOrder ι] [Nonempty ι] [Zoom] [T2Space G]

private lemma edge
    (hx : (A.obj P).Has x) (sx : Supports {P.wire} x)
    (hy : (A.obj Q).Has y) (sy : Supports {Q.wire} y)
    (w : F.mass + scale z * Q.width < P.width)
    (fit : (F.zoom z).mass < Q.width)
    (all : ∀ {f}, Band thinU.f z f zMass →
        ∃ c : A.Pier P Q z, c.f = f ∧ ∀ t, c.Carries t x y) (j : ι) :
    Edge z F (fun g => A.filled P x (.single j g)) (fun g => A.voids Q y (.single j g)) := by
  intro H h b l m
  have hq := (Profile.mass_le_mass h).trans_lt fit
  obtain ⟨t,Z,e,full,tr⟩ := fill_ticket hq j
  have band := (Band.thin z).comp l
  rw [show Strip.mass ∘ b = zMass from funext m] at band
  obtain ⟨c,cf,carry⟩ := all band
  let W := Z.zoom z⁻¹
  have e' : W j = 0 := by simp [W,MP.zoom_apply,e]
  have land : c.land t = Finsupp.single j (H.zoom z⁻¹) + W := by
    rw [Coast.land,full,MP.zoom_add,MP.zoom_single]
  have wide : F.mass + (c.land t).mass < P.width := by rwa [c.mass]
  refine ⟨_, fun i Y => c.residue t x y i (.single j Y) (.single j H), c.ballot.small,?_,?_⟩
  · intro Y _ hyf
    have dx := (apart_singleton.mpr (Chart.apart_right.mp c.p.apart.symm)).of_support
      (.singleton _) sx
    refine c.sounding t hx dx hy (carry t) ?_ (by simpa) ?_ ?_
    · simpa using (Profile.mass_le_mass hyf).trans_lt
        ((le_add_of_nonneg_right (MP.mass_nonneg _)).trans_lt wide)
    · rw [land, MP.zoom_single, ← Finsupp.single_add, slip e' le_add_self,
        Finsupp.single_add,add_assoc]
    · rw [MP.mass_add,MP.mass_single]
      exact (add_le_add_left (Profile.mass_le_mass hyf) _).trans_lt wide
  filter_upwards [c.access j,t.width] with i access width
  obtain ⟨V,v,tv⟩ := tr i
  intro Y C lo hi s r test le tiny
  rw [Finsupp.single_add,Finsupp.single_add]
  change _ ≤ _ + (_ + (_ - r.profile.mass)) * C.mass
  rw [← MP.mass_single j C, ← MP.mass_single j r.profile]
  refine c.wake t i ?_ ?_ (by rw [MP.mass_single]; exact tiny) ?_
  · rw [land]
    apply flank c.p.mds c.p.mobile hx sx lo e'
    rw [land,MP.mass_add] at wide
    exact (add_le_add (Profile.mass_le_mass hi)
      (le_add_of_nonneg_left (MP.mass_nonneg _))).trans wide.le
  · rw [tv]
    apply flank c.p.mds c.p.mobile hy sy le_rfl v
    rw [tv,Chart.width_cut,MP.mass_add,MP.mass_single] at width
    rw [Profile.mass_add]
    change r.profile.mass ≤ _ at tiny
    linarith only [width,tiny]
  · simpa only [MP.mass_single] using access Y H s r (cf ▸ test) C le
/-- Growing coverage at profile F. -/
def Growing (A : Slots G ι S) (P : Chart G ι) (x : Cut S) (j : ι) (F : Profile G) : Prop :=
  ∀ Y : Profile G, Y ≤ F → Y.mass < F.mass →
    A.filled P x (.single j Y) < A.filled P x (.single j F)

/-- A period endowed with cost coverage propagation over zooms. -/
structure Summer (A : Slots G ι S) (h : S.Gauge) (j : ι) : Prop extends A.Period h j where
  sun {P Q : Chart G ι} {x y : Cut S} {X Y F : Profile G} {a b δ : ℝ} {z : TimeGroup G}
      (hp : P.Fresh j) (hq : Q.Fresh j) (sep : P.wire ≠ Q.wire)
      (u : A.Prize P h a b (.single j X) x)
      (n : A.Prize Q h (a-δ) (b+δ) (.single j Y) y) (d : 0 < δ)
      (w : X.mass + scale z * Q.width < P.width) (fit : Y.mass < Q.width)
      (le : X.zoom z ≤ Y) (f : F ≤ X) (g : A.Growing P x j F) :
      A.slot Q (.single j (F.zoom z)) ≤ y

lemma Survey.summer [ZoomGeometry] [Replay S 1] [Visibility] [SecondCountableTopology G]
    (r : A.Survey) (sat : Sat S) {σ : ZIdx → ι} (esc : Tendsto σ thinU.f atBot)
    {h : S.Gauge} (p : A.Period h j) : A.Summer h j := by
  refine ⟨p,?_⟩
  intro P Q x y X Y F a b δ z hp hq sep u n d w fit le f g
  have pos := Y.mass_nonneg.trans_lt fit
  have fx := (le_add_of_nonneg_right (mul_pos (scale_pos z) pos).le).trans_lt w
  have fq : F.zoom z ≤ Y := le_trans (by simpa) le
  refine Cut.gap_eq_zero.mp (Visibility.zero
    (p.mds.filled_potential u.has j) (p.mds.voids_potential n.has j) g
    (edge u.has u.support n.has n.support
      ((add_le_add_left (Profile.mass_le_mass f) _).trans_lt w)
      ((Profile.mass_le_mass fq).trans_lt fit) ?_ j))
  intro b band
  obtain ⟨c,e⟩ := r.pier sep pos
    ((le_add_of_nonneg_left X.mass_nonneg).trans_lt w) esc band
  refine ⟨c,e,c.awarded sat c.manifest (r.replacements sat esc)
    p hp hq (c.flat p hp hq) u n d (by simpa) (by simpa) ?_⟩
  rwa [MP.zoom_single,Finsupp.single_le_single]

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
