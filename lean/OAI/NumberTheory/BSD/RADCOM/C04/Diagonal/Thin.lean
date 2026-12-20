module

public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Gain
public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Arc
import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Contacts
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import Mathlib.Tactic.LinearCombination

/-!
# Gain on a thin age grade

We use two applications of submodularity, enhanced by contact
rewards.

* For the first pair, `D` and a packet at complementary depth,
  we use the local overlap estimate.
* For the second pair, their intersection and the small third
  packet, we use that contact gives full local inclusion on a
  shorter duration. This gives the term in the gain depending on
  the remaining size in the depth step.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Kite
open Sheet OAI.NumberTheory.HeckeWeil.AR Set Filter

variable {W : Coh} [W.Zonal] {E : Curve} {Ps S : GoodSet} {B : Box} {a : ℝ}
  {K : Kite W E} (h : K.Laws Ps B a)
include h
variable {P Q R : E.Point KB} {g : Grade B} {t : Step} (hw : g.v-g.u ≤ a*t.s^2)

private theorem arcLaw (Z : Slice W) (hz : Z.Laws K.amb) (hp : P ∈ E.labels) :
    LocalLaw W.charge (Z.flag K.amb) (fun x => Z.take K.amb (K.gp g a P x))
      (Z.take K.amb (K.base g)) (Z.scale * K.mass g) where
  anti := fun _ _ le =>
    hz.mono (h.reg_gp _ hp _) (h.reg_gp _ hp _) (h.gp_anti g hp le)
  le _ := hz.mono (h.reg_gp _ hp _) (h.reg_base _) (K.gp_le ..)
  rate y _ hx := by
    rw [hz.rate (h.reg_base _) (h.reg_gp _ hp _) hx, ← vol, h.vol_gp _ hp]
    ring

variable [Accounts] [ArcTheory]
include hw

omit [Accounts] in
private theorem first_loc (hp : P ∈ E.labels) (hq : Q ∈ E.labels)
    {D} (hd : W.Reg K.amb D)
    (hl : K.gp g a P t.y ≤ D) (hu : D ≤ K.gp g a P (t.y-t.s))
    (hs : D ⊔ K.gp g a Q t.z = K.base g)
    {F : NF} {p} (hp' : P ∈ E.rational F) (hq' : Q ∈ E.rational F)
    (hp0 : p ∈ Ps) (s : Sector F (some p)) {l}
    (hpos : 0 < l) (he : E.contact s.lift (P-Q) = l) :
    Claim K.amb D (K.gp g a Q t.z) s
      ((t.z * K.vol g D - 2*t.s^2*K.mass g) * (B.nuLo*a) * l) := by
  let Z : Slice W := ⟨some p,F,s,B.nuLo*a*l⟩
  have hd' : 0 < Z.d := mul_pos (mul_pos B.nuLo_pos h.apos) hpos
  refine ⟨_, hd', ?_⟩
  have hz := ArcTheory.laws (Z := Z) h.bundle hd'
  have line := hz.line (h.reg_base g)
  change _ ≤ Z.reward ..
  rw [hz.reward hd (h.reg_gp _ hq _), hs]
  have hc (u) (hu : u ∈ Icc 0 1) :
      Barrier (Z.flag K.amb) (fun x => Z.take K.amb (K.gp g a P x)) 1 (1+t.s^2)
        (Z.flag K.amb u ⊔ Z.take K.amb (K.gp g a Q (1-u))) := by
    intro v hv
    rcases le_or_gt u v with le | lt
    · exact inf_le_left.trans ((line.anti hu hv le).trans le_sup_left)
    exact hz.sub (h.reg_gp _ hp _) (h.reg_gp _ hq _) hv.1 lt hu.2
      (ArcTheory.contact h g hp hq (sub_nonneg.mpr hu.2)
        (by linear_combination hw)
        (sub_pos.mpr lt) hpos rfl hp0 s hp' hq' he)
  have hn := mul_nonneg hz.pos.le (h.mass_nonneg g)
  refine le_trans ?_ (contact_overlap line hz.last hn
    (arcLaw h Z hz hp) (arcLaw h Z hz hq) (sq_nonneg _) hc
    (x := Z.scale * K.vol g D)
    t.zpos.le t.spos.le t.sy t.yz
    (hz.mono hd (h.reg_gp _ hp _) hu) (hz.mono (h.reg_gp _ hp _) hd hl)
    (hz.rate (h.reg_base _) hd ⟨t.zpos.le,t.z_lt.le⟩))
  rw [show s.weight * (_ * (B.nuLo*a) * l) =
      Z.scale * (t.z * K.vol g D - 2*t.s^2*K.mass g) by
    simp [Slice.scale, Slice.wt, Z]; ring]
  linear_combination (t.s^2/2)*hn

omit [Accounts] in
private theorem second_loc
    (hS : S ≤ Ps) (hp : P ∈ E.labels) (hr : R ∈ E.labels)
    {X} (hx : W.Reg K.amb X) {u v}
    (hu : X ≤ K.gp g a P u) (hv : v - t.s ≤ u)
    (hpos : 0 < gap X (K.gp g a R t.s) * ((v-3*t.s) * (B.nuLo*a))) :
    ∀ᶠ F in atTop, ∀ p ∈ S, ∀ (s : Sector F (some p)) l, 0 < l →
      E.contact s.lift (P-R) = l →
      Claim K.amb X (K.gp g a R t.s) s
        (gap X (K.gp g a R t.s) * ((v-3*t.s) * (B.nuLo*a)) * l) := by
  have ha := h.apos
  have hn := mul_pos B.nuLo_pos ha
  have hd := pos_of_mul_pos_left (pos_of_mul_pos_right hpos (gap_nonneg ..)) hn.le
  filter_upwards [eventually_rational P, eventually_rational R]
    with F hp' hr' p hp0 s l hl he
  let Z : Slice W := ⟨some p,F,s,(v-3*t.s)*(B.nuLo*a*l)⟩
  have hz : 0 < Z.d := mul_pos hd (mul_pos hn hl)
  rw [mul_assoc,mul_assoc (v-3*t.s), mul_comm]
  refine Slice.claim Z hz
    (((ArcTheory.laws h.bundle hz).mono hx (h.reg_gp _ hp _) hu).trans ?_)
  exact ArcTheory.contact h g hp hr t.spos.le
    (by linear_combination hw + a*t.sq_le + a*hv)
    hd hl rfl (hS hp0) s hp' hr' he

private theorem second
    (hS : S ≤ Ps) (k : Triple S P Q R)
    {X} (hx : W.Reg K.amb X)
    (hp : X ≤ K.gp g a P (t.y-t.s)) (hq : X ≤ K.gp g a Q t.z) :
    gap X (K.gp g a R t.s) *
        ((t.y-3*t.s) * (B.nuLo*a * (fee S P R).deg)
         + (t.z-3*t.s) * (B.nuLo*a * (fee S Q R).deg)) ≤
      loss K.amb X (K.gp g a R t.s) := by
  let pair (i : Bool) := if i then P else Q
  let d (i : Bool) := gap X (K.gp g a R t.s) *
    (((if i then t.y else t.z) - 3*t.s) * (B.nuLo*a))
  have disj p (hp : p ∈ S) (v : Abs (some p)) i
      (hi : 0 < E.contact v (pair i - R)) j (hj : j ≠ i) :
      E.contact v (pair j - R) = 0 := by
    cases i <;> cases j
    · contradiction
    · exact (k.apart hp v).resolve_right hi.ne'
    · exact (k.apart hp v).resolve_left hi.ne'
    · contradiction
  refine le_trans ?_ (pay_many hx (h.reg_gp g k.rmem t.s) S pair (fun _ => R) d disj
    (fun i => ?_))
  · rw [Fintype.sum_bool]
    dsimp [pair,d]
    exact le_of_eq (by ring)
  · cases i
    · exact second_loc h hw hS k.qmem k.rmem hx hq (sub_le_self _ t.spos.le)
    · exact second_loc h hw hS k.pmem k.rmem hx hp le_rfl

private theorem thin (hS : S ≤ Ps) (R : E.Point KB) :
    ∃ c : ℝ, ∀ P Q, Triple S P Q R → ∀ D, W.Reg K.amb D →
      K.gp g a P t.y ≤ D → D ≤ K.gp g a P (t.y-t.s) →
      award S B a t P Q R (K.mass g) (K.vol g D) ≤
        K.cost D + K.cost (K.gp g a Q t.z) + c := by
  obtain ⟨l,hfloor⟩ := cost_floor h.bundle
  let M := K.gp g a R t.s
  refine ⟨K.cost M - 3*l, ?_⟩
  intro P Q k D hd hl hu
  let Y := K.gp g a Q t.z
  have hm : W.Reg K.amb M := h.reg_gp _ k.rmem _
  have hy : W.Reg K.amb Y := h.reg_gp _ k.qmem _
  have hs : D ⊔ Y = K.base g := le_antisymm
    (sup_le (hu.trans (K.gp_le ..)) (K.gp_le ..))
    ((h.triple_gp g k.pmem k.qmem k.rmem k.pq k.pr k.qr t.ypos.le t.zpos.le
      (le_refl 0) (by rw [t.yz,add_zero])).1.ge.trans (sup_le_sup hl le_rfl))
  have hi : D ⊓ Y ⊓ M = K.age g.v := le_antisymm
    ((inf_le_inf (inf_le_inf hu le_rfl) le_rfl).trans
      (h.triple_gp g k.pmem k.qmem k.rmem k.pq k.pr k.qr
        (sub_nonneg.mpr t.sy) t.zpos.le t.spos.le (by linarith only [t.yz])).2.le)
    (le_inf (le_inf ((h.lower_gr ..).trans hl) (h.lower_gr ..)) (h.lower_gr ..))
  have hg : gap (D ⊓ Y) M = t.y*K.mass g - K.vol g D := by
    have hv := len_val D Y
    rw [hs] at hv
    have hvy : K.vol g Y = K.mass g * t.z := by
      rw [show Y = K.gp g a Q t.z from rfl, h.vol_gp _ k.qmem,
        unitCut_of_mem ⟨t.zpos.le,t.z_lt.le⟩]
    rw [gap_eq, hi]
    unfold mass vol at *
    linear_combination hv - hvy - (len (K.base g) - len (K.age g.v))*t.yz
  have h1 := pay hd hy S P Q
    ((t.z * K.vol g D - 2*t.s^2*K.mass g) * (B.nuLo*a)) (by
      intro _
      filter_upwards [eventually_rational P, eventually_rational Q]
        with F hp hq p hp0 s l hl' he
      exact first_loc h hw k.pmem k.qmem hd hl hu hs hp hq (hS hp0) s hl' he)
  have h2 := second h hw hS k (hd.inf hy) (inf_le_left.trans hu) inf_le_right
  rw [hg] at h2
  unfold award Step.gain
  unfold loss at h1 h2
  linear_combination h1 + h2 + hfloor _ (hd.sup hy)
    + hfloor _ ((hd.inf hy).inf hm) + hfloor _ ((hd.inf hy).sup hm)

omit h hw in
public theorem provideThinGain : ThinGain where
  bound h _ hS _ _ hw := thin h hw hS

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Kite
