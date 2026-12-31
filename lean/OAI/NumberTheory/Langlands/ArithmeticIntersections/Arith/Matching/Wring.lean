module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Matching.Micro
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Swatch
public import OAI.CategoryTheory.Langlands.AbTilt.Aperture
import OAI.NumberTheory.Langlands.SubobjectMayerVietoris
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichKoszul
import OAI.NumberTheory.Langlands.Degree.HN

/-!
# Finite wringing

After amplification, a tilted subobject of a cut bundle can be sent to a
unit-slot-shaped target with arbitrarily small loss, by a map defined on
the entire parent object. Also, up to arbitrarily small loss both on kernel
and cokernel, amplified objects are represented by cut bundles.
-/

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace Matching

open Recut

variable {R : Arith} [Ready R] (t : R.SlopeTilt) (r : R.Radix)
variable {X Y : R.C}

/-- A target clasped by a unit slot, via two full-length quotients. -/
def Clasp (a : R.N) (Z : t.cat) : Prop :=
  ∃ (P : t.cat) (i : Mor P Z) (j : Mor P (t.cut (r.slot 1 a))),
    i.Epic ∧ j.Epic ∧ t.length P = t.length Z ∧ t.length P = len _ a

theorem slot_length (a : R.N) : t.length (t.cut (r.slot 1 a)) = len _ a := by
  rw [t.length_cut,r.call_slot _ _ zero_le_one,mul_one]

variable {r}

/-- Neutral-kernel transition is length-neutral in the tilt. -/
theorem neutral_short {a : R.N} {i : Mor (R.nObj a) X} {p : Mor X Y} (h : ShortExactA i p) :
    (t.cut.map p).Epic ∧ t.length (t.cut X) = t.length (t.cut Y) := by
  have h' := pitch_nObj a
  have k := t.cut_short h h'.ge
  refine ⟨k.epic,?_⟩
  rw [t.length.add k,t.length_high h'.ge,h'.deg,zero_mul,zero_add]

omit [Ready R] in
theorem Bracket.iso {s : ℝ} {a b : R.N} (h : Bracket r s a X) (e : IsoA a b) :
    Bracket r s b X := by
  obtain ⟨_,_,h⟩ := h
  exact bracket_of_short h (R.nObj.iso e) ((r.slot s).iso e)

private theorem clasp {s : ℝ} (hs : 0 < s) {m : ℕ} (hm : ((m:ℝ)+1) * s = 1)
    {a : R.N} (h : Bracket r s a X) :
    ∃ (c v : R.N), len _ c = 1 ∧ Clasp t r v (t.cut (X ⊗ₒ R.nObj c)) ∧
      SlopeGE 0 X := by
  obtain ⟨b,hb⟩ := AllLengths.exists_len (C := R.N) s hs.le
  let v := a ⊗ₒ b
  let c := many (m+1) b
  let e : IsoA (a ⊗ₒ c) (many (m+1) v) := (tLeft a).biproIso _
  obtain ⟨i,p,hp⟩ := (h.amp c).iso e
  obtain ⟨j,q,hq,-⟩ := slots r hs.le m hm v
  obtain ⟨hp,kp⟩ := neutral_short t hp
  obtain ⟨hq,kq⟩ := neutral_short t hq
  refine ⟨c,v,?_,⟨_,_,_,hp,hq,kp,kq.trans (slot_length ..)⟩,?_⟩
  · rw [len_many,Nat.cast_succ,hb,hm]
  · obtain ⟨_,_,h⟩ := h
    exact fun _ _ he => (r.pitch_slot _ _).ge.anti hs.le (h.epic.seq he)

theorem Pass.amp {f : Mor X Y} {Z : R.C} (h : Pass f Z) (a : R.N) :
    Pass (f ▷ₐ R.nObj a) (Z ⊗ₒ R.nObj a) := by
  obtain ⟨q,h⟩ := h
  refine ⟨q ▷ₐ R.nObj a, ?_⟩
  rw [← wr_seq]
  exact R.signPair.cover (R.exact_right _
    (show ShortExactA (f ≫ₐ q).ker.incl (f ≫ₐ q) from
      ⟨Sb.incl_monic _,Mor.exact_ker _,h.1⟩)) (SlopeGE.act R h.2 _)

private theorem press {f : Mor X Y} {Z : R.C} {b : R.N}
    (h : Pass (f ▷ₐ R.nObj b) Z) :
    ∃ q : Mor (t.act (t.cut Y) b) (t.cut Z),
      Mor.Epic ((t.act.right b).map (t.cut.map f) ≫ₐ q) := by
  obtain ⟨q,h⟩ := h
  refine ⟨(t.bridge.move _ _).hom ≫ₐ t.cut.map q, ?_⟩
  rw [← Mor.seq_assoc]
  change Mor.Epic ((t.act.map _ (aid b) ≫ₐ _) ≫ₐ _)
  rw [t.bridge.natural,Mor.seq_assoc,← AF.map_seq]
  exact (t.bridge.move _ _).hom_epic.seq (t.cut_cover h)

omit [Ready R] in
theorem Opens.bundle [IsBundle Y] {f : Mor X Y} (h : Opens f) : IsBundle X := by
  have := h.le.isBundle
  exact IsBundle.of_exact f.short_factor

theorem reveal [IsBundle Y] {Z : t.cat} {i : Mor Z (t.cut Y)} (hi : i.Monic) :
    ∃ (X : R.Bundle) (f : Mor X.obj Y) (e : IsoA (t.cut X.obj) Z),
      SlopeGE 0 X.obj ∧ Opens f ∧ e.hom ≫ₐ i = t.cut.map f := by
  let u := i.range
  have low : Opens (t.out u) := t.low u
  have := low.bundle
  let j := u.incl_monic.iso hi u.range_incl
  refine ⟨.of (t.window u),_,(t.openedIso u).trans j,t.high u,low,?_⟩
  rw [IsoA.trans_hom, Mor.seq_assoc, show j.hom ≫ₐ i = u.incl from Mor.Monic.iso_hom .., t.openedIso_incl]

variable (r)

theorem wring [PowerAPI] [TileAPI] [Map.SpecAPI] [IsBundle Y]
    {Z : t.cat} {i : Mor Z (t.cut Y)} (hi : i.Monic) {δ : ℝ} (hd : 0 < δ) :
    ∃ (b v : R.N) (W : t.cat) (q : Mor (t.act (t.cut Y) b) W),
      len _ b = 1 ∧ Mor.Epic ((t.act.right b).map i ≫ₐ q) ∧
      t.length Z ≤ δ + t.length W ∧ Clasp t r v W := by
  obtain ⟨X,f,e,hx,hf,sq⟩ := reveal t hi
  obtain ⟨s,m,hs,hm,_,⟨b,a,T,hb,hp,h,rfl⟩,hle⟩ := loop_cover r hf hx hd
  obtain ⟨c,v,hc,hk,ht⟩ := clasp t hs hm h
  obtain ⟨q,hq⟩ := press t ((hp.amp c).flatten hx)
  rw [← sq,AF.map_seq,Mor.seq_assoc] at hq
  refine ⟨_,_,_,q,by rw [len_tObj,hb,hc,mul_one], Mor.Epic.of_seq hq,?_,hk⟩
  rw [← t.length.iso e,t.length_high hx]
  have hw := t.length_high (SlopeGE.act R ht c)
  rw [SlopeTilt.deg_act,hc,mul_one] at hw
  exact hle.trans (le_of_eq (congrArg _ hw.symm))

end Matching
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace Matching

private theorem diamond {C : Ac} [Abel C] {A B X D Y : C}
    {i : Mor A B} {p : Mor B X} (h : ShortExactA i p)
    {j : Mor A D} {g : Mor D Y} (k : ShortExactA j g) :
    ∃ (U : C) (i' : Mor D U) (p' : Mor U X) (j' : Mor B U) (g' : Mor U Y),
      ShortExactA i' p' ∧ ShortExactA j' g' := by
  obtain ⟨U,q,p',hq,-,hp,-⟩ := h.exists_push j
  have hz : bip.lift i (-j) ≫ₐ bip.snd ≫ₐ g = 0 := by
    rw [← Mor.seq_assoc,bip.lift_snd, Mor.neg_seq, k.exact.seq_eq_zero,neg_zero]
  let g' := hq.exact.desc hq.epic _ hz
  have sq : q ≫ₐ g' = bip.snd ≫ₐ g := hq.exact.seq_desc ..
  refine ⟨_,_,_,bip.inl ≫ₐ q,g',hp, ?_,?_,Mor.Epic.of_seq (f := q) ?_⟩
  · refine Mor.monic_iff.mpr fun b hb => ?_
    rw [Mor.seq_apply] at hb
    obtain ⟨a,ha⟩ := (hq.exact _).mp hb
    have haq := congrArg (bip.snd.act ·) ha
    simp [k.monic.eq_zero] at haq
    simpa [haq] using congrArg (bip.fst.act ·) ha.symm
  · intro u
    constructor
    · obtain ⟨x,rfl⟩ := hq.epic u
      rw [← Mor.seq_apply,sq,Mor.seq_apply,k.exact]
      rintro ⟨a,ha⟩
      let y := x + bip.lift i (-j) a
      have hy : bip.snd.act y = 0 := by simp [y,ha]
      obtain ⟨b,hb⟩ := ((bip.short_inl ..).exact _).mp hy
      refine ⟨b,?_⟩
      rw [Mor.seq_apply,hb]
      unfold y
      rw [Mor.map_add,hq.exact.apply_eq_zero,add_zero]
    · rintro ⟨b,rfl⟩
      rw [← Mor.seq_apply,Mor.seq_assoc,sq]; simp
  · rw [sq]; exact (bip.short_inl ..).epic.seq k.epic

variable {R : Arith} [Ready R] (t : R.SlopeTilt) (r : R.Radix)

open Filter

private theorem raise (X : R.C) [IsBundle X] {δ : ℝ} (hd : 0 < δ) :
    ∃ s : ℝ, 0 ≤ s ∧ R.call 0 (r.l s ⊗ₒ X) ≤ R.deg (r.l s ⊗ₒ X) + δ := by
  let A := Bundle.of X
  have h := A.degree.tendsto_profit_atBot
  have e : A.degree.total = R.deg X :=
    EReal.coe_eq_coe_iff.mp (A.degree.coe_total.trans A.d_top)
  have k : Ranked.rk (⊤ : Sb A.gen) = R.rk X := (Sb.rk_top _).trans A.rank_eq_rk
  rw [e,k] at h
  obtain ⟨s,hs,h⟩ := ((eventually_le_atBot 0).and
    (h.eventually (ge_mem_nhds (lt_add_of_pos_right _ hd)))).exists
  refine ⟨-s,neg_nonneg.mpr hs,?_⟩
  rw [r.call_l, zero_sub, neg_neg, deg_tensor_right,r.deg_l,r.rk_l,
    show R.call s X = _ from A.call_eq_profit s]
  change A.degree.profit s + s * R.rk X ≤ _ at h
  linarith

include r in
private theorem padded (X : R.C) {δ : ℝ} (hd : 0 < δ) :
    ∃ (A : R.Bundle) (p : Mor A.obj X),
      R.deg X ≤ t.length.rk (t.cut.map p) + δ := by
  obtain ⟨B,p,hB,hp⟩ := R.cover' X
  have : IsBundle B := ⟨hB⟩
  let K := p.ker.obj
  have hp' : ShortExactA p.ker.incl p := ⟨p.ker.incl_monic,p.exact_ker,hp⟩
  obtain ⟨s,hs,h⟩ := raise r K (half_pos hd)
  let D := r.l s ⊗ₒ K
  have e := R.exact_right K (r.koszul hs hs (zero_add (s+s)).symm)
  let u := ((tRight K).iso r.v.lineUnit).trans (tLUnit _)
  let v := (tRight K).bipIso (r.l s) (r.l s)
  have k : ∃ (i : Mor K (bip D D)) (p : Mor (bip D D) (r.l (s+s) ⊗ₒ K)),
      ShortExactA i p := by
    generalize (tRight K).map (bip.lift _ _) = a at e
    generalize (tRight K).map (bip.desc _ _) = b at e
    exact ⟨u.inv ≫ₐ a ≫ₐ v.hom, v.inv ≫ₐ b,e.of_iso u v (.refl _) (by simp) (by simp)⟩
  obtain ⟨_,_,k⟩ := k
  obtain ⟨U,i,q,_,_,hq,hU⟩ := diamond hp' k
  have := IsBundle.of_exact hU
  refine ⟨Bundle.of U,q,?_⟩
  obtain ⟨he,hm⟩ := t.leftExact hq.exact hq.monic
  have hr := t.length.rk_add he
  rw [t.length.rk_monic hm,t.length_cut,t.length_cut,R.call_bip] at hr
  have hl := R.net_le_call 0 U
  rw [net,zero_mul,sub_zero,R.deg_exact hq, R.deg_exact (bip.short_inl ..)] at hl
  change R.deg X ≤ t.length.rk (t.cut.map q) + δ
  change R.call 0 D ≤ _ at h
  linarith only [hr,hl,h]

include r in
private theorem loose (X : t.cat) {δ : ℝ} (hd : 0 < δ) :
    ∃ (A : R.Bundle) (q : Mor (t.cut A.obj) X),
      t.length X ≤ t.length.rk q + δ := by
  obtain ⟨B,p,hp⟩ := t.resolves.cover X
  obtain ⟨A,f,hf⟩ := padded t r (R.signPair.inc B) hd
  let q : Mor (t.cut (R.signPair.inc B)) X := (t.round.app B).hom ≫ₐ p
  have h := t.length.le_rk_seq_add (t.cut.map f) q
  have hq : q.Epic := (t.round.app B).hom_epic.seq hp
  rw [t.length.rk_epic hq,t.length_high (show SlopeGE 0 (R.signPair.inc B) from B.2)] at h
  exact ⟨A,t.cut.map f ≫ₐ q,by linarith only [hf,h]⟩

private theorem fill {C : Ac} [Abel C] {A B X Y : C}
    {i : Mor A B} {f : Mor B X} {q : Mor B Y}
    (hz : i ≫ₐ f = 0) (he : Mor.Epic (i ≫ₐ q)) :
    (q.ker.incl ≫ₐ f).range = f.range := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,(Mor.seq_apply ..).symm⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨a,ha⟩ := he (q x)
    obtain ⟨y,hy⟩ := (q.exact_ker (x - i a)).mp (by rw [Mor.map_sub,← Mor.seq_apply,ha,sub_self])
    exact ⟨y,by rw [Mor.seq_apply,hy,Mor.map_sub,← Mor.seq_apply,hz]; simp⟩

variable [PowerAPI] [TileAPI] [Map.SpecAPI]

include r in
/-- In both directions the length loss is at most δ. -/
theorem near_cover (X : t.cat) {δ : ℝ} (hd : 0 < δ) :
    ∃ (b : R.N) (A : R.Bundle) (p : Mor (t.cut A.obj) (t.act X b)),
      len _ b = 1 ∧ t.length (t.cut A.obj) ≤ t.length.rk p + δ ∧
      t.length X ≤ t.length.rk p + δ := by
  obtain ⟨B,f,hf⟩ := loose t r X hd
  obtain ⟨b,_,Y,q,hb,he,hy,-⟩ := wring t r f.ker.incl_monic hd
  let j := q.ker.incl ≫ₐ (t.bridge.move B.obj b).hom
  obtain ⟨A,_,e,-⟩ := reveal t (Y := B.obj ⊗ₒ R.nObj b) (i := j)
    (q.ker.incl_monic.seq (t.bridge.move _ _).hom_monic)
  let i := (t.act.right b).map f.ker.incl
  let g := (t.act.right b).map f
  let p := e.hom ≫ₐ q.ker.incl ≫ₐ g
  have k : ExactA i g ∧ i.Monic := (t.exact_right b).leftExact f.exact_ker f.ker.incl_monic
  have hp : t.length.rk p = t.length.rk g := by
    rw [t.length.rk_epic_seq e.hom_epic]
    exact congrArg t.length.sb (fill k.1.seq_eq_zero he)
  have ha (Z) : t.length ((t.act.right b) Z) = t.length Z :=
    (t.length_act Z b).trans (by rw [hb,mul_one])
  have hk := t.length.rk_add k.1
  rw [t.length.rk_monic k.2, ha,ha] at hk
  have hq : q.Epic := Mor.Epic.of_seq he
  have hl : t.length q.ker.obj + t.length Y = t.length (t.cut B.obj) :=
    ((t.length.add ⟨q.ker.incl_monic,q.exact_ker,hq⟩).symm.trans (ha _))
  have hm : t.length.rk g = t.length.rk f :=
    add_left_cancel (hk.trans (t.length.ker_add_rk f).symm)
  refine ⟨b,A,p,hb,?_,by rwa [hp,hm]⟩
  rw [t.length.iso e,hp]
  linarith only [hy,hk,hl]

end Matching
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Matching

open scoped Ac

variable {R : Arith} [Ready R] (t : R.SlopeTilt) (r : R.Radix)

/-- Unit slot in the tilt. -/
abbrev rail : AF R.N t.cat := (r.slot 1).seq t.cut

def rail_amp (u b : R.N) : IsoA (t.act (rail t r u) b) (rail t r (u ⊗ₒ b)) :=
  (t.bridge.move _ _).trans (t.cut.iso (tAssoc ..))

theorem rail_length (u : R.N) : t.length (rail t r u) = len _ u := slot_length ..

variable [PowerAPI]

private theorem rail_embed {u v : R.N} (h : len _ u ≤ len _ v) :
    ∃ (b : R.N) (Z : t.cat), len _ b = 1 ∧
      Nonempty (IsoA (t.act (rail t r v) b) (bip (t.act (rail t r u) b) Z)) := by
  obtain ⟨w,hw⟩ := AllLengths.exists_len (C := R.N) _ (sub_nonneg.mpr h)
  have e : len _ v = len _ (bip u w) := by rw [Length.bip,hw,add_sub_cancel]
  have c := Rich.compresses R (j := TFun.id _) (fun _ => rfl)
  have k := (TFun.id R.N).covered
  have := c.neBot
  obtain ⟨b,hb,⟨i⟩⟩ := ((batteryFilter.mass _).and (c.iso (k _) (k _) e)).exists
  let j := ((rail_amp t r v b).trans ((rail t r).iso i)).trans (rail_amp ..).symm
  exact ⟨b,_,hb,⟨j.trans (((rail t r).seq (t.act.right b)).bipIso ..)⟩⟩

theorem rail_match (u v : R.N) :
    ∃ (b : R.N) (f : Mor (t.act (rail t r u) b) (t.act (rail t r v) b)),
      len _ b = 1 ∧ t.length.rk f = min (len _ u) (len _ v) := by
  rcases le_total (len _ u) (len _ v) with h|h
  · obtain ⟨b,Z,hb,⟨i⟩⟩ := rail_embed t r h
    refine ⟨b,bip.inl ≫ₐ i.inv,hb,?_⟩
    rw [t.length.rk_monic ((bip.short_inl ..).monic.seq i.inv_monic),
      t.length_act,hb,mul_one,rail_length,min_eq_left h]
  · obtain ⟨b,Z,hb,⟨i⟩⟩ := rail_embed t r h
    refine ⟨b,i.hom ≫ₐ bip.fst,hb,?_⟩
    rw [t.length.rk_epic (i.hom_epic.seq (bip.short_inr ..).epic),
      t.length_act,hb,mul_one,rail_length,min_eq_right h]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Matching
