module

public import OAI.NumberTheory.Langlands.PortGlue
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.PortArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MonoDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.TapePrimes

/-! # Construction of the ambient slots -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open ArithmeticIntersections Arith Jet
open scoped Ac

section

variable {R : Arith} {v w : R.Place} {X Y Z D : R.C}

/-- Euler criterion for short exactness. -/
theorem short_of_euler {i : Mor X Y} {p : Mor Y Z}
    (hi : i.Monic) (hip : i ≫ₐ p = 0) (hp : p.Epic)
    (hr : R.rk Y = R.rk X + R.rk Z)
    (hd : R.deg Y = R.deg X + R.deg Z) : ShortExactA i p := by
  have h : ShortExactA p.ker.incl p := ⟨p.ker.incl_monic, p.exact_ker,hp⟩
  let e := hi.iso i.range.incl_monic i.range.range_incl.symm
  refine ⟨hi,ExactA.iff_range.mpr (R.eq_of_le_of_deg (Mor.range_le_ker_iff.mpr hip) ?_ ?_),hp⟩
  · rw [← R.rk_iso e]
    exact add_right_cancel (hr.symm.trans (R.rk_exact h))
  · rw [← R.deg_iso e]
    exact (add_right_cancel (hd.symm.trans (R.deg_exact h))).symm.le

variable [IsBundle X] [IsBundle Y] [IsBundle Z] [IsBundle D]

theorem sharp_tail {f : Mor X Y} {g : Mor Y Z} (h : v.Sharp (f ≫ₐ g)) (hg : g.Monic) :
    v.Sharp g := by
  have e := h.generic
  rw [AF.map_seq] at e
  have k := ((R.η_monic_iff g).mpr hg).isIso e.epic.of_seq
  exact (h.factors (e.of_seq_left k) k).2

private theorem sharp_range {A : R.C} {k : Mor X A} {f : Mor A Z}
    (h : v.Sharp (k ≫ₐ f)) : v.Sharp f.range.incl :=
  sharp_tail (f := k ≫ₐ f.factor) (by rwa [Mor.seq_assoc,Mor.factor_incl]) f.range.incl_monic

theorem sharp_epi {f : Mor X Z} {g : Mor Y Z}
    (hf : v.Sharp f) (hg : w.Sharp g) (hw : v.Coprime w) :
    (bip.desc f (-g)).Epic := by
  let p := bip.desc f (-g)
  have a : v.Sharp (bip.inl ≫ₐ p) := by simpa [p] using hf
  have b : w.Sharp ((-bip.inr) ≫ₐ p) := by simpa [p] using hg
  change p.Epic
  rw [← p.factor_incl]
  exact p.factor_epic.seq ((sharp_range a).isIso (sharp_range b) hw).epic

/-- A commuting square with coprime losses is bicartesian. -/
theorem sharp_square {f : Mor X Y} {g : Mor X Z} {i : Mor Y D} {j : Mor Z D}
    (hf : v.Sharp f) (hg : w.Sharp g) (hi : w.Sharp i) (hj : v.Sharp j)
    (hw : w.Coprime v) (e : f ≫ₐ i = g ≫ₐ j) :
    ShortExactA (bip.lift f g) (bip.desc i (-j)) := by
  refine short_of_euler ?_ ?_ (sharp_epi hi hj hw) ?_ ?_
  · apply Mor.Monic.of_seq (g := bip.fst)
    rw [bip.lift_fst]
    exact (R.η_monic_iff f).mp hf.generic.monic
  · simp [bip.lift_desc,e]
  · have r : R.rk X = R.rk Y := R.rank_iso hf.generic.iso
    have r' : R.rk Z = R.rk D := R.rank_iso hj.generic.iso
    rw [R.rk_bip,r,r']
  · rw [R.deg_bip]
    linarith [Place.sharp_loss_eq hw hf hj hg hi e]

end

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] (l : t.Label G) (s : Sample P G)

variable {l s}
variable {Q : PortQuots l} (A : Q.Arrows)

theorem zero_slotOK (ht : t.Valid) (h : SlotLaws l) (w) : l.SlotOK w 0 := by
  have z (u) (hu : (0 : Profile G).mass < u) :
      (t.T u).d (l.kernel u 0) = 0 := by
    simp at hu
    have hk : l.kernel u 0 = ⊤ := h.zero (P₀ := .tape) hu.le
    rw [hk, Bundle.d_top, (ht.neutral hu.le).deg]; simp
  refine ⟨⟨fun B w => ?_,fun h1 h2 => ?_⟩,
    .inr ⟨⟨⟨0,L,ht.pos,by simp⟩,L,ht.pos⟩,bot_le⟩⟩
  · have hk : l.slotK B w 0 = ⊤ := h.zero (P₀ := .slot B) trivial
    rw [hk]; exact Bundle.rational_top _
  · rw [z _ h1,z _ h2]; simp

namespace PortQuots.Arrows

def HasSharp : Prop :=
  ∀ ⦃p u w f⦄, p ∈ t.uses → l.SlotOK u f → u ≤ w →
    (P.place p).Sharp (A.rad p u w f)

def data : l.SlotData :=
  ⟨⟨l.SlotOK,t.mult,t.uses,Q.b,A.res,A.rad⟩,A.eval, fun B w f => Q.pi w f (.slot B)⟩


private theorem rad_comm (ht : t.Valid) {p q u v v' w f} (hp : p ∈ t.uses) (hq : q ∈ t.uses)
    (hf : l.SlotOK u f) (le : u ≤ v) (le' : u ≤ v') (e : v-u = w-v') :
    A.rad p u v f ≫ₐ A.rad q v w f = A.rad q u v' f ≫ₐ A.rad p v' w f := by
  obtain ⟨I,hi⟩ := hf.port
  apply (Q.proj hf hi).epic.cancel.mp
  rw [← Mor.seq_assoc,A.pi_rad hp hf le hi,Mor.seq_assoc,
    A.pi_rad hq (hf.up le) (show v ≤ w by linarith) (hi.up le),
    ← Mor.seq_assoc,Port.rad_comm ht hi.fits.valid hp hq le le' e]
  symm
  rw [← Mor.seq_assoc,A.pi_rad hq hf le' hi,Mor.seq_assoc,
    A.pi_rad hp (hf.up le') (show v' ≤ w by linarith) (hi.up le'), Mor.seq_assoc]

theorem slots_valid (ht : t.Valid) (h : SlotLaws l) (hs : A.HasSharp) :
    A.data.slots.Valid := by
  constructor <;> dsimp only [Tape.Label.SlotData.slots, data]
  · exact ht.mult_pos
  · exact infinite_of_isSparse_compl ht.sparse
  · exact fun hf => hf.up
  · exact zero_slotOK ht h
  · intro w f hf
    obtain ⟨I,hi⟩ := hf.port
    exact (Q.size h hf hi).1
  · intro u w f hf le
    obtain ⟨I,hi⟩ := hf.port
    rw [(Q.size h hf hi).2,(Q.size h (hf.up le) (hi.up le)).2,
      h.affine hf.toFirm hi (hi.up le)]
    ring
  · intro w f hf
    obtain ⟨I,hi⟩ := hf.port
    apply (Q.proj hf hi).epic.cancel.mp
    rw [A.pi_res hf hf le_rfl hi,Mor.seq_aid]
  · rintro w a b c ⟨ha,hb,p⟩ ⟨-,hc,q⟩
    dsimp only at *
    obtain ⟨I,hi⟩ := hc.port
    apply (Q.proj hc hi).epic.cancel.mp
    rw [← Mor.seq_assoc,A.pi_res hc hb q hi,A.pi_res hb ha p (hi.mono q),
      A.pi_res hc ha (p.trans q) hi]
  · rintro w a b ⟨ha,hb,p⟩
    dsimp only at *
    obtain ⟨I,hi⟩ := hb.port
    apply Mor.Epic.of_seq (f := Q.pi w b I)
    rw [A.pi_res hb ha p hi]
    exact (Q.proj ha (hi.mono p)).epic
  · intro p w f hp hf
    obtain ⟨I,hi⟩ := hf.port
    apply (Q.proj hf hi).epic.cancel.mp
    rw [A.pi_rad hp hf le_rfl hi, Port.rad_self ht hi.fits.valid hp,
      Mor.aid_seq,Mor.seq_aid]
  · intro p u v w f hp hf le le'
    obtain ⟨I,hi⟩ := hf.port
    apply (Q.proj hf hi).epic.cancel.mp
    rw [← Mor.seq_assoc,A.pi_rad hp hf le hi,Mor.seq_assoc,
      A.pi_rad hp (hf.up le) le' (hi.up le),← Mor.seq_assoc,
      Port.rad_trans ht hi.fits.valid hp le le',A.pi_rad hp hf (le.trans le') hi]
  · exact fun hp => A.rad_comm ht hp
  · exact fun hp hf le => (R.η_monic_iff _).mp (hs hp hf le).generic.monic
  · rintro p u w a b hp ⟨ha,hb,h⟩ le
    dsimp only at *
    obtain ⟨I,hi⟩ := hb.port
    apply (Q.proj hb hi).epic.cancel.mp
    rw [← Mor.seq_assoc,A.pi_rad hp hb le hi,Mor.seq_assoc,
      A.pi_res (hb.up le) (ha.up le) h (hi.up le)]
    symm
    rw [← Mor.seq_assoc,A.pi_res hb ha h hi,A.pi_rad hp ha le (hi.mono h)]
  · intro p q u v v' w f hp hq n hf le le' e
    exact sharp_square (hs hp hf le) (hs hq hf le')
      (hs hq (hf.up le) (by linarith)) (hs hp (hf.up le') (by linarith))
      (ht.places.coprime hq hp n.symm) (A.rad_comm ht hp hq hf le le' e)

theorem ok_box (h : SlotLaws l) (B : Box L) (w) : l.SlotOK w B.profile :=
  ⟨(h.thick B w).toFirm,.inr ⟨B,le_rfl⟩⟩

theorem eval_tape {w f} (hf : l.SlotOK w f) (hi : (Port.tape (L := L)).Broad w f) :
    A.eval w f = Q.pi w f .tape :=
  (A.ev_pi hf hi.fits.valid hi).symm.trans (Mor.aid_seq _)

theorem valid [LengthComplete R.G] (ht : t.Valid) (hl : l.Valid) (h : SlotLaws l)
    (hs : A.HasSharp) : A.data.Valid := by
  refine ⟨A.slots_valid ht h hs,?_,?_,?_,?_,fun hp => hs hp,ok_box h,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals dsimp only [Tape.Label.SlotData.slots, data]
  · intro w f hf hw
    obtain ⟨_ | B,hi⟩ := hf.port
    · rw [A.eval_tape hf hi]; exact (Q.proj hf hi).ker
    · rw [← A.ev_pi hf hw hi,Mor.ker_seq,(Q.proj hf hi).ker,
        ← (h.rational hi.fits.valid hf.regular).sat_pull,
        hl.kernel_fit ht hw (Port.broad_slot.mp hi)]
      rfl
  · intro w f hf hi
    rw [A.eval_tape hf hi]
    exact (Q.proj (I := .tape) hf hi).epic
  · rintro w a b ⟨ha,hb,h⟩ hw
    dsimp only at *
    obtain ⟨I,hi⟩ := hb.port
    rw [← A.ev_pi hb hw hi,Mor.seq_assoc,A.pi_res hb ha h hi,A.ev_pi ha hw (hi.mono h)]
  · intro p u w f hp hf hu le
    obtain ⟨I,hi⟩ := hf.port
    have e : t.radT p u w ≫ₐ I.ev t w = I.ev t u ≫ₐ I.rad t p u w :=
      Port.rad_res (port := .tape) (u := u) ht hu hp I.le_tape le
    rw [← A.ev_pi hf hu hi,Mor.seq_assoc,A.pi_rad hp hf le hi,
      ← Mor.seq_assoc, ← e,Mor.seq_assoc,A.ev_pi (hf.up le) (hu.trans le) (hi.up le)]
  · exact fun B _ _ hf hi => (Q.proj (I := .slot B) hf hi).ker
  · exact fun B _ _ hf hi => (Q.proj (I := .slot B) hf hi).epic
  · intro B w
    have e := Q.proj (I := .slot B) (ok_box h B w) (Port.broad_slot.mpr le_rfl)
    refine Mor.isIso_iff.mpr ⟨Mor.monic_iff_ker.mpr ?_, e.epic⟩
    rw [e.ker]
    have b : (Port.slot B).F l w B.profile = ⊥ := h.slotK_bot B w
    rw [b,Bundle.sat_bot]
  · intro B w f hf hi hw
    exact A.ev_pi (I := .slot B) hf hw hi
  · intro B w a b hg hi
    exact A.pi_res hg.right hg.left hg.le hi
  · intro B C w f hf le hj
    exact Q.agree hf (Port.broad_slot.mpr (hj.trans (Box.profile_mono le)))
      (Port.broad_slot.mpr hj) le
  · intro p B u w f hp hf hi le
    exact A.pi_rad hp hf le hi

end PortQuots.Arrows

end OAI.NumberTheory.Langlands.FundamentalCurve
