module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light
public import OAI.NumberTheory.Langlands.FundamentalCurve.PinReverse
public import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCatalog
import OAI.NumberTheory.Langlands.MotionPeriod
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactBasic

/-!
# Pin-erasure split inclusions; eventual guards at a Lie stage
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.AlarmProof
open ArithmeticIntersections FundamentalCurve Tower _root_.Filter
open scoped NNReal

private lemma base_stud (v : Place ℚ) : Pin.base v = Pin.stud ⊥ (botPlace v) := by
  let i := algebraMap ℚ (⊥ : LField)
  let j := LField.botEquiv.toRingHom
  have h : (botPlace v).restrict i = v := by
    cases v with
    | finite v =>
      simp only [botPlace, Place.restrict_finite, Place.finite.injEq]
      apply FinPlace.p_injective
      rw [FinPlace.p_restrict]
      let := inhabitedFinPlace (⊥ : LField)
      exact Function.invFun_eq (f := FinPlace.p) ⟨v.restrict j, FinPlace.p_restrict ..⟩
    | infinite v =>
      simp only [botPlace, Place.restrict_infinite, Place.infinite.injEq]
      exact Subsingleton.elim _ _
  have left (w : Place (⊥ : LField)) : (w.restrict i).restrict j = w := by
    have hj : i.comp j = RingHom.id _ := by
      rw [show i = LField.botEquiv.symm.toRingHom from Subsingleton.elim _ _]
      ext; exact LField.botEquiv.symm_apply_apply _
    rw [← Place.restrict_comp, hj, Place.restrict_id]
  ext x
  have e : x.rational = v ↔ x.place ⊥ = botPlace v := by
    rw [← x.rational_place ⊥]
    constructor
    · intro eq
      rw [← left (x.place _), ← left (botPlace v), h]
      exact congrArg (fun w : Place ℚ ↦ w.restrict j) eq
    · intro eq
      rw [eq]
      exact h
  rw [Pin.base_apply, Pin.stud_apply]
  classical
  exact if_congr e rfl rfl

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid]
  [HaveContactGuard] [KnobDepthAPI] [HaveGuardDescent]
  [PriorAPI] {R : Rates T.K}
  (D : Dial T) (τ : LampLaw R)
  {q : LieQuotient T.K} (X : Deck q)


include D τ in
private lemma pin (F : Profile T.K) (hf : GentleAt q F) (hw : F.mass ≤ X.w)
    {x y : Pin} (hx : 0 ≤ x) (fx : x.Fits q) (hy : 0 ≤ y) (h : Spray F y x) :
    X.notch x ≤ X.ink F ⊔ X.blank y := by
  refine ((KnobSectorAPI.sectors T).sector X.valid).forward hx fx hy X.w (drop q F)
    (by rw [hf.onLevel.mass_drop]; exact hw)
    (τ.toTariffs.rational X (F.mass_nonneg.trans hw) hf) ?_
  intro i e _
  rw [D.read]
  let z := (Level.lie q).compactPt i e
  have good := Level.ContactLaws.good_contact ((Level.lie q).compactPt i e)
  rw [Level.contact_eq_contactOn] at good
  obtain ⟨U, E, he, hu, hb⟩ := (HaveGuardDescent.descend q).spray (drop q F)
    _ z h hf.continuous hf.onLevel.drop_apply good
  refine ⟨U, E, he, hu, ?_⟩
  filter_upwards [(Level.lie q).ae_compactLaw z.label] with z' hz
  obtain ⟨a, rfl⟩ := (z.label_eq z').mp hz.symm
  obtain ⟨a, rfl⟩ := proj_surj q a
  exact (hb a).trans_eq (D.orbit fx i e a).symm

variable [HavePinReverse]
include D τ in
private lemma plateau (F : Profile T.K) (hf : GentleAt q F) (hw : F.mass ≤ X.w)
    {v : Place ℚ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : Plateau F v x y)
    (hxw : x ≤ X.w) (fx : (x • Pin.base v).Fits q) :
    X.ink F ≤ X.notch (x • Pin.base v) ⊔ X.blank (y • Pin.base v) := by
  let w : ℝ≥0 := ⟨X.w, hx.trans hxw⟩
  let p := x • Pin.base v
  have hp : 0 ≤ p := smul_nonneg hx (Pin.base_nonneg v)
  let i := Place.ratEquiv v
  have vi : compactRat i = v := Place.ratEquiv.symm_apply_apply _
  have cut : Pin.cut {compactRat i} p = p := by
    ext z
    rw [vi, Pin.cut_apply]
    split
    · rfl
    · rename_i hz
      have hz' : z.rational ≠ v := hz
      simp only [p, Voice.smul_apply, Pin.base_apply, ite_eq_right hz', mul_zero]
  have bill : Pin.width (Pin.cut {compactRat i} p) ≤ w := by
    rw [cut]
    change Pin.width p ≤ X.w
    simpa [p] using hxw
  let L := Level.lie q
  have cost (z : L.CompactPt) : p.asDate z ≤ x := by
    rw [Pin.asDate, D.read]
    simp only [p, Voice.smul_apply, Pin.base_apply]
    split <;> simp [hx]
  have S := KnobSectorAPI.sectors T
  have endDate := (S.lie q fx).endDate hp i w bill
  have reverse := HavePinReverse.pinReverse X.valid endDate cost
  have eq := (S.sector X.valid).eq_pin hp fx i w bill
  rw [cut] at eq
  have neg : (-pinLine B (y • Pin.base v)).form = (B.compact i).path (-y) := by
    rw [S.match_place, vi, base_stud, pinLine_stud, ← Arith.Place.twist_neg]
    rfl
  have notch : X.notch p = X.source.sat (X.valid.pin i w p.asDate) :=
    congrArg X.source.sat eq
  rw [notch, Deck.blank, neg]
  refine reverse.sector (p := B.compact i) (Arith.Place.sector_self _)
    (f := drop q F) ?_ (τ.toTariffs.rational X w.2 hf) hy ?_
  · rw [hf.onLevel.mass_drop]; exact hw
  intro e
  let z := L.compactPt i (e.expand _)
  obtain ⟨U,E,back,mass,hit,all⟩ :=
    (HaveGuardDescent.descend q).plateau (drop q F) z h hx hy hf.onLevel.drop_apply
      (v.hasPeriod _ fun t ↦ by
        have hz := z.times t
        have iz : compactRat z.label = v := by
          simp only [z, Level.label_compactPt, vi]
        unfold compactRat at iz
        rw [iz] at hz
        exact hz)
  refine ⟨U, E, back, mass.le.trans hxw, hit, ?_⟩
  filter_upwards [L.ae_compactLaw z.label] with z' hz'
  obtain ⟨a, rfl⟩ := (z.label_eq z').mp hz'.symm
  exact (cost _).trans (all a)

variable [B.R.PrefixKit] [B.R.TotalOnKit] (L : LiftLaw T)
    {a b c : EdgeFee T.K} {r : ℝ}
include D τ L

private lemma primitive (h : R.Primitive a b c r) :
    0 ≤ r ∧ 0 ≤ a.2 ∧ 0 ≤ b.2 ∧ 0 ≤ c.2 ∧
      ∀ᶠ q : LieQuotient T.K in atTop, ∀ X Y : Deck q, r < X.w → r < Y.w →
        X.Z Y c.1 (c.2 false) (c.2 true) ≤
          X.Z Y a.1 (a.2 false) (a.2 true) ⊔ X.Z Y b.1 (b.2 false) (b.2 true) := by
  have fit (p : Pin) : ∀ᶠ q : LieQuotient T.K in atTop, p.Fits q :=
    (Pole.Fits.eventually (Pole.pin T.K p)).mono fun _ ↦ (Pole.fits_pin p).mp
  cases h with
  | @split P F G y t _ p f g dis hy pay s hs =>
    have ht : t ≤ r := (le_add_of_nonneg_right (Pin.width_nonneg hy)).trans hs
    have hr := s.nonneg.trans ht
    refine ⟨hr, le_rfl, le_rfl, Pi.single_nonneg.mpr ((Pole.pin_nonneg y).mpr hy), ?_⟩
    filter_upwards [p.eventually, f.eventually, g.eventually, s.eventually, fit y]
      with q p f g s fy X Y hx hv
    have u := hr.trans hx.le
    have v := hr.trans hv.le
    simp only [Pi.zero_apply, X.Z_master Y u v]
    refine L.split X Y u v (p.add f) (p.add g) p hy fy
      (split_kernel D τ.toTariffs X p f g dis hy pay
        ((τ.mass s).trans_lt (ht.trans_lt hx))) ?_
    rw [split_sup P dis]
    exact τ.light X s (ht.trans_lt hx) (ht.trans_lt hv)
  | @anchor F y x t _ hy hx h s hs =>
    have bb : t + Anchor.width y ≤ r := by linarith only [hs, Anchor.width_nonneg hx]
    have ht : t ≤ r := (le_add_of_nonneg_right (Anchor.width_nonneg hy)).trans bb
    have hr := s.nonneg.trans ht
    refine ⟨hr, le_rfl, Pi.single_nonneg.mpr ((Pole.anchor_nonneg y).mpr hy),
      Pi.single_nonneg.mpr ((Pole.anchor_nonneg x).mpr hx), ?_⟩
    have by' : Anchor.width y ≤ r := (le_add_of_nonneg_left s.nonneg).trans bb
    filter_upwards [s.eventually, (Anchor.cylindrical x).eventually, (Anchor.cylindrical y).eventually]
      with q s fx fy X Y u' v'
    have u := hr.trans u'.le
    have v := hr.trans v'.le
    simp only [Pi.zero_apply, X.Z_master Y u v, X.Z_zero Y u v]
    exact L.anchor X Y u s.gentleAt hx fx hy fy (by'.trans v'.le) h
      (τ.light X s (ht.trans_lt u') (lt_sub_iff_add_lt.mpr (bb.trans_lt v')))
  | @pin F y x t _ hy hx h s hs =>
    have bb : t + Pin.width y ≤ r := by linarith only [hs, Pin.width_nonneg hx]
    have ht : t ≤ r := (le_add_of_nonneg_right (Pin.width_nonneg hy)).trans bb
    have hr := s.nonneg.trans ht
    refine ⟨hr, le_rfl, Pi.single_nonneg.mpr ((Pole.pin_nonneg y).mpr hy),
      Pi.single_nonneg.mpr ((Pole.pin_nonneg x).mpr hx), ?_⟩
    have by' : Pin.width y ≤ r := (le_add_of_nonneg_left s.nonneg).trans bb
    filter_upwards [s.eventually, fit x, fit y]
      with q s fx fy X Y u' v'
    have u := hr.trans u'.le
    have v := hr.trans v'.le
    simp only [Pi.zero_apply, X.Z_master Y u v, X.Z_zero Y u v]
    exact L.pin X Y u s.gentleAt hx fx hy fy (by'.trans v'.le)
      (pin D τ X F s.gentleAt ((τ.mass s).trans (ht.trans u'.le)) hx fx hy h)
      (τ.light X s (ht.trans_lt u') (lt_sub_iff_add_lt.mpr (bb.trans_lt v')))
  | @plateau F z x y t _ hx hy h s hs =>
    have ht : t ≤ r := by linarith only [hx, hy, hs]
    have hr := s.nonneg.trans ht
    have x0 := smul_nonneg hx (Pin.base_nonneg z)
    have y0 := smul_nonneg hy (Pin.base_nonneg z)
    refine ⟨hr, Pi.single_nonneg.mpr ((Pole.pin_nonneg _).mpr x0),
      Pi.single_nonneg.mpr ((Pole.pin_nonneg _).mpr y0), le_rfl, ?_⟩
    have xr : x ≤ r := by linarith only [s.nonneg, hy, hs]
    have yr : Pin.width (y • Pin.base z) ≤ r := by
      simpa using (show y ≤ r by linarith only [s.nonneg, hx, hs])
    filter_upwards [s.eventually, fit (x • Pin.base z), fit (y • Pin.base z)]
      with q s fx fy X Y u' v'
    have u := hr.trans u'.le
    have v := hr.trans v'.le
    simp only [Pi.zero_apply, X.Z_master Y u v, X.Z_zero Y u v]
    exact L.plateau X Y u s.gentleAt x0 fx y0 fy (yr.trans v'.le)
      (plateau D τ X F s.gentleAt ((τ.mass s).trans (ht.trans u'.le)) hx hy h (xr.trans u'.le) fx)

public lemma guard_ok (h : R.catalog.Guard a b c r)
    (ha : Gentle a.1) (hb : Gentle b.1) (hc : Gentle c.1) :
    0 ≤ r ∧ 0 ≤ a.2 ∧ 0 ≤ b.2 ∧ 0 ≤ c.2 ∧
      ∀ᶠ q : LieQuotient T.K in atTop, ∀ X Y : Deck q, r < X.w → r < Y.w →
        X.Z Y c.1 (c.2 false) (c.2 true) ≤
          X.Z Y a.1 (a.2 false) (a.2 true) ⊔ X.Z Y b.1 (b.2 false) (b.2 true) := by
  rcases h with h | h
  · exact primitive D τ L h
  · obtain ⟨hr, ha', hb', hc', hg⟩ := primitive D τ L h
    have pos {f : EdgeFee T.K} (h : 0 ≤ (flipFee f).2) : 0 ≤ f.2 := by
      intro i
      cases i
      · exact h true
      · exact h false
    refine ⟨hr, pos ha', pos hb', pos hc', ?_⟩
    filter_upwards [hg, ha.eventually, hb.eventually, hc.eventually]
      with q h fa fb fc X Y hx hy
    have u := hr.trans hx.le
    have v := hr.trans hy.le
    rw [← (tBraid X.space Y.space).sub.le_iff_le, OrderIso.map_sup,
      X.Z_dual Y u v fa.onLevel fa.continuous,
      X.Z_dual Y u v fb.onLevel fb.continuous,
      X.Z_dual Y u v fc.onLevel fc.continuous]
    exact h Y X hy hx

end OAI.NumberTheory.Langlands.BlochKato.TP.AlarmProof
