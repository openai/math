module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Volumes.Haar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.BaseSite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Haar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FiniteRank
import OAI.NumberTheory.BirchSwinnertonDyer.Compact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.HaarDet

/-!
# Standalone Haar: proof adapter, at any saturated site
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Volumes

open _root_.CategoryTheory CategoryTheory Limits BSDSpec.Volumes
open scoped ENNReal

variable {P : Probe.{0}} [P.Saturated] (S : P.Stone)

/-- The reduced sheaves (as in `P3.Spec.GenericAlphabet`). -/
abbrev display : Display (Spec.site S) where
  Δ := P.RAb
  F := P.toSheaf
  full := inferInstanceAs P.toSheaf.Full
  faithful := inferInstanceAs P.toSheaf.Faithful
  reduced X _ h := X.reduced h
  onto G h := ⟨Probe.RAb.ofSheaf G (fun {_} => h _), ⟨Iso.refl _⟩⟩
  lim := inferInstanceAs (PreservesLimits P.toSheaf)
  colim := inferInstanceAs (PreservesColimits P.toSheaf)
  limits := inferInstance
  colimits := inferInstance
  entropy_zero X := by rw [Spec.site_entropy]; exact Probe.RAb.entropy_eq_zero
  entropy_iso e := by rw [Spec.site_entropy, Spec.site_entropy]; exact Probe.RAb.entropy_iso e
  entropy_exact E h := by
    rw [Spec.site_entropy, Spec.site_entropy, Spec.site_entropy]
    exact Probe.RAb.entropy_exact h

open Probe.RAb hiding entropy

variable {S} {X Y Z : (display S).Δ}

@[expose] def readPart (A : Part X) : Test X := @A.has

lemma read_inj (A B : Part X) :
    readPart A = readPart B ↔ A = B := by
  refine ⟨fun h => Probe.RAb.Part.ext (fun x => ?_), congrArg _⟩
  exact Iff.of_eq (congrFun (congrFun h _) x)

lemma read_le (A B : Part X) :
    readPart A ≤ readPart B ↔ A ≤ B := .rfl

lemma locally_iff (A : Test X) (U) (x : Sec X U) :
    locally A U x ↔ Probe.Loc (fun a => A _ (res a x)) := by
  refine ⟨?_, Spec.loc_sieve _⟩
  rintro ⟨s, hs, h⟩
  exact Probe.Loc.mono hs (fun f => h _ f)

lemma valid (A : Part X) : Valid (readPart A) where
  zero _ := A.zero
  restrict f _ := A.res f
  locality _ _ h := A.of_loc ((locally_iff ..).mp h)

lemma valid_iff (A : Test X) : Valid A ↔ ∃ B, A = readPart B := by
  constructor
  · intro h
    exact ⟨⟨fun x => A _ x, h.zero _, fun f => h.restrict f _,
      fun hx => h.locality _ _ ((locally_iff ..).mpr hx)⟩, rfl⟩
  · rintro ⟨B, rfl⟩; exact valid B

lemma whole_eq (X : (display S).Δ) : whole X = readPart ⊤ := rfl

lemma point_eq (X : (display S).Δ) : point X = readPart ⊥ := rfl

lemma neg_eq (A : Part X) : neg (readPart A) = readPart (-A) := rfl

lemma plus_eq (A B : Part X) :
    plus (readPart A) (readPart B) = readPart (A+B) := by
  funext U x; exact propext (locally_iff ..)

lemma push_eq (f : X ⟶ Y) (A : Part X) :
    push f (readPart A) = readPart (A.image f) := by
  funext U y; exact propext (locally_iff ..)

lemma pull_eq (f : X ⟶ Y) (B : Part Y) :
    pull f (readPart B) = readPart (B.preimage f) := rfl

lemma union_eq {I : Type} [Nonempty I] (A : I → Part X) :
    union (fun i => readPart (A i)) = readPart (⨆ i, A i) := by
  funext U x
  exact propext ((locally_iff ..).trans (Probe.RAb.Part.iSup_apply A x).symm)

lemma cap_eq (A B : Part X) : cap (readPart A) (readPart B) = Probe.h A B := rfl

/-! ### Gauges -/

@[expose] def readGauge (G : Vol.Gauge X) : Balls X :=
  fun r => readPart (G.ball r)

lemma gauge (G : Vol.Gauge X) : Gauge (readGauge G) where
  part _ := valid _
  nonpos r h := by rw [readGauge, G.ball_nonpos h, point_eq]
  negative r := by rw [readGauge, neg_eq, G.neg_ball]
  add r s hr hs := by
    unfold readGauge
    rw [plus_eq, read_le]
    exact G.add_ball hr hs
  exhaust := by unfold readGauge; rw [union_eq, G.exhaust, whole_eq]
  sep _ := G.eq_zero
  complete x := G.complete x

lemma gauge_iff (B : Balls X) : Gauge B ↔ ∃ G, B = readGauge G := by
  refine ⟨fun h => ?_, by rintro ⟨G, rfl⟩; exact gauge G⟩
  choose A hA using fun r => (valid_iff _).mp (h.part r)
  obtain rfl : B = fun r => readPart (A r) := funext hA
  let B : Vol.Balls X := {
    ball := A
    ball_nonpos := by
      intro r hr
      exact (read_inj ..).mp (h.nonpos r hr)
    neg_ball r := (read_inj ..).mp (h.negative r)
    add_ball := by
      intro r s hr hs
      exact (read_le ..).mp (by rw [← plus_eq]; exact h.add _ _ hr hs)
    sep := by
      apply bot_unique
      intro U x hx
      simp only [Probe.RAb.Part.iInf_apply] at hx
      exact h.sep x hx
    exhaust := (read_inj ..).mp (by rw [← union_eq]; exact h.exhaust)
  }
  exact ⟨⟨B, @h.complete⟩, rfl⟩

lemma good {G : Vol.Gauge X} (hG : G.IsLC) : Good (readGauge G) where
  toGauge := gauge G
  finite _ _ _ hs := hG.h_ball _ hs
  growth := hG

lemma of_good {B : Balls X} (h : Good B) :
    ∃ G : Vol.Gauge X, G.IsLC ∧ B = readGauge G := by
  obtain ⟨G, rfl⟩ := (gauge_iff _).mp h.toGauge
  exact ⟨G, h.growth, rfl⟩

lemma lc : LC X ↔ Vol.LC X := by
  constructor
  · rintro ⟨B, h⟩
    obtain ⟨G, hG, _⟩ := of_good h; exact ⟨G, hG⟩
  · rintro ⟨G, hG⟩; exact ⟨_, good hG⟩

lemma ban (H : Vol.Banach ℝ X) :
    Ban (readGauge H.toGauge) H.scalar.ringHom where
  toGauge := gauge _
  scale c r := (read_le ..).mpr (H.scalar_ball c r)
  closed _ _ _ := ⟨fun h _ hs => H.mono_mem hs.le h, H.rightCont.mem⟩

lemma of_ban {B : Balls X} {σ} (h : Ban B σ) :
    ∃ H : Vol.Banach ℝ X, B = readGauge H.toGauge ∧ σ = H.scalar.ringHom := by
  obtain ⟨G, rfl⟩ := (gauge_iff _).mp h.toGauge
  exact ⟨⟨G, fun r => Probe.RAb.Part.ext (fun x => by
    simp only [Probe.RAb.Part.iInf_apply]
    exact (h.closed r x).symm), .ofRingHom σ,
    fun c r => (read_le ..).mp (h.scale c r)⟩, rfl, rfl⟩

lemma dimension_eq (H : Vol.Banach ℝ X) :
    dimension (readGauge H.toGauge) = H.rank := rfl

lemma finiteBan : FiniteBan X ↔ Vol.FiniteBan X := by
  constructor
  · rintro ⟨B, σ, h, h'⟩
    obtain ⟨H, rfl, rfl⟩ := of_ban h
    exact H.finiteBan_iff.mpr h'
  · intro h
    exact ⟨_, _, ban h.banach, h.banach.rank_ne_top h⟩

/-! ### Volumes

On valid tests use the internal volume. -/

private def v (A : Test X) : EReal :=
  Vol.vol (Classical.epsilon (fun B => A = readPart B))

private lemma v_eq (A : Part X) :
    v (readPart A) = Vol.vol A := by
  have h : ∃ B, readPart A = readPart B := ⟨A, rfl⟩
  exact congrArg Vol.vol ((read_inj ..).mp (Classical.epsilon_spec h)).symm

private lemma v_translate (a : ℝ) (A : Part X) :
    translate v a (readPart A) = Vol.volAt a A := by
  rw [translate, v_eq]; rfl

private lemma volume (G : Vol.Gauge X) (hG : G.IsLC) (w : Test X → EReal)
    (a : ℝ) (h : ∀ A : Part X, w (readPart A) = Vol.volAt a A) :
    Volume (readGauge G) w := by
  have e : ∀ {U} (x : Sec X U) c, gain (readGauge G) w x c =
      Vol.gainOff G (Vol.volAt a) x c := by
    intros; unfold gain readGauge
    simp_rw [h]
    rfl
  have hv := (hG.haar_iff _).mpr ⟨a, rfl⟩
  constructor
  · intro t ht; rw [readGauge, h]; exact hv.ball t ht
  · intro A hA; obtain ⟨A, rfl⟩ := (valid_iff _).mp hA
    rw [neg_eq, h, h, Vol.volAt_neg]
  · intro I _ A hA
    choose aa ha using fun i => (valid_iff _).mp (hA i)
    rw [funext ha, union_eq]
    simp_rw [h]; exact Vol.volAt_iSup _ _
  · intro A hA; obtain ⟨A, rfl⟩ := (valid_iff _).mp hA
    rw [h, Vol.volAt_ne_bot]
    exact hG.lc.positive_iff.symm
  · intro A T hA hT
    obtain ⟨A, rfl⟩ := (valid_iff _).mp hA
    obtain ⟨T, rfl⟩ := (valid_iff _).mp hT
    rw [neg_eq, plus_eq, h, h, h, cap_eq, Vol.volAt_ne_bot]
    intro hp
    exact ⟨Vol.volAt_le _ (.inl hp), hG.lc.pad_sub_volAt ..⟩
  · intro U x c hc
    rw [e, e]
    exact (hG.gain_volAt a x Set.countable_empty).trans (hG.gain_volAt a x hc).symm
  · intro A hA; obtain ⟨A, rfl⟩ := (valid_iff _).mp hA
    simp_rw [h, e]; exact hv.gain A ∅ Set.countable_empty

private lemma of_volume (G : Vol.Gauge X) (w : Test X → EReal)
    (hw : Volume (readGauge G) w) :
    Vol.IsHaar G (fun A => w (readPart A)) := by
  have hm : Monotone (fun A => w (readPart A)) := by
    intro A B h
    dsimp only
    rw [hw.sup_gain _ (valid A), hw.sup_gain _ (valid B)]
    exact iSup_mono fun _ => iSup_mono fun _ => iSup_mono' fun hx => ⟨h hx, le_rfl⟩
  constructor
  · exact hw.ball
  · intro t ht s hs
    have h := hw.padding _ _ (valid (G.ball t)) (valid (G.ball s)) (hw.ball s hs).1
    rw [neg_eq, G.neg_ball, plus_eq, cap_eq] at h
    exact ⟨h.1, h.2.trans (hm (G.add_ball ht.le hs.le))⟩
  · intro A c hc
    rw [hw.sup_gain _ (valid A)]
    simp_rw [fun x => hw.off_countable x c hc]
    rfl

private lemma volumes (B : Balls X) (h : Good B) (w) :
    Volume B w ↔ ∃ a, ∀ A, Valid A → w A = translate v a A := by
  obtain ⟨G, hG, rfl⟩ := of_good h
  constructor
  · intro hw
    obtain ⟨a, ha⟩ := (hG.haar_iff _).mp (of_volume G w hw)
    refine ⟨a, fun A hA => ?_⟩
    obtain ⟨A, rfl⟩ := (valid_iff _).mp hA
    rw [v_translate]
    exact congrFun ha _
  · rintro ⟨a, ha⟩
    exact volume G hG w a fun A => (ha _ (valid A)).trans (v_translate ..)

/-! ### Fubini -/

private lemma ses {f : X ⟶ Y} {g : Y ⟶ Z} : LCSES f g → ObjectProperty.SES Vol.LC f g := by
  rintro ⟨x, y, z, w, h⟩
  exact ⟨lc.mp x, lc.mp y, lc.mp z, w, h⟩

private lemma fubini (f : X ⟶ Y) (g : Y ⟶ Z) (s : LCSES f g) (x y z : ℝ) :
    Combines f g (translate v x) (translate v y) (translate v z) ↔
      y = x + z - Vol.defect f g := by
  constructor
  · intro h
    have e := (ses s).shift_unique x y z 0
      (fun A => by
        rw [EReal.coe_zero, add_zero]
        have H := h.fiber _ (valid A)
        rwa [push_eq, pull_eq, v_translate, v_translate, v_translate] at H)
      (fun A T => by
        rw [EReal.coe_zero, add_zero]
        have H := h.sum _ _ (valid A) (valid T)
        rwa [push_eq, push_eq, plus_eq, v_translate, v_translate, v_translate] at H)
    linear_combination -e
  · intro h
    have e : Vol.defect f g + y - x - z = 0 := by linear_combination h
    constructor
    · intro A hA
      obtain ⟨A, rfl⟩ := (valid_iff _).mp hA
      rw [push_eq, pull_eq, v_translate, v_translate, v_translate]
      simpa only [e, EReal.coe_zero, add_zero] using (ses s).fiber_volAt x y z A
    · intro A T hA hT
      obtain ⟨A, rfl⟩ := (valid_iff _).mp hA
      obtain ⟨T, rfl⟩ := (valid_iff _).mp hT
      rw [push_eq, push_eq, plus_eq, v_translate, v_translate, v_translate]
      simpa only [e, EReal.coe_zero, add_zero] using (ses s).sum_volAt x y z A T

/-! ### Assembly -/

lemma entropy_eq (X : (display S).Δ) :
    entropy X = Probe.RAb.entropy X := Spec.site_entropy S X

private lemma finite (X : (display S).Δ) :
    entropy X ≠ ⊤ ↔ LC X ∧ v (point X) ≠ ⊥ ∧ v (whole X) ≠ ⊤ := by
  rw [entropy_eq, point_eq, whole_eq, v_eq, v_eq, lc]
  change Vol.LCFinite X ↔ _
  rw [Vol.lcFinite_iff]
  exact ⟨fun ⟨d, c⟩ => ⟨d.lc, d.lc.discrete_iff.mp d, c.lc.compact_iff.mp c⟩,
    fun ⟨h, d, c⟩ => ⟨h.discrete_iff.mpr d, h.compact_iff.mpr c⟩⟩

private lemma closureTest_eq (G : Vol.Gauge X) (A : Part X) :
    closureTest (readGauge G) (readPart A) = readPart (G.cl A) := by
  funext U x
  unfold closureTest readGauge
  simp_rw [plus_eq]
  exact propext (G.cl_apply A x).symm

private lemma closed_image (f : X ⟶ Y) (B : Balls Y) (h : Good B) :
    closureTest B (push f (whole X)) = push f (whole X) ↔ LC (cokernel f) := by
  obtain ⟨G, hG, rfl⟩ := of_good h
  rw [whole_eq, push_eq, closureTest_eq, read_inj, lc, ← hG.lc.closed_image_iff,
    ← hG.isClosed_iff, ← Subobject.part_image]
  exact ⟨fun e => e.le, fun h => le_antisymm h (G.le_cl _)⟩

open Filter Topology in
private lemma exhaustion {I : Type} [Preorder I] [Nonempty I]
    (B : Balls X) (h : Good B) (r) (A : I → Test X) :
    (∀ i, Valid (A i)) → Monotone A → union A = whole X →
      Tendsto (fun i => cap (B r) (A i)) atTop (𝓝 0) := by
  obtain ⟨G, hG, rfl⟩ := of_good h
  intro hA
  choose a ha using fun i => (valid_iff _).mp (hA i)
  obtain rfl := funext ha
  rw [union_eq, whole_eq, read_inj]
  intro hm hex
  exact hG.exhaustion (fun _ _ h => (read_le ..).mp (hm h)) hex _

def haar (S : P.Stone) : Haar (display S) where
  vol := v
  logDet := Vol.logDet
  defect := Vol.defect
  volumes := volumes
  tendsto_zero B h A hA := by
    obtain ⟨G, hG, rfl⟩ := of_good h
    obtain ⟨A, rfl⟩ := (valid_iff _).mp hA
    rw [v_eq]; exact hG.tendsto_zero
  exhaustion := exhaustion
  lc_iso e h := lc.mpr ((lc.mp h).iso e)
  lc_kernel f x y := lc.mpr ((lc.mp x).kernel (lc.mp y) f)
  lc_coimage f x y := lc.mpr (((lc.mp x).closed_mk_iff (kernel.ι f)).mp
    ((lc.mp x).closed_kernel (lc.mp y) f))
  lc_sum x y := lc.mpr ((lc.mp x).biprod (lc.mp y))
  closed_image := closed_image
  finite := finite
  finite_iff_lc B σ h := by
    obtain ⟨H, rfl, rfl⟩ := of_ban h
    rw [dimension_eq, lc, H.lc_iff]
  good_ban B σ h x := by
    obtain ⟨H, rfl, rfl⟩ := of_ban h
    exact good (H.isLC (lc.mp x))
  transport f i h A hA := by
    obtain ⟨A, rfl⟩ := (valid_iff _).mp hA
    rw [push_eq, v_eq, v_eq]; exact (lc.mp h).vol_image f A
  normalized X hz := by
    rw [whole_eq, v_eq]; exact Vol.vol_of_isZero hz _
  fubini := fubini
  comp f g h i j := (lc.mp h).logDet_comp f g
  unit_left _ _ s := Vol.defect_of_isZero_left (ses s)
  unit_right _ _ s := Vol.defect_of_isZero_right (ses s)
  natural e s t a b c :=
    (ses s).defect_naturality (ses t) _ _ _ e.comm₁₂ e.comm₂₃
  symmetry _ _ _ _ s t := (ses s).defect_symm (ses t)
  assoc _ _ _ _ _ _ s t u v e := Vol.defect_assoc (ses s) (ses t) (ses u) (ses v) rfl e rfl
  grid i j x y z a b c := (Vol.haarDet P).grid
    (ses x) (ses y) (ses z) (ses a) (ses b) (ses c) i.comm₁₂ i.comm₂₃ j.comm₁₂ j.comm₂₃

lemma haar_vol (A : Part X) : (haar S).vol (readPart A) = Vol.vol A := v_eq _

lemma haar_logDet (f : X ⟶ Y) : (haar S).logDet f = Vol.logDet f := by rfl

lemma haar_defect (f : X ⟶ Y) (g : Y ⟶ Z) :
    (haar S).defect f g = Vol.defect f g := by rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Volumes
