module
public import OAI.NumberTheory.BSD.RADCOM.C11.Palette.Provider
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareTheory
public import OAI.NumberTheory.BSD.RADCOM.Pressure.TensorTask
import OAI.NumberTheory.BSD.RADCOM.C11.Palette.Descent
import OAI.NumberTheory.BSD.RADCOM.C11.Palette.Prefix
import OAI.NumberTheory.BSD.RADCOM.C11.Palette.Dress
import OAI.NumberTheory.BSD.RADCOM.C11.Palette.Build
import OAI.NumberTheory.BSD.RADCOM.C11.Palette.Amp
import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Batched
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Functorial
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Chart
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeEmbed
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeCyl
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Slice
import OAI.NumberTheory.BSD.RADCOM.ST.ZFacts

/-!
# Palette on free charts from the padded final realization
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Ferry
open Sheet Coh Diag StageE Realize.Pad
open scoped Quaternion

variable {ι : Type 1} {G : QGroup} {I : Type}

def mode : Dial G ι → WaveMode G ι PProbe
  | .blank => .blank
  | .H q => .H (probe q)
  | .V q z => .V (probe q) z

abbrev unary (m : Dial G ι) : I → WaveMode G ι PProbe := fun _ => mode m

abbrev dual (m n : Dial G ι) : I ⊕ I → WaveMode G ι PProbe :=
  Sum.elim (unary m) (unary n)

lemma unary_h (m : Dial G ι) (h : m.IsH) (i : I) :
    (unary m i).IsH := by cases m <;> exact h

lemma dual_h (m n : Dial G ι) (h : m.IsH) (k : n.IsH) (i : I ⊕ I) :
    (dual m n i).IsH := by
  cases i with
  | inl i => exact unary_h m h i
  | inr i => exact unary_h n k i

lemma probe_translate (q : ℍˣ) (z : Z G) :
    (probe q).translate z = probe (q * z.s) := by
  apply PProbe.ext
  · apply Subtype.ext
    change (polarQ q : ℍ) * z.g = (polarQ (q * z.s) : ℍ)
    apply smul_right_injective ℍ (show ‖(q : ℍ) * z.s‖ ≠ 0 from
      norm_ne_zero_iff.mpr (mul_ne_zero q.ne_zero z.s_ne_zero))
    dsimp only
    rw [norm_smul_polarQ, norm_mul, mul_smul, ← mul_smul_comm, ← smul_mul_assoc,
        norm_smul_polarQ, z.norm_s]
    rfl
  · funext j
    rw [PProbe.translate_x, Pi.smul_apply, smul_eq_mul]
    simp only [probe, norm_mul]
    ring

variable {U : Ultrafilter ι}

lemma unary_probe (m : Dial G ι) :
    WaveCfg.probes U PProbe.translate (unary (I := I) m) = unaryProbe (m.val U) := by
  funext i
  cases m with
  | blank => exact probe_zero.symm
  | H => rfl
  | V q z => exact probe_translate q (z.lim U)

lemma dual_probe (m n : Dial G ι) :
    WaveCfg.probes U PProbe.translate (dual (I := I) m n) =
      pairProbe (m.val U) (n.val U) := by
  funext i
  cases i with
  | inl i => exact congrFun (unary_probe m) i
  | inr i => exact congrFun (unary_probe n) i

section Build

variable {D : Coh} [D.Here] [D.Linear KB]
  {β : Beta} {X : D.G.Ob} {w : Plane β X}
  (hw : w.Valid) [Fintype I] [DecidableEq I] [Nonempty I]

local notation "uc" q:arg => w.words.chart (unaryProbe (I := I) q)
local notation "pc" q:arg r:arg => w.words.chart (pairProbe (I := I) q r)
local notation "US" => Ob.columnShell (X.word I)
local notation "PS" => Ob.columnShell (X.word (I ⊕ I))
local notation "box" => X.wordBox (Equiv.refl (I ⊕ I))

include hw in lemma law (q) : (uc q).Law := hw.law.law _

include hw in lemma law2 (q q') : (pc q q').Law := hw.law.law _

include hw in lemma boxed (q q') : (uc q).Boxed (uc q') (pc q q') box :=
  by
    have h := hw.law.boxed (.refl (I ⊕ I)) (pairProbe q q')
    rw [show pairProbe q q' ∘ Equiv.refl (I ⊕ I) ∘ Sum.inl = unaryProbe q from rfl,
      show pairProbe q q' ∘ Equiv.refl (I ⊕ I) ∘ Sum.inr = unaryProbe q' from rfl] at h
    exact h

variable [Chart.FreeTheory]

include hw in lemma ok :
    (box).FreeOK (w.chart I).Reg (w.chart I).Reg (w.chart (I ⊕ I)).Reg :=
  Chart.FreeTheory.freeOK (law hw _) (law hw _) (law2 hw _ _) (boxed hw 0 0)

include hw in lemma boxLaws :
    w.BoxLaws (I := I) ((box).free (ok hw)) where
  boxed q q' :=
    Chart.FreeTheory.boxed (law hw _) (law hw _) (law2 hw _ _) (boxed hw q q') _
  split q q' := by
    exact (hw.law.columns (pairProbe (I := I) q q')).free_isom_columnBox (law2 hw q q')
      (X.wordSplit_on (.refl (I ⊕ I))) (X.wordSplit_iso _)
  zero {A x} hx := by
    change (uc 0).free.Reg A x at hx
    change (uc 0).free.deg A x = 0
    obtain ⟨ha,_,hx⟩ := ((uc 0).free_reg ..).mp hx
    have z {y} (hy : (uc 0).Reg A.base y) : (uc 0).deg A.base y = 0 := by
      rw [show unaryProbe (I := I) 0 = 0 from funext fun _ => probe_zero]
      exact hw.spectator.zero hy
    rw [Chart.free_deg, z hx, z ((law hw 0).sliced_free ha).lo, sub_zero]

variable [UPTheory] [FreeUl U] [BareTheory.{1}] [ChartTheory]
  {W V : Coh} [W.Here] [V.Here]
  {F : W.Strong V} [F.Here] {L : Joint U V D} [Shifted L]
  {Φ : CoreAction W G} [Φ.Optimal]
  {M : Rig F L Φ}
  {r : Realize G F L PProbe} {p : Realize.Pad G F L PProbe}
  (hr : r.Final w.words PProbe.translate)
  (hp : p.Works r M X (fun i _ _ _ => (w.chart i).Reg))

local notation "Q" => p.Root I
local notation "uD" m:arg => p.column r (X := X) (unary (I := I) m)
local notation "uP" m:arg => p.ink r X (unary (I := I) m)
local notation "pD" m:arg n:arg => p.pairColumn r X (dual (I := I) m n)
local notation "pP" m:arg n:arg => p.pairInk r X (dual (I := I) m n)

include hw hr hp

section
omit [Chart.FreeTheory] [F.Here] [Shifted L] [Φ.Optimal]

lemma showU (m : Dial G ι) : Display Q (uc (m.val U)) (uD m) ∧
    (m.IsH → Packed Q (uc (m.val U)) (uD m) (uP m)) :=
  let h := hp.display hr hw.law (unary (I := I) m) (unary_probe m)
  ⟨h.1, fun hm => h.2 (unary_h m hm)⟩

lemma showP (m n : Dial G ι) : Display (Q * Q) (pc (m.val U) (n.val U)) (pD m n) ∧
    (m.IsH → n.IsH → Packed (Q * Q) (pc (m.val U) (n.val U)) (pD m n) (pP m n)) :=
  let h := hp.pair_display hr hw.law (dual (I := I) m n) (dual_probe m n)
  ⟨h.1, fun hm hn => h.2 (dual_h m n hm hn)⟩

omit hw [ChartTheory] [D.Linear KB] [DecidableEq I] [Nonempty I] in
lemma pairs (m n : Dial G ι) :
    Pairs Q Q box (uD m) (uD n) (pD m n) := by
  have := hp.pairs hr (dual (I := I) m n)
  rw [show dual (I := I) m n ∘ Sum.inl = unary m from rfl,
    show dual (I := I) m n ∘ Sum.inr = unary n from rfl] at this
  exact this

omit hw hp [ChartTheory] [D.Linear KB] [DecidableEq I] [Nonempty I] in
lemma packPairs (m n : Dial G ι) :
    PackPairs Q Q box (uP m) (uP n) (pP m n) := by
  have := Works.packPairs (p := p) hr (dual (I := I) m n)
  rw [show dual (I := I) m n ∘ Sum.inl = unary m from rfl,
    show dual (I := I) m n ∘ Sum.inr = unary n from rfl] at this
  exact this

end

lemma ready (q : ℍˣ) :
    ∃ c, ∀ A : (US).Free, (w.frameShell I).Ok A →
      M.Ready c (extendPack US Q (uP .blank) A)
        (fun z => extendObj US Q (uD (.V q z)) A) := by
  obtain ⟨c,hc⟩ := hp.ready_columns hr.valid (unaryProbe (I := I) q)
  refine ⟨c, fun A ha => ?_⟩
  have h : M.Ready c ((uP .blank) A.base) (fun z => (uD (.V q z)) A.base) := hc A.base
  have hb := showU (I := I) hw hr hp .blank
  exact h.slice ((hb.2 trivial).sliceOk (law hw _) hb.1 ha)
    ((showU hw hr hp _).1.sliceOk (law hw _) ha)

section
omit [F.Here] [Shifted L] [Φ.Optimal]

lemma prefixed [OutDescent F L] {A : (US).Free} (ha : (w.frameShell I).Ok A) :
    _root_.Dense {t | PrefixAt ((w.unaryChart I 1).D A)
      (D.D (extendObj US Q (uD (.H 1)) A))
      (D.D (extendObj US Q (uD (.V 1 1)) A))
      (extendPack US Q (uP .blank) A).Wit t} := by
  have cl : (uc 1).Law := law hw _
  have s := cl.sliced_free ha
  have slice (m : Dial G ι) :=
    ((showU hw hr hp m).1.sliced (law hw _) ha).sliced (chart_law D)
  have blank := showU (I := I) hw hr hp .blank
  refine dense_prefix hp.rank_root ?_ s (hr.prefixCall (unaryProbe 1) A.base)
    (hp.shadow (unary (.H 1)) A.base) (hp.shadow (unary (.V 1 1)) A.base)
    ?_ (slice _) (slice _) ?_
  · exact ⟨⟨_,s.lo⟩, ⟨0,fun _ hx => hw.nonpos _ hx⟩, ⟨_,fun _ hx => cl.le hx⟩⟩
  · exact hr.agrees.eq A.base (unary (.H 1)) s.lo
  · intro x y hx hy e
    have := ((blank.2 trivial).sliced (law hw _) blank.1 ha).pull hx
    have eq : (p.power I).base = Q := p.base_power
    rw [e, ← eq] at this
    refine OutDescent.wit hp.nl_power (hr.valid.ampPack_blank _) ?_ ?_ this
    · rw [eq, hp.rank_root]
      exact one_pos
    · rw [hr.valid.ampPack_base]
      rwa [((Chart.FreeTheory.ok_iff cl _).mp ha).host] at hy

lemma neutral (m : Dial G ι) :
    D.Neutral (extendObj US Q (uD m) (X.word I).familyBase) := by
  rw [Ob.familyBase, (showU hw hr hp m).1.extend_embed (law hw _) trivial,
    column, (hp.form_word hr.valid _).amp_left_one]
  have iso := hp.isom_word hr.valid (unary (I := I) m)
  rw [Neutral, iso.right.semi_iff, ← iso.slope_eq, ← iso.left.semi_iff]
  refine neutral_ten fun i _ => ?_
  rw [Neutral, ((hp.valid hr.valid).form _).bundle.semi_iff, hp.slope]
  exact ⟨(hr.neutral _).lower,(hr.neutral _).upper⟩

end

lemma build [OutDescent F L] :
    ∃ p' : Palette G F L (w.frameShell I) (w.frameShell (I ⊕ I)),
      p'.Valid M (w.unaryChart I) (w.pairChart I) ((box).free (ok hw)) ∧
      p'.Neutral (X.word I).familyBase := by
  choose c hc using ready (I := I) hw hr hp
  have u := showU (I := I) hw hr hp
  have t := showP (I := I) hw hr hp
  refine ⟨⟨Q,
      fun m => extendObj US Q (uD m),
      fun m n => extendObj PS (Q * Q) (pD m n),
      fun m => extendPack US Q (uP m),
      fun m n => extendPack PS (Q * Q) (pP m n), c⟩,
    ?_, neutral hw hr hp⟩
  exact {
    unary m := (u m).1.extend (law hw _)
    pair m n := (t m n).1.extend (law2 hw _ _)
    pairs m n := (pairs hr hp m n).extend
      (law hw _) (law hw _) (law2 hw _ _) (u m).1 (u n).1 (t m n).1 (ok hw)
    pack m hm := ((u m).2 hm).extend (law hw _) (u m).1
    pairPack m n hm hn := ((t m n).2 hm hn).extend (law2 hw _ _) (t m n).1
    packPairs m n hm hn := (packPairs hr m n).extend
      (law hw _) (law hw _) (law2 hw _ _) (u m).1 (u n).1 (t m n).1
      ((u m).2 hm) ((u n).2 hn) ((t m n).2 hm hn) (ok hw)
    nl ha := ((u .blank).2 trivial).extend_nl (law hw _) (u .blank).1
      (fun _ => hp.nl_power.mul (hr.valid.ampPack_blank _)) ha
    ready ha q := hc q _ ha
    dense_prefix := prefixed hw hr hp
  }

end Build

public theorem paletteProvider
    [BareTheory.{1}] [ChartTheory] [Chart.FreeTheory] [TensorPressureTheory] :
    PaletteProvider where
  palette {_ _ _ _} _ _ _ _ {_} _ {_ δ} _ {_ _} _ {L} _ {_ _} _ {_ _ _ _}
      hw {_} hr hp I _ _ _ := by
    obtain ⟨p,hp⟩ := hp
    have := outDescent_const δ L
    obtain ⟨a,ha⟩ := build (I := I) hw hr hp
    exact ⟨_,a, boxLaws hw, ha⟩

end OAI.NumberTheory.BSD.RADCOM.C11.Ferry
