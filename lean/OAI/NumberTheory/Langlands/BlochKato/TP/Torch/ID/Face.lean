module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Black
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Slide
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Track
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PostKernel

/-! One rational place: arc realizes a black cut -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

open ArithmeticIntersections FundamentalCurve Tower Arith TimeGroup _root_.Filter
open scoped Ac _root_.Topology

variable {B : Base} {T : Tower B} {q : LieQuotient T.K}
  {r : ℝ} {t : Tape B.P r} {l : t.Label q.G} {w : NNReal}

open Level

variable [HavePin] [HaveSpectrum] [HaveStabCompat]
  [B.Valid] [B.R.Ambient] [T.Valid] [SecondCountableTopology T.K]
  {F : GField} {i : Option Nat.Primes} {p : Pin}
  (hl : (lie q).IsTape l) (h : artin T F ≤ lie q)

abbrev face (hl : (lie q).IsTape l) (h : artin T F ≤ lie q)
    (i : Option Nat.Primes) (w : NNReal) (p : Pin) :=
  hl.pin i w (dial h p)

variable (hp : 0 ≤ p) (hf : p.Through F) (cap : Pin.width (chip i p) ≤ w)
include hp hf cap

lemma face_laws : hl.PinLaws i w (dial h p) :=
  hl.pinLaws (end_dial h hp hf cap) (dial_bound h p).choose_spec

lemma face_rank :
    rk (face hl h i w p) = t.mult * max ((w:ℝ) - Pin.width (chip i p)) 0 := by
  have s := hl.arcLaws i
  change rk ((hl.arc i).kernel w (dial h p)) = _
  rw [(s.shows (end_dial h hp hf cap)).rk_kernel,s.mult,dial_area h hf,
    max_eq_left (sub_nonneg.mpr cap)]

variable [B.R.Grouping] [B.R.GroupingEval] (tr : Track T i)
include tr


variable {I : Type} {μ : Filter I} {f : I → Profile (lie q).K}

lemma face_shade (s : Slide μ f h 0 1) (a : ℝ) (ha : 0 < a) (lt : a < 1) :
    ∀ᶠ j in μ, (t.T w).Rational (l.kernel w (f j)) →
      PinShade (a • chip i p) (t.T w) (face hl h i w p) (l.kernel w (f j)) := by
  have nn := chip_nn (i := i) hp
  have nn' := smul_nonneg ha.le nn
  rcases cap.eq_or_lt with eq|k
  · have e : face hl h i w p = ⊥ := by
      symm
      apply eq_of_le_of_rk_ge bot_le
      rw [face_rank hl h hp hf cap,Sb.rk_bot,eq,sub_self,max_self,mul_zero]
    rw [e]
    exact .of_forall fun _ _ => shade_bot nn'
  filter_upwards [s.press_all hp ha lt,s.small ((Pin.width_nonneg nn).trans_lt k)] with j psi m hr
  rw [shade_iff nn' ((hf.cut _).smul a)]
  intro v mem
  have z := Finsupp.mem_support_iff.mp mem
  have wpos : 0 < (a • chip i p).down F v := lt_of_le_of_ne (nn' _) z.symm
  apply sector_vanish v wpos.le
  change 0 < a * (chip i p).down F v at wpos
  rw [chip_down] at wpos
  split at wpos
  · rename_i hue
    apply (face_laws hl h hp hf cap).sector (tr.offshoot hue) m hr (nn' _)

    intro e
    specialize psi ((lie q).compactPt i (e.expand _))
    have dx : dial h p ((lie q).compactPt i (e.expand _)) = p.down F v := by
      rw [dial,tr.expand h hue]
    rw [dx] at psi
    change Pressure _ _ _ (a * (chip i p).down F v)
    rw [chip_down,ite_eq_left hue]
    exact psi (pos_of_mul_pos_right wpos ha.le)
  · simp at wpos

lemma face_black : Black l w (chip i p) (face hl h i w p) where
  clear := (face_laws hl h hp hf cap).clear
  lower := (face_rank hl h hp hf cap).ge
  dark := face_shade hl h hp hf cap tr (slide h)


lemma face_post {q' : LieQuotient T.K} (le : q' ≤ q)
    (h' : artin T F ≤ lie q') :
    Black (q := q') (l.post (LieQuotient.projOfLE le)) w (chip i p) (face hl h i w p) where
  clear := (face_laws hl h hp hf cap).clear
  lower := (face_rank hl h hp hf cap).ge
  dark := by
    intro a b c
    filter_upwards [face_shade hl h hp hf cap tr
      ((slide h').pull (show lie q' ≤ lie q from le)) a b c] with f s
    rw [hl.label.kernel_post hl.tape _ (LieQuotient.projOfLE_surjective le)]
    exact s

omit hp hf cap tr

variable [LevelSourceAPI] [KernelAPI] [FocusSlopeAPI]
  {v : Place F} {d : ℝ}

lemma eq_face_dot (tr : Track T (hue F v)) (hd : 0 ≤ d)
    (cap : Pin.width (dot F v d) ≤ w) :
    kPin q l w (dot F v d) = face hl h (hue F v) w (dot F v d) ∧
      Black l w (dot F v d) (kPin q l w (dot F v d)) := by
  have k := face_black hl h (dot_nn hd) (dot_through ..) ((dot_chip F v d).symm ▸ cap) tr
  rw [dot_chip] at k
  exact ⟨k.eq hl w.coe_nonneg (dot_nn hd),k.canonical hl w.coe_nonneg (dot_nn hd)⟩

include h hl


lemma black_dot {w : ℝ} (hw : 0 ≤ w) (tr : Track T (hue F v)) (hd : 0 ≤ d) :
    Black l w (dot F v d) (kPin q l w (dot F v d)) := by
  rcases le_total (Pin.width (dot F v d)) w with cap|cap
  · exact (eq_face_dot hl h (w := ⟨w,hw⟩) tr hd cap).2
  · exact (black_bot (dot_nn hd) cap).canonical hl hw (dot_nn hd)

omit h hl

lemma grid (am : T.ArchMatch) : Grid T where
  black hl _ hw _ hp fit := by
    obtain ⟨_,h,hf⟩ := fit
    exact black_dots hl hw (fun _ _ hd => ⟨_,black_dot hl h hw (tracks am _) hd.le⟩) hp hf

variable [LevelPostAPI]
include hl

lemma grid_post (am : T.ArchMatch) {w : ℝ} (hw : 0 ≤ w)
    {q' : LieQuotient T.K} (le : q' ≤ q) (hp : 0 ≤ p) (fit : p.Fits q') :
    kPin q' (l.post (LieQuotient.projOfLE le)) w p = kPin q l w p := by
  obtain ⟨F,hF,hf⟩ := fit
  change artin T F ≤ lie q' at hF
  have hle : lie q' ≤ lie q := le
  have h := hF.trans hle
  have hl' : (lie q').IsTape (l.post (LieQuotient.projOfLE le)) := hl.post hle
  have g := grid am
  refine dots (fun p => kPin q' (l.post (LieQuotient.projOfLE le)) w p = kPin q l w p)
    ?_ ?_ ?_ hp hf
  · rw [Grid.zero hl' hw,Grid.zero hl hw]
  · intro v d hd
    have tr := tracks am (hue F v)
    have nn := dot_nn (v := v) hd.le
    rcases le_total (Pin.width (dot F v d)) w with c|c
    · let n : NNReal := ⟨w,hw⟩
      have k := face_post hl h nn (dot_through ..) (w := n) (by rwa [dot_chip]) tr le hF
      rw [dot_chip] at k
      exact (k.eq hl' hw nn).trans (eq_face_dot hl h (w := n) tr hd.le c).1.symm
    · rw [Grid.bot hl' hw nn c,Grid.bot hl hw nn c]
  · intro a b ap af bp bf _ ae be
    rw [g.sup hl' hw ap ⟨_,hF,af⟩ bp ⟨_,hF,bf⟩,g.sup hl hw ap ⟨_,h,af⟩ bp ⟨_,h,bf⟩,ae,be]

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID
