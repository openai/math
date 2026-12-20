module
public import OAI.NumberTheory.BSD.C07.Local.Frob.Frame
public import OAI.NumberTheory.BSD.C07.Local.Frob.Voice
import OAI.NumberTheory.BSD.C07.Spin.Push
import OAI.NumberTheory.BSD.Cat.Mat.Scalars

/-!
# Two commuting actions

The left and right actions on the monomial frame transport from
the left-copy and right-horizontal actions, respectively. On integral
forms they commute by affine calculation. The general case follows
by clearing denominators.
-/

@[expose] public section
noncomputable section

attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

namespace OAI.NumberTheory.BSD.C07.Frob
open Horiz ShaFiniteness Stage Obj
open RankCircuits.EC (Geo)

def chan (S : ArithSys) (E : Geo) (P : S.A.Point) (x : ℝ) (w : ℚ → ℚ) :
    Voice (fun d => horizontal S P (w d)) where
  op _ _ := action S E P (tag x) _ _

abbrev scal (S : ArithSys) (P : S.A.Point) :=
  (P.pushKLin S.k).toScalars

def ChanOK (S : ArithSys) (E : Geo) (P : S.A.Point) : Prop :=
  ∀ x, (chan S E P x id).Valid E (scal S P) (tag x) (Set.Ioi 0)

variable {S : ArithSys} {E : Geo} {P : S.A.Point}
  {p : Nat.Primes} {e : Pad p}

lemma ChanOK.valid (h : ChanOK S E P) (x : ℝ)
    {w : ℚ → ℚ} {s : ℚ} (hw : w = fun d => d + s) (hs : 0 ≤ s) :
    (chan S E P x w).Valid E (scal S P) (tag x) (Set.Ioi 0) := by
  subst w
  exact ((h x).shift s).mono (Set.nonempty_Ioi) (isUpperSet_Ioi _)
    (fun _ hd => add_pos_of_pos_of_nonneg hd hs)

lemma ratP (p : Nat.Primes) : 0 < (p.val : ℚ) := by
  exact_mod_cast p.property.pos

lemma balance (p : Nat.Primes) (a b) :
    p.val * leftW p a b = rightW p a b := by
  rw [leftW, rightW, mul_add, mul_div_cancel₀ _ (ratP p).ne']

lemma leftPos (p : Nat.Primes) {a b} (ha : 0 < a) (hb : 0 < b) :
    0 < leftW p a b :=
  add_pos ha (div_pos hb (ratP p))

lemma rightPos (p : Nat.Primes) {a b} (ha : 0 < a) (hb : 0 < b) :
    0 < rightW p a b :=
  add_pos (mul_pos (ratP p) ha) hb

namespace Frame

variable (F : Frame S E P e)

abbrev space (a b : ℚ) :=
  F.R.line (rightW p a b)

def duet (x y : ℝ) : Duet F.space where
  a b := ((chan S E P x (leftW p · b)).copies (Fin p.val)).changeObj
    (fun a => F.inLeft (balance p a b))
  b a := (chan S E P y (rightW p a)).changeObj
    (fun b => F.chart (rightW p a b))

variable {x y : ℝ} {a a' b b' w : ℚ} {s t : MarkVal}

lemma valid_a [MarkAPI] (h : ChanOK S E P) (x y) (hb : 0 < b) :
    ((F.duet x y).a b).Valid E (scal S P) (tag x) (Set.Ioi 0) :=
  ((h.valid x rfl (div_nonneg hb.le (ratP p).le)).copies _).of_intertwines
    (Voice.inter_changeObj ..) (fun _ _ => Iso.bijective _)

lemma valid_b [MarkAPI] (h : ChanOK S E P) (x y) (ha : 0 < a) :
    ((F.duet x y).b a).Valid E (scal S P) (tag y) (Set.Ioi 0) :=
  (h.valid y (funext fun _ => add_comm _ _) (mul_nonneg (ratP p).le ha.le)).of_intertwines
    (Voice.inter_changeObj ..) (fun _ _ => Iso.bijective _)

lemma left_op (x y a a' b s) :
    (F.inLeft (balance p a' b)).symm.hom ∘ₒ ((F.duet x y).a b).op a a' s =
      Hom.piMap (fun _ => action S E P (tag x) _ _ s) ∘ₒ
        (F.inLeft (balance p a b)).symm.hom := by
  simp only [duet, Voice.changeObj_op, Voice.copies_op]
  rw [← Hom.assoc, Iso.symm_hom_comp]
  rfl

lemma right_op (x y a b b' s) :
    (F.chart (rightW p a b')).symm.hom ∘ₒ ((F.duet x y).b a).op b b' s =
      action S E P (tag y) _ _ s ∘ₒ
        (F.chart (rightW p a b)).symm.hom := by
  simp only [duet, Voice.changeObj_op]
  rw [← Hom.assoc, Iso.symm_hom_comp]
  rfl

variable [OKAPI] [UnaryAPI]
variable {z z' : SeqA E (RingAt e)}

lemma left_form (y : ℝ) (ha : 0 < a) (hb : 0 < b) (he : w + a = a')
    (hw : 0 ≤ w) (hs : s ∈ marks E (w • (tag x).sq))
    (hz : Form x w (pluck s) z) :
    ((F.duet x y).a b).op a a' s =
      F.R.mu _ _ (raise F.l z) := by
  have hv : w + leftW p a b = leftW p a' b := by
    rw [leftW, leftW, ← add_assoc, he]
  simp only [duet, Voice.changeObj_op, Voice.copies_op, chan]
  rw [← Hom.assoc, F.inLeft_action hw hs hz (leftPos p ha hb) hv
    (balance ..) (balance ..), Hom.assoc, Iso.hom_symm_comp, Hom.comp_id]

lemma right_form (x : ℝ) (ha : 0 < a) (hb : 0 < b) (he : w + b = b')
    (hw : 0 ≤ w) (hs : s ∈ marks E (w • (tag y).sq))
    (hz : Form y w (pluck s) z) :
    ((F.duet x y).b a).op b b' s =
      F.R.mu _ _ z := by
  have hv : w + rightW p a b = rightW p a b' := by
    rw [rightW, rightW, add_left_comm, he]
  simp only [duet, Voice.changeObj_op, chan]
  rw [← Hom.assoc, F.chart_action hw hs hz (rightPos p ha hb) hv,
    Hom.assoc, Iso.hom_symm_comp, Hom.comp_id]

private lemma commute_integral
    (ha : 0 < a) (ha' : 0 < a') (hb : 0 < b) (hb' : 0 < b')
    (hn : 0 ≤ a'-a) (hm : 0 ≤ b'-b)
    (hs : s ∈ marks E ((tag x).w (a'-a)))
    (ht : t ∈ marks E ((tag y).w (b'-b)))
    (hz : Form x (a'-a) (pluck s) z)
    (hz' : Form y (b'-b) (pluck t) z') :
    ((F.duet x y).a b').op a a' s ∘ₒ ((F.duet x y).b a).op b b' t =
      ((F.duet x y).b a').op b b' t ∘ₒ ((F.duet x y).a b).op a a' s := by
  have h₁ := (F.fit_mark hn hs hz).raise F.l
  have h₂ := (F.fit_mark hm ht hz').soft F.l
  rw [F.left_form y ha hb' (sub_add_cancel ..) hn hs hz,
    F.left_form y ha hb (sub_add_cancel ..) hn hs hz,
    F.right_form x ha hb (sub_add_cancel ..) hm ht hz',
    F.right_form x ha' hb (sub_add_cancel ..) hm ht hz',
    F.R.mu_comp h₁ h₂ (rightPos p ha hb) (by unfold rightW; ring),
    F.R.mu_comp h₂ h₁ (rightPos p ha hb) (by unfold rightW; ring), mul_comm]

omit [OKAPI] [UnaryAPI] in
private lemma act_cancel {C : Stage} {X Y : C.Obj} (S : C.Scalars Kalg)
    {f g : X ⟶ₒ Y} {c : Kalg} (hc : c ≠ 0)
    (h : S.act c f = S.act c g) : f = g := by
  simpa only [← S.mul_act, inv_mul_cancel₀ hc, S.one_act] using
    congrArg (S.act c⁻¹) h

variable [MarkRR] [MarkAPI] [AG.ToSAPI] [AG.Curve.CubeAPI]
  [AG.EncodeAPI] [AG.Curve.MonomialAPI] [AG.Curve.ThetaAPI]

lemma valid (h : ChanOK S E P) (x y) :
    (F.duet x y).Valid E (scal S P) (tag x) (tag y) (Set.Ioi 0) (Set.Ioi 0) where
  pne := Set.nonempty_Ioi
  qne := Set.nonempty_Ioi
  a := F.valid_a h x y
  b := F.valid_b h x y
  comm {a a' b b' s t} ha ha' hb hb' hs ht := by
    have va := F.valid_a h x y hb
    have va' := F.valid_a h x y hb'
    have vb := F.valid_b h x y ha
    have vb' := F.valid_b h x y ha'
    rcases eq_or_ne s 0 with rfl|sn
    · rw [va.zero ha ha', va'.zero ha ha', Hom.zero_comp, Hom.comp_zero]
    rcases eq_or_ne t 0 with rfl|tn
    · rw [vb.zero hb hb', vb'.zero hb hb', Hom.zero_comp, Hom.comp_zero]
    have hn := Axis.w_nonneg.mp (nonneg_of_mem_sections hs sn)
    have hm := Axis.w_nonneg.mp (nonneg_of_mem_sections ht tn)
    have : AG.Smooth E (RingAt e) := valRing.smooth Kalg e F.good
    obtain ⟨c,z,hc,hz⟩ := exists_form (A := RingAt e) hn (raw_tag ..) hs
    obtain ⟨d,z',hd,hz'⟩ := exists_form (A := RingAt e) hm (raw_tag ..) ht
    have he := F.commute_integral ha ha' hb hb' hn hm
      ((marks _ _).smul_mem c hs) ((marks _ _).smul_mem d ht) hz hz'
    rw [va.smul ha ha' c hs, va'.smul ha ha' c hs,
      Scalars.act_comp, Scalars.comp_act] at he
    have h' := act_cancel _ hc he
    rw [vb.smul hb hb' d ht, vb'.smul hb hb' d ht,
      Scalars.act_comp, Scalars.comp_act] at h'
    exact act_cancel _ hd h'

end Frame
end OAI.NumberTheory.BSD.C07.Frob
