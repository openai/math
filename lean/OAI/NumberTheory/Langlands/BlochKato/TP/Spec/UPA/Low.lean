module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA.Little
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA.Num
public import OAI.NumberTheory.Langlands.BlochKato.TP.Profiles
import OAI.NumberTheory.Langlands.BlochKato.TP.Convolution

/-!
# Trials: low variables and bit equations

Each input has a high variable in the prescribed rectangle; bit inputs
also have a low variable through 1/2 on the slope plus slack.
The bit residual lies in the dilation-by-2 packet for this low variable.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA

variable {ι X : Type} [CommRing X]

def auxiliary (B : Budget X (Plain ι)) (w : Window) : Kind ι True → AddSubgroup X
  | .rect _ => ⊥
  | .bit _ v => B.ribbon w.low v.q w.slack

def target (B : Budget X (Plain ι)) (w : Window) : Kind ι True → AddSubgroup X
  | .rect _ => ⊥
  | .bit _ v => B.ribbon (w.low+w.low) v.q (w.slack+w.slack)

def residual (B : Budget X (Plain ι)) (d x : X) : Kind ι True → X
  | .rect _ => 0
  | .bit _ _ => B.cut 1 (x*x) - B.cut 1 (d*x)

structure Good (B : Budget X (Plain ι)) (w : Window) (d h v : X) (k : Kind ι True) : Prop where
  slice : B.slice k.P.band (h+v) = h
  pos : Positive B.toSpectrum (h+v)
  cheap : h+v ∈ B.box (bound k)
  mem : residual B d (h+v) k ∈ target B w k
  input : residual B d (h+v) k = 0 → trialInput B w.u d (h+v) k

variable {B : Budget X (Plain ι)} {w : Window} {k : Kind ι True} {d h v : X}

private def through (w : Window) : Band :=
  ⟨w.a,1,w.apos.le,w.low.lo_le_hi.trans Band.high.lo_le_hi,one_pos⟩

private theorem bit_product (hc : B.Closed) {z : Plain ι} {x y}
    (hx : x ∈ B.ribbon (through w) z w.slack)
    (hy : y ∈ B.ribbon (through w) z w.slack) :
    B.cut 1 (x*y) ∈ B.ribbon (w.low+w.low) z (w.slack+w.slack) := by
  have hp := Budget.mul_mem_ribbon hc hx hy
  have ha : B.cut (w.low+w.low).lo (x*y) = 0 := (B.above_of_mem_part hp.1).eq
  have e : (w.low+w.low).hi = 1 := add_halves _
  have hs := B.layer.slice_mem_family (w.low+w.low) hp
  rwa [Spectrum.slice_apply,ha,e,sub_zero] at hs

private theorem cone {z : Plain ι} (hz : 0 ≤ z) {x}
    (hx : x ∈ B.ribbon (through w) z w.slack) {a : ℝ} (ha : 0 < a) :
    B.cut a x ∈ B.box (a • z + w.slack) := by
  rw [← B.slice_upto a ha]
  exact (B.layer.test (J := .upto a ha) hx (fun _ _ hr =>
    add_le_add (smul_le_smul_of_nonneg_right hr.2 hz) le_rfl)).2

private theorem fits {I : Band} {p z : Plain ι} {x}
    (hle : I ≤ through w) (h : ∀ r ∈ I.range, p ≤ r • z + w.slack)
    (hx : x ∈ B.wire I p) :
    x ∈ B.ribbon (through w) z w.slack :=
  B.layer.family_mono hle (fun _ _ => le_rfl) (B.layer.level_le_family h hx)

theorem good (hc : B.Closed)
    (hd : d ∈ B.wire w.den w.slack)
    (hh : h ∈ B.wire k.P.band k.P.box)
    (hv : v ∈ auxiliary B w k) :
    Good B w d h v k := by
  cases k with
  | rect P =>
    change v = 0 at hv
    subst v
    constructor <;> rw [add_zero]
    · exact hh.1
    · exact ⟨P.band,P.pos,hh.1⟩
    · exact hh.2
    · exact rfl
    · exact fun _ => hh.1
  | bit _ z =>
    change h ∈ B.wire .high z.p at hh
    change v ∈ B.ribbon w.low z.q w.slack at hv
    have low : w.low ≤ through w := ⟨le_rfl,Band.high.lo_le_hi⟩
    have D : d ∈ B.ribbon (through w) z.q w.slack :=
      fits (I := w.den) ⟨le_rfl,w.tiny.trans Band.high.lo_le_hi⟩
        (fun _ hr => le_add_of_nonneg_left (smul_nonneg (w.apos.le.trans hr.1) z.nonneg)) hd
    have X : h+v ∈ B.ribbon (through w) z.q w.slack := by
      refine add_mem ?_ (B.layer.family_mono low (fun _ _ => le_rfl) hv)
      refine fits (I := .high) ⟨w.low.lo_le_hi,le_rfl⟩ (fun _ hr => ?_) hh
      exact z.le.trans ((smul_le_smul_of_nonneg_right hr.1 z.nonneg).trans
        (le_add_of_nonneg_right w.slack_nonneg))
    have bx : B.cut 1 (h+v) = h+v := (B.below_of_mem_part X.1).eq
    constructor
    · have e : B.slice .high v = 0 := B.slice_zero_of_below (B.below_of_mem_part hv.1)
      change B.slice .high _ = _
      rw [map_add,e,add_zero]
      exact hh.1
    · exact ⟨through w,w.apos,X.1⟩
    · have one := cone z.nonneg X one_pos
      rw [bx,one_smul] at one
      exact B.box_mono (add_le_add le_rfl w.slack_le) one
    · exact sub_mem (bit_product hc X X) (bit_product hc D X)
    · exact fun e => ⟨bx,sub_eq_zero.mp e,fun _ ha _ => cone z.nonneg X ha⟩

/-- A low variable collapses if the denominator and the high variable have. -/
theorem auxiliary_silent (hv : v ∈ auxiliary B w k)
    (he : residual B 0 v k = 0) : v*v=0 := by
  cases k with
  | rect =>
    change v=0 at hv
    rw [hv,zero_mul]
  | bit _ z =>
    change v ∈ B.ribbon w.low z.q w.slack at hv
    have lo : B.Below (1/2) v := (B.below_of_mem_part hv.1).eq
    have hlo := lo.mul lo
    rw [add_halves] at hlo
    simpa only [residual,hlo.eq,zero_mul,map_zero,sub_zero] using he

theorem residual_smul {T : Type} [Fintype ι] {b : T → Plain ι} {eqs : Set (Word T)}
    (O : Pre b eqs) (m : O.E.M) (d x : O.X) :
    residual O.M.B (m • d) (m • x) k = m • residual O.M.B d x k := by
  cases k with
  | rect => rw [residual,residual,smul_zero]
  | bit =>
    rw [residual,residual,smul_sub,← O.mul,← O.mul,O.cut_equivar _ m,O.cut_equivar _ m]

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA
