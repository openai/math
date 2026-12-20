module

public import Mathlib.Data.Int.Interval
public import OAI.NumberTheory.RankCircuits.Flags.Cone

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits
open NSA Growth
set_option synthInstance.maxSize 4096

namespace NSA

theorem hceil_le {t : ℝˢ} {z : ℤˢ} : hceil t ≤ z ↔ t ≤ z := by
  standardize; exact Int.ceil_le
theorem le_hceil (t : ℝˢ) : t ≤ hceil t := hceil_le.mp le_rfl
@[simp] theorem hceil_coe (z : ℤˢ) : hceil z = z := by standardize; simp

@[internal] def ZSeg (a b : ℤˢ) : Obj := ★(↥(Finset.Icc a b))

namespace ZSeg

variable {a b : ℤˢ}

@[internal] def val (i : ZSeg a b) : ℤˢ := ★(i.1)
@[internal] def mk (x : ℤˢ) (l : a ≤ x) (r : x ≤ b) : ZSeg a b :=
  ★(⟨x, Finset.mem_Icc.mpr ⟨l,r⟩⟩)
@[simp] theorem val_mk (x : ℤˢ) (l : a ≤ x) (r : x ≤ b) :
    val (mk x l r) = x := by standardize; rfl
theorem lo (i : ZSeg a b) : a ≤ val i := by standardize; exact (Finset.mem_Icc.mp i.2).1
theorem hi (i : ZSeg a b) : val i ≤ b := by standardize; exact (Finset.mem_Icc.mp i.2).2

@[simp] theorem eta (i : ZSeg a b) : mk (val i) (lo i) (hi i) = i := by
  standardize; rfl

theorem val_injective : Function.Injective (@val a b) := by
  unfold Function.Injective; standardize; exact fun _ _ => Subtype.ext

instance : HFinite (ZSeg a b) := by standardize; infer_instance

theorem card (a b : ℤˢ) : (hcard (ZSeg a b) : ℝˢ) = max ((b:ℝˢ) + 1 - a) 0 := by
  standardize
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,Int.card_Icc]
  exact_mod_cast (show ((b+1-a).toNat : ℤ) = max (b+1-a) 0 by omega)

theorem small {G : Scale} (a b : ℤˢ) (ma : G.Mod a) (mb : G.Mod b) :
    G.Small (ZSeg a b) := ⟨inferInstance, by rw [card]; trop⟩

def grain (G : Scale) (a b : ℤˢ) (le : a ≤ b)
    (ma : G.Mod a := by score_mod) (mb : G.Mod b := by score_mod) : Grain G :=
  letI := small a b ma mb
  letI : Nonempty (ZSeg a b) := ⟨mk a le_rfl le⟩
  Grain.image (fun i : ZSeg a b => (val i : ℝˢ)) (by
    intro i
    have l : (a:ℝˢ) ≤ val i := by exact_mod_cast lo i
    have r : (val i : ℝˢ) ≤ b := by exact_mod_cast hi i
    trop)
@[legal] theorem legal_grain (G : Scale) : Legal (@grain G) := by unfold grain; legal

theorem mem_grain {G : Scale} {le ma mb} {x : ℝˢ} :
    x ∈ grain G a b le ma mb ↔ ∃ z : ℤˢ, a ≤ z ∧ z ≤ b ∧ (z:ℝˢ) = x := by
  let := small a b ma mb
  let : Nonempty (ZSeg a b) := ⟨mk a le_rfl le⟩
  rw [grain,Grain.mem_image]
  exact ⟨fun ⟨i,h⟩ => ⟨_,lo i,hi i,h⟩, fun ⟨z,l,r,h⟩ => ⟨mk z l r,by simpa⟩⟩
end ZSeg
end NSA

namespace HX.Obj.Flag
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj} {X Y : V.Flag} {a b c d : ℤˢ}

/-- Scores on an integer grid (cuts see only threshold ceilings). -/
def Integral (X : V.Flag) := ∀ t, X.cut (hceil t) = X.cut t

structure ZOn (X : V.Flag) (a b : ℤˢ) : Prop where
  integral : X.Integral
  within : X.Within a b

structure StepCuts (f : ℤˢ → V.Sub) (a b : ℤˢ) : Prop where
  anti : Antitone f
  full : f a = ⊤
  empty : ∀ z, b < z → f z = ⊥

namespace StepCuts
variable {f : ℤˢ → V.Sub} (h : StepCuts f a b)
include h

theorem below {z} (l : z ≤ a) : f z = ⊤ :=
  top_unique (h.full ▸ h.anti l)

theorem grained (l : a ≤ b) (ma : G.Mod a) (mb : G.Mod b) :
    Grained (fun t => f (hceil t)) (ZSeg.grain G a b l ma mb) where
  full k := h.below (hceil_le.mpr (k _ (ZSeg.mem_grain.mpr ⟨_,le_rfl,l,rfl⟩)))
  empty k := h.empty _ (not_le.mp (hceil_le.not.mpr (not_le.mpr
    (k _ (ZSeg.mem_grain.mpr ⟨_,l,le_rfl,rfl⟩)))))
  le {t u} k := by
    rcases le_total (hceil t) a with ha|ha
    · have hu := k _ (ZSeg.mem_grain.mpr ⟨_,le_rfl,l,rfl⟩) (hceil_le.mp ha)
      rw [h.below ha,h.below (hceil_le.mpr hu)]
    · rcases le_or_gt (hceil t) b with hb|hb
      · exact h.anti (hceil_le.mpr
          (k _ (ZSeg.mem_grain.mpr ⟨_,ha,hb,rfl⟩) (le_hceil t)))
      · rw [h.empty _ hb]; exact bot_le

def flag (l : a ≤ b) (ma : G.Mod a) (mb : G.Mod b) (lf : Legal f) : V.Flag :=
  Flag.make _ _ (h.grained l ma mb)

omit h in
@[legal] theorem legal_flag : Legal (@flag G κ C) := by unfold flag; legal

variable {l : a ≤ b} {ma : G.Mod a} {mb : G.Mod b} {lf : Legal f}

theorem cut (t) : (h.flag l ma mb lf).cut t = f (hceil t) := rfl

@[simp] theorem cut_int (z : ℤˢ) : (h.flag l ma mb lf).cut z = f z := by
  rw [h.cut,hceil_coe]

theorem zOn : (h.flag l ma mb lf).ZOn a b where
  integral t := by rw [h.cut_int,h.cut]
  within := {
    low t := h.below (hceil_le.mpr t)
    high t := h.empty _ (not_le.mp (hceil_le.not.mpr (not_le.mpr t))) }

end StepCuts

theorem ZOn.steps (h : X.ZOn a b) : StepCuts (fun z : ℤˢ => X.cut z) a b where
  anti _ _ l := X.antitone (by exact_mod_cast l)
  full := h.within.low le_rfl
  empty _ l := h.within.high (by exact_mod_cast l)

theorem ZOn.on (h : X.ZOn a b) (l : a ≤ b)
    (ma : G.Mod a := by score_mod) (mb : G.Mod b := by score_mod) :
    X.On (ZSeg.grain G a b l ma mb) := by
  have e := h.steps.grained l ma mb
  rwa [show (fun t => X.cut ↑(hceil t)) = X.cut from funext h.integral] at e

theorem ZOn.mono (h : X.ZOn a b) (l : c ≤ a) (r : b ≤ d) :
    X.ZOn c d :=
  ⟨h.integral, h.within.mono (by exact_mod_cast l) (by exact_mod_cast r)⟩

theorem Integral.ext (h : X.Integral) (k : Y.Integral)
    (e : ∀ t : ℤˢ, X.cut t = Y.cut t) : X = Y :=
  Flag.ext fun t => by rw [←h t, ←k t, e]

theorem zOn_const (a : ℤˢ) (m : G.Mod a) : (V.const a m).ZOn a a := by
  refine ⟨fun t => ?_, ⟨?_, ?_⟩⟩
  · simp [cut_const, hceil_le]
  · intro t h; simp [cut_const,h]
  · intro t h; simp [cut_const,not_le.mpr h]

theorem zOn_zero : (0 : V.Flag).ZOn 0 0 := by
  simpa using zOn_const (V := V) 0 (by push_cast; trop)

theorem Integral.add (h : X.Integral) (k : Y.Integral) : (X+Y).Integral := by
  intro t
  apply le_antisymm ((X+Y).antitone (le_hceil t))
  apply cut_add_le.mpr
  intro u v l
  rw [← h u, ← k v]
  apply le_cut_add
  rw [← hintCast_add]
  exact_mod_cast hceil_le.mpr (show t ≤ (((hceil u + hceil v) : ℤˢ) : ℝˢ) by
    push_cast; exact l.trans (add_le_add (le_hceil u) (le_hceil v)))

theorem ZOn.add (h : X.ZOn a b) (k : Y.ZOn c d) : (X+Y).ZOn (a+c) (b+d) :=
  ⟨h.integral.add k.integral, by push_cast; exact h.within.add k.within⟩

theorem ZOn.add_cut (h : X.ZOn a b) [G.Small (ZSeg a b)] (l : a ≤ b) (Y : V.Flag)
    (t : ℤˢ) :
    (X+Y).cut t = ⋁ₕ i : ZSeg a b, X.cut (ZSeg.val i) ⊓ Y.cut (t - ZSeg.val i : ℤˢ) := by
  apply le_antisymm
  · apply cut_add_le.mpr
    intro u v e
    by_cases high : (b : ℝˢ) < u
    · rw [h.within.high high, bot_inf_eq]
      exact bot_le
    let i := ZSeg.mk (max a (hceil u)) (le_max_left ..)
      (max_le l (hceil_le.mpr (le_of_not_gt high)))
    refine le_trans ?_ (Sub.le_join _ i)
    simp only [i,ZSeg.val_mk]
    apply inf_le_inf
    · rcases le_total a (hceil u) with ha|ha
      · rw [max_eq_right ha,h.integral u]
      · rw [max_eq_left ha,h.within.low le_rfl]; exact le_top
    · apply Y.antitone
      rw [hintCast_sub,sub_le_iff_le_add']
      exact e.trans (add_le_add (hceil_le.mp (le_max_right ..)) le_rfl)
  · exact Sub.join_le (fun i => le_cut_add (by push_cast; apply le_of_eq; ring))


/-- Floor the scores. -/
def zfloor (X : V.Flag) : V.Flag :=
  X.rescore (fun t => hfloor t)
    (by unfold Monotone; standardize; intros; gcongr)
    (by
      intro t h
      have : (hfloor t : ℝˢ) ≤ t ∧ t < (hfloor t : ℝˢ) + 1 := by
        standardize; exact ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
      trop)

@[legal] theorem legal_zfloor : Legal (@zfloor G κ C) := by unfold zfloor; legal

theorem cut_zfloor (X : V.Flag) (t : ℝˢ) :
    X.zfloor.cut t = X.cut (hceil t) := by
  apply cut_rescore_of
  intro u
  standardize; rw [← Int.le_floor,Int.ceil_le]

theorem integral_zfloor (X : V.Flag) : X.zfloor.Integral := by
  intro t; rw [cut_zfloor,cut_zfloor,hceil_coe]

theorem zOn_zfloor (h : X.Within a b) : X.zfloor.ZOn a b where
  integral := integral_zfloor X
  within := {
    low {t} l := by rw [cut_zfloor]; exact h.low (by exact_mod_cast hceil_le.mpr l)
    high {t} l := by rw [cut_zfloor]; exact h.high (l.trans_le (le_hceil t)) }

end HX.Obj.Flag
end OAI.NumberTheory.RankCircuits
