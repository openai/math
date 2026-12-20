module

public import OAI.NumberTheory.BSD.C07.Pair.One.Triangle
public import OAI.NumberTheory.BSD.C07.Pair.One.Interval
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Restriction in age

The system axioms pass to any age interval, rebasing age.
This is key to using tangent segments to transfer estimates:
the transfer will work over **tiny** age intervals re-centered
at zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C07

open HeckeWeil.AR Set

universe u

variable {G : Type*} {L : Type u} [RankLat L]

/-- An age interval on which to restrict the experiment. -/
structure AgeSpan where
  x : ℝ
  y : ℝ
  start : 0 ≤ x
  lt : x < y

namespace AgeSpan

variable (I : AgeSpan)

def length : ℝ := I.y - I.x

theorem pos : 0 < I.length := sub_pos.mpr I.lt

def lo (a : Age L) : L := a.boxlet I.x

def hi (a : Age L) : L := a.boxlet I.y

instance (a : Age L) : Fact (I.lo a ≤ I.hi a) := ⟨a.mono I.lt.le⟩

abbrev Lat (a : Age L) : Type u := Icc (I.lo a) (I.hi a)

theorem total_lat {a : Age L} (h : I.y ≤ a.height) :
    total (I.Lat a) = total L * (I.length / a.height) := by
  rw [ShaFiniteness.total_Icc, lo, hi, a.law_of_le (I.start.trans I.lt.le) h,
    a.law_of_le I.start (I.lt.le.trans h), length, sub_div, mul_sub]

def clamped (u : ℝ) : ℝ := I.x + min I.length (max u 0)

theorem clamped_mem (u : ℝ) : I.clamped u ∈ Icc I.x I.y := by
  unfold clamped length
  constructor <;> cash only [I.lt]

variable {a : Age L}

def age (h : I.y ≤ a.height) : Age (I.Lat a) where
  height := I.length
  pos := I.pos
  boxlet u := ⟨a.boxlet (I.clamped u), a.mono (I.clamped_mem u).1, a.mono (I.clamped_mem u).2⟩
  mono := fun _ _ h => a.mono (by unfold clamped; gcongr)
  law u := by
    rw [I.total_lat h, ShaFiniteness.len_Icc]
    change len (a.boxlet (I.clamped u)) - len (a.boxlet I.x) = _
    rw [a.law_of_le (I.start.trans (I.clamped_mem u).1) ((I.clamped_mem u).2.trans h),
      a.law_of_le I.start (I.lt.le.trans h), ← mul_sub, ← sub_div, clamped,
      add_sub_cancel_left]
    have := I.pos
    field_simp

theorem coe_boxlet (h : I.y ≤ a.height) {u : ℝ} (hu : u ∈ Icc 0 I.length) :
    ((I.age h).boxlet u : L) = a.boxlet (I.x + u) := by
  change a.boxlet (I.clamped u) = _
  rw [clamped, max_eq_left hu.1, min_eq_right hu.2]

variable [Infinite G] {p : Coupling L G} (hp : p.Fits a)

abbrev pair (hp : p.Fits a) : Coupling (I.Lat a) G :=
  p.interval (lo := I.lo a) (hi := I.hi a) (hp.stable _) (hp.stable _)

variable (h : I.y ≤ a.height)

theorem density_eq : (I.pair hp).density (I.age h) = p.density a := by
  unfold Coupling.density
  change total (I.Lat a) / (I.length * (p.v.width * p.h.width)) = _
  rw [I.total_lat h]
  have := I.pos
  field_simp

theorem fits : (I.pair hp).Fits (I.age h) where
  vh := by simp only [pair, Coupling.interval]; exact hp.vh.interval
  stable u := (p.stable_interval ..).mpr (hp.stable _)

open Coupling

set_option backward.isDefEq.respectTransparency false in
/-- Inclusion of restricted diagonal for upper bounds. -/
theorem coe_diag_le {cap : ℝ} (hc : cap ≤ I.length) (ν e : ℝ) :
    ((I.pair hp).diag (I.age h) cap ν e : L) ≤
      I.lo a ⊔ p.diag a (I.x + cap) ν (e + ν * I.x) := by
  let d := p.diag a (I.x + cap) ν (e + ν * I.x)
  have hi : d ≤ I.hi a :=
    diag_le_boxlet.trans (a.mono (show I.x + cap ≤ I.y by unfold length at hc; cash))
  let dst : I.Lat a :=
    ⟨I.lo a ⊔ d, le_sup_left, sup_le Fact.out hi⟩
  change (I.pair hp).diag (I.age h) cap ν e ≤ dst
  refine diag_le fun g t ht htc b hb c hc' he => ?_
  change Subtype.val _ ≤ I.lo a ⊔ d
  rw [p.inf_interval_rect _ _ hp.vh, I.coe_boxlet h ⟨ht, htc.trans hc⟩]
  exact sup_le_sup le_rfl (p.rect_le_diag a g (add_nonneg I.start ht)
    (by gcongr) hb hc' (by cash))

theorem upper {ν : ℝ} (hu : p.Upper a ν) : (I.pair hp).Upper (I.age h) ν := by
  intro t cap e ht htc hc he
  rw [ShaFiniteness.gap_Icc, I.coe_boxlet h ⟨ht, htc.trans hc⟩, density_harm, I.density_eq]
  apply le_trans (gap_mono_left (I.coe_diag_le hp h hc ν e) _)
  have hlow : I.lo a ≤ a.boxlet (I.x + t) := a.mono (le_add_of_nonneg_right ht)
  rw [gap_eq_sup, sup_comm (I.lo a), sup_assoc, sup_eq_right.mpr hlow, ← gap_eq_sup]
  change cap ≤ I.y - I.x at hc
  apply (hu _ _ _ (add_nonneg I.start ht) (by gcongr) (by cash) ?_).trans
  · rw [density_harm, primitive_sub, primitive_sub,
      show e + ν * I.x - ν * (I.x + t) = e - ν * t by ring, add_sub_add_left_eq_sub]
    exact le_rfl
  · rw [show e + ν * I.x - ν * (I.x + t) = e - ν * t by ring]
    exact he

variable {L' : Type u} [RankLat L'] {a' : Age L'} {q : Coupling L' G}
  (hq : q.Fits a') (h' : I.y ≤ a'.height) {f : L → L'}

theorem shortens {g : G} {d : ℝ} (s : p.ShortensAge a q a' g d f) :
    ∃ f', (I.pair hp).ShortensAge (I.age h) (I.pair hq) (I.age h') g d f' := by
  have h₀ : f (I.lo a) = I.lo a' := s.age _
  have h₁ : f (I.hi a) = I.hi a' := s.age _
  refine ⟨_, s.toShortens.interval hp.vh h₀ h₁ _ _ _ _, rfl, ?_⟩
  intro t; exact Subtype.ext (s.age (I.clamped t))

theorem trial {Y : Panel L' G} {w : ℝ} (t : p.AppendsTrial a q a' Y w f) :
    ∃ Y' f', (I.pair hp).AppendsTrial (I.age h) (I.pair hq) (I.age h') Y' w f' := by
  have h₀ : f (I.lo a) = I.lo a' := t.age _
  have h₁ : f (I.hi a) = I.hi a' := t.age _
  have yl : Y.Stable (I.lo a') := t.stable _
  have yh : Y.Stable (I.hi a') := t.stable _
  refine ⟨Y.interval yl yh, _, t.toAppends.interval h₀ h₁ _ _
    ⟨(hq.stable _).1, yl⟩ ⟨(hq.stable _).1, yh⟩, t.width, rfl,
    fun u => Subtype.ext (t.age (I.clamped u)), ?_, ?_, ?_, ?_⟩
  · simp only [pair, Coupling.interval]; exact t.vy.interval
  · simp only [pair, Coupling.interval]; exact t.xy.interval
  · intro u; exact (Y.stable_interval yl yh _).mpr (t.stable _)
  · intro u v hu huv hv
    apply (directAt_interval (lo := I.lo a') (hi := I.hi a')
      (p := ⟨q.h,Y⟩) (hlo := ⟨(hq.stable _).2, yl⟩)
      (hhi := ⟨(hq.stable _).2, yh⟩) t.xy _ _).mpr
    rw [I.coe_boxlet h' ⟨hu, huv.trans hv⟩, I.coe_boxlet h' ⟨hu.trans huv, hv⟩]
    change v ≤ I.y - I.x at hv
    exact t.direct _ _ (add_nonneg I.start hu) (by gcongr) (by cash)

end AgeSpan

namespace DiagSystem

variable [Infinite G] {ν : ℝ}

inductive ValidSpan (S : DiagSystem.{u} G ν) (I : AgeSpan) :
    {L : Type u} → [RankLat L] → Coupling L G → Age L → Prop
  | mk {L : Type u} [RankLat L] {p : Coupling L G} {a : Age L}
    (hp : S.valid p a) (h : I.y ≤ a.height) :
    ValidSpan S I (I.pair (S.fits hp)) (I.age h)

/-- Restrict to an age interval. -/
def restrict (S : DiagSystem G ν) (I : AgeSpan) : DiagSystem G ν where
  pos := S.pos
  valid := ValidSpan S I
  fits := by
    rintro _ _ _ _ ⟨hp,h⟩
    exact I.fits (S.fits hp) h
  upper := by
    rintro _ _ _ _ ⟨hp,h⟩
    exact I.upper (S.fits hp) h (S.upper hp)
  widen := by
    rintro _ _ _ _ ⟨hp,h⟩ d hd
    obtain ⟨L',inst,q,a',hq,hs⟩ := S.widen hp d hd
    have h' : I.y ≤ a'.height := by
      obtain ⟨_,s⟩ := hs (Classical.ofNonempty : G)
      rwa [s.height]
    refine ⟨_, _, _, _, .mk hq h', fun g => ?_⟩
    obtain ⟨_,s⟩ := hs g
    exact I.shortens _ _ _ _ s
  narrow := by
    rintro _ _ _ _ ⟨hp,h⟩ d hd hd'
    obtain ⟨L',inst,q,a',hq,hs⟩ := S.narrow hp d hd hd'
    have h' : I.y ≤ a'.height := by
      obtain ⟨_,s⟩ := hs (Classical.ofNonempty : G)
      rwa [← s.height]
    refine ⟨_, _, _, _, .mk hq h', fun g => ?_⟩
    obtain ⟨_,s⟩ := hs g
    exact I.shortens _ _ _ _ s
  trial := by
    rintro _ _ _ _ ⟨hp,h⟩ w hw
    obtain ⟨L',inst,q,a',Y,f,hq,t⟩ := S.trial hp w hw
    have h' : I.y ≤ a'.height := by rwa [← t.height]
    obtain ⟨_,_,ht⟩ := I.trial (S.fits hp) h (S.fits hq) h' t
    exact ⟨_, _, _, _, _, _, .mk hq h', ht⟩

theorem restrict_valid (S : DiagSystem G ν) (I : AgeSpan)
    {p : Coupling L G} {a : Age L} (hp : S.valid p a) (h : I.y ≤ a.height) :
    (S.restrict I).valid (I.pair (S.fits hp)) (I.age h) :=
  ValidSpan.mk hp h

end DiagSystem

end OAI.NumberTheory.BSD.C07
