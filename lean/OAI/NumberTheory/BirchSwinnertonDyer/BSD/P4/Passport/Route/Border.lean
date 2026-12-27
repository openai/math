module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Route.Cost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Route.Edge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Cascade

/-!
# Border control via cascade
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Route

open Common TruncPath
open scoped Analytic

open Stamp Columns Interp

variable {D : Desk}
    {L : Gauge (Loop D.src)}

/-- The tags assigned to source and wing tables of a span. -/
structure Stampede (D : Desk) (S : Span) (t : Trial) where
  center : S.s.S.Index t.N → Tag D t.N
  wing (w i : Bool) : S.Row t.N w i → Tag D t.N

namespace Stampede

variable {S : Span} {t : Trial} (X : Stampede D S t) {γ : ArchSector} {k b C : ℝ}

/-- Source-localized masks give couplings of wing tables. -/
def Aperture (L : Gauge (Loop D.src)) (k : ℝ) (γ : ArchSector) : Prop :=
  ∀ (q : ℕ) (η d c ε : ℝ) (bad : Set (S.s.S.Index t.N)),
    0 < η →
    ∑ u, bad.indicator (fun u => (u.mult:ℝ)) u ≤ η * S.s.T.deg t.N →
    3*k*t.w + 2*max (d+2*c) 0 < 4^q * η * t.w / k →
    3*η ≤ ε →
    ∀ (p : Tag D t.N → Prop),
      (∀ u, u ∉ bad → ∀ z, (L.tag D.d t.N).dist (X.center u) z ≤ Cascade.guard k q →
        (p (X.center u) ↔ p z)) →
      ∀ i j, (S.table t false i).Coupled (S.table t true j) (sector.symm γ).1.abs
        {v | p (X.wing false i v)} {v | p (X.wing true j v)} d c ε

abbrev Border (L : Gauge (Loop D.src)) (k b : ℝ) :=
  Cascade.Lifts L Image.loop_surj X.center (fun u => (u.mult:ℝ)) k b

def strips (f : Tag D t.N → Loop D.src) : Strip S D.height t.N :=
  fun w i v => D.frame (f (X.wing w i v))

variable {X} (R : X.Border L k b)

def badge : Seal S D.height t where
  run q := X.strips (R.approx q)
  top := X.strips R.lift
  done := R.stable.mono fun _ h => congrArg X.strips h

lemma stride (q) : (badge R).stride q = X.strips (R.step q) := by
  funext w i v
  simp only [Seal.stride, badge, strips]
  rw [R.next, map_mul, mul_inv_cancel_right]

lemma bad (q : ℕ) {η : ℝ} (hη : 2 / 4^q ≤ η) :
    ∑ u, (R.bad q).indicator (fun u => (u.mult:ℝ)) u ≤ η * S.s.T.deg t.N := by
  have h := Cascade.Light.mono (fun _ => Nat.cast_nonneg _) (R.bound_bad q) hη
  unfold Cascade.Light at h
  rw [Finset.sum_filter, ← Nat.cast_sum, DivTable.sum_mult_index] at h
  exact h

lemma clear (h : X.Aperture L k γ) (g : Cost D L k b C) :
    (badge R).Clear C γ where
  fwd q _ _ _ := g.small q _ (R.size q _)
  rev q w i v := by
    simp only [badge, strips, ← map_inv]
    apply g.small
    rw [Gauge.size, L.inv]
    exact R.size ..
  step q := by
    rw [stride]
    exact fun _ _ _ => g.small q _ (R.fee q _)
  coupled q p i j d c hd hc := by
    rw [stride]
    obtain ⟨η,hη,hb,size,fee⟩ := g.fit q _ _ _ t.real_pos hd hc
    refine h q η d c _ _ hη (bad R q hb) size fee
      (fun z => p (D.frame (R.step q z))) ?_ i j
    intro u hu z hz
    rw [R.guard_step q u hu z hz]

end Stampede

theorem guard (D : Desk) (L : Gauge (Loop D.src)) (k : ℝ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {B : Book D} {F : Sheet D.XΩ} {S : Set (F.V.pts Ω)}
      (K : Kiosk B.system F S) (p : Bool → S) {t : Trial} {γ : ArchSector} {y : Bool → D.Pose}
      (X : Stampede D (span K p) t), X.Aperture L k γ →
      (∀ w i u, (span K p).ok u → X.wing w i u = pos B K.along γ (y w) u) →
        ∃ s : Seal (span K p) D.height t, s.Clear C γ ∧ Lifted K p γ y s := by
  obtain ⟨b,hb,cast⟩ := Cascade.path L D.d k hk
  obtain ⟨C,c,g⟩ := cost D L hk hb
  refine ⟨C,c,?_⟩
  intro B F S K p t γ y X h hx
  let R : X.Border L k b := (cast _ _ _ (fun _ => Nat.cast_nonneg _)).some
  refine ⟨_,Stampede.clear R h g,_,R.exact_lift,fun w i u hu => ?_⟩
  rw [← hx w i u hu]
  rfl


/-- Uniform border control at a kiosk with poses over a given region. -/
def Guarded {B : Book D} {F : Sheet D.XΩ} {S : Set (F.V.pts Ω)} (K : Kiosk B.system F S)
    (W : Set D.Pose) (C : ℝ) : Prop :=
  ∀ (p : Bool → S) (t : Trial) (γ : ArchSector) (y : Bool → D.Pose),
    (∀ w, y w ∈ W) → (∀ w, (y w).proj = D.spot γ (F.φ.onPts Ω (p w))) →
      ∃ s : Seal (span K p) D.height t, s.Clear C γ ∧ Lifted K p γ y s

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Route
