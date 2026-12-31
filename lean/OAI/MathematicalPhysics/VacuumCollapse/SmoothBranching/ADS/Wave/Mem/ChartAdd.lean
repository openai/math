module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Cover
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFRibbon

/-!
# Addition of profile variables

Reflecting proof. Linear operations in profile coordinates,
to supplement the chart APIs (ADS hcell).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

open Filter

namespace Vars.Rest

variable {x y : Vars} (a : K)

theorem zero : (0 : Vars).Rest :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => ⟨rfl, rfl⟩, rfl⟩

theorem add (h : x.Rest) (g : y.Rest) : (x + y).Rest where
  m i j ψ := congrArg₂ (·+·) (h.m i j ψ) (g.m i j ψ)
  f i j ψ := congrArg₂ (·+·) (h.f i j ψ) (g.f i j ψ)
  u i j ψ := congrArg₂ (·+·) (h.u i j ψ) (g.u i j ψ)
  geo i := by simp [h.geo i, g.geo i]
  harm := by rw [add_harm, h.harm, g.harm, add_zero]

theorem smul (h : x.Rest) : (a • x).Rest where
  m i j ψ := congrArg (a • ·) (h.m i j ψ)
  f i j ψ := congrArg (a • ·) (h.f i j ψ)
  u i j ψ := congrArg (a • ·) (h.u i j ψ)
  geo i := by simp [h.geo i]
  harm := by rw [smul_harm, h.harm, smul_zero]

theorem neg (h : x.Rest) : (-x).Rest := by
  simpa only [neg_one_smul] using h.smul (-1)

theorem sub (h : x.Rest) (g : y.Rest) : (x - y).Rest :=
  sub_eq_add_neg x y ▸ h.add g.neg

theorem turn (h : x.Rest) : x.turn a = x := by
  apply Vars.ext
  · exact funext fun i => funext fun j => funext fun ψ =>
      (h.m i j _).trans (h.m i j ψ).symm
  · exact funext fun i => funext fun j => funext fun ψ =>
      (h.f i j _).trans (h.f i j ψ).symm
  · exact funext fun i => funext fun j => funext fun ψ =>
      (h.u i j _).trans (h.u i j ψ).symm
  · rfl
  · rfl
  · funext i k
    fin_cases k <;> simp [Vars.turn, GeoVec.turn, h.geo i]
  · simp [Vars.turn, h.harm]; rfl

theorem of_approx (h : ∀ p, ∃ y : Vars, y.Rest ∧ Price p (x - y)) : x.Rest := by
  have e {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A] {a b : A}
      (ht : ∀ p y, Rest y → Price p (x - y) → Price p (a - b)) : a = b :=
    sub_eq_zero.mp (PriceGroup.sep fun p => by
      obtain ⟨y, g, hp⟩ := h p
      exact ht _ _ g hp)
  have d {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A] {a b a' b' : A} {p}
      (he : a' = b') (ha : Price p (a - a')) (hb : Price p (b - b')) : Price p (a - b) :=
    ha.sub_trans (he.symm ▸ hb.sub_symm)
  exact {
    m i j ψ := e fun _ _ g hp => d (g.m i j ψ) (hp.1 i j ψ) (hp.1 i j 0)
    f i j ψ := e fun _ _ g hp => d (g.f i j ψ) (hp.2.1 i j ψ) (hp.2.1 i j 0)
    u i j ψ := e fun _ _ g hp => d (g.u i j ψ) (hp.2.2.1 i j ψ) (hp.2.2.1 i j 0)
    geo i :=
      ⟨e fun _ _ g hp => by rw [←(g.geo i).1]; exact hp.2.2.2.2.2.1 i 2,
       e fun _ _ g hp => by rw [←(g.geo i).2]; exact hp.2.2.2.2.2.1 i 3⟩
    harm := e fun _ _ g hp => by rw [←g.harm]; exact hp.2.2.2.2.2.2
  }

theorem limit {s : ℕ → Vars} (hs : Convs s x) (h : ∀ᶠ n in atTop, (s n).Rest) : x.Rest :=
  of_approx fun p => by
    obtain ⟨n, hn, hp⟩ := (h.and (hs p)).exists
    exact ⟨_, hn, hp.sub_symm⟩

end Vars.Rest

namespace Vars.Joint

variable {P R : Type} [Reps P R] {x y : P → Vars} {U : Set P}

theorem zero : Joint (fun _ => 0) U where
  m _ _ := .const 0
  f _ _ := .const 0
  u _ _ := .const 0
  nu := .const 0
  b := .const 0
  geo := .const 0
  harm _ := .const 0

theorem add (h : Joint x U) (g : Joint y U) : Joint (fun t => x t + y t) U where
  m i j := (h.m i j).add (g.m i j)
  f i j := (h.f i j).add (g.f i j)
  u i j := (h.u i j).add (g.u i j)
  nu := h.nu.add g.nu
  b := h.b.add g.b
  geo := h.geo.add g.geo
  harm j := (h.harm j).add (g.harm j)

theorem neg (h : Joint x U) : Joint (fun t => -x t) U where
  m i j := (h.m i j).neg
  f i j := (h.f i j).neg
  u i j := (h.u i j).neg
  nu := h.nu.neg
  b := h.b.neg
  geo := h.geo.neg
  harm j := (h.harm j).neg

theorem sub (h : Joint x U) (g : Joint y U) : Joint (fun t => x t - y t) U := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem smul {a : P → K} (h : Joint x U) (g : LiftsOn a U) :
    Joint (fun t => a t • x t) U where
  m i j := (g.comp (.fst .id) (fun _ ha => ha)).smul (h.m i j)
  f i j := (g.comp (.fst .id) (fun _ ha => ha)).smul (h.f i j)
  u i j := (g.comp (.fst .id) (fun _ ha => ha)).smul (h.u i j)
  nu := g.smul h.nu
  b := g.smul h.b
  geo := g.smul h.geo
  harm j := (g.comp (.fst .id) (fun _ ha => ha.1)).smul (h.harm j)

theorem congr (h : Joint x U) (e : Set.EqOn x y U) : Joint y U where
  m i j := (h.m i j).congr (fun _ hx => by rw [←e hx])
  f i j := (h.f i j).congr (fun _ hx => by rw [←e hx])
  u i j := (h.u i j).congr (fun _ hx => by rw [←e hx])
  nu := h.nu.congr (fun _ hx => by rw [←e hx])
  b := h.b.congr (fun _ hx => by rw [←e hx])
  geo := h.geo.congr (fun _ hx => by rw [←e hx])
  harm j := (h.harm j).congr (fun _ hx => by rw [←e hx.1])

end Vars.Joint

namespace Venue

variable {v : Venue} {x : Vars}

theorem Fit.f_rest (h : v.Fit x) (g : x.Rest) : x.f = 0 := by
  funext i j ψ
  have he : x.f i j = fun _ => x.f i j 0 := funext (g.f i j)
  have hm := h.mean i j
  rw [he, integralZ_const] at hm
  rw [g.f i j ψ]
  simpa using hm

theorem Shape.m_rest (h : v.Shape x) (g : x.Rest) (i) : x.m i 1 = x.m i 0 := by
  funext ψ
  have he : x.m i 1 (ψ + K.pi) = x.m i 0 ψ := (h.m i).flip 0 ψ
  exact (g.m i 1 _).trans (((g.m i 1 _).symm).trans he)

end Venue

section
omit [Loom]

variable {p q e : ℝ}

namespace Chirps.Reg
variable {x y : Chirps}

theorem mono (h : Reg p x) (hp : p ≤ q) : Reg q x :=
  ⟨fun i => (h.ribbon i).mono hp, h.flip⟩

theorem zero : Reg p 0 :=
  ⟨fun _ => .zero, fun _ _ => rfl⟩

theorem add (h : Reg p x) (g : Reg p y) : Reg p (x + y) where
  ribbon i := (h.ribbon i).add (g.ribbon i)
  flip i ψ := congrArg₂ (·+·) (h.flip i ψ) (g.flip i ψ)

theorem smul (h : Reg p x) (a : K) : Reg p (a • x) where
  ribbon i := (Ribbon.const a).smul (h.ribbon i)
  flip i ψ := congrArg (a • ·) (h.flip i ψ)

theorem neg (h : Reg p x) : Reg p (-x) := by
  simpa only [neg_one_smul] using h.smul (-1)

theorem sub (h : Reg p x) (g : Reg p y) : Reg p (x - y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

end Chirps.Reg

namespace Sheets.Reg
variable {x y : Sheets} {s : K}

theorem mono (h : Reg p e s x) (hp : p ≤ q) : Reg q e s x :=
  ⟨fun i => (h.web i).mono hp (sub_le_sub hp le_rfl) (sub_le_sub hp le_rfl), h.flip⟩

theorem zero : Reg p e s 0 :=
  ⟨fun _ => .zero, fun _ _ _ => (smul_zero _).symm⟩

theorem add (h : Reg p e s x) (g : Reg p e s y) : Reg p e s (x + y) where
  web i := (h.web i).add (g.web i)
  flip i ψ z :=
    (congrArg₂ (·+·) (h.flip i ψ z) (g.flip i ψ z)).trans (smul_add ..).symm

theorem smul (h : Reg p e s x) (a : K) : Reg p e s (a • x) where
  web i := (h.web i).const_smul a
  flip i ψ z := (congrArg (a • ·) (h.flip i ψ z)).trans (smul_comm ..)

theorem neg (h : Reg p e s x) : Reg p e s (-x) := by
  simpa only [neg_one_smul] using h.smul (-1)

theorem sub (h : Reg p e s x) (g : Reg p e s y) : Reg p e s (x - y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

end Sheets.Reg
end

namespace Venue
variable {v : Venue} {q : ℝ} {x y : Vars}

theorem pw_mono (hp : v.p ≤ q) (w) : v.pw w ≤ (v.reset q).pw w := by
  unfold pw
  split
  · exact hp
  · exact max_le_max hp le_rfl

theorem pc_mono (hp : v.p ≤ q) (i) : v.pc i ≤ (v.reset q).pc i :=
  pw_mono hp _

namespace Shape

theorem mono (h : v.Shape x) (hp : v.p ≤ q) : (v.reset q).Shape x :=
  { h with
    m := fun i => (h.m i).mono (pc_mono hp i)
    f := fun i => (h.f i).mono (pc_mono hp i)
    u := fun i => (h.u i).mono (pc_mono hp i)
    harm := fun w => (h.harm w).mono (pw_mono hp w) }

theorem zero : v.Shape 0 where
  m _ := .zero
  f _ := .zero
  u _ := .zero
  off _ := ⟨rfl, rfl, rfl, rfl⟩
  geo _ := rfl
  shot h := (h rfl).elim
  harm _ := .zero
  lifts _ := .const 0

theorem add (h : v.Shape x) (g : v.Shape y) : v.Shape (x + y) where
  m i := (h.m i).add (g.m i)
  f i := (h.f i).add (g.f i)
  u i := (h.u i).add (g.u i)
  off hi := by simp [h.off hi, g.off hi]
  geo hi := by simp [h.geo hi, g.geo hi]
  shot {w} hw := by
    by_cases hx : x.harm w = 0
    · exact g.shot (by simpa [hx] using hw)
    · exact h.shot hx
  harm w := (h.harm w).add (g.harm w)
  lifts j := (h.lifts j).add (g.lifts j)

theorem smul (h : v.Shape x) (a : K) : v.Shape (a • x) where
  m i := (h.m i).smul a
  f i := (h.f i).smul a
  u i := (h.u i).smul a
  off hi := by simp [h.off hi]
  geo hi := by simp [h.geo hi]
  shot hw := h.shot (fun hx => hw (by simp [hx]))
  harm w := (h.harm w).smul a
  lifts j := (LiftsOn.const a).smul (h.lifts j)

theorem neg (h : v.Shape x) : v.Shape (-x) := by
  simpa only [neg_one_smul] using h.smul (-1)

theorem sub (h : v.Shape x) (g : v.Shape y) : v.Shape (x - y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

end Shape

namespace Fit

theorem mono (h : v.Fit x) (hp : v.p ≤ q) : (v.reset q).Fit x :=
  ⟨h.toShape.mono hp, h.mean⟩

theorem zero : v.Fit 0 :=
  ⟨.zero, fun _ _ => integralZ_zero _⟩

theorem add (h : v.Fit x) (g : v.Fit y) : v.Fit (x + y) where
  toShape := h.toShape.add g.toShape
  mean i j := (integralZ_add _ (x.f i j) (y.f i j)).trans (by rw [h.mean, g.mean, add_zero])

theorem smul (h : v.Fit x) (a : K) : v.Fit (a • x) where
  toShape := h.toShape.smul a
  mean i j := (integralZ_smul _ a (x.f i j)).trans (by rw [h.mean, smul_zero])

theorem neg (h : v.Fit x) : v.Fit (-x) := by
  simpa only [neg_one_smul] using h.smul (-1)

theorem sub (h : v.Fit x) (g : v.Fit y) : v.Fit (x - y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

end Fit
end Venue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
