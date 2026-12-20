module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Window
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Lift

/-! # Coupled cut window -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage
open OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07.Coupled.Valid

variable [RFClosed] [AmbientAPI]
variable {S : ArithSys} {E G : Geo} {cv ch : Color}
variable {κ η : Type} [Finite κ] [Finite η] {Y Z J : Scope}
variable {C : Coupled S E G cv ch κ η Y Z J} (h : C.Valid)
variable {a b : κ → ℚ} {c d : η → ℚ}

def window : Window C.F ((κ → ℚ) × (η → ℚ)) where
  fit x := C.Fit x.1 x.2
  coord x := C.join x.1 x.2
  wt x := C.wt x.1 x.2
  obj x := (C.board x.1 x.2).obj
  map x := C.splitMap x.1 x.2
  Q P := P.Good (S.goodEnv G).place
  gen := S.A.genPoint_good _
  div := h.allDiv
  inj hx hy e :=
    le_antisymm ((h.join_le_iff hx hy).mp e.le) ((h.join_le_iff hy hx).mp e.ge)
  up {_ f} hx le := ⟨(_, _), h.fit_diag (fun i => (h.join_pos hx i).trans_le (le i)),
    h.join_vert_horiz f⟩
  diag _ := h.wt_eq_diagW
  good := h.good
  bij := h.splitMap_bijective

theorem unstep_y (ha : C.Fit a c) (hb : C.Fit b d) {y : Y}
    (s : AxisStep (h.yin y) (h.window.coord (a,c)) (h.window.coord (b,d))) :
    AxisStep (C.view.e y) a b ∧ c = d := by
  change AxisStep _ (C.join _ _) (C.join _ _) at s
  simpa only [h.vert_join ha, h.vert_join hb, h.horiz_join] using h.step_y s

theorem unstep_z (ha : C.Fit a c) (hb : C.Fit b d) {j : η}
    (s : AxisStep (h.jin j) (h.window.coord (a,c)) (h.window.coord (b,d))) :
    AxisStep j c d ∧ a = b := by
  change AxisStep _ (C.join _ _) (C.join _ _) at s
  simpa only [h.vert_join ha, h.vert_join hb, h.horiz_join] using h.step_z s

theorem above_le (ha : C.Fit a c) (hb : h.window.Above (a,c) (b,d)) :
    a ≤ b ∧ c ≤ d :=
  (h.join_le_iff ha hb.fit).mp hb.le

variable {p : (κ → ℚ) → (η → ℚ) → Prop}
variable {R : (κ → ℚ) → (η → ℚ) → ℝ}

theorem affine (ha : C.AffineOn (fun b d => h.window.Above (a,c) (b,d)) R) :
    h.window.Affine (a,c) (fun x => R x.1 x.2) := by
  rintro ⟨a₁,c₁⟩ h₁ i
  obtain ⟨y,rfl⟩ | ⟨j,rfl⟩ := h.axes i
  · obtain ⟨u,v,k⟩ := ha.vert h₁ y
    refine ⟨u,v,?_⟩
    rintro ⟨a₂,c₂⟩ h₂ s
    obtain ⟨t,rfl⟩ := h.unstep_y h₁.fit h₂.fit s
    change R a₂ c₁ = (C.join a₂ c₁ (h.yin y) : ℝ) * u + v
    rw [k a₂ h₂ t, h.join_yin]
  · obtain ⟨u,v,k⟩ := ha.horiz h₁ j
    refine ⟨u,v,?_⟩
    rintro ⟨a₂,c₂⟩ h₂ s
    obtain ⟨t,rfl⟩ := h.unstep_z h₁.fit h₂.fit s
    change R a₁ c₂ = (C.join a₁ c₂ (h.jin j) : ℝ) * u + v
    rw [k c₂ h₂ t, h.join_jin]

theorem affine_tail (hp : C.IsTail p) (hm : p a c) (ha : C.AffineOn p R) :
    h.window.Affine (a,c) (fun x => R x.1 x.2) :=
  h.affine (ha.mono fun _ _ hx =>
    (h.above_le (hp.fit hm) hx).elim (hp.upper hm hx.fit))

variable [LexRedAPI]

set_option backward.isDefEq.respectTransparency false in
theorem reads_ofBoard (U : ∀ a c, (C.board a c).obj.DCut)
    (hu : h.window.Liftable (fun x => U x.1 x.2)) :
    h.window.Reads (C.ofBoard U) (fun x => U x.1 x.2) := by
  have iff X : h.window.Reads X (fun x => U x.1 x.2) ↔ C.Reads X U := by
    rw [Window.reads_iff, Prod.forall]
    rfl
  exact (iff _).mpr (C.reads_ofBoard (hu.reads.imp (fun X => (iff X).mp)))

/-- Starting point for the coupled expression proof. -/
structure Seeds : Prop where
  slot (b : Box) : h.window.Liftable (fun x => (C.board x.1 x.2).slot b)
  v (i g) (d : ℝ) : h.window.Liftable (fun x => (C.board x.1 x.2).v (.axis i) g d)
  h' (j g) (d : ℝ) : h.window.Liftable (fun x => (C.board x.1 x.2).h j g d)

theorem liftLaw_of_lifts [LexLength] [LexJoin] (P : S.A.Point)
    (k : ∀ W, C.Reflects P W → h.window.Lifts P (fun x =>
      P.dbox (C.board x.1 x.2).vert (C.board x.1 x.2).horiz (W x.1) ⊤)) :
    h.LiftLaw P := by
  constructor
  · intro W hw
    obtain ⟨X,hx⟩ := k W hw
    exact ⟨X,fun {a c} hf => (hx (a,c) hf).symm⟩
  · intro p hp X hlen a c hf
    have hr := h.affine_tail hp hf hlen
    exact Window.Affine.good (X := X)
      (w := h.window) (x := (a,c)) hr
      (h.window.here (hp.fit hf)) (C.F.good_red P (h.good (hp.fit hf)))
  · intro p hp X Y h₁ h₂ hlen a c hf
    have hr := h.affine_tail hp hf hlen
    exact Window.Affine.sup (X := X) (Y := Y)
      (w := h.window) (x := (a,c)) hr
      (h.window.here (hp.fit hf)) (C.F.good_red P (h.good (hp.fit hf))) (h₁ hf) (h₂ hf)

end OAI.NumberTheory.BSD.C07.Coupled.Valid
