module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Folio
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Chorus
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Ghost
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rectangular.Screen

/-!
# Aria: the tuple relation at a rectangular cell

Here we work at a single rectangular twist, assumed sufficiently
wide, and study tuplewise agreement using the film block decomposition.
No scale control here. Used later in the production of voices
for winding.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

open Studio Pixel Scale
open Light

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [HasContact K]
variable {R : Rates K} {J : Type}

variable (K J) in
structure Aria where
  x : ℕ
  y : ℕ
  v : Place ℚ
  e : J → Echo K
  A : ℝ
  B : ℝ
  a : Pole K
  b : Pole K
  t : Paint K

namespace Aria

variable (c : Aria K J)

structure Wide (R : Rates K) (P : Packets K) (b : ℕ → ℝ) : Prop where
  xy : c.x ≠ c.y
  rt : rect c.t.1 = c.t
  A : 0 ≤ c.A
  B : 0 ≤ c.B
  a : c.a = coin K c.v c.A
  b' : c.b = coin K c.v c.B
  chamber (k) : (c.e k).Chamber R c.v
  hall (k) : MaxPlateau (c.e k).P c.v (4*c.A) (4*c.B)
  wx : 4*c.A ≤ (P.bed b).w c.t c.x
  wy : 4*c.B ≤ (P.bed b).w c.t c.y
  space (k) :
    let r := Film.slack (c.e k).toComb c.a c.b
    r < (P.bed b).w c.t c.x ∧ r < (P.bed b).w c.t c.y

abbrev chord := ∀ k, (c.e k).I

abbrev key (R : Rates K) := {m : c.chord // Live R c.v c.e m}

variable {P : Packets K} {E : Point}
variable (S : Signed P E)

abbrev f : Film K E S.A (ℕ →₀ Pole K) := S.bare.film c.x c.y
abbrev w := (c.f S).w c.t.1
abbrev block := (c.f S).block c.v c.a c.b c.t.1 c.e

/-- Live tuple match. -/
def Tune (x : S.A) (z : c.key R → ℤ) (y : S.A) : Prop :=
  y ∈ c.w S ∧ ∀ i, y - z i • x ∈ c.block S i.1

variable {c S}
variable {x y y' : S.A} {z z' : c.key R → ℤ}

theorem tune_one (h : x ∈ c.w S) : c.Tune (R := R) S x 1 x :=
  ⟨h,fun _ => by rw [Pi.one_apply,one_smul,sub_self]; exact zero_mem _⟩

theorem Tune.sub (h : c.Tune S x z y) (k : c.Tune S x z' y') :
    c.Tune S x (z-z') (y-y') := by
  refine ⟨sub_mem h.1 k.1,fun i => ?_⟩
  rw [Pi.sub_apply,sub_smul,sub_sub_sub_comm]
  exact sub_mem (h.2 i) (k.2 i)

theorem Tune.mul (h : c.Tune S x z y) (a : ℤ) :
    c.Tune S x (fun i => a * z i) (a • y) := by
  refine ⟨zsmul_mem h.1 _,fun i => ?_⟩
  rw [mul_smul, ← smul_sub]
  exact zsmul_mem (h.2 i) _

section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

theorem bare_ker (x y F d) :
    (S.bare.film x y).z F d = Folio.ker S x y F (rect d) := by
  change S.bare.J _ _ _ _ = _
  unfold Rectangular.J Signed.bare
  simp only [map_sub]
  rfl

theorem bare_joint (x y a b F d) :
    (S.bare.film x y).joint a b F d = Folio.joint S x y a b F (rect d) := by
  unfold Film.joint
  rw [bare_ker]
  change _ ⊔ S.W (rect (d - _)) ⊔ S.W (rect (d - _)) = _
  rw [map_sub,map_sub]; rfl

end

namespace Wide

open TimeGroup in
theorem max {b} (h : c.Wide R P b) (k) :
    MaxPlateau (c.e k).P c.v c.A c.B := by
  obtain ⟨v,d,t⟩ := h.hall k
  refine ⟨v,d,fun z hz => le_trans (max_le_max ?_ (div_le_div_of_nonneg_right ?_
    (scale_pos _).le)) (t z hz)⟩ <;> linarith only [h.A,h.B]

variable (h : c.Wide R P S.t.w) (ok : S.OK R.catalog.pulse) (api : GhostAPI R)
include h

theorem w : c.w S = S.W c.t :=
  congrArg _ h.rt

private theorem width :
    (S.bare.weight c.t.1).w = (P.bed S.t.w).w c.t := by
  suffices e : (S.bare.weight c.t.1).w = (P.bed S.t.w).w (rect c.t.1) by
    rw [h.rt] at e; exact e
  funext i
  rw [Bed.w_rect]
  rfl

private theorem bills :
    Pole.width c.a ≤ (c.f S).u c.t.1 ∧ Pole.width c.b ≤ (c.f S).v c.t.1 := by
  change _ ≤ (S.bare.weight c.t.1).w _ ∧ _ ≤ (S.bare.weight c.t.1).w _
  rw [h.width,h.a,h.b']
  simp [coin]
  constructor
  · exact le_trans (by linarith only [h.A]) h.wx
  exact le_trans (by linarith only [h.B]) h.wy

include ok api
variable [Finite J]

private theorem split : (c.f S).Split c.v c.a c.b c.e := by
  rw [h.a,h.b']
  exact (api (ok.bare.litPulse h.xy)).split h.A h.B h.chamber h.max

private theorem away : c.w S ≤ (c.f S).wAway c.v c.t.1 := by
  rw [← ((h.split ok api).pair h.bills.1 h.bills.2).1]
  exact le_sup_left

private theorem dead {m} (n : ¬ Live R c.v c.e m) :
    c.w S ≤ c.block S m := by
  apply (h.away ok api).trans
  unfold block
  rw [h.a,h.b']
  exact of_not_not (fun t => n ⟨_,_,_,_,_,_,_,_,_,_,ok.bare.litPulse h.xy,h.A,h.B,h.max,t⟩)

theorem tune (hx : x ∈ S.W c.t) (z : c.key R → ℤ) : ∃ y, c.Tune S x z y := by
  classical
  let a (m) := if h : Live R c.v c.e m then z ⟨m,h⟩ else 0
  rw [← h.w] at hx
  have k := h.split ok api
  obtain ⟨y,hy,g⟩ := k.epic c.t.1 (fun m => a m • x)
    (fun _ => h.away ok api (zsmul_mem hx _))
  rw [← (k.pair h.bills.1 h.bills.2).1] at hy
  obtain ⟨w,hw,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
  refine ⟨w,hw,?_⟩
  rintro ⟨m,l⟩
  have r := sub_mem (g m) (k.lower _ _ hb)
  rw [add_sub_right_comm,add_sub_cancel_right] at r
  simpa only [a,dite_eq_left l] using r

theorem shade (f : c.Tune (R := R) S x 0 y) :
    y ∈ S.W (c.t - mark c.x c.a) ⊔ S.W (c.t - mark c.y c.b) := by
  have k := h.split ok api
  have g := k.detect (h.away ok api f.1) (fun m => by
    by_cases l : Live R c.v c.e m
    · simpa using f.2 ⟨m,l⟩
    exact h.dead ok api l f.1)
  have t := Submodule.mem_inf.mpr ⟨f.1,g⟩
  unfold Aria.w at t
  rw [(k.pair h.bills.1 h.bills.2).2] at t
  change y ∈ S.W (rect _) ⊔ S.W (rect _) at t
  rw [map_sub,map_sub,h.rt] at t
  exact t

theorem incident (f : c.Tune S x z y) (k : J) (i)
    (eqz : ∀ m : c.key R, m.val k = i → z m = 0) :
    y ∈ Folio.joint S c.x c.y c.a c.b ((c.e k).F i) c.t := by
  rw [← h.rt, ← bare_joint]
  refine (h.split ok api).incident k i ?_ f.1 ?_
  · change _ < (S.bare.weight c.t.1).w _ ∧ _ < (S.bare.weight c.t.1).w _
    rw [h.width]
    exact h.space k
  intro m hm
  by_cases l : Live R c.v c.e m
  · simpa only [eqz ⟨m,l⟩ hm,zero_smul,sub_zero] using f.2 ⟨m,l⟩
  exact h.dead ok api l f.1

end Wide

end Aria
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
