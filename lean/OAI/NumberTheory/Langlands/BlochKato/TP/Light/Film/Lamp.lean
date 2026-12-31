module

import OAI.NumberTheory.Langlands.PlacesRational
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Film.LightUp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Mark
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Peb
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Beam

/-!
# Light: valid beam adapter

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light

namespace Film

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
  {D : Type} [AddCommGroup D] {p : Film K E A D}
  {d : D} {a b : Pole K} {F G : Profile K} {r : ℝ}


def beam (p : Film K E A D) (R : Rates K) :
    Beam (Pole K) (Profile K) D (Submodule E.R A) where
  x := p.x
  y := p.y
  mass := Pole.width.toAddMonoidHom
  u := p.u
  v := p.v
  f := p.f
  μ := Profile.mass
  ν := Profile.moment
  energy := R.energy
  Good := Gentle
  Rated := R.Rated
  w := p.w
  z := p.z
  Small := Peb
  len := spanLen

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma Wide.high (w : p.Wide r d) (h : R.Rated F r) : (p.beam R).High F d := by
  refine ⟨r,h,?_⟩
  rw [max_eq_right h.nonneg]
  exact w


section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

/-- Coin of any positive width disjoint from a given pole. -/
lemma fresh_coin (ha : 0 ≤ a) {r : ℝ} (hr : 0 ≤ r) : ∃ b,
    a ⊓ b = 0 ∧ Pole.width b = r := by
  obtain ⟨v,hv⟩ := a.1.finite.exists
  refine ⟨coin K v r, Prod.ext ?_ ?_, by simp [coin]⟩
  · change a.1 ⊓ (r • Pin.base v) = 0
    ext x
    simp
    by_cases h : x.rational = v
    · simp [h,hv x h,hr]
    · simp [h]
      exact ha.1 x
  · exact inf_eq_right.mpr ha.2

private lemma pos_single (ha : 0 ≤ a) (i : Bool) : (0 : Bool → Pole K) ≤ Pi.single i a := by
  intro j
  by_cases h : j = i <;> simp [h,ha]

private lemma inf_single (h : a ⊓ b = 0) (i : Bool) :
    (Pi.single i a ⊓ Pi.single i b : Bool → Pole K) = 0 := by
  funext j
  by_cases t : j = i <;> simp [t,h]

end

namespace Lit
variable (l : p.Lit R)
include l

lemma z_anti (f : Gentle F) (g : Gentle G) (h : F ≤ G) (d) : p.z G d ≤ p.z F d := by
  rw [l.read f]
  obtain ⟨x,y⟩ := (l.read g d _).mp le_rfl
  exact ⟨x, fun a b t => y a b (t.mono h)⟩


lemma small_z (g : Gentle F) (d) : Peb (p.z F d) := by
  have := l.clear
  let I := {i : Pole K × Pole K // Reads F i.1 i.2}
  let N (i : I) := p.w (d - p.x i.val.1) ⊔ p.w (d - p.y i.val.2)
  have e : p.z F d = p.w d ⊓ ⨅ i, N i := by
    refine eq_of_forall_le_iff fun U => ?_
    rw [l.read g, le_inf_iff, le_iInf_iff]
    exact and_congr_right fun _ => ⟨fun h i => h _ _ i.property,
      fun h a b t => h ⟨(a,b),t⟩⟩
  rw [e]
  exact (l.small d).inf_iInf fun _ => (l.small _).sup (l.small _)


lemma u_x (d a) : p.u (d - p.x a) = p.u d - Pole.width a := by
  simpa using l.u_cut d (Pi.single false a)

lemma v_x (d a) : p.v (d - p.x a) = p.v d := by
  simpa using l.v_cut d (Pi.single false a)

lemma f_x (d a) : p.f (d - p.x a) = p.f d := by
  simpa using l.f_cut d (Pi.single false a)

lemma shrink_x (ha : 0 ≤ a) (d) : p.w (d - p.x a) ≤ p.w d := by
  simpa using l.shrink (pos_single ha false) d

lemma meet_x (h : a ⊓ b = 0) (d) :
    p.w (d - p.x a) ⊓ p.w (d - p.x b) = p.w (d - p.x a - p.x b) := by
  simpa using l.meet (inf_single h false) d

lemma pull_x (g : Gentle F) (ha : 0 ≤ a) (d) :
    p.w (d - p.x a) ⊓ p.z F d = p.z F (d - p.x a) := by
  simpa using l.pull g (pos_single ha false) d

lemma v_y (d a) : p.v (d - p.y a) = p.v d - Pole.width a := by
  simpa using l.v_cut d (Pi.single true a)

lemma u_y (d a) : p.u (d - p.y a) = p.u d := by
  simpa using l.u_cut d (Pi.single true a)

lemma f_y (d a) : p.f (d - p.y a) = p.f d := by
  simpa using l.f_cut d (Pi.single true a)

lemma shrink_y (ha : 0 ≤ a) (d) : p.w (d - p.y a) ≤ p.w d := by
  simpa using l.shrink (pos_single ha true) d

lemma meet_y (h : a ⊓ b = 0) (d) :
    p.w (d - p.y a) ⊓ p.w (d - p.y b) = p.w (d - p.y a - p.y b) := by
  simpa using l.meet (inf_single h true) d

lemma pull_y (g : Gentle F) (ha : 0 ≤ a) (d) :
    p.w (d - p.y a) ⊓ p.z F d = p.z F (d - p.y a) := by
  simpa using l.pull g (pos_single ha true) d

lemma meet_xy (ha : 0 ≤ a) (hb : 0 ≤ b) (d) :
    p.w (d - p.x a) ⊓ p.w (d - p.y b) = p.w (d - p.x a - p.y b) := by
  have h : (Pi.single false a ⊓ Pi.single true b : Bool → Pole K) = 0 := by
    funext i
    cases i <;> simp [ha,hb]
  simpa using l.meet h d

theorem valid : (p.beam R).Valid := by
  have := l.clear
  exact {
    toSide := ⟨l.u_x,l.v_x,l.f_x,l.shrink_x,l.meet_x,fun g _ h => l.pull_x g h⟩
    right := ⟨l.v_y,l.u_y,l.f_y,l.shrink_y,l.meet_y,fun g _ h => l.pull_y g h⟩
    mass_nonneg := Pole.width_nonneg
    f_nonneg := l.f_nonneg
    fresh h _ hr := fresh_coin h hr
    rated g := Gentle.exists_rated R g
    small_bot := Peb.bot
    small_sup := Peb.sup
    small_inf := Peb.inf
    len_bot := spanLen_bot
    len_strict := Peb.strict
    valuation := Peb.val
    small_w := l.small
    small_z := l.small_z
    meet_xy := l.meet_xy
    len_w := l.length
    len_z _ t := by
      obtain ⟨_,r,h,k⟩ := t
      exact l.high r ((le_max_right ..).trans_lt h) ((le_max_right ..).trans_lt k)
  }

end Lit
end Film
end OAI.NumberTheory.Langlands.BlochKato.TP.Light
