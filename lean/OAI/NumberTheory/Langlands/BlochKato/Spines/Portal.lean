module

public import OAI.NumberTheory.Langlands.BlochKato.Spines.Contact
public import OAI.NumberTheory.Langlands.BlochKato.Spines.Halo

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylSize

/-!
# Aperture input and construction over one prime

`Portal` collects the parent-level arithmetic information accessing
a tangent at a prime. We use it to build the vertical beam and
open the prime.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spines

open ArithmeticIntersections.Packet _root_.MeasureTheory Set

variable {G ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [T2Space G] [SecondCountableTopology G]
variable {S T : Space} {p : Nat.Primes} {L : Surface G}
  {A : Slots G ι S} {B : Slots G κ T}
  {j : ι → κ} {e : S.NomEmb T} {k : κ}

/-- Active slot at epoch k on a parent. -/
def light (B : Slots G κ T) (k : κ) (P : Pack) (f : Profile G) : Cut T :=
  B.atPack P (.single k f)

/-- Paint a full period at a given mass parameter. -/
def stripe (G : Type) [TopologicalSpace G] [MeasurableSpace G] [CompactSpace G] [T2Space G]
    (p : Nat.Primes) (d : ℝ) : Profile G :=
  Panel.paint (p := p) (Mask.const (d / logPrime p))

/-- Radix cuts as a function of parent and mass. -/
abbrev Radial (S : Space) := Pack → ℝ → Cut S

/-- Aperture information on a glint at p, using parent slots only.
`β` is the ambient radix. `solid` at all primes; `union` and
`shift` only at good primes with the specified Frobenius. -/
structure Aperture (B : Slots G κ T) (k : κ) (L : Surface G) (p : Nat.Primes)
    (β : Radial T) {U : Space} (c : Glint T U) : Prop where
  solid (P : Pack) {d} : 0 ≤ d → d ≤ P.size →
    c.cut (light B k P (stripe G p d)) = c.cut (β P d)
  union : p ∈ L.good → ∀ (x y : Panel G p) W, ∃ P : Pack, W < P.size ∧
    c.cut (light B k P (Panel.paint (x ⊔ y))) =
      c.cut (light B k P (Panel.paint x)) ⊔ c.cut (light B k P (Panel.paint y))
  shift : p ∈ L.good → ∀ (x : Panel G p) (n : ℤ) W, ∃ P : Pack, W < P.size ∧
    c.cut (light B k P ((Panel.paint x).right (phaseStep p (L.phi p) ^ n))) =
      c.cut (light B k P (Panel.paint x))

structure Portal (A : Slots G ι S) (B : Slots G κ T) (j : ι → κ) (e : S.NomEmb T)
    (k : κ) (L : Surface G) (p : Nat.Primes) (β : Radial T) where
  target : Space
  slots : Slots G ι target
  inc : S.NomEmb target
  glint : Glint T target
  hinge : Hinge A B j e slots inc glint
  aperture : Aperture B k L p β glint


/-- Ambient radix lies in fresh on its prescribed domain. -/
def Fresh (e : S.NomEmb T) (β : Radial T) : Prop :=
  ∀ P d, 0 ≤ d → d ≤ P.size → β P d ∈ range (Cut.map e.toHom)

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [SecondCountableTopology G] in
lemma Panel.paint_pos (x : Panel G p) : paint (x ⊔ 0) = paint x := by
  ext z
  by_cases h : z ∈ phaseSet G p
  · let u : Phase G p := ⟨z,h⟩
    change paint (x ⊔ 0) u = paint x u
    rw [paint_apply le_sup_right,paint_coe]
    rfl
  · rw [paint_off _ h, paint_off _ h]

omit [T2Space G] [SecondCountableTopology G] in
lemma ext_wide [A.DivisorLaws] (h : A.Scene) {D E : A.Divisor}
    (w : ∀ W, ∃ P : Pack, W < P.size ∧ D P.chart = E P.chart) :
    D = E := by
  obtain ⟨P,hp,eq⟩ := w (max D.deg E.deg)
  have hw : max D.deg E.deg < (P.chart : Chart G ι).width := by simpa using hp
  exact le_antisymm ((h.divisor_le_iff (max_lt_iff.mp hw).2).mpr eq.le)
    ((h.divisor_le_iff (max_lt_iff.mp hw).1).mpr eq.ge)

namespace Portal

variable {β : Radial T} (g : Portal A B j e k L p β)

omit [SecondCountableTopology G] in
lemma scene : g.slots.Scene := g.hinge.tangent.target

variable [Uncountable ι] [Uncountable κ] [Zoom] [ZoomGeometry] [FaceTheory] [B.DivisorAlgebra]

/-- Painted beam values on full masks. -/
def flash (x : Panel G p) : g.slots.Divisor :=
  g.hinge.ray k (Panel.paint x)

lemma ray_parent (P : Pack) (f) :
    g.hinge.ray k f P.chart = g.glint.cut (light B k P f) := by
  rw [g.hinge.ray_eval, light, ← B.slot_chart]
  congr 2

lemma flash_pos (x) : g.flash (x ⊔ 0) = g.flash x := by rw [flash,Panel.paint_pos]; rfl

lemma flash_mono : Monotone g.flash := (g.hinge.ray_mono k).comp Panel.paint_mono

lemma flash_deg {x} (hx : 0 ≤ x) :
    (g.flash x).deg = ∫ t, x t ∂phaseMeasure G p := by
  rw [flash,Hinge.ray_deg,Panel.mass_paint hx]

variable [DivisorTheory]

lemma flash_add {x y} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    g.flash (x + y) = g.flash x + g.flash y := by
  rw [flash,Panel.paint_add hx hy,g.hinge.ray_add]
  rfl

lemma flash_sup (hp : p ∈ L.good) (x y) :
    g.flash (x ⊔ y) = g.flash x ⊔ g.flash y := by
  apply ext_wide g.scene
  intro W
  obtain ⟨P,hP,h⟩ := g.aperture.union hp x y W
  refine ⟨P,hP,?_⟩
  rw [Slots.Divisor.sup_apply _ _ g.scene]
  simpa only [flash, g.ray_parent]

lemma flash_inf (hp : p ∈ L.good) (x y) :
    g.flash (x ⊓ y) = g.flash x ⊓ g.flash y := by
  have := g.scene.divisorAlgebra
  suffices h : ∀ a b, 0 ≤ a → 0 ≤ b → g.flash (a ⊓ b) = g.flash a ⊓ g.flash b by
    have e : x ⊓ y ⊔ 0 = (x ⊔ 0) ⊓ (y ⊔ 0) := by
      ext t
      exact sup_inf_right (x t) (y t) 0
    rw [← g.flash_pos, e,h _ _ le_sup_right le_sup_right,flash_pos,flash_pos]
  intro a b ha hb
  apply add_left_cancel (a := g.flash a ⊔ g.flash b)
  rw [Slots.Divisor.sup_add_inf, ← g.flash_sup hp,
    ← g.flash_add (ha.trans le_sup_left) (le_inf ha hb),
    add_comm (a ⊔ b), inf_add_sup,g.flash_add ha hb]

lemma shift (hp : p ∈ L.good) (x : Panel G p) (n : ℤ) :
    g.hinge.ray k ((Panel.paint x).right (phaseStep p (L.phi p) ^ n)) =
      g.hinge.ray k (Panel.paint x) := by
  apply ext_wide g.scene
  intro W
  simpa only [g.ray_parent] using g.aperture.shift hp x n W

/-- The full prime beam and touch in the tangent. -/
def halo (hp : p ∈ L.good) : Halo p (L.phi p) g.slots where
  val := g.flash
  deg := g.flash_deg
  add := g.flash_add
  inf := g.flash_inf hp
  pos := g.flash_pos
  touch d := fun hs ht _ _ ha hb hz => g.hinge.ray_contact k d hs ht ha hb hz (g.shift hp _)

end Portal

lemma mask_constant {α : Type} {m : MeasurableSpace α} (hm : m = ⊥)
    (x : Mask m) : ∃ c, x = Mask.const c := by
  rcases isEmpty_or_nonempty α with h|h
  · exact ⟨0,by ext b; exact isEmptyElim b⟩
  obtain ⟨a⟩ := h
  let s := x ⁻¹' {x a}
  have hs : MeasurableSet[m] s := x.measurable (measurableSet_singleton _)
  have hs' : MeasurableSet[⊥] s := hm.le s hs
  rcases MeasurableSpace.measurableSet_bot_iff.mp hs' with e|e
  · exact False.elim (Set.notMem_empty a (e ▸ (show a ∈ s from rfl)))
  · exact ⟨x a,by ext b; exact (show b ∈ s from e.symm ▸ mem_univ b)⟩

lemma mask_total {α : Type} {m : MeasurableSpace α} (hm : m = ⊥)
    (x y : Mask m) : x ≤ y ∨ y ≤ x := by
  obtain ⟨c,rfl⟩ := mask_constant hm x
  obtain ⟨d,rfl⟩ := mask_constant hm y
  exact (le_total c d).imp (fun h => Mask.const.monotone h) (fun h => Mask.const.monotone h)

namespace Portal

variable {β : Radial T} (g : Portal A B j e k L p β)
variable [Uncountable ι] [Uncountable κ] [Zoom] [ZoomGeometry] [FaceTheory]
  [B.DivisorAlgebra] [DivisorTheory]

def beam (hp : p ∉ L.opened) : Beam p (L.m p) g.slots where
  val x := g.flash (Mask.push (L.m_le p) x)
  deg hx := g.flash_deg ((Mask.push _).nonneg hx)
  add hx hy := by rw [map_add]; exact g.flash_add ((Mask.push _).nonneg hx) ((Mask.push _).nonneg hy)
  pos _ := by rw [map_sup,map_zero,flash_pos]
  inf x y := by
    have := g.scene.divisorAlgebra
    by_cases hp' : p ∈ L.good
    · rw [map_inf,g.flash_inf hp']
    rcases mask_total (by simp [Surface.m,hp,hp']) x y with hx | hy
    · rw [inf_of_le_left hx, inf_of_le_left (g.flash_mono ((Mask.push _).monotone hx))]
    · rw [inf_of_le_right hy, inf_of_le_right (g.flash_mono ((Mask.push _).monotone hy))]

omit [DivisorTheory] in
lemma flash_solid (fresh : Fresh e β) (P : Pack) {d} (hd : 0 ≤ d) (hP : d ≤ P.size) :
    ∃ X : Cut S, X.map e.toHom = β P d ∧
      g.flash (Mask.const (d / logPrime p)) P.chart = X.map g.inc.toHom := by
  obtain ⟨X,hX⟩ := fresh P d hd hP
  refine ⟨X,hX,?_⟩
  rw [flash,g.ray_parent, ← stripe, g.aperture.solid _ hd hP, ← hX,g.hinge.extends_fresh]

variable [A.DivisorAlgebra]

lemma descend (fresh : Fresh e β) (cost : Lit A) (hp : p ∉ L.opened) :
    ∃ b : Beam p (L.m p) A, ∀ x,
      g.hinge.reflects.map (b.val x) = g.flash (Mask.push (L.m_le p) x) := by
  have := g.scene.divisorAlgebra
  let h := g.hinge.reflects
  have sol {a : ℝ} (ha : 0 ≤ a) : g.flash (Mask.const a) ∈ range h.map := by
    apply h.descend_parent
    intro ε W he
    obtain ⟨P,_,lt,_⟩ := wide_pair (max W (a * logPrime p))
    obtain ⟨hw,hd⟩ := max_lt_iff.mp lt
    obtain ⟨X,_,hX⟩ := g.flash_solid fresh P (mul_nonneg ha (logPrime_pos p).le) hd.le
    rw [mul_div_cancel_right₀ a (logPrime_pos p).ne'] at hX
    exact ⟨P,hw,X, by rw [hX,dist_self]; exact he⟩
  by_cases hp' : p ∈ L.good
  · apply h.beam_down_patch (g.beam hp)
    intro t ht a ha
    rcases (show MeasurableSet[MeasurableSpace.comap (phaseFrob (L.phi p)) inferInstance] t by
      rw [Surface.m, ite_eq_right hp, ite_eq_left hp'] at ht
      exact ht) with ⟨r,hr,rfl⟩
    have u := h.recover cost (Cut.map_bot _) (fun _ _ => Cut.map_inf ..)
      g.hinge.tangent.transfer.tri (g.halo hp') ha (sol ha.le) hr
    rw [Halo.patch,dite_eq_left (L.m_le p _ ht)] at u
    exact u
  · apply h.beam_down (g.beam hp)
    intro x
    obtain ⟨c,rfl⟩ := mask_constant (by simp [Surface.m,hp,hp']) x
    change g.flash (Mask.const c) ∈ _
    rw [← g.flash_pos, ← map_zero Mask.const, ← map_sup]
    exact sol le_sup_right

lemma opens (hp : p ∈ L.good) (F : Fan L A)
    (hF : ∀ x, g.hinge.reflects.map ((F.atPrime p).val x) =
      g.flash (Mask.push (L.m_le p) x)) :
    Nonempty (F.spines.Opening p) := by
  have := g.scene.divisorAlgebra
  let h := g.hinge.reflects
  let b := (g.halo hp).toBeam.restrict ((L.corner p).m_le p)
  obtain ⟨C,push,patch⟩ := h.opens_corner F b (fun x => (hF x).symm)
  refine ⟨⟨_,_,_,g.hinge.tangent.preserves.symm,g.scene,C,fun x P => ?_,?_⟩⟩
  · rw [push,h.eval]
  have eq {s} (hs : MeasurableSet s) (a) :
      C.axis (L.patch (p := p) hs a) = (g.halo hp).val (Mask.patch hs a) := by
    have hs' : MeasurableSet[(L.corner p).m p] s := by rwa [L.corner_m]
    exact patch (Mask.patch hs' a)
  intro P f _ s t hs ht a d ha hd w
  obtain ⟨n,hn⟩ := zone_of_strict w
  apply le_trans _ (Cut.le_span _ n)
  · unfold cyl Square.Post.cyl
    rw [eq,eq,inf_comm]
    simp only [Bool.not_true, Bool.not_false]
    rw [← Ivl.rect_eq (Slots.Divisor.has ..) (Slots.Divisor.has ..) (g.slots.bare_obj _)]
    · exact (g.halo hp).touch P.ne.symm hs ht ha hd hn
    · exact ⟨_,_,.singleton _,.singleton _, g.scene.mobile.supports_obj _,
        g.scene.mobile.supports_obj _, by simpa using P.ne⟩
  · exact ⟨(g.slots.box P.v P.h).hi, by rintro _ ⟨i,rfl⟩; exact (g.slots.has_tri ..).2⟩

include g in
lemma result (fresh : Fresh e β) (cost : Lit A) (hp : p ∉ L.opened) :
    ∃ b : Beam p (L.m p) A,
      (∀ P : Pack, ∀ d, 0 ≤ d → d ≤ P.size →
        (b.val (Mask.const (d / logPrime p)) P.chart).map e.toHom = β P d) ∧
      (p ∈ L.good → ∀ F : Fan L A, F.atPrime p = b → Nonempty (F.spines.Opening p)) := by
  obtain ⟨b,hb⟩ := g.descend fresh cost hp
  refine ⟨b,fun P d hd hP => ?_,fun hp' F e => g.opens hp' F (by rw [e]; exact hb)⟩
  obtain ⟨X,hX,hp⟩ := g.flash_solid fresh P hd hP
  rw [← hX]
  congr 1
  apply g.inc.cut_isometry.injective
  rw [← g.hinge.reflects.eval,hb]
  exact hp

end Portal

end OAI.NumberTheory.Langlands.BlochKato.Spines
