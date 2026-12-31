module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Rail
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Codex
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Carillon
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Mesh.Waltz
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Codex.Study.Illuminate

/-!
# Composition of arithmetic, geometric and cohomological parts
-/


set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open Studio Function Finset

variable {ℓ : ℕ}

theorem Steps.killed {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
    (S : Steps E X) (h : Killed ℓ X) : Killed ℓ S.space := by
  intro y
  obtain ⟨x,rfl⟩ := S.pot.surj y
  rw [←map_nsmul,show ℓ • x = 0 by exact Subtype.ext (h _),map_zero]

theorem Killed.spool {R D : Type} [Ring R] [PartialOrder D]
    {M : Coef} (h : Killed ℓ M) (S : Spools R D) : Killed ℓ (S.F M).A := by
  have z : ℓ • AddMonoidHom.id M = 0 := AddMonoidHom.ext h
  have t := S.map_nsmul ℓ (AddMonoidHom.id M)
  rw [z,S.map_zero,S.map_id] at t
  intro x
  exact congrArg (fun k => k.f x) t.symm

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K]
  {S : Stage K} {B : Album S.nominal}

namespace Codex
variable (r : Codex B)

omit [Stabilizers K] in
theorem killed (h : Killed ℓ r.P.M) : Killed ℓ r.F.Y :=
  r.F.steps.killed (Return.killed_obj r.P.T (h.spool S.spools))

theorem tors {X : Type} [AddCommGroup X] (h : Killed ℓ X) (n : ℕ) (p : n.Coprime ℓ) :
    Injective (fun x : X => n • x) := by
  obtain ⟨a,b,e⟩ := p.isCoprime
  have f (x : X) : x = a • n • x := by
    calc
      x = (1 : ℤ) • x := (one_smul _ _).symm
      _ = _ := by
        rw [←e, add_smul,mul_smul,mul_smul,natCast_zsmul,natCast_zsmul,h x,smul_zero,add_zero]
  exact fun x y g => (f x).trans ((congrArg (a • ·) g).trans (f y).symm)

end Codex

variable {T : Finset VPlace} {h : ℝ} {M : Coef} {a : Dye M} {v : VPlace}

structure Phrase (L : B.Library) (c : Scene T h) (g : a.Good T)
    (H : Hue a ℓ) (O : Octave K v) (J : Finset ℕ) : Prop where
  disk (hv : v ∉ T) (d : ℕ) : 4 ≤ d → d + 1 < #J → (Block (L.disk c g hv) J).Van d
  mer (d : ℕ) : 4 ≤ d → d + 1 < #J → (Block (L.laurent h g.toAction v) J).Van d
  ray (U : ProfileInk H) : O.Tick U.pulse → O.Trill U.κ →
    ∀ (f : L.Ray h g.toAction v J) (x : (Block (L.laurent h g.toAction v) J).H 3),
      ∃ w, packet.d w = 0 ∧ (Block (L.laurent h g.toAction v) J).cls 3 (f.eval 2 w) = x

variable [SysAPI] [NeZero ℓ]

theorem Codex.phrase (r : Codex B) (H : Hue r.P.a ℓ) (O : Octave K r.F.v)
    (sing : O.Sings H.χ) (oil : r.F.Oil)
    (big : 8 * r.P.h ≤ r.F.v.period)
    (N : ℕ) (many : 6 ≤ N)
    (i : r.F.I = Finset.range (N+2)) (z : r.F.z = N+1) :
    Phrase r.P.L r.P.scene r.P.good H O (Finset.range N) := by
  have room : r.F.Room O (Finset.range N) := {
    sub := by rw [i]; exact range_mono (by omega)
    new := by rw [z,mem_range]; omega
    spare := ⟨⟨N,by simp [i,z]⟩,mem_range.not.mpr (lt_irrefl _)⟩
    big := by
      unfold Oven.Axis; rw [Fintype.card_coe,card_erase_of_mem r.F.perm,i,card_range]
      omega
    tors := tors (r.killed H.killed) _ sing.1
  }
  obtain ⟨d⟩ := r.F.mesh room r.P.pos big
  let : r.F.Oiled := ⟨oil⟩
  obtain ⟨spin⟩ := d.spin sing
  let R : r.Study ℓ (Finset.range N) := {
    C := d.C
    d := d.dial
    row := room.toRow
    P := d.panel
    H := H
    paint := spin
  }
  have e := card_range N
  exact {
    disk hv _ _ _ := R.disk hv _ (by omega) (by omega)
    mer _ _ _ := R.laurent _ (by omega) (by omega)
    ray U f g := (d.timing f).elim fun j =>
      R.generates U (d.laned g (by omega)) j (by omega)
  }

variable (api : Point.Completion) {A : Affix S.F B} {L : B.Library}
  (p : S.Primed) (f : A.Illustrated) (w : S.nominal.Scale) (b : L.Book)
  (oil : ∀ r : Codex B, r.F.Oil)
include api p f w b oil

theorem phrase (c : Scene T h) (g : a.Good T) (H : Hue a ℓ)
    (O : Octave K v) (sing : O.Sings H.χ) (N : ℕ) (many : 6 ≤ N) :
    Phrase L c g H O (range N) := by
  let t := min h (v.period / 8)
  have ht : 0 < t := lt_min c.pos (by linarith [O.pos])
  have big : 8*t ≤ v.period := by
    linarith [show t ≤ v.period / 8 from min_le_right ..]
  let r := Codex.bind api p f w b c g v t ht (min_le_left ..) (range (N+2)) (N+1) (by simp)
  exact r.phrase H O sing (oil r) big N many rfl rfl

public theorem punctual (y : Rings K ℓ) : L.Punctual ℓ := by
  obtain ⟨s,q,hq,k⟩ := y
  refine ⟨s,q,hq,?_⟩
  intro T j h c M a g t
  obtain ⟨H,e,O,U,sing,tick,trill⟩ := k t
  have x := phrase api p f w b oil c g H O sing
  constructor
  · intro v hv d hd
    obtain ⟨V,u⟩ := e v (fun h => hv (j h))
    exact ⟨range (d+2), by rw [card_range]; omega,
      (phrase api p f w b oil c g H V u (d+2) (by omega)).disk hv _ hd (by rw [card_range]; omega)⟩
  · intro d hd
    exact ⟨range (d+2), by rw [card_range]; omega,
      (x (d+2) (by omega)).mer _ hd (by rw [card_range]; omega)⟩
  · exact ⟨range 6, by simp,(x 6 le_rfl).ray U tick trill⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
