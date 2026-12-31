module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Music.Bar
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Slabber

/-!
# Jump law on one stick
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

namespace Music
open Studio DuoLight
open Real (exp)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {E : Point} {p : ℕ} [Fact p.Prime]
  {F : Fabric E.R (Paint K)} {s : Scene p F}
  (m : Music s)
open _root_.NumberField
variable {e : Seam K} (he : s.zone e) (d : Paint K) {t : ℝ} (ht : 0 ≤ t)

set_option backward.isDefEq.respectTransparency.types false in
private lemma jump_diag {i : ℕ} {k : Set (Paint K)}
    (h : Focus F (tack K i) (⊤ : Spot p) k)
    {D : ℝ} (hD : 0 ≤ D) (g : F.Guard k (timer p (tack K i) D))
    (J : JumpData p) (U : Sector p) (good : ∀ x ∈ U, J.Good D x) :
    J.left (m.stroke h d) * sing (s.clock.lit i) (h.allSeen d) U.ind =
      sing (s.clock.lit i) (h.allSeen d) (Light.teich J.value) *
        (J.right (m.stroke h d) * sing (s.clock.lit i) (h.allSeen d) U.ind) := by
  let l := s.clock.lit i
  have eq z : opSec k d (l.operator h.allSeen z) = sing l (h.allSeen d) z := by
    simp only [opSec,RingHom.comp_apply,Fabric.Op.diagRing_apply,Lit.operator_diag]
    rfl
  have lift := congrArg (opSec k d) (((m.jump i).guard hD g good).read (m.bright i i))
  simp only [map_mul,J.map_left,J.map_right] at lift
  erw [eq,eq] at lift
  exact lift

/-- On a single guarded axis with corresponding beam, all
simultaneously probed tilt values give raised test values.
Jump along the frequency walk separately on each thin phase sector. -/
theorem raise {i : ℕ}
    (h : Focus F (tack K i) (⊤ : Spot p) (s.window e t))
    {D : ℝ} (hD : 0 ≤ D) (g : F.Guard (s.window e t) (timer p (tack K i) D))
    {T : Tile} {j k : ℕ} (hk : 0 < k) (short : D ≤ T.w)
    (hw : 4 * T.w * p ≤ (p:ℝ)^j)
    (room : T.w + k * (2 * (p:ℝ)^j) ≤ aperture T.x)
    (f : Light p →+* DuoLight p)
    (beam : ∀ z, s.run he d ht (f z) = sing (s.clock.lit i) (h.allSeen d) z)
    (X : TiltO p →+* DuoLight p)
    (hX : ∀ r, X r = f (Light.teich r))
    {mask : DuoLight p} (id : mask*mask = mask)
    (U : Sector p) (sub : f U.ind * mask = mask)
    {I : Type} (c : I → TiltO p) (z : I → Intpt)
    (close : ∀ r x, x ∈ U → dist (c r).val.sharp (x.face.eval (z r)) ≤ (p:ℝ)⁻¹) :
    (m.stick he d ht T h).Raises mask z (fun r => X (c r) ^ p^j) k := by
  refine raises_via_slabs _ hk hw room f U id sub _ _ ?_
  intro V hV a b low _ phase r l w l' w' fits fits' start finish narrow
  let J : JumpData p := ⟨T.x,j,l,w,l',w',T.w,c r,z r,fits,fits'⟩
  have good x (hx : x ∈ V) : J.Good D x := by
    have beat : Local.beat J.j x ∈ Set.Icc a b := by
      change Local.beat j x ∈ _
      rw [Local.beat,zpow_natCast]; exact phase x hx
    refine ⟨start.trans_le (add_le_add le_rfl beat.1),
      lt_of_le_of_lt (add_le_add le_rfl beat.2) finish, ?_, ?_, ?_⟩
    · change w' < _
      linarith only [beat.1,low,short,narrow,T.pos]
    · change T.w < _
      linarith only [beat.1,low,short,T.pos]
    · rw [← dist_eq_norm, dist_comm]; exact close r x (hV hx)
  have val : X (c r)^p^j = f (Light.teich J.value) := by
    have v : J.value = c r ^ p^j := by
      change wind j (c r) = _
      rw [wind,zpow_natCast,← iterateFrobeniusEquiv_eq_pow,iterateFrobeniusEquiv_def]
    rw [← map_pow,hX,v]
  rw [beam,val,beam]
  have eq := m.jump_diag d h hD g J V good
  rw [JumpData.left,JumpData.right] at eq
  simp only [← mul_assoc] at eq
  exact eq

end Music
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
