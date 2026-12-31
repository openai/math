module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Inputs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Glass.Core

/-!
# Optical equivariance via gates

How to verify the optical part of the criterion for comparing pens with the geometric
cutoffs. For the tile speed the usual stave criterion suffices, together with nominal
metric matching. For wing speeds we ask for ruling-velocity agreement even beyond the
region with canvas: here what matters is where the light is bright. Also match bands relevant
at gates. These verifications then suffice to compare cutoffs on **all** directions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open DSL Stave
open scoped Matrix

variable [Zoom]

open Pen.Glass

/-- Index permutation for wings. -/
def wingPerm (flip : Bool) : Equiv.Perm Bool where
  toFun e := xor e flip
  invFun e := xor e flip
  left_inv := by intro; simp
  right_inv := by intro; simp

/-- Sign on velocity; negative for tile if flipping. -/
def indexSign (flip : Bool) : Ix → K
  | none => Wing.sign flip
  | some _ => 1

/-- If either gate is appreciable, the gates transform into each other;
so do the bands and velocities (velocity changes sign for tile if wings flip). -/
def BandMatch (i : Iso) (U : Set K4) (τ : K) (flip : Bool) (g g' : K4 → RM)
    (s t : Stave K) (b b' : K4 → K) : Prop :=
  ∀ x ∈ U, ∀ j : Ix,
    let x' := i.pos x
    let j' := j.map (wingPerm flip)
    1 / 8 ≤ Gate s j x ∨ 1 / 8 ≤ Gate t j' x' →
    Gate t j' x' = Gate s j x ∧ b' x' = b x ∧
      V τ g' t j' x' = indexSign flip j • (i.m *ᵥ V τ g s j x)

variable {i : Iso} {φ : Map} {U : Set K4} {Y : Set (K4 × K4)} {τ : K} {flip : Bool}
  {g g' : K4 → RM} {s t : Stave K} {b b' : K4 → K} {x : K4}

private theorem bright_of_ge {y : K} (hy : 1 / 8 ≤ y) : Bright y :=
  ⟨1 / 8, by norm_num, by simpa [map_ofNat] using hy⟩

theorem Iso.dot_m (i : Iso) (x y : K4) : (i.m *ᵥ x) ⬝ᵥ (i.m *ᵥ y) = x ⬝ᵥ y := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, i.orth,
    Matrix.one_mulVec]

theorem NomMatch.inv (h : NomMatch i U g g') (hx : x ∈ U) :
    (g' (i.pos x))⁻¹ = i.m * (g x)⁻¹ * i.mᵀ := by
  rw [h hx, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv i.orth,
    Matrix.inv_eq_left_inv i.orth', mul_assoc]

theorem NomMatch.velocity_tile (nom : NomMatch i U g g') (hx : x ∈ U)
    (freq : t.sail.freq (i.pos x) = (Wing.sign flip : K) • (i.m *ᵥ s.sail.freq x)) :
    V τ g' t none (i.pos x) = (Wing.sign flip : K) • (i.m *ᵥ V τ g s none x) := by
  simp only [V, velocity]
  rw [freq, nom.inv hx]
  simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  rw [mul_assoc, i.orth, mul_one, smul_comm τ]

private theorem find_pad {c : Chart K} (leg : c.Legal)
    (hp : 1 / 8 ≤ c.pad x) :
    ∃ a, c.pos a = x ∧ 1 / 8 ≤ c.light a := by
  have hp' : 0 < c.pad x := lt_of_lt_of_le (by norm_num) hp
  have := leg.sum_share hp'
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (this ▸ one_ne_zero)
  have h : 0 < c.share j x := lt_of_le_of_ne (leg.share j x).1 hj.symm
  exact ⟨_, leg.pos_back hp' h, by rwa [leg.light_back hp' h]⟩

theorem LightMatch.gate_velocity {e e'}
    (h : LightMatch i U (s.wing e).chart (t.wing e').chart)
    (leg : (s.wing e).chart.Legal) (leg' : (t.wing e').chart.Legal)
    (hx : x ∈ U)
    (hp : 1 / 8 ≤ Gate s (some e) x ∨ 1 / 8 ≤ Gate t (some e') (i.pos x)) :
    Gate t (some e') (i.pos x) = Gate s (some e) x ∧
    V τ g' t (some e') (i.pos x) = i.m *ᵥ V τ g s (some e) x := by
  obtain ⟨a, b, rfl, hl, hab⟩ :
      ∃ a b, (s.wing e).chart.pos a = x ∧ 1 / 8 ≤ (s.wing e).chart.light a ∧
        LightPair i (s.wing e).chart (t.wing e').chart a b := by
    rcases hp with hp | hp
    · obtain ⟨a, rfl, hl⟩ := find_pad leg hp
      obtain ⟨b, hab⟩ := h.left hx (bright_of_ge hl)
      exact ⟨a, b, rfl, hl, hab⟩
    · obtain ⟨b, hb, hl⟩ := find_pad leg' hp
      obtain ⟨a, hab⟩ := h.right (by simpa [hb]) (bright_of_ge hl)
      have ha := congrArg i.symm.pos (hab.pos.symm.trans hb)
      exact ⟨a, b, by simpa using ha, hab.light ▸ hl, hab⟩
  have hpos : 0 < (s.wing e).chart.light a := lt_of_lt_of_le (by norm_num) hl
  have hpos' : 0 < (t.wing e').chart.light b := hab.light.symm ▸ hpos
  rw [← hab.pos, V_pos leg hpos, V_pos leg' hpos', hab.vel, Matrix.mulVec_neg]
  exact ⟨by rw [Gate, Gate, leg.pad_at hpos, leg'.pad_at hpos', hab.light], rfl⟩

theorem BandMatch.of_light_sail
    (nom : NomMatch i U g g')
    (flag : ∀ x ∈ U, 1 / 8 ≤ s.sail.flag x ∨ 1 / 8 ≤ t.sail.flag (i.pos x) →
      t.sail.flag (i.pos x) = s.sail.flag x)
    (freq : ∀ x ∈ U, 1 / 8 ≤ s.sail.flag x →
      t.sail.freq (i.pos x) = (Wing.sign flip : K) • (i.m *ᵥ s.sail.freq x))
    (leg : ∀ e, (s.wing e).chart.Legal) (leg' : ∀ e, (t.wing e).chart.Legal)
    (light : ∀ e, LightMatch i U (s.wing e).chart (t.wing (xor e flip)).chart)
    (band : ∀ x ∈ U, ∀ j, 1 / 8 ≤ Gate s j x → b' (i.pos x) = b x) :
    BandMatch i U τ flip g g' s t b b' := by
  intro x hx j x' j' hp
  cases j with
  | none =>
    have he : Gate t j' x' = Gate s none x := flag x hx hp
    have hp' := hp.elim id (fun h => h.trans_eq he)
    exact ⟨he, band x hx _ hp', nom.velocity_tile hx (freq x hx hp')⟩
  | some e =>
    obtain ⟨he, hv⟩ := (light e).gate_velocity (τ := τ) (g := g) (g' := g') (leg _) (leg' _) hx hp
    refine ⟨he, band x hx _ (hp.elim id (fun h => h.trans_eq he)), ?_⟩
    rw [indexSign, one_smul]
    exact hv

/-- Construct a band match by comparing light on wings and bands
wherever a gate is appreciable. -/
theorem BandMatch.of_light {pitch ratio full}
    (nom : NomMatch i U g g') (stave : StaveMatch pitch ratio U i flip full s t)
    (leg : ∀ e, (s.wing e).chart.Legal) (leg' : ∀ e, (t.wing e).chart.Legal)
    (light : ∀ e, LightMatch i U (s.wing e).chart (t.wing (xor e flip)).chart)
    (band : ∀ x ∈ U, ∀ j, 1 / 8 ≤ Gate s j x → b' (i.pos x) = b x) :
    BandMatch i U τ flip g g' s t b b' := by
  exact BandMatch.of_light_sail nom (fun _ hx _ => stave.flag hx)
    (fun _ hx hp => stave.freq hx (bright_of_ge hp)) leg leg' light band

theorem BandMatch.compat (h : BandMatch i U τ flip g g' s t b b') (hx : x ∈ U) (p : K4) :
    Compat (wingPerm flip) (indexSign flip) τ g s b x p g' t b' (i.pos x) (i.m *ᵥ p) where
  norm := i.dot_m ..
  sign := by rintro (_ | e) <;> cases flip <;> simp [indexSign, Wing.sign]
  cell j := by
    let j' := j.map (wingPerm flip)
    by_cases hp : 1 / 8 ≤ Gate s j x ∨ 1 / 8 ≤ Gate t j' (i.pos x)
    · obtain ⟨hg, hb, hv⟩ := h x hx j hp
      refine .inr ⟨hg, hb, ?_⟩
      rw [speed, speed, hv, dotProduct_smul, Iso.dot_m, smul_eq_mul]
    · push Not at hp
      exact .inl ⟨hp.1.le, hp.2.le⟩

/-- Comparing the geometric glass recipe. -/
class GlassTheory : Prop where
  glass : ∀ [Zoom] {φ : Map} {U : Set K4} {Y : Set (K4 × K4)} {τ : K} {flip : Bool}
    {g g' : K4 → RM} {s t : Stave K} {b b' : K4 → K},
    BandMatch φ.iso U τ flip g g' s t b b' → Set.MapsTo Prod.fst Y U →
      GlassMatch φ Y 1 flip (make τ g s b) (make τ g' t b')

namespace BandMatch
export GlassTheory (glass)
end BandMatch

omit [Zoom] in
theorem provideGlass [Pen.Glass.Theory] : GlassTheory where
  glass := by
    intro _ φ U Y τ flip g g' s t b b' h hy
    constructor
    · intro z hz
      rw [Map.lift, one_smul]
      exact (Pen.Glass.Theory.rotate (h.compat (hy hz) z.2) (some false)).1
    · intro z hz
      rw [Map.lift, one_smul]
      exact (Pen.Glass.Theory.rotate (h.compat (hy hz) z.2) none).1
    · intro e z hz
      rw [Map.lift, one_smul, one_mul]
      exact (Pen.Glass.Theory.rotate (h.compat (hy hz) z.2) (some e)).2.trans (one_mul _)
    · intro z hz
      rw [Map.lift, one_smul, one_mul]
      exact (Pen.Glass.Theory.rotate (h.compat (hy hz) z.2) none).2

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Rotate.provideGlass

/-- The dilation case can start just with legality of the device
to be compared with itself. -/
theorem GlassMatch.dilate {r : Gear} {f : Pen.Glass K} {c : K}
    (h : Test r τ g s f) (hc : 0 < c)
    (hy : ∀ z ∈ Y, Low r.b z.2 ∧ Low r.b (c • z.2)) :
    GlassMatch .ident Y c false f f := by
  constructor <;>
    simp only [Map.lift, Map.iso_ident, Iso.pos_ident, Iso.m_ident, Matrix.one_mulVec,
      Bool.xor_false, Wing.sign, one_mul]
  · exact fun {z} hz => (h.conic (some false) z.1 z.2 _ hc (hy z hz).1 (hy z hz).2).1
  · exact fun {z} hz => (h.conic none z.1 z.2 _ hc (hy z hz).1 (hy z hz).2).1
  · exact fun e {z} hz => (h.conic (some e) z.1 z.2 _ hc (hy z hz).1 (hy z hz).2).2
  · exact fun {z} hz => (h.conic none z.1 z.2 _ hc (hy z hz).1 (hy z hz).2).2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate
