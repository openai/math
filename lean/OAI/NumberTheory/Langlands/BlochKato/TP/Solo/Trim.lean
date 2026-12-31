module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.CordRoll
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.BeaconSharpAPI

/-!
# Compress the crossing from second catalyst
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

open Function Studio Studio.Fabric Studio.Fabric.Op CX Scale Stream Arc

set_option autoImplicit false

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {I : Batch} {E : Point} {S : Finset (Place ℚ)} {p : Panel K}
variable {U P X : Hull E I K} {active : ℕ → Prop}

section

variable {J L : Type} [Fintype J] [Fintype L]

/-- Compressed crossing, same geometry. -/
private def trim (r : Crossing P.F X.F J S) (u : Cord X.F J L)
    (q : Cord P.F L J) : Crossing P.F X.F L S :=
  fun x k => ((r x k).comap (LinearMap.prodMap LinearMap.id (through u))).map
    (LinearMap.prodMap (through q) LinearMap.id)

private theorem trim_pass [PaletteAPI K] {vp : Roll P.F J} {vx : Roll X.F J}
    {vp' : Roll P.F L} {vx' : Roll X.F L}
    {r : Crossing P.F X.F J S} {u : Cord X.F J L} {q : Cord P.F L J}
    (ok : p.Use X.F)
    (su : Steady X u) (sq : Steady P q)
    (bp : vp'.Braid vp (Envoy S) q)
    (bx : vx.Braid vx' (Envoy S) u)
    (h : OpenPass S active vp P.spin {ζ | OpenSurf S active X.spin ζ}
      (OpenEdge S vx X.spin) r) :
    OpenPass S active vp' P.spin {ζ | OpenSurf S active X.spin ζ}
      (OpenEdge S vx' X.spin) (trim r u q) := by
  intro ζ hz
  obtain ⟨point,edge⟩ := h _ (su.openSurf hz)
  have mem (x k) (a : Wharf P.F J S x k) (b : Wharf P.F L S x k)
      (h : (a, incident (through u (ζ x)) k) ∈ r x k)
      (e : through q a = b) : (b, incident (ζ x) k) ∈ trim r u q x k := by
    rw [← through_incident] at h
    exact ⟨(a, incident (ζ x) k), h, Prod.ext e rfl⟩
  constructor
  · intro x hx
    obtain ⟨a,ha,inc⟩ := point x hx
    exact ⟨_, sq.dots ha, fun k hk => mem _ _ _ _ (inc k hk) (through_incident a k)⟩
  · intro x y a hx hy ne mail rent
    obtain ⟨w,near,far⟩ := edge x y a hx hy ne mail (su.openEdge ok bx ne rent)
    have trial : Trial p.P a := by
      obtain ⟨e,post,rfl⟩ := mail
      exact post.trial I p.P
    exact ⟨through q w, mem _ _ _ _ near (through_wMove bp trial ne w),
      mem _ _ _ _ far (through_up q (cellar_le S x y) w)⟩

end

variable {D ι L : Type} [Fintype D] [Fintype ι] [Fintype L] [DecidableEq D]

def SheerMast (p : Panel K) (S : Finset (Place ℚ)) (π : I.Blocks)
    (m : Dock U P X) (rp : Roll P.F (D × ι)) (rx : Roll X.F (D × ι))
    (u : Cord X.F (D × ι) L) (q : Cord P.F L (D × ι)) : Prop :=
  ∀ {x y s J d}, x ≠ y → Fanout p x y s J → Angle p x y 1 s d →
    Sheer (standard p S π m rp rx x y) (mr D u) (mr D q) J d 2

variable {π : I.Blocks} {m : Dock U P X}

theorem trimmed [PaletteAPI K]
    {gp : Gambit P.F (D × ι)} {gx : Gambit X.F (D × ι)}
    {vp : Roll P.F L} {vx : Roll X.F L} {y z : ℕ}
    {u : Cord X.F (D × ι) L} {q : Cord P.F L (D × ι)}
    {r : Crossing P.F X.F ((D × ι) × D) S}
    (sharp : CX.Sharp p S π m gp gx active y z r)
    (pass : OpenPass S active (gp.v.right D) P.spin {ζ | OpenSurf S active X.spin ζ}
      (OpenEdge S (gx.v.right D) X.spin) r)
    (ok : p.Use X.F) (hz : ¬active z)
    (su : Steady X u) (sq : Steady P q)
    (cu : Clear u S gx.t) (cq : Clear q S gp.t)
    (bp : vp.Braid gp.v (Envoy S) q)
    (bx : gx.v.Braid vx (Envoy S) u)
    (mast : SheerMast p S π m gp.r gx.r u q) :
    OpenTicket S (Trial p.P) active z (vp.right D) gp.t gx.t P.spin
      {ζ | OpenSurf S active X.spin ζ} (OpenEdge S (vx.right D) X.spin) := by
  refine ⟨_, ?_, trim_pass ok (su.mr D) (sq.mr D) (braid_right bp D) (braid_right bx D) pass⟩
  rintro x k star a v ⟨⟨a',v'⟩,mem,eq⟩ H trial d e _ _
  change (through (mr D q) a', v') = (a,v) at eq
  have ea := congrArg Prod.fst eq
  have ev := congrArg Prod.snd eq
  dsimp only at ea ev
  subst a v
  have ne : x ≠ z := by
    rintro rfl
    exact hz (by cases star <;> assumption)
  rw [← through_test (cq.mr D) trial ne]
  have link := sharp x k star a' (through (mr D u) v') mem H trial d e
  exact link.reflect _ _ (fun hxy _ _ fan angle => mast hxy fan angle)
    (through_test (cu.mr D) trial ne d e v')

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
