module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Whistle
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Hull.Burst

/-!
# A hook from a ratchet
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Function Studio Scale Studio.Fabric Studio.Fabric.Op

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [HasContact K]
variable {I : Batch} {E : Point}


variable {U P X : Hull E I K} {D ι : Type} [Fintype D] [Fintype ι]
variable {p : Panel K} {S : Finset (Place ℚ)} {π : I.Blocks}
variable {m : Dock U P X} {mp : Roll P.F (D × ι)} {mx : Roll X.F (D × ι)}
variable {w : Wind ι} {x y : ℕ} {G H : HS I K} {d e : HD I K}

variable {r s b : HD I K}

local notation "g" => (seam x y G : HD I K)
local notation "h" => (seam y x H : HD I K)
local notation "dM" M:arg => Rotor.dCount (Roll.move M y x H s)
local notation "gM" M:arg => Rotor.gCount (Roll.move M x y G r)

namespace Rim

variable (c : Rim p S π x y G H r s b {seam x y G, seam y x H})

theorem echo (X : Hull E I K) (M : Roll X.F (D × ι)) (l k) :
    X.echo (dM M) (gM M) l k = c.chirp X M l k := by
  rw [chirp,Roll.chirp,Hull.echo,mcomp_apply,Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro a _
  rw [mcomp_apply]
  rfl

include c

theorem hook (sing : Singing p S m mp mx w)
    (hd : Laid π.ν d) (he : Laid π.ν e) (paid : d+s+b ≤ e) (de : d+s ≤ e) (i : ℤ) :
    Rack.Hook m p.Use (gM mp) (gM mx) (dM mp) (dM mx) ∅ π de i := by
  have la : Laid π.ν g := c.laidG.seam ..
  refine ⟨la,fun F u => ⟨F.monic_empty c.safe.left,u.monic c.safe⟩,?_⟩
  intro j k
  rw [c.echo, c.echo]
  apply c.linkν sing ((hd.sub c.laidR).add la) (he.add la)
  calc
    _ = d+s+b+g := by abel
    _ ≤ _ := add_le_add_left paid _

end Rim

namespace Hull

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

variable {a : HD I K}

omit [Fintype ι] in
theorem clear_empty (f : Matrix ι D (X.F.Op X.F {a} r)) {i}
    (ok : X.Loud f ∅ d i) :
    X.Clear f (Set.empty_subset _) (le_refl (d+r)) i := by
  have le : ∀ (t : Set (HD I K)) (sub : {a} ⊆ t), t = {a} →
      X.Clear (mcut f sub) (Set.empty_subset _) (le_refl (d+r)) i →
      X.Clear f (Set.empty_subset _) (le_refl (d+r)) i := by
    rintro _ sub rfl
    rw [mcut, mrestrict_refl]
    exact id
  exact le _ (layer a ∅) (by simp) ok

omit [Fintype ι] in
theorem clear_pay (f : Matrix ι D (X.F.Op X.F {a} s)) {i} (sr : s ≤ r)
    (ok : X.Loud (mpay f sr) ∅ d i) :
    X.Clear f (Set.empty_subset _) (add_le_add_right sr d) i := by
  intro v hv e
  refine clear_empty _ ok v hv ?_
  rw [ping, mh_mpay]
  exact e

theorem clear_glide [DecidableEq D] [DecidableEq ι]
    (gl : mx.Glides (Envoy S))
    (rs : Envoy S y x H s) (rr : Envoy S y x H r) (sr : s ≤ r) {i}
    (ok : X.Loud (Rotor.dCount (mx.move y x H r)) ∅ d i) :
    X.Clear (dM mx) (Set.empty_subset _) (add_le_add_right sr d) i := by
  have eq := gl.smaller rs rr le_rfl (.refl _ _) sr le_rfl
  rw [Roll.moveAt_refl, mpay_refl] at eq
  rw [← eq] at ok
  exact clear_pay _ sr ok

end Hull
end OAI.NumberTheory.Langlands.BlochKato.TP.CX
