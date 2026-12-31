module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBArmor
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.HaCure
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Setup
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalParamTurf
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
# Transfer of rank (Ha5)

`CombAPI` interfaces between chamber wave/allocator tests and vacuum
solvability. It also allows gauge correction on ordinary periodic
vacuum tangents.

* `Reed`: solvability in I on every unit twist.
* `Warp`: full rank on O on every unit twist, on actual variations
  through both chambers.
* `Weave`: the witnesses in ordinary (real periodic) terms.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Ha

open Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground Set
open scoped ENat Matrix SmoothBranching.FastInstances

local notation "U" => Ground (Ten ℝ)
local notation "S" => Slots ℝ

def Reed (i : Setup) (u : U) (P : ℝ) (k : ℕ∞) (m : ℕ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → ∀ f : Cx U, (∀ j : ℕ, ↑j ≤ k → TwField P z j f) →
    ∃ du : Cx U, TwField P z m du ∧ (∀ w, CanonI (du w)) ∧
      ∀ w t x, x ∈ ki → i.shrink.dF u (du w) t x = f w t x

def Warp (i e : Setup) (ξ : S) (r : ℝ) (u v : U) (P : ℝ) (m : ℕ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → ∀ y, e.ValidTwist P z⁻¹ y →
    ∃ (du dv : Cx U) (dξ : Cx S), TwField P z m du ∧ TwField P z⁻¹ m dv ∧
      e.ValidTwist P z⁻¹ dξ ∧
      ∀ w, CanonI (du w) ∧ CanonE r (dv w) ∧
        (∀ t x, x ∈ ki → i.shrink.dF u (du w) t x = 0) ∧
        Variation e ξ r u v (du w) (dv w) (dξ w) ∧
        e.readA (dv w) + dξ w = y w

section

variable {i e : Setup} {ξ : S} {r P : ℝ} {u v : U} {k k' : ℕ∞} {n m : ℕ}

theorem Reed.mono (h : Reed i u P k m) (hk : k ≤ k') (hn : n ≤ m) :
    Reed i u P k' n := by
  intro z hz f hf
  obtain ⟨du, hd, ht⟩ := h z hz f fun j hj => hf _ (hj.trans hk)
  exact ⟨du, hd.of_le hn, ht⟩

theorem Warp.mono (h : Warp i e ξ r u v P m) (hn : n ≤ m) :
    Warp i e ξ r u v P n := by
  intro z hz y hy
  obtain ⟨du, dv, η, hi, he, ht⟩ := h z hz y hy
  exact ⟨du, dv, η, hi.of_le hn, he.of_le hn, ht⟩

end

/-! ## Ordinary form -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Texture (P : ℝ) (m : ℕ) (u : Ground E) : Prop where
  iso : (Iso m univ).mem u
  per : u.Per univ
  periodic : Function.Periodic u P

variable {P : ℝ} {m n : ℕ} {f : Cx (Ground E)} {u : Ground E}

/-- Real vectors by evaluation. -/
theorem TwField.texture (hf : TwField P 1 m f) (w : ℂ) : Texture P m (f w) :=
  ⟨hf.iso _, hf.per _, fun t => by rw [hf.shift, mul_one]⟩

theorem Texture.twField (hu : Texture P m u) : TwField P 1 m (Cx.single u) where
  shift w t := by simp [hu.periodic t]
  per w := by rw [Cx.single_apply]; exact fun _ h => (hu.per _ h).const_smul _
  iso w := by rw [Cx.single_apply]; exact Iso_valid.smul_mem _ hu.iso

theorem Texture.mono (hu : Texture P m u) (hn : n ≤ m) : Texture P n u := by
  simpa using (hu.twField.of_le hn).texture 1

end

structure Weave (i e : Setup) (ξ : S) (r : ℝ) (u v : U) (P : ℝ)
    (m : ℕ) (du dv : U) (dξ y : S) : Prop where
  west : Texture P m du
  east : Texture P m dv
  valid : e.Valid P dξ
  canonI : CanonI du
  canonE : CanonE r dv
  solves : ∀ t x, x ∈ ki → i.shrink.dF u du t x = 0
  variation : Variation e ξ r u v du dv dξ
  output : e.readA dv + dξ = y

section

variable {i e : Setup} {ξ : S} {r : ℝ} {u v : U} {P : ℝ} {m n : ℕ} {du dv : U} {dξ y : S}

theorem Weave.mono (h : Weave i e ξ r u v P m du dv dξ y) (hn : n ≤ m) :
    Weave i e ξ r u v P n du dv dξ y :=
  { h with west := h.west.mono hn, east := h.east.mono hn }

theorem Warp.weave (h : Warp i e ξ r u v P m) (hy : e.Valid P y) :
    ∃ du dv dξ, Weave i e ξ r u v P m du dv dξ y := by
  have hh := h 1 (by simp) (Cx.single y)
  rw [inv_one] at hh
  have ht : e.ValidTwist P 1 (Cx.single y) := {
    shift w n := by simp [hy.1 n]
    zero w n i hi := by simp [hy.2 n i hi]
  }
  obtain ⟨a, b, η, ha, hb, hη, he⟩ := hh ht
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := he 1
  exact ⟨_, _, _, ha.texture 1, hb.texture 1, hη.valid 1, h₁, h₂, h₃, h₄, by simpa using h₅⟩

end

/-! ## Transfer interface -/

open SmoothBranching.World

class CombAPI : Prop where
  outbound {θ : Turf} {i e : Setup} {ξ : S} {r : ℝ} {u v : U} {P : ℝ} {k : ℕ∞}
    (hθ : θ.Valid) (hP : 1 ≤ P) (hf : Fort θ i e ξ r u v k P)
    (hk : (↑(θ.S * 90 / 100 : ℕ) : ℕ∞) ≤ k)
    (hc : Cured r u v P (θ.S * 85 / 100) (θ.S * 82 / 100)) :
    Reed i u P (↑(θ.S * 88 / 100 : ℕ)) (θ.S * 76 / 100) ∧
      Warp i e ξ r u v P (θ.S * 76 / 100)
  inbound {θ : Turf} {i e : Setup} {ξ : S} {r : ℝ} {u v : U} {P : ℝ} {k : ℕ∞}
    {m n p q : ℕ}
    (hθ : θ.Valid) (hP : 1 ≤ P) (hf : Fort θ i e ξ r u v k P)
    (hm : 10000000 ≤ m) (hn : 300000 + m ≤ n) (hS : 200 * n ≤ 199 * θ.S)
    (hk : (↑(100000 + n : ℕ) : ℕ∞) ≤ k)
    (hr : Reed i u P ⊤ p)
    (hw : Warp i e ξ r u v P q)
    (hp : n ≤ p) (hq : n ≤ q) :
    FaintCured r u v P n m
  gauge {θ : Turf} {i e : Setup} {ξ : S} {r : ℝ} {u v : U} {P : ℝ} {k : ℕ∞}
    {a b : U}
    (hθ : θ.Valid) (hP : 1 ≤ P) (hf : Fort θ i e ξ r u v k P)
    (hk : (↑(θ.S * 90 / 100 : ℕ) : ℕ∞) ≤ k)
    (ha : Texture P (θ.S * 88 / 100) a) (hb : Texture P (θ.S * 88 / 100) b)
    (hc : DCuff u v a b)
    (hv : VacVariation r u v a b) :
    ∃ du dv dξ, Weave i e ξ r u v P (θ.S * 76 / 100) du dv dξ 0 ∧
      ∃ x y : Ground (V 4),
        Texture P (θ.S * 76 / 100) x ∧ Texture P (θ.S * 76 / 100) y ∧
        (∀ z, sp z ∈ ki → du.uncurry z = a.uncurry z + drape .i u x z) ∧
        (∀ z, sp z ∈ ke r → dv.uncurry z = b.uncurry z + drape .e v y z) ∧
        EqOn y.uncurry (fun z => (jacmat switchF z)⁻¹ *ᵥ x.uncurry (switchF z)) overlap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
