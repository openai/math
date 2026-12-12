module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.ShearCoordinates
public import OAI.AlgebraicGeometry.ZilberPink.Pink.MiddleWeight

/-!
# Pings at Euler origins
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : QGrp} {U : G.QSub} {h : Hodge G}

/-- Euler data plus an h-centered lift. -/
structure EulerSplitting (h : Hodge G) (U : G.QSub) where
  varnish : h.WeightReality U
  θ : G.lie
  eu : Euler U θ
  rat (σ) : G.lieGal σ θ = θ
  T : G.lie
  gap : T - θ ∈ G.unipRad.skin
  fixed (s) : G.ad (h s) T = T
  real : G.lieGal cc T - T ∈ U.skin

lemma Hodge.WeightReality.dial (v : h.WeightReality U) : Nonempty (EulerSplitting h U) := by
  obtain ⟨θ,e,r⟩ := v.euler
  obtain ⟨T,a,b,c⟩ := v.origin e (r cc)
  exact ⟨⟨v,θ,e,r,T,a,b,c⟩⟩

namespace EulerSplitting

variable (D : EulerSplitting h U)

abbrev t := D.T - D.θ

def Δ (g : G) := G.ad g D.θ - D.θ

lemma Δ_mem (g) : D.Δ g ∈ G.unipRad.skin := D.eu.diff D.varnish.conn _

lemma Δ_gal (σ g) : D.Δ (G.gal σ g) = G.lieGal σ (D.Δ g) := by
  rw [Δ,Δ,map_sub,G.lieGal_ad,D.rat]

lemma Δ_one : D.Δ 1 = 0 := by simp [Δ]

lemma Δ_reg : VRegular D.Δ := (coeffRegular_adjointRep.orbit _).sub vRegular_const

lemma Δ_step (s g) : D.Δ (h s * g) - D.t = G.ad (h s) (D.Δ g - D.t) := by
  simp [Δ,t,map_mul,map_sub,D.fixed]

lemma dmem {X} (hx : X ∈ G.unipRad.skin) : depth D.T X ∈ U.skin := by
  rw [depth_shift D.T D.θ]
  exact add_mem (D.varnish.bracket_w (by rw [← neg_sub]; exact neg_mem D.gap) hx)
    (D.eu.depth_w hx)

variable (p : LieSubquotient G.unipRad U) (i j : G.n)

lemma middle_real : IsRationalPoint ℝ (p.π D.t) := by
  apply OAI.NumberTheory.Transcendence.MixedTate.Jets.real_point.mpr
  rw [← p.π_gal, ← sub_eq_zero, ← map_sub, t,map_sub (G.lieGal _),D.rat,sub_sub_sub_cancel_right,
    p.π_zero D.real]

lemma play (X) (hx : X ∈ G.unipRad.skin) :
    solo (p.scroll i j) (p.π D.t) (G.cell i j (depth D.θ D.t))
      (p.π X) (G.cell i j (depth D.θ X)) =
      G.cell i j (depth D.T (X - D.t)) := by
  rw [solo,riff, ← map_sub, ← map_sub, ← map_sub,
    p.scroll_π i j D.varnish D.gap (sub_mem hx D.gap), ← map_sub,
    depth_shift D.θ D.T,add_sub_cancel_left]

def ping :
    ShearCoordinates h (h.map p.rep) (p.scroll i j) (p.π D.t) (G.cell i j (depth D.θ D.t)) where
  w g := p.π (D.Δ g)
  d g := G.cell i j (depth D.θ (D.Δ g))
  w_reg := regular_pi_iff.mpr (fun k => D.Δ_reg ((LinearMap.proj k).comp p.π))
  d_reg := D.Δ_reg ((G.cell i j).comp (depth D.θ))
  w_gal σ g := by rw [D.Δ_gal,p.π_gal]
  d_gal σ g := by rw [D.Δ_gal,depth_gal _ (D.rat σ)]; rfl
  w_one := by rw [D.Δ_one,map_zero]
  d_one := by rw [D.Δ_one,map_zero,map_zero]
  w_step s g _ := by
    rw [← map_sub,← map_sub,D.Δ_step,p.π_ad _ (sub_mem (D.Δ_mem _) D.gap),stdOp_eq]; rfl
  d_step s g _ := by
    rw [D.play p i j _ (D.Δ_mem _), D.play p i j _ (D.Δ_mem _), D.Δ_step,
      depth_ad _ (D.fixed s), D.varnish.ad_u _ (D.dmem (sub_mem (D.Δ_mem _) D.gap)),
      map_smul]
    rfl

lemma Δ_zero (g)
    (w : ∀ i j, (D.ping p i j).w g = 0)
    (d : ∀ i j, (D.ping p i j).d g = 0) :
    D.Δ g = 0 := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  have hx := (p.ker (D.Δ_mem g)).mp (w i j)
  rw [← D.eu.depth_u hx]
  exact d i j
