module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BKTate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ell

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}


open Common Band
open scoped BSD.ModuleTop

namespace Coord

variable {V : CRep ℚ_[p] (Gp p)} [IsModuleTopology ℚ_[p] V] (c : Coord V)
  (n : ℕ) {J : Band}

abbrev twist : Coord (V.tateTwist p (n:ℤ)) where
  ι := c.ι
  b := c.b

lemma twist_ρ (g i j) : (c.twist n).ρ g i j = chiQp p g ^ n * c.ρ g i j := by
  rw [ρ, ρ, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  change c.b.repr (tateChar ℚ_[p] p ℚ_[p] n g • V.ρ g (c.b j)) i = _
  simp [tateChar_apply,chiQp_apply]

lemma Integral.twist {c : Coord V} (h : c.Integral) : (c.twist n).Integral := by
  intro g i j
  rw [twist_ρ,norm_mul,norm_pow,norm_chiQp_one,one_pow,one_mul]
  exact h ..

lemma twist_diag (g : Gp p) (x : c.ι → B p J) :
    (c.twist n).diag g x = chiQp p g ^ n • c.diag g x := by
  funext i
  rw [diag, diag, Pi.smul_apply, etAct_apply, etAct_apply, Finset.smul_sum]
  simp [twist_ρ,mul_smul]

lemma diag_t (h : J ≤ core p) (g : Gp p) (x : c.ι → B p J) :
    c.diag g (B.t p J ^ n • x) = B.t p J ^ n • (c.twist n).diag g x := by
  rw [diag_smulB, smul_pow', twist_diag, ← B.res_t h, ← B.res_gal,
    B.t_gal, map_smul, smul_pow, smul_assoc, smul_comm (chiQp p g ^ n)]

def timesT (h : J ≤ core p) : (c.twist n).D J →L[ℚ_[p]] c.D J where
  toFun x := ⟨B.t p J ^ n • x.1, fun g hg => by rw [c.diag_t n h, x.property g hg]⟩
  map_add' _ _ := Subtype.ext (smul_add ..)
  map_smul' _ _ := Subtype.ext (smul_comm ..)
  cont := by exact Continuous.subtype_mk (by fun_prop) _

lemma times_res (h : J ≤ core p) (x : B p (core p)) :
    B.res h (B.t _ _ ^ n * x) = B.t _ _ ^ n * B.res h x := by
  rw [map_mul,map_pow,B.res_t]

lemma times_phi (x : B p (core p)) :
    B.phi (core_hi p) (B.t _ _ ^ n * x) =
      (p.val:ℚ_[p])^n • (B.t _ _ ^ n * B.phi (core_hi p) x) := by
  rw [map_mul,map_pow,B.phi_t,mul_pow,Algebra.smul_def,map_pow,map_natCast,mul_assoc]

def toneBridge : (c.twist n).Bridge c ((p.val:ℚ_[p])^n) where
  f := c.timesT n
  gal h g x := Subtype.ext (c.diag_t n h g x.1).symm
  res h x := Subtype.ext (funext fun i => times_res n h (x.1 i))
  phi x := Subtype.ext (funext fun i => times_phi n (x.1 i))

variable {s : Rad}

lemma timesT_norm (h : pt s ≤ core p) (x) :
    ‖c.timesT n h x‖ = ‖B.t p (pt s)‖ ^ n * ‖x‖ := by
  change ‖B.t p (pt s) ^ n • x.1‖ = _ * ‖x.1‖
  rw [← norm_pow, norm_smul]

lemma timesT_bijective (h : pt s ≤ core p) (hs : s.val < 1) :
    Function.Bijective (c.timesT n h) := by
  let z := B.t p (pt s) ^ n
  have hz : IsUnit z := (B.unit_t s h hs).pow _
  have hi := hz.smul_bijective (β := c.ι → B p (pt s))
  refine ⟨fun x y he => Subtype.ext (hi.1 (congrArg Subtype.val he)), ?_⟩
  intro x
  obtain ⟨y,hy⟩ := hi.2 x.val
  refine ⟨⟨y,fun g hg => hi.1 ?_⟩,Subtype.ext hy⟩
  exact (c.diag_t n h g y).symm.trans ((congrArg (c.diag g) hy).trans
    ((x.property g hg).trans hy.symm))

variable {R S : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R] [IsUltrametricDist R]
  [NormedCommRing S] [NormedAlgebra ℚ_[p] S] [IsUltrametricDist S]

def tone (w : R) : Trio.Hom ((c.twist n).cube ((p.val:R)^n) w) (c.cube 1 w) :=
  (c.toneBridge n).cubeHom (by simp [Algebra.smul_def]) w

def toneVert (w : R) (h : J ≤ core p) :
    (c.twist n).coker w J →ₗ[R] c.coker w J :=
  (c.toneBridge n).vert w h

lemma proj_tone (w : R) (x) :
    c.proj 1 w ((c.tone n w).h1 x) =
      c.toneVert n w le_rfl ((c.twist n).proj _ w x) :=
  (c.toneBridge n).proj_cubeHom ..

lemma toneVert_res (w : R) (h : J ≤ core p) (x) :
    c.cokerRes w h (c.toneVert n w le_rfl x) =
      c.toneVert n w h ((c.twist n).cokerRes w h x) :=
  (c.toneBridge n).vert_res ..

lemma cubeMap_tone (σ : R →ₐ[ℚ_[p]] S) (hσ : Continuous σ)
    {w w'} (h : σ w = w') :
    (c.cubeMap σ hσ (map_one σ) h).comp (c.tone n w) =
    (c.tone n w').comp ((c.twist n).cubeMap σ hσ (by simp) h) :=
  (c.toneBridge n).cubeMap_cubeHom ..

lemma toneVert_sameness (w : R) (h : pt s ≤ core p) (hs : s.val < 1) :
    Function.Bijective (c.toneVert n w h) ∧
    ∃ f : Box R ((c.twist n).D (pt s)) →ₗ[R] Box R (c.D (pt s)),
      Function.Bijective f ∧
      (∀ x, ‖f x‖ = ‖B.t p (pt s)‖ ^ n * ‖x‖) ∧
      (∀ x, c.qv w _ (f x) = c.toneVert n w h ((c.twist n).qv w _ x)) := by
  obtain ⟨hb,hn⟩ := Box.right_iso p R _ (c.timesT_bijective n h hs)
  have hp : 0 < ‖B.t p (pt s)‖ := by
    have : (0:ℝ) < p.val := by exact_mod_cast p.2.pos
    rw [B.norm_t s h hs]
    positivity
  exact ⟨(c.toneBridge n).vert_bijective w h hb,
    ((c.toneBridge n).step R h).toLinearMap, hb, hn _ (pow_pos hp _) (c.timesT_norm n h),
    fun _ => rfl⟩

lemma cokerMap_toneVert (σ : R →ₐ[ℚ_[p]] S) (hσ : Continuous σ)
    {w w'} (hw : σ w = w') (h : J ≤ core p) (x) :
    c.cokerMap σ hσ hw (c.toneVert n w h x) =
      c.toneVert n w' h ((c.twist n).cokerMap σ hσ hw x) :=
  (c.toneBridge n).cokerMap_vert ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord
