module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle.ExpansionLaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle.Edges
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Trims.Dock

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle

open _root_.CategoryTheory CategoryTheory Common Plate Filter
open scoped Analytic

set_option autoImplicit false

open Cross Pin AlgebraicGeometry _root_.Topology Topology Hodge Function Drop Sing Modular.Geo
open Vista (qq)

variable {p : Nat.Primes} {Y : QP ℚ}

local notation "K" => PadicAlgCl p
local notation "C" => Cp p
local notation "D" => Disk p
local notation "R" => Rift p
local notation "ι" => algebraMap K C
local notation "ladder" => algebraMap C R

variable {Φ : Sea p ≃+* ℂ}

local notation "ε" => algebraMap R (Sea p)
local notation "σ" => algebraMap D R

lemma plain_from (align : Aligned Φ) (x : AlgebraicClosure ℚ) :
    (intake Φ).snow ((ratPlace p).prolong x) = qbarComplex x := by
  change Φ (ε (σ (algebraMap C D (ι _)))) = _
  rw [← IsScalarTower.algebraMap_apply C D, ← IsScalarTower.algebraMap_apply, align]

private lemma whirl_intake (g : Zephyr p) :
    (whirl Φ g).ring.comp (intake Φ).ρ = (intake Φ).ρ.comp (gust g.res) :=
  RingHom.ext fun x => by
    change (whirl Φ g).ring (Φ (ε (σ x))) = _
    rw [whirl_apply,Zephyr.smul_rift,Rift.smul_disk]
    rfl

private lemma strained [Y.space.Aff] (dy : Y.Dim 1)
    {z : Sheet p Y qq.emb} (whole : Whole z)
    (lc : ∀ n, IsLocallyConstant (z n))
    (cocycle : ∀ n g h, z n (g*h) = z n g + cycTw ℚ (p.val ^ n) g • qq.act Y _ g (z n h))
    (align : Aligned Φ) (y) (t) :
    ∃ a, Strain (fun g => (intake Φ).drip (vein z g) y t) a := by
  refine (intake Φ).exists_strain_tap (flows whole)
    (fun n => (lc n).comp_continuous (ratPlace p).loc.continuous) ?_ dy _ _ (tangent_fixed y t)
  intro g h
  obtain ⟨g,rfl⟩ := Zephyr.surjective g
  refine ⟨_,whirl_intake g,fun n => ?_⟩
  rw [align.res]
  simp only [vein,map_mul,cocycle]

private lemma billow_rim (t : Billow p) :
    (whirl Φ t).ring.comp (rimEmb Φ) = rimEmb Φ :=
  RingHom.ext fun x =>
    (whirl_apply Φ t (ε x)).trans (congrArg Φ (billow_smul_rift t x))

private lemma ear_tag {x : Y.space.pt (rim p)} {n : ℕ} {a} {u}
    (h : (rimSock (rimEmb Φ)).Key x a u) (t : Billow p) :
    ear qq (whirl Φ t) ((rimSock (rimEmb Φ)).spot x) a = tag Φ n (ε u.val) t := by
  have nz : ε u.val ≠ 0 := (u.isUnit.map ε).ne_zero
  apply tooth_injective Φ
  apply mul_right_cancel₀ (bud_ne n nz)
  rw [← tag_root Φ _ nz (show t.val • _ = _ from billow_smul_rift t _)]
  apply Φ.injective
  rw [map_mul,tooth,RingEquiv.apply_symm_apply,← whirl_apply]
  exact (h _ (billow_rim t) _ (by rw [← map_pow,bud_pow]; rfl)).symm

lemma whispers_plume (x : Y.space.pt (rim p)) {a : Stack p qq.emb Y}
    (h : Flows a) (n : ℕ) :
    Whispers Φ ((rimSock (rimEmb Φ)).spot x) (a n) (plume Φ x a) := by
  have k := (rimBend Φ).key_pick x (a n)
  refine ⟨?_, (rimBend Φ).pick x (a n), ?_, ?_⟩
  · rw [plume,Rift.norm_disk]
    exact le_of_tendsto ((rimBend Φ).tendsto_pick x h).norm
      (.of_forall fun _ => (rimBend Φ).le _)
  · rw [plume,← map_sub,Rift.norm_disk,← dist_eq_norm,dist_comm,norm_pow,
      ← map_natCast ladder,norm_algebraMap']
    exact (rimBend Φ).dist_yield h k
  · intro P u hu t v w l
    rw [← ear_tag k t, ear_hears ((rimSock _).under (billow_rim t) x) hu v.eqn]
    exact u.congr rfl l.symm

/-- **Geometric criterion for the dual-exponential readout** on the
whole curve (before pushing to an elliptic curve).
Supply separating cusp arcs with Drop's Trims certificate and
matching expansion of a rational form. -/
theorem criterion
    {p : Nat.Primes} {Y : QP ℚ} (dy : Y.Dim 1)
    (r : RatForm Y)
    (fin : IsFinite r.j.hom.scheme.left)
    (z : Sheet p Y qq.emb)
    (whole : Whole z)
    (lc : ∀ n, IsLocallyConstant (z n))
    (cocycle : ∀ n g h, z n (g*h) = z n g + cycTw ℚ (p.val ^ n) g • qq.act Y _ g (z n h))
    (Φ : Sea p ≃+* ℂ)
    (align : Aligned Φ)
    {J : Type} {i : ℚ →+* Rift p}
    (x : J → Y.space.pt i) (w : J → Rift p)
    (sep : ∀ (I : Type) [Fintype I] (a : I → Y.space.Func) (c : I → Cp p),
      (∀ j, ∑ t, algebraMap (Cp p) (Rift p) (c t) * Y.space.eval (x j) (a t) = 0) →
      ∀ y : Y.space.pt (algebraMap ℚ (Cp p)), ∑ t, c t * Y.space.eval y (a t) = 0)
    (fix : ∀ j, ∀ᶠ g : Gp p in 𝓝 1,
      Y.space.map (MulSemiringAction.toRingHom _ _ g) (Subsingleton.elim ..) (x j) = x j)
    (ne : ∀ j, Rift.theta (val r.j (x j)) ≠ 0)
    (exp_ : ∀ j, val r.b (x j) * w j = val r.a (x j) * Rift.theta (val r.j (x j)))
    (trims : ∀ j, Trims Φ (Y.space.map (Φ.toRingHom.comp (algebraMap _ _))
      (Subsingleton.elim ..) (x j)) z (w j)) :
    Contains (intake Φ) (vein z) r := by
  have : Y.space.Aff := ⟨isAffine_of_isAffineHom r.j.hom.scheme.left⟩
  obtain rfl : i = rim p := Subsingleton.elim ..
  exact contains_by_prediction dy (flows whole) (level whole)
    (strained dy whole lc cocycle align) r fin x w sep fix ne exp_
    (fun j => (trims j).predicts align fun g n => whispers_plume (x j) (flows whole g) n)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle
