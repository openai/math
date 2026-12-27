module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage.Growth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage.Pairing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage.Count
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage.Transvection
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Residual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Res
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DescentProps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PointRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoProduct
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.WeilPerfect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage.Finale

/-!
# Application to elliptic curves and application to support estimates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage

open CategoryTheory Filter Function Common

section NonCM

def OnlyIntEnd {K : Type} [Field K] (A : GS K) := ∀ f : End A, ∃ m : ℤ, f = m • 1

lemma OnlyIntEnd.descend {K L : Type} [Field K] [Field L]
    {A : GS K} {i : K →+* L} (h : OnlyIntEnd (A.bc i)) : OnlyIntEnd A := by
  intro f
  obtain ⟨m, hm⟩ := h (f.bc i)
  exact ⟨m, GS.bc_injective_ff (ff_field i) hm⟩

lemma elliptic_irred {K : Type} [Field K] [NumberField K]
    (A : GS K) [A.IsAV] (hd : A.dim = 1) (h : OnlyIntEnd A) :
    ∀ᶠ p : Nat.Primes in cofinite,
      (∀ x : A.Short p, x ≠ 0 → ∃ σ, A.ρₙ p σ x ∉ Submodule.span (ZMod p) {x}) ∧
      (∃ σ τ, A.ρₙ p σ * A.ρₙ p τ ≠ A.ρₙ p τ * A.ρₙ p σ) := by
  filter_upwards [A.residual_faltings] with p hf
  have hn : Module.finrank (ZMod p) (A.Short p) = 2 := by rw [A.finrank_short, hd, mul_one]
  have scalar (e : End A) : ∃ c : ZMod p, ∀ x, e.short p x = c • x := by
    obtain ⟨m, rfl⟩ := h e
    refine ⟨m, fun x ↦ ?_⟩
    rw [Int.cast_smul_eq_zsmul]
    rfl
  have hi (x : A.Short p) (hx : x ≠ 0) : ∃ σ, A.ρₙ p σ x ∉ Submodule.span (ZMod p) {x} := by
    by_contra! he
    let L := Submodule.span (ZMod p) {x}
    obtain ⟨e, hm, hid⟩ := hf.1 L (fun σ y hy ↦ by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [map_smul]
      exact L.smul_mem a (he σ))
    obtain ⟨c, hc⟩ := scalar e
    have : c = 1 := smul_left_injective _ hx (by
      dsimp only
      rw [one_smul, ← hc, hid x (Submodule.mem_span_singleton_self _)])
    subst c
    have ht : L = ⊤ := top_unique (fun y _ ↦ by simpa [hc] using hm y)
    have hk : Module.finrank (ZMod p) L = 1 := finrank_span_singleton hx
    rw [ht, finrank_top, hn] at hk
    contradiction
  refine ⟨hi, ?_⟩
  by_contra! hc
  have : Nontrivial (A.Short p) := Module.finrank_pos_iff.mp
    (show 0 < Module.finrank (ZMod p) (A.Short p) by omega)
  obtain ⟨x, hx⟩ := exists_ne (0 : A.Short p)
  obtain ⟨σ, hσ⟩ := hi x hx
  obtain ⟨e, he⟩ := hf.2 (A.ρₙ p σ).toLinearMap (fun τ y ↦ DFunLike.congr_fun (hc σ τ) y)
  obtain ⟨c, hc⟩ := scalar e
  exact hσ (Submodule.mem_span_singleton.mpr ⟨c, (hc x).symm.trans (DFunLike.congr_fun he x)⟩)

variable (A : GS ℚ) [A.IsAV]

lemma noncomm_open (hd : A.dim = 1)
    (h : OnlyIntEnd (A.bc (algebraMap ℚ (AlgebraicClosure ℚ))))
    {U : Subgroup (GalAbs ℚ)} [U.Normal] (ho : IsOpen (U : Set (GalAbs ℚ))) :
    ∀ᶠ p : Nat.Primes in cofinite,
      ¬ ∀ a ∈ U.map (A.ρₙ p), ∀ b ∈ U.map (A.ρₙ p), a * b = b * a := by
  obtain ⟨K, _, _, _, hk⟩ := realize U ho
  let i := GalAbs.lift ℚ K
  let B := A.bc (algebraMap ℚ K)
  have he : OnlyIntEnd B := by
    let j : K →+* AlgebraicClosure ℚ :=
      (IsAlgClosed.lift : K →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom
    rw [Subsingleton.elim (algebraMap ℚ (AlgebraicClosure ℚ)) (j.comp (algebraMap ℚ K))] at h
    exact OnlyIntEnd.descend (i := j) h
  filter_upwards [elliptic_irred B ((A.space.bc_dim _).trans hd) he] with p hp
  let e := A.resCtors p i
  let f : A.Short p → B.Short p := fun x ↦ e.hom x
  have hf : Surjective f := fun y ↦ ⟨e.inv y, by
    change (e.inv ≫ e.hom) y = y
    rw [e.inv_hom_id]
    rfl⟩
  have he (σ : GalAbs K) (x : A.Short p) :
      f (A.ρₙ p (GalAbs.restrict i σ) x) = B.ρₙ p σ (f x) :=
    e.hom.comm σ x
  intro hcomm
  obtain ⟨σ, τ, hne⟩ := hp.2
  apply hne
  ext1 y
  obtain ⟨x, rfl⟩ := hf y
  simp only [LinearEquiv.mul_apply, ← he]
  congr 1
  exact DFunLike.congr_fun (hcomm _ ⟨_, hk.le ⟨σ, rfl⟩, rfl⟩ _ ⟨_, hk.le ⟨τ, rfl⟩, rfl⟩) x

open scoped IsMulCommutative in
lemma comm_of_subgroup {p : ℕ} [Fact p.Prime] {V : Type}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    {Γ : Subgroup (GLV (ZMod p) V)} {C d : ℕ} (hd : 1 ≤ d) (h : Window Γ d C)
    (B : Subgroup Γ) [IsMulCommutative B] (hp : C^2 * B.index < p) :
    ∀ a ∈ Γ, ∀ b ∈ Γ, a * b = b * a := by
  have : Finite (GLV (ZMod p) V) := finite_GL
  have propagate {f : GLV (ZMod p) V → ZMod p} (hf : Low 1 f)
      (hB : ∀ a : B, f a.val.val = 0) : ∀ a ∈ Γ, f a = 0 := by
    by_contra! hn
    have hc : Nat.card B ≤ {a : Γ | f a.val = 0}.ncard :=
      Set.ncard_le_ncard (s := (B : Set Γ)) (fun _ ha ↦ hB ⟨_, ha⟩)
    have z := h.zeros (hf.mono hd) hn
    rw [Nat.card_zmod] at z
    have b := (Nat.mul_le_mul_left p hc).trans z
    rw [← B.index_mul_card, ← mul_assoc] at b
    exact hp.not_ge (le_of_mul_le_mul_right b Nat.card_pos)
  have step {a : GLV (ZMod p) V}
      (ha : ∀ b : B, a * b.val.val = b.val.val * a) :
      ∀ b ∈ Γ, a * b = b * a := by
    intro b hb
    ext1 x
    refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff (ZMod p) _).mp ?_)
    intro u
    rw [map_sub]
    let hentry := Low.entry u x
    exact propagate ((hentry.left a).sub (hentry.right a))
      (fun b ↦ by rw [ha, sub_self]) b hb
  intro a ha
  exact step (fun b ↦ (step (fun c ↦ congrArg (fun d : B ↦ d.val.val) (mul_comm b c)) a ha).symm)

theorem eventually_surjective_ρₙ (hd : A.dim = 1)
    (h : ∀ f : End (A.bc (algebraMap ℚ (AlgebraicClosure ℚ))), ∃ m : ℤ, f = m • 1) :
    ∀ᶠ p : Nat.Primes in cofinite, Surjective (A.ρₙ p) := by
  obtain ⟨U, -, ho, _, hgrow⟩ := growth ⟨A, inferInstance⟩ ⊤ (by simp)
  obtain ⟨D,C,hD,hC⟩ := hgrow 1
  obtain ⟨J, hJ⟩ := jordan (2*A.dim)
  filter_upwards [eventually_large (C^2*J), hC, elliptic_irred A hd (OnlyIntEnd.descend h),
    noncomm_open A hd h ho] with p hp hg hi hn
  have hdim : Module.finrank (ZMod p) (A.Short p) = 2 := by rw [A.finrank_short, hd, mul_one]
  rw [← MonoidHom.range_eq_top]
  apply gl_of_prime _ hdim
  · intro x hx
    obtain ⟨σ, e⟩ := hi.1 x hx
    exact ⟨_, ⟨σ, rfl⟩, e⟩
  · have : Finite (GLV (ZMod p) (A.Short p)) := finite_GL
    let Γ := U.map (A.ρₙ p)
    have hle : Γ ≤ (A.ρₙ p).range := Subgroup.map_le_range _ _
    suffices p.val ∣ Nat.card Γ from this.trans (Subgroup.card_dvd_of_le hle)
    by_contra hq
    obtain ⟨B, hB, e⟩ := hJ _ _ (A.finrank_short p) Γ Γ (.id _) surjective_id hq
    exact hn (comm_of_subgroup hD hg B ((Nat.mul_le_mul_left (C^2) e).trans_lt hp))
  · intro z
    obtain ⟨σ, e⟩ := surjective_det_ρₙ A hd p p 1 (pow_one _).symm z
    exact ⟨_, ⟨σ, rfl⟩, e⟩

end NonCM

section Density

lemma dual_free {K : Type} [Field K] [CharZero K] (A : AV K) (p : Nat.Primes)
    (σ : GalAbs K) (hσ : cycMod K p σ = 1)
    (h : FreePart (A.ρₙ p σ)) : FreePart (A.dual.ρₙ p σ) := by
  let f := (A.ρₙ p σ).toLinearMap - 1
  have hf : Surjective f := Finite.surjective_of_injective <|
    (injective_iff_map_eq_zero f).mpr (fun x hx ↦ h x (sub_eq_zero.mp hx))
  intro y hy
  let i := algebraMap K (AlgebraicClosure K)
  have y0 : p.val • y.val = 0 := y.property
  apply Subtype.ext
  refine A.weil_nondeg_right (NeZero.ne _) y0 ?_
  intro x x0
  obtain ⟨t, ht⟩ := hf ⟨x, x0⟩
  have t0 : p.val • t.val = 0 := t.property
  let b := A.weil i p.val t.val y.val
  have hb : b.val ^ p.val = 1 := congrArg Units.val (A.weil_pow t0 y0)
  have e : A.weil i p.val (A.ρₙ p σ t).val (A.dual.ρₙ p σ y).val = b := by
    refine (A.weil_map _ σ.toAlgHom.comp_algebraMap t0 y0).trans (Units.ext ?_)
    change σ b.val = b.val
    rw [cycMod_spec σ hb, hσ, Units.val_one, ZMod.val_one, pow_one]
  have ex : (A.ρₙ p σ t).val = x + t.val :=
    sub_eq_iff_eq_add.mp (congrArg Subtype.val ht)
  rw [hy, ex, A.weil_add_left x0 t0 y0] at e
  exact mul_right_cancel (e.trans (one_mul b).symm)

lemma prod_free (A B : AV ℚ) (p : Nat.Primes) (σ : GalAbs ℚ) :
    FreePart ((A.prod B).ρₙ p σ) ↔ FreePart (A.ρₙ p σ) ∧ FreePart (B.ρₙ p σ) := by
  let i := (GS.prodInl A.toGS B.toGS).short p
  let j := (GS.prodInr A.toGS B.toGS).short p
  let f := (GS.prodFst A.toGS B.toGS).short p
  let g := (GS.prodSnd A.toGS B.toGS).short p
  have fixed {X Y : GS ℚ} (u : X ⟶ Y) {x : X.Short p} (hx : X.ρₙ p σ x = x) :
      Y.ρₙ p σ (u.short p x) = u.short p x := by rw [← GS.short_ρₙ, hx]
  constructor
  · intro h
    constructor <;> intro x hx
    · exact (congrArg f (h (i x) (fixed _ hx))).trans (map_zero f)
    · exact (congrArg g (h (j x) (fixed _ hx))).trans (map_zero g)
  · rintro ⟨ha, hb⟩ x hx
    exact Subtype.ext (Prod.ext
      (congrArg (fun y : A.Short p ↦ y.val) (ha (f x) (fixed _ hx)))
      (congrArg (fun y : B.Short p ↦ y.val) (hb (g x) (fixed _ hx))))

theorem residual_counts (Z : AV ℚ) (U₀ : Subgroup (GalAbs ℚ))
    (ho : IsOpen (U₀ : Set (GalAbs ℚ))) (_hn : U₀.Normal) :
    ∃ U : Subgroup (GalAbs ℚ), U ≤ U₀ ∧ IsOpen (U : Set (GalAbs ℚ)) ∧ U.Normal ∧
    ∃ C : ℕ, ∀ᶠ p : Nat.Primes in cofinite,
      let B := (Z.prod Z).prod (Z.prod Z)
      let E := B.prod B.dual
      let Γ := (cycMod ℚ p.val).ker.map (E.ρₙ p)
      let Γ' := (U ⊓ (cycMod ℚ p.val).ker).map (E.ρₙ p)
      let good (g : E.Short p ≃ₗ[ZMod p.val] E.Short p) := ∀ x, g x = x → x = 0
      (∃ s : (ZMod p.val)ˣ, s ≠ 1 ∧ ∃ σ ∈ U, ∀ x, E.ρₙ p σ x = s.val • x) ∧
      p.val * {g : Γ' | ¬ good g.val}.ncard ≤ C * Nat.card Γ' ∧
      Nat.card Γ ≤ (4 * Z.dim).choose (2 * Z.dim) * {g : Γ | good g.val}.ncard := by
  let P := Z.prod Z
  let B := P.prod P
  let E := B.prod B.dual
  obtain ⟨U, hu, ho, hn, C, hC⟩ := census E U₀ ho _hn
  refine ⟨U, hu, ho, hn, 2*C^3, ?_⟩
  filter_upwards [hC, eventually_large (C+1), eventually_large (2*C^3)] with p hp h1 h2
  let χ := cycMod ℚ p.val
  let Γ := χ.ker.map (E.ρₙ p)
  let J := (U ⊓ χ.ker).map (E.ρₙ p)
  have hj : p.val * {g : J | ¬ FreePart g.val}.ncard ≤ 2*C^3 * Nat.card J := hp.2
  refine ⟨scalar_hit U (E.ρₙ p) hp.1 h1, hj, ?_⟩
  have : Finite (GLV (ZMod p) (E.Short p)) := finite_GL
  let S := {g : Γ | FreePart g.val}
  have hs : S.Nonempty := by
    obtain ⟨g, hg, hf⟩ := free_hit J hj h2
    exact ⟨⟨g, Subgroup.map_mono inf_le_right hg⟩, hf⟩
  have iff (σ : GalAbs ℚ) (hσ : σ ∈ χ.ker) :
      FreePart (E.ρₙ p σ) ↔ FreePart (Z.ρₙ p σ) := by
    rw [prod_free, and_iff_left_of_imp (dual_free B p σ hσ),
      prod_free, and_self, prod_free, and_self]
  choose r hr he using (fun a : Γ ↦
    show ∃ σ ∈ χ.ker, E.ρₙ p σ = a.val from a.property)
  rw [show 4 * Z.dim = 2 * (2 * Z.dim) by omega, ← Z.finrank_short p]
  apply support_blade hs (fun a ↦ Z.ρₙ p (r a))
  intro a b
  change FreePart (a.val * b.val) ↔ FreePart (Z.ρₙ p (r a) * Z.ρₙ p (r b))
  rw [← he, ← he b, ← map_mul, ← map_mul]
  exact iff _ (χ.ker.mul_mem (hr a) (hr b))

end Density

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage
