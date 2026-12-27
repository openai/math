module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Monodromy.Monodromy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusMixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pieces
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Soft

/-!
# Sorting constituents by weight

Even in the mixed case (`Weighted`), each irreducible constituent has
a single weight: integer powers give the absolute values squared, and
a Tate twist uniformly clears denominators of Frobenius eigenvalues,
all up to finitely many places.

`sort_induction`: we may split by weight when trying to show a
property of compatible representations which is inherited by direct sums.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Monodromy

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD Filter Topology
open Abelian Function
open scoped RepNotation

section weights

section values

variable {q : ℕ} {i j m n : ℤ} {x : ℂ}

def Tint (i : ℤ) (q : ℕ) (x : ℂ) : Prop :=
  ∀ σ : ℂ →+* ℂ, ‖σ x‖ ^ 2 = (q : ℝ) ^ i

def Clear (m : ℤ) (q : ℕ) (x : ℂ) : Prop :=
  IsIntegral ℤ ((q : ℂ) ^ m * x)

lemma Tint.abs (h : Tint i q x) : ‖x‖ ^ 2 = (q : ℝ) ^ i :=
  h (.id ℂ)

lemma Tint.unique (h : Tint i q x) (g : Tint j q x) (hq : 1 < q) : i = j :=
  (zpow_right_strictMono₀ (by exact_mod_cast hq : (1:ℝ) < q)).injective
    (h.abs.symm.trans g.abs)

lemma tint_aut (σ : ℂ ≃+* ℂ) : Tint i q (σ x) ↔ Tint i q x := by
  constructor
  · intro h τ
    simpa using h (τ.comp σ.symm.toRingHom)
  · exact fun h τ => h (τ.comp σ.toRingHom)

lemma tint_nat (w : ℕ) : Tint w q x ↔
    ∀ σ : ℂ →+* ℂ, ‖σ x‖ = (q : ℝ) ^ ((w:ℝ)/2) := by
  refine forall_congr' fun σ => ?_
  rw [← sq_eq_sq₀ (by positivity : 0 ≤ ‖σ x‖) (by positivity : 0 ≤ (q : ℝ)^((w:ℝ)/2)),
    ← Real.rpow_mul_natCast (by positivity)]
  simp

lemma Tint.inv (h : Tint i q x) : Tint (-i) q x⁻¹ := by
  intro σ
  rw [map_inv₀, norm_inv, inv_pow, h σ, zpow_neg]

lemma Tint.shift (h : Tint i q x) (hq : 0 < q) (j : ℤ) :
    Tint (2*j+i) q ((q : ℂ)^j * x) := by
  intro σ
  rw [map_mul, map_zpow₀, map_natCast, norm_mul, norm_zpow, mul_pow, h σ,
    zpow_add₀ (by positivity), zpow_mul', Complex.norm_natCast]
  rw [show (2 : ℤ) = ((2:ℕ):ℤ) from rfl, zpow_natCast]

lemma Clear.mono (h : Clear m q x) (hq : 0 < q) (h' : m ≤ n) : Clear n q x := by
  obtain ⟨d, rfl⟩ := Int.exists_add_of_le h'
  rw [Clear, add_comm, zpow_add₀ (by exact_mod_cast hq.ne'), zpow_natCast, mul_assoc]
  exact ((isIntegral_natCast (R := ℤ) q).pow d).mul h

lemma Clear.inv (h : Clear m q x) (ht : Tint i q x) (hq : 0 < q) :
    Clear (m+i) q x⁻¹ := by
  have hp : 0 < ‖x‖ ^ 2 := ht.abs.symm ▸ (by positivity : 0 < (q:ℝ)^i)
  have hx : x ≠ 0 := by rintro rfl; simp at hp
  have e : (q : ℂ)^i = starRingEnd ℂ x * x := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, ht.abs]; simp
  rw [Clear, zpow_add₀ (by exact_mod_cast hq.ne'), e, mul_assoc, mul_inv_cancel_right₀ hx]
  unfold Clear at h
  simpa using h.map (starRingEnd ℂ).toIntAlgHom

lemma Clear.shift (h : Clear m q x) (hq : 0 < q) (j : ℤ) :
    Clear (m-j) q ((q : ℂ)^j * x) := by
  rw [Clear, ← mul_assoc, ← zpow_add₀ (by exact_mod_cast hq.ne'), sub_add_cancel]
  exact h

end values

variable {K : Type} [Field K] [NumberField K] [Places K]
variable {i : ℤ} {V W : Rho (Galois K)}

lemma away (ℓ : Nat.Primes) : ∀ᶠ v : FPlace K in cofinite, v.p ≠ ℓ :=
  FPlace.tendsto_p.eventually (eventually_cofinite_ne _)

/-- Pure integral spectra of (actual) weight `i`, up to clearing by a Tate twist. -/
def Hue (i : ℤ) (V : Rho (Galois K)) : Prop :=
  ∃ m : ℤ, ∀ᶠ v : FPlace K in cofinite,
    ∀ x ∈ V.roots v.arithFrob, Tint i v.q x ∧ Clear m v.q x

namespace Hue

lemma tint (h : Hue i V) : ∀ᶠ v : FPlace K in cofinite, ∀ x ∈ V.roots v.arithFrob, Tint i v.q x := by
  obtain ⟨_, h⟩ := h
  exact h.mono fun _ hv x hx => (hv x hx).1

lemma of_le (h : Hue i V) (hle : ∀ g, W.roots g ≤ V.roots g) : Hue i W := by
  obtain ⟨m, h⟩ := h
  exact ⟨m, h.mono fun _ hv x hx => hv x (Multiset.mem_of_le (hle _) hx)⟩

lemma of_dim (h : V.dim = 0) : Hue i V := by
  have hh (g) : V.roots g = 0 := Multiset.card_eq_zero.mp ((V.card_roots g).trans h)
  exact ⟨0, .of_forall fun _ => by simp [hh]⟩

lemma of_pure {w : ℕ}
    (h : ∀ᶠ v : FPlace K in cofinite, PureAt ⊤ v.q w (V.roots v.arithFrob)) :
    Hue w V := by
  refine ⟨0, h.mono fun v hv x hx => ?_⟩
  exact ⟨(tint_nat _).mpr (hv.norm x hx), by simpa [Clear] using hv.integral x hx⟩

lemma prod (h : Hue i V) (h' : Hue i W) : Hue i (V.prod W) := by
  obtain ⟨m, h⟩ := h
  obtain ⟨n, h'⟩ := h'
  refine ⟨max m n, ?_⟩
  filter_upwards [h, h'] with v hv hv'
  rw [Rho.roots_prod]
  intro x hx
  rcases Multiset.mem_add.mp hx with hx|hx
  · exact ⟨(hv x hx).1, (hv x hx).2.mono v.q_pos (le_max_left _ _)⟩
  · exact ⟨(hv' x hx).1, (hv' x hx).2.mono v.q_pos (le_max_right _ _)⟩

lemma dual (h : Hue i V) : Hue (-i) V.dual := by
  obtain ⟨m, h⟩ := h
  refine ⟨m+i, ?_⟩
  filter_upwards [h] with v hv
  rw [Rho.roots_dual]
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨ht, hc⟩ := hv y hy
  exact ⟨ht.inv, hc.inv ht v.q_pos⟩

lemma twist (h : Hue i V) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (j : ℤ) :
    Hue (2*j+i) (V.twist ((zpowGroupHom j).comp (cyclo K ℓ))) := by
  obtain ⟨m, h⟩ := h
  refine ⟨m-j, ?_⟩
  filter_upwards [h, away ℓ] with v hv hne
  rw [Rho.roots_twist, MonoidHom.comp_apply, cyclo_frob v hne]
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨ht, hc⟩ := hv y hy
  exact ⟨ht.shift v.q_pos j, hc.shift v.q_pos j⟩

end Hue

lemma Rational.scale {E : IntermediateField ℚ ℂ} {Λ : Multiset ℂ} (h : Rational E Λ) {x : ℂ} (hx : x ∈ E) :
    Rational E (Λ.map (x * ·)) := by
  intro n
  rw [Multiset.map_map]
  simp only [Function.comp_def, mul_pow, Multiset.sum_map_mul_left]
  exact E.mul_mem (pow_mem hx _) (h n)

lemma Realization.large {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {E : IntermediateField ℚ ℂ}
    (h : Realization (standard K) ℓ E V) (ht : Hue i V) :
    ∀ᶠ m : ℕ in atTop, IsPure (standard K) ℓ E ((2*(m:ℤ)+i).toNat) (V.twist (cyclo K ℓ ^ m)) := by
  obtain ⟨j, ht⟩ := ht
  filter_upwards [eventually_ge_atTop j.toNat, eventually_ge_atTop (-i).toNat] with m hm hm'
  let := h.finite
  have t := IsPure.tate (K := K) (ℓ := ℓ) (E := E) m
  refine ⟨h.finite, ?_, ?_, ?_⟩
  · exact (t.weak.mul h.weak).congr (by simp)
  · filter_upwards [h.unram, t.unram] with v hu ht'
    rw [Rho.ker_line] at ht'
    exact (le_inf hu ht').trans (V.le_ker_twist _)
  · have hr : ∀ᶠ v : FPlace K in cofinite, Rational E (V.roots v.arithFrob) := h.rational
    change ∀ᶠ v : FPlace K in cofinite, PureAt E v.q _ ((V.twist _).roots v.arithFrob)
    filter_upwards [ht, hr, away ℓ] with v ht hr hne
    rw [Rho.roots_twist, MonoidHom.pow_apply, cyclo_frob v hne]
    refine ⟨hr.scale (pow_mem (natCast_mem _ _) _), fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
      simpa only [Clear, zpow_natCast] using
        (ht y hy).2.mono v.q_pos (by omega : j ≤ m)
    · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
      rw [← tint_nat, Int.toNat_of_nonneg (by omega)]
      simpa using (ht y hy).1.shift v.q_pos m

end weights

section
variable {G : Type} [Group G] {V W : Rho G}

lemma homDim_dual (V W : Rho G) : V.dual.homDim W.dual = W.homDim V := by
  rw [Rho.homDim_eq_invDim, Rho.homDim_eq_invDim]
  exact ((V.dual_dual.tprod (.refl _)).trans (V.tprod_comm W.dual)).invDim_eq

lemma dual_irred (h : V.Irred) : V.dual.Irred := by
  rw [Rho.irred_iff, ← V.dual.semisimple_iff.mp h.semisimple.dual, homDim_dual, h.homDim_self]

lemma twist_irred (h : V.Irred) (χ : G →* ℂ) : (V.twist χ).Irred := by
  rw [Rho.irred_iff, ← (V.twist χ).semisimple_iff.mp (h.semisimple.twist χ),
    Rho.homDim_twist_twist, h.homDim_self]

lemma ss_inj (f : V.ρ →ᵣ W.ρ) (hf : Injective f) :
    ∃ X, W.ss.Iso (V.ss.prod X) := by
  let P := f.range
  have he : Rho.SES f (Rho.SES.mkQ P) := by
    refine ⟨hf, fun x => ?_, (Rho.SES.sub P).surj⟩
    exact Submodule.Quotient.mk_eq_zero _
  exact ⟨_, (Rho.iso_ss he.better.char).symm.trans (V.ss_prod _)⟩

lemma ss_surj (f : W.ρ →ᵣ V.ρ) (hf : Surjective f) :
    ∃ X : Rho G, W.ss.Iso (X.prod V.ss) := by
  let P := f.ker _ _
  have he : Rho.SES (A := W.sub P) P.subtype f :=
    ⟨Subtype.val_injective, fun x =>
      ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.prop⟩, hf⟩
  exact ⟨_, (Rho.iso_ss he.better.char).symm.trans (Rho.ss_prod _ _)⟩

lemma prod_roots_le {A B : Rho G} (e : V.Iso (A.prod B)) (g : G) :
    A.roots g ≤ V.roots g := by
  rw [e.roots_eq, Rho.roots_prod]
  exact le_self_add

lemma exists_factor (hs : V.Semisimple) (h : V.dim ≠ 0) :
    ∃ S : Rho G, S.Irred ∧ S.homDim V ≠ 0 := by
  induction hd : V.dim using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases hi : V.Irred
    · exact ⟨V, hi, by rw [hi.homDim_self]; decide⟩
    -- Compare the proof of Rho.irred_iff.
    have : Nontrivial V := Module.finrank_pos_iff.mp (Nat.pos_of_ne_zero h)
    obtain ⟨P, hb, ht⟩ : ∃ P : Subrepresentation V.ρ, P ≠ ⊥ ∧ P ≠ ⊤ := by
      contrapose! hi
      exact (isSimpleOrder_iff _).mpr ⟨⟨⊥, ⊤, fun e =>
        bot_ne_top (α := Submodule ℂ V) (congrArg Subrepresentation.toSubmodule e)⟩,
        fun P => or_iff_not_imp_left.mpr (hi P)⟩
    have hb' : Nontrivial (V.sub P) := Submodule.nontrivial_iff_ne_bot.mpr
      (fun e => hb (Subrepresentation.toSubmodule_injective e))
    have ht' : (V.sub P).dim < n := hd ▸ Submodule.finrank_lt
      (fun e => ht (Subrepresentation.toSubmodule_injective e))
    obtain ⟨S, hS, hn⟩ := ih _ ht' (hs.sub P) (Module.finrank_pos_iff.mpr hb').ne' rfl
    obtain ⟨X, e⟩ := hs.split_of_injective (W := V.sub P) P.subtype Subtype.val_injective
    refine ⟨S, hS, ?_⟩
    rw [(Rho.Iso.refl S).homDim_eq e, Rho.homDim_prod_right]
    omega

end

variable {K : Type} [Field K] [NumberField K] [Places K] {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
variable {i : ℤ} {V W : Rho (Galois K)}

lemma Weighted.hues (h : Weighted (standard K) ℓ V) :
    ∀ S : Rho (Galois K), S.Irred → S.homDim V.ss ≠ 0 → ∃ i, Hue i S := by
  induction h with
  | pure V w h =>
    intro S hS hn
    obtain ⟨_, e⟩ := V.semisimple_ss.split_irred hS hn
    exact ⟨_, (Hue.of_pure h).of_le (fun g => by simpa using prod_roots_le e g)⟩
  | @prod V W _ _ a b =>
    intro S hS hn
    rw [(Rho.Iso.refl S).homDim_eq (V.ss_prod W), Rho.homDim_prod_right] at hn
    by_cases hx : S.homDim V.ss = 0
    · exact b S hS (by omega)
    · exact a S hS hx
  | @dual V _ a =>
    intro S hS hn
    rw [(Rho.Iso.refl S).homDim_eq V.ss_dual,
      hS.semisimple.homDim_comm V.semisimple_ss.dual,
      ← homDim_dual, (Rho.Iso.refl _).homDim_eq V.ss.dual_dual] at hn
    obtain ⟨i, hi⟩ := a _ (dual_irred hS) hn
    exact ⟨_, hi.dual.of_le (by rw [S.dual_dual.roots_eq]; exact fun _ => le_rfl)⟩
  | @twist V j _ a =>
    intro S hS hn
    let χ := (zpowGroupHom j).comp (cyclo K ℓ)
    rw [(Rho.Iso.refl S).homDim_eq (V.ss_twist χ),
      ← Rho.homDim_twist_twist _ _ (invMonoidHom.comp χ), Rho.twist_twist_cancel] at hn
    obtain ⟨i, hi⟩ := a _ (twist_irred hS _) hn
    have h := hi.twist ℓ j
    rw [S.twist_twist_cancel' χ] at h
    exact ⟨_, h⟩
  | sub f hf _ a =>
    intro S hS hn
    obtain ⟨_, e⟩ := ss_inj f hf
    refine a S hS ?_
    rw [(Rho.Iso.refl S).homDim_eq e, Rho.homDim_prod_right]
    omega
  | quot f hf _ a =>
    intro S hS hn
    obtain ⟨_, e⟩ := ss_surj f hf
    refine a S hS ?_
    rw [(Rho.Iso.refl S).homDim_eq e, Rho.homDim_prod_right]
    omega

def Avoid (i : ℤ) (V : Rho (Galois K)) : Prop :=
  ∀ᶠ v : FPlace K in cofinite, ∀ x ∈ V.roots v.arithFrob, ¬Tint i v.q x

lemma Avoid.zero : Avoid i (Rho.zero (Galois K)) :=
  .of_forall fun _ => by simp [Rho.roots_zero]

lemma Avoid.prod (h : Avoid i V) (h' : Avoid i W) : Avoid i (V.prod W) := by
  filter_upwards [h, h'] with v hv hv'
  rw [Rho.roots_prod]
  exact fun x hx => (Multiset.mem_add.mp hx).elim (hv x) (hv' x)

lemma Hue.avoid {j : ℤ} (h : Hue j V) (hne : j ≠ i) : Avoid i V :=
  h.tint.mono fun v hv x hx ht => hne ((hv x hx).unique ht v.one_lt_q)

/-- A weight separation. -/
structure Peel (i : ℤ) (V A B : Rho (Galois K)) : Prop where
  iso : V.Iso (A.prod B)
  hue : Hue i A
  avoid : Avoid i B

lemma prod_injections {G : Type} [Group G] {V A B : Rho G} (e : V.Iso (A.prod B)) :
    (∃ f : A.ρ →ᵣ V.ρ, Injective f) ∧ (∃ f : B.ρ →ᵣ V.ρ, Injective f) := by
  obtain ⟨d⟩ := e.symm
  exact ⟨⟨d.toIntertwiningMap.comp (.inl _ _ _),
    (EquivLike.injective d).comp (fun _ _ h => congrArg Prod.fst h)⟩,
    ⟨d.toIntertwiningMap.comp (.inr _ _ _),
    (EquivLike.injective d).comp (fun _ _ h => congrArg Prod.snd h)⟩⟩

lemma Weighted.start (h : Weighted (standard K) ℓ V) (hs : V.Semisimple) (hd : V.dim ≠ 0) :
    ∃ S X : Rho (Galois K), ∃ i, 0 < S.dim ∧ V.Iso (S.prod X) ∧ Hue i S := by
  obtain ⟨S, hS, hS'⟩ := exists_factor hs hd
  obtain ⟨X, e⟩ := hs.split_irred hS hS'
  rw [(Rho.Iso.refl S).homDim_eq hs.iso_ss] at hS'
  obtain ⟨i, hi⟩ := h.hues S hS hS'
  exact ⟨S, X, i, hS.pos_dim, e, hi⟩

lemma Weighted.peel (h : Weighted (standard K) ℓ V) (hs : V.Semisimple) (i : ℤ) :
    ∃ A B, Peel i V A B := by
  induction hn : V.dim using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases hd : V.dim = 0
    · exact ⟨V, .zero _, hs.iso_of_char_eq (hs.prod (Rho.semisimple_zero _))
        (by ext; simp), Hue.of_dim hd, .zero⟩
    obtain ⟨S, X, j, hS, e, hj⟩ := h.start hs hd
    have hX : X.dim < n := by rw [← hn, e.dim_eq, Rho.dim_prod]; omega
    obtain ⟨f, hf⟩ := (prod_injections e).2
    obtain ⟨A, B, e', ha, hb⟩ := ih _ hX (Weighted.sub f hf h) (hs.of_injective f hf) rfl
    have d := e.trans ((Rho.Iso.refl S).prod e')
    have s := hs.congr d
    have sa := s.of_prod_right.of_prod_left
    have sb := s.of_prod_right.of_prod_right
    by_cases hji : j = i
    · subst j
      exact ⟨S.prod A, B, hs.iso_of_char_eq ((s.of_prod_left.prod sa).prod sb)
        (by rw [d.char_eq]; ext; simp [add_assoc]), hj.prod ha, hb⟩
    · exact ⟨A, S.prod B, hs.iso_of_char_eq (sa.prod (s.of_prod_left.prod sb))
        (by rw [d.char_eq]; ext; simp [add_left_comm]), ha, (hj.avoid hji).prod hb⟩

variable {E : IntermediateField ℚ ℂ}

lemma Rational.right {A B : Multiset ℂ} (h : Rational E (A+B)) (ha : Rational E A) :
    Rational E B := by
  intro n
  simpa using E.sub_mem (h n) (ha n)

lemma Rational.add {A B : Multiset ℂ} (h : Rational E A) (h' : Rational E B) :
    Rational E (A+B) := by
  intro n
  simpa using E.add_mem (h n) (h' n)

lemma Rational.tint {Λ : Multiset ℂ} (h : Rational E Λ) (q : ℕ)
    [DecidablePred (Tint i q)] : Rational E (Λ.filter (Tint i q)) := by
  refine moments_iff.mpr (fun σ hσ => ?_)
  symm
  calc
    _ = (Λ.map σ).filter (Tint i q) := by rw [moments_iff.mp h σ hσ]
    _ = _ := by
      rw [Multiset.filter_map]
      exact congrArg _ (Multiset.filter_congr fun x _ => tint_aut σ)

lemma le_ker_inj {G : Type} [Group G] {V W : Rho G}
    (f : W.ρ →ᵣ V.ρ) (hf : Injective f) : V.ρ.ker ≤ W.ρ.ker := by
  intro g hg
  refine LinearMap.ext (fun x => hf ?_)
  rw [f.comm, MonoidHom.mem_ker.mp hg]
  rfl

lemma Realization.sub (h : Realization (standard K) ℓ E V)
    (hi : ∃ f : W.ρ →ᵣ V.ρ, Injective f)
    (hr : ∀ᶠ v : FPlace K in cofinite, Rational E (W.roots v.arithFrob)) :
    Realization (standard K) ℓ E W := by
  obtain ⟨f, hf⟩ := hi
  exact ⟨h.semisimple.of_injective f hf,
    ((h.semisimple.soft h.weak).of_injective f hf).char,
    h.unram.mono (fun _ hv => hv.trans (le_ker_inj f hf)),
    .sub f hf h.weighted, h.finite, hr⟩

namespace Peel

variable {A B A' B' : Rho (Galois K)}
open scoped Classical

lemma roots (p : Peel i V A B) :
    ∀ᶠ v : FPlace K in cofinite, (V.roots v.arithFrob).filter (Tint i v.q) = A.roots v.arithFrob := by
  filter_upwards [p.hue.tint, p.avoid] with v hv hv'
  rw [p.iso.roots_eq, Rho.roots_prod, Multiset.filter_add,
    Multiset.filter_eq_self.mpr hv, Multiset.filter_eq_nil.mpr hv', add_zero]

lemma agree (p : Peel i V A B) (p' : Peel i W A' B') (h : AgreeRoots (standard K) V W) :
    AgreeRoots (standard K) A A' ∧ AgreeRoots (standard K) B B' := by
  change ∀ᶠ v : FPlace K in cofinite, V.roots v.arithFrob = W.roots v.arithFrob at h
  have ha : ∀ᶠ v : FPlace K in cofinite, A.roots v.arithFrob = A'.roots v.arithFrob := by
    filter_upwards [h, p.roots, p'.roots] with v hv r s
    rw [← r, ← s, hv]
  refine ⟨ha, ?_⟩
  filter_upwards [h, ha] with v hv ha
  rw [p.iso.roots_eq, p'.iso.roots_eq, Rho.roots_prod, Rho.roots_prod, ha] at hv
  exact add_left_cancel hv

lemma realize (p : Peel i V A B) (h : Realization (standard K) ℓ E V) :
    Realization (standard K) ℓ E A ∧ Realization (standard K) ℓ E B := by
  have hr : ∀ᶠ v : FPlace K in cofinite, Rational E (V.roots v.arithFrob) := h.rational
  have ha : ∀ᶠ v : FPlace K in cofinite, Rational E (A.roots v.arithFrob) := by
    filter_upwards [hr, p.roots] with v hv r
    rw [← r]
    exact hv.tint _
  obtain ⟨l, r⟩ := prod_injections p.iso
  refine ⟨h.sub l ha, h.sub r ?_⟩
  filter_upwards [hr, ha] with v hv ha
  rw [p.iso.roots_eq, Rho.roots_prod] at hv
  exact hv.right ha

lemma smaller (p : Peel i V A B)
    {S X : Rho (Galois K)} (e : V.Iso (S.prod X)) (hs : Hue i S) (hd : 0 < S.dim) :
    B.dim < V.dim := by
  obtain ⟨v, r, hv⟩ := (p.roots.and hs.tint).exists
  rw [e.roots_eq, Rho.roots_prod, Multiset.filter_add, Multiset.filter_eq_self.mpr hv] at r
  have := congrArg Multiset.card r
  rw [Multiset.card_add, Rho.card_roots, Rho.card_roots] at this
  rw [p.iso.dim_eq, Rho.dim_prod, ← this]
  omega

end Peel

/-- Sorting argument for the mixed case. To show P holds of all
compatible pairs of realizations, it suffices to treat the pure
case (both pure after the same twist), provided P is closed under
taking direct sums. -/
lemma sort_induction {ℓ' : Nat.Primes} [Algebra ℚ_[ℓ'] ℂ]
    (h : Realization (standard K) ℓ E V) (h' : Realization (standard K) ℓ' E W)
    (ha : AgreeRoots (standard K) V W)
    (P : Rho (Galois K) → Rho (Galois K) → Prop)
    (pure : ∀ {V W}, Realization (standard K) ℓ E V → Realization (standard K) ℓ' E W →
      AgreeRoots (standard K) V W → ∀ i, Hue i V → Hue i W → P V W)
    (prod : ∀ {V W A B A' B' : Rho (Galois K)},
      V.Iso (A.prod B) → W.Iso (A'.prod B') → P A A' → P B B' → P V W) :
    P V W := by
  induction hn : V.dim using Nat.strong_induction_on generalizing V W with
  | h n ih =>
    by_cases hd : V.dim = 0
    · exact pure h h' ha 0 (.of_dim hd) (.of_dim (ha.dim_eq.symm.trans hd))
    obtain ⟨S, X, i, hs, e, hi⟩ := h.weighted.start h.semisimple hd
    obtain ⟨A, B, p⟩ := h.weighted.peel h.semisimple i
    obtain ⟨A', B', p'⟩ := h'.weighted.peel h'.semisimple i
    obtain ⟨ah, bh⟩ := p.realize h
    obtain ⟨ah', bh'⟩ := p'.realize h'
    obtain ⟨aa, ba⟩ := p.agree p' ha
    exact prod p.iso p'.iso (pure ah ah' aa i p.hue p'.hue)
      (ih _ ((p.smaller e hi hs).trans_eq hn) bh bh' ba rfl)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Monodromy
