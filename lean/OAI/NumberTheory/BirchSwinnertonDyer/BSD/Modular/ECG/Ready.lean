module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Launch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Proximity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.FrameBuild.FrameBuild
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SelmerLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalExtension

/-!
# Twisted elliptic launches and local alignment

Framed twists furnish launch data after normalization. In particular
we verify weak purity: if unramified at q ≠ p, then Frobenius
trace is not `±(q+1)`. Otherwise, for the underlying elliptic
representation before twisting, a nonzero vector would have finite
orbit locally; impossible by finiteness of local torsion.

We compare two launches made from elliptic curves close at q,
in a common residual frame (and twisted by a common character).
Combining purity with visibility of ramification on finite torsion,
the prescribed alignment condition follows there.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.ECG

open Common Filter Topology
open Nat (Primes)

variable {E : EC ℚ} {p q : Primes} {X : Start p} {ρ : GRep Gℚ ℤ_[p]}

open scoped LocalNorm in
private theorem fixed_zero {F : Type} [NontriviallyNormedField F] [LocalFld F]
    (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure F)
    (x : E.Tp p)
    (hx : ∀ᶠ g : GalAbs F in 𝓝 1, E.ρT p (GalAbs.restrict i g) x = x) :
    x = 0 := by
  obtain ⟨K,_,h⟩ := (krullTopology_mem_nhds_one_iff F (AlgebraicClosure F) _).mp hx
  obtain ⟨j,hj⟩ := GalAbs.embedding_surjective K.val
  let l := (j.restrictScalars ℚ).comp i
  have fixed (g : GalAbs K) : E.ρT p (GalAbs.restrict l g) x = x := by
    have e : GalAbs.restrict l g = GalAbs.restrict i (GalAbs.restrict j g) := by
      ext y
      apply l.injective
      refine (GalAbs.restrict_apply l g y).trans ?_
      symm
      exact (congrArg j (GalAbs.restrict_apply i _ y)).trans (GalAbs.restrict_apply j g _)
    rw [e]
    apply h
    apply (K.mem_fixingSubgroup_iff _).mpr
    intro y hy
    simpa only [hj] using! GalAbs.restrict_embedding j g ⟨y,hy⟩
  have := E.subsingleton_tpInv_loc p l
  exact congrArg Subtype.val (this.elim ⟨x,fixed⟩ 0)

open scoped Matrix

private theorem no_sign (hr : Framed E p ρ) (q : Primes) (v : Fin 2 → ℤ_[p])
    (h : ∀ g, ρ.loc q g *ᵥ v = v ∨ ρ.loc q g *ᵥ v = -v) : v = 0 := by
  have c : Continuous fun g => ρ.loc q g *ᵥ v :=
    (ρ.loc q).continuous.matrix_mulVec continuous_const
  have ev : ∀ᶠ g in 𝓝 1, ρ.loc q g *ᵥ v = v := by
    obtain hv|hv := eq_or_ne v (-v)
    · exact Eventually.of_forall fun g => (h g).elim id (·.trans hv.symm)
    filter_upwards [c.continuousAt.eventually_ne (by simpa using hv)] with g hg
    exact (h g).resolve_right hg
  obtain ⟨b,hb⟩ := hr
  obtain ⟨x,rfl⟩ := b.equivFun.surjective v
  have hx : x = 0 := by
    apply fixed_zero (ratPlace q).prolong
    filter_upwards [ev] with g hg
    apply b.equivFun.injective
    change ρ.loc q g *ᵥ (b.repr x) = _ at hg
    rw [GRep.loc_apply, ← hb, LinearMap.toMatrix_mulVec_repr] at hg
    exact hg
  rw [hx,map_zero]

-- Undoing the frame permutation to test equality with identity.
private theorem bend_one {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (ρ : GRep Gℚ R) (D : Quad) (g : Gℚ) :
    ρ.bend D g = 1 ↔ ρ g = ((D.gal g).val : R) • (1 : Mat R) := by
  rw [GRep.bend_apply, ← map_smul, map_eq_one_iff _ (AlgEquiv.injective _)]
  rcases Int.units_eq_one_or (D.gal g) with h | h <;> simp [h, neg_eq_iff_eq_neg]

private theorem has_sign (A : Mat ℤ_[p]) (h : A.trace ^ 2 = (A.det + 1)^2) :
    ∃ v ≠ 0, A *ᵥ v = v ∨ A *ᵥ v = -v := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · have : (A-1).det = 0 := by
      simp [Matrix.det_fin_two, Matrix.trace_fin_two] at *
      linear_combination -h
    obtain ⟨v,hv,e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr this
    exact ⟨_,hv,.inl (by simpa [Matrix.sub_mulVec, sub_eq_zero] using e)⟩
  · have : (A+1).det = 0 := by
      simp [Matrix.det_fin_two, Matrix.trace_fin_two] at *
      linear_combination h
    obtain ⟨v,hv,e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr this
    exact ⟨_,hv,.inr (by simpa [Matrix.add_mulVec, eq_neg_iff_add_eq_zero] using e)⟩

private theorem pure (hr : Framed E p ρ) (D : Quad) (hq : q ≠ p)
    (hu : (ρ.bend D).UnramAt q) :
    (ρ.bend D).tr (Frob q) ^ 2 ≠ (q.val + 1 : ℤ_[p]) ^ 2 := by
  intro h
  rw [GRep.bend_tr,mul_pow,sign_sq,one_mul] at h
  obtain ⟨v,hv,e⟩ := has_sign (ρ.loc q (Fq q)) (by rw [(hr.cyclo.loc q).Fq hq]; exact h)
  apply hv
  apply no_sign hr q
  intro g
  induction g using GalAbs.local_induction with
  | inertia i hi =>
    rw [GRep.loc_apply, (bend_one _ D (loc q i)).mp (hu i hi)]
    rcases Int.units_eq_one_or (D.gal (loc q i)) with h|h <;> simp [h,Matrix.neg_mulVec]
  | frob => exact e
  | mul _ _ h1 h2 =>
    rw [map_mul, ← Matrix.mulVec_mulVec]
    rcases h2 with h2|h2
    · rwa [h2]
    · rcases h1 with h1|h1 <;> simp [h2,h1,Matrix.mulVec_neg]
  | closed =>
    have c : Continuous fun g => ρ.loc q g *ᵥ v :=
      (ρ.loc q).continuous.matrix_mulVec continuous_const
    exact (isClosed_eq c continuous_const).union (isClosed_eq c continuous_const)

theorem launch (hr : Framed E p ρ) (h : X.Restore ρ)
    {D : Quad} (hm : (X.bend D).Mild) :
    (X.bend D).Launch (ρ.bend D) where
  mild := hm
  restore := h.bend D
  pure _ := pure hr D
  finite := by
    filter_upwards [show ∀ᶠ q in cofinite, q ≠ p by simp,
      E.degree_eventually,show ∀ᶠ q in cofinite, q ∉ D.S by simp]
      with q hp hd hq
    rwa [GRep.bend_unram_iff _ _ hq, ← hr.degree_two hp]

private theorem transport (d : ℕ) (A B : Mat (ZMod d)) (c : ZMod d)
    (e : (Fin 2 → ZMod d) ≃+ (Fin 2 → ZMod d))
    (h : ∀ v, e (A *ᵥ v) = B *ᵥ e v) :
    A.trace = B.trace ∧ (B = c • (1 : Mat (ZMod d)) → A = c • (1 : Mat (ZMod d))) := by
  let f := LinearEquiv.ofBijective (e.toAddMonoidHom.toZModLinearMap d) e.bijective
  have hf (v) : f (A *ᵥ v) = B *ᵥ f v := h v
  constructor
  · have he : f.conj A.toLin' = B.toLin' := by
      apply LinearMap.ext
      intro v
      change f (A *ᵥ f.symm v) = B *ᵥ v
      rw [hf,f.apply_symm_apply]
    rw [← Matrix.trace_toLin'_eq A, ← Matrix.trace_toLin'_eq B, ← he, LinearMap.trace_conj']
  · intro hb
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    change A *ᵥ v = _ *ᵥ v
    apply f.injective
    rw [hf,hb]
    simp [Matrix.smul_mulVec]

open Switch

@[expose] def Stable (B : Brief ℚ) (q : Primes) (P : Brief ℚ → Prop) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ B' : Brief ℚ,
    ‖(B.a : ℚ_[q]) - B'.a‖ < ε → ‖(B.b : ℚ_[q]) - B'.b‖ < ε → P B'

variable {B : Brief ℚ}

private theorem Stable.mono {P Q} (h : Stable B q P)
    (hf : ∀ B', P B' → Q B') : Stable B q Q := by
  obtain ⟨ε,hε,h⟩ := h
  exact ⟨_,hε,fun B' ha hb => hf _ (h _ ha hb)⟩

private theorem Stable.and {P Q} (h : Stable B q P) (k : Stable B q Q) :
    Stable B q (fun B' => P B' ∧ Q B') := by
  obtain ⟨ε,hε,h⟩ := h
  obtain ⟨δ,hδ,k⟩ := k
  exact ⟨_,lt_min hε hδ,fun B' ha hb =>
    ⟨h _ (lt_min_iff.mp ha).1 (lt_min_iff.mp hb).1,
      k _ (lt_min_iff.mp ha).2 (lt_min_iff.mp hb).2⟩⟩

local notation "red" => PadicInt.toZModPow (p := p)

open TorScope in
private theorem near (h : Framed B.ec p ρ) (q : Primes) (g : Gq q) (n : ℕ) (c : ℤ_[p]) :
    Stable B q fun B' => ∀ η, Framed B'.ec p η →
      red n (ρ.tr (loc q g)) = red n (η.tr (loc q g)) ∧
      (η (loc q g) = c • (1 : Mat ℤ_[p]) →
        (ρ (loc q g)).map (red n) = (c • (1 : Mat ℤ_[p])).map (red n)) := by
  obtain ⟨_,hε,h'⟩ := proximity B q (p.val ^ n) (pow_pos p.prop.pos _)
  refine ⟨_,hε,fun B' ha hb η k => ?_⟩
  obtain ⟨e,he⟩ := h' B' ha hb
  obtain ⟨b,hb⟩ := h
  obtain ⟨b',hb'⟩ := k
  obtain ⟨f,hf⟩ := FrameBuild.torsion_power b n
  obtain ⟨f',hf'⟩ := FrameBuild.torsion_power b' n
  simp only [hb] at hf
  simp only [hb'] at hf'
  obtain ⟨ht,hs⟩ := transport _ ((ρ (loc q g)).map (red n)) ((η (loc q g)).map (red n))
    (red n c) ((f.trans e).trans f'.symm) (fun v => by
      apply f'.injective
      apply Subtype.ext
      simp only [AddEquiv.trans_apply, hf', AddEquiv.apply_symm_apply]
      exact he g _ _ (hf _ v))
  refine ⟨by simpa [GRep.tr,Matrix.trace_fin_two] using ht,fun eq => ?_⟩
  rw [eq] at hs
  have ee : (c • (1 : Mat ℤ_[p])).map (red n) = red n c • (1 : Mat _) := by
    ext i j
    by_cases hij : i=j <;> simp [hij]
  rw [ee] at hs ⊢
  exact hs rfl

private theorem pin (h : Framed B.ec p ρ) (D : Quad) (q : Primes) (y : ℤ_[p]) :
    Stable B q fun B' => ∀ η, Framed B'.ec p η →
      (η.bend D).tr (Frob q) = y → (ρ.bend D).tr (Frob q) = y := by
  have : ∃ n, red n ((ρ.bend D).tr (Frob q)) = red n y → (ρ.bend D).tr (Frob q) = y := by
    by_contra! he
    exact (he 0).2 (PadicInt.ext_of_toZModPow.mp fun n => (he n).1)
  obtain ⟨n,hn⟩ := this
  apply (near h q (Fq q) n 0).mono
  intro B' hb η hf hy
  apply hn
  rw [← hy,GRep.bend_tr,GRep.bend_tr,map_mul,map_mul]
  exact congrArg _ (hb η hf).1

private theorem ramified (h : Framed B.ec p ρ) (D : Quad) (q : Primes) :
    Stable B q fun B' => ∀ η, Framed B'.ec p η →
      (η.bend D).UnramAt q → (ρ.bend D).UnramAt q := by
  by_cases hu : (ρ.bend D).UnramAt q
  · exact ⟨1,zero_lt_one,fun _ _ _ _ _ _ => hu⟩
  simp only [GRep.UnramAt,GRep.Unram,GRep.loc_apply,bend_one] at hu
  push Not at hu
  obtain ⟨i,hi,he⟩ := hu
  let c : ℤ_[p] := (D.gal (loc q i)).val
  have : ∃ n, (ρ (loc q i)).map (red n) ≠ (c • (1 : Mat ℤ_[p])).map (red n) := by
    by_contra! hm
    apply he
    ext a b
    exact PadicInt.ext_of_toZModPow.mp fun n => congrArg (· a b) (hm n)
  obtain ⟨n,hn⟩ := this
  apply (near h q i n c).mono
  intro B' hb η hf he'
  exact False.elim (hn ((hb η hf).2 ((bend_one ..).mp (he' i hi))))

/-- At any place requiring alignment off p, a sufficiently close second
launch gives alignment without jump. -/
theorem align (h : Framed B.ec p ρ) (D : Quad) (X : Start p) (q : Primes) :
    Stable B q fun B' => ∀ η, Framed B'.ec p η → X.Restore (η.bend D) →
      q ≠ p → X.r.UnramAt q →
      ((ρ.bend D).UnramAt q ↔ (η.bend D).UnramAt q) ∧
        (¬ (ρ.bend D).UnramAt q → (ρ.bend D).tr (Frob q) = (η.bend D).tr (Frob q)) := by
  let y : ℤ_[p] := q.val + 1
  apply ((ramified h D q).and ((pin h D q y).and (pin h D q (-y)))).mono
  rintro B' ⟨hr,h₁,h₂⟩ η hf hs hp hu
  by_cases hη : (η.bend D).UnramAt q
  · have hρ := hr _ hf hη
    exact ⟨iff_of_true hρ hη, fun hn => (hn hρ).elim⟩
  have t := hs.tr_plain hp hu hη
  have ts : (ρ.bend D).tr (Frob q) = (η.bend D).tr (Frob q) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp t with e | e
    · exact (h₁ _ hf e).trans e.symm
    · exact (h₂ _ hf e).trans e.symm
  rw [← ts] at t
  exact ⟨iff_of_false (fun hu => pure h D hp hu t) hη,fun _ => ts⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.ECG
