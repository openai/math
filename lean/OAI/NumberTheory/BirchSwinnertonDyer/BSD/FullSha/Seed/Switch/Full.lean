module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Switch.Index
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Switch.Groove

/-!
# From one form to spanning corrections

Proof of fullness given one good form and box scalings. Pull it back by all
elements of the twisted action. The locus where it and all those translates
vanish is invariant, so if nonempty, the index lemma would contradict
the period. Fullness then follows from Macaulay.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2

namespace Seed.Switch

open MvPolynomial

variable {X : Surface} {F : Level} {m : ℕ} {p : Nat.Primes}
  {x : Fin m → Above p → X.Pt} {d k l : ℕ} {B H : ℝ}
  {f : Poly X.I}

def Initial (F : Level) (x : Fin m → Above p → X.Pt) (l k : ℕ) (B : ℝ) : Prop :=
  ∃ f : Poly X.I, f.IsHomogeneous l ∧ Based F.toIntermediateField f ∧
    Small B f ∧ (∀ i u, Groove u (x i u) k f) ∧
    ∃ y z, X.Coords y z ∧ f.eval z ≠ 0

def Scaled (F : Level) (y : X.Pt) (n : ℕ) (H : ℝ) : Prop :=
  ∃ w a, X.Coords y w ∧ (∀ i, w i ∈ F.toIntermediateField) ∧
    a ≠ 0 ∧ a ∈ F.toIntermediateField ∧ Box y w a n H

structure Correction (F : Level) (x : Fin m → Above p → X.Pt) (d k : ℕ)
    (H : ℝ) (f : Poly X.I) : Prop where
  hom : f.IsHomogeneous d
  based : Based F.toIntermediateField f
  small : Small H f
  tube i u : TubeZero u (x i u) k f

lemma Correction.monomial_mul (h : Correction F x d k H f) (n : X.I →₀ ℕ) :
    Correction F x (n.degree+d) k H (monomial n 1 * f) where
  hom := (hom_monomial rfl 1).mul h.hom
  based := .mul (.monomial F.toIntermediateField.one_mem n) h.based
  small := h.small.monomial_mul n
  tube i u := by
    intro y y' hy hy' z z' hz hz' t ht ht' he
    rw [map_mul, map_mul, ← one_mul ((p : ℝ)⁻¹ ^ k)]
    apply PairBound.mul _ (h.tube i u y y' hy hy' z z' hz hz' t ht ht' he)
    refine (CoeffBound.monomial (by simp) n).pair_eval ht.le fun j =>
      ⟨hz.small j,hz'.small j,(he j).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (radius_lt p).le ht.le

lemma full_of_free {D} (hD : 0 < D) (hd : X.n * D ≤ d)
    (h : ∀ z, z ≠ 0 → ∃ n f, (n ≤ D ∧ Correction F x n k H f) ∧ f.eval z ≠ 0) :
    Full F x d k H := by
  have hd' : Fintype.card X.I * D ≤ d := by simpa [Surface.I]
  refine (macaulay (S := fun n f => n ≤ D ∧ Correction F x n k H f) hD hd'
    (fun _ _ h => ⟨h.2.hom, h.1⟩) h).trans (Submodule.span_mono ?_)
  rintro _ ⟨_,_,⟨_,hf⟩,n,he,rfl⟩
  subst d
  have hc := hf.monomial_mul n
  exact ⟨hc.hom,hc.based,hc.small,hc.tube⟩

def EqCost (E : Equations X) (H : ℝ) : Prop :=
  ∀ f ∈ E.set, Small H f

lemma EqCost.mono {E : Equations X} (h : EqCost E H) (hle : H ≤ B) : EqCost E B :=
  fun f hf => (h f hf).mono hle

lemma eqCost (E : Equations X) : ∃ H, EqCost E H := by
  choose v hv using fun f : E.set => E.small f.2
  have := E.finite.fintype
  obtain ⟨C,hC⟩ := (Set.finite_range v).bddAbove
  exact ⟨C,fun f hf => (hv ⟨f,hf⟩).mono (hC ⟨_,rfl⟩)⟩

lemma eq_correction {E : Equations X} (hF : X.K ≤ F)
    (h : EqCost E H) (hf : f ∈ E.set) :
    Correction F x E.d k H f where
  hom := E.hom hf
  based := (E.based hf).mono (Level.le_iff.mp hF)
  small := h f hf
  tube i u := by
    intro y y' _ _ z z' hz hz' t ht _ _
    have hv := equations_vanish (Z := Set.univ) E hf
    rw [hv (Set.mem_univ _) hz.coords, hv (Set.mem_univ _) hz'.coords]
    exact .zero ht.le (pow_nonneg (radius_pos p).le _)

lemma based_map (hf : Based F.toIntermediateField f) (σ : GQ) :
    Based F.toIntermediateField (map σ.toRingHom f) := by
  intro n
  let a : F := ⟨_,hf n⟩
  rw [coeff_map]
  change σ (a : Qbar) ∈ _
  rw [← Level.coe_res]
  exact (F.res σ a).property

namespace Twist

variable (t : Twist X) (G : Subgroup GQ)

def locus (f : Poly X.I) : Set X.Pt :=
  {y | ∀ σ : Gal X.K, σ.val ∈ G → f.eval (X.coords (t.go σ y)) = 0}

lemma map_locus {σ : Gal X.K} (hσ : σ.val ∈ G) :
    Set.MapsTo (t.go σ) (t.locus G f) (t.locus G f) := by
  intro y hy τ hτ
  rw [← go_mul]
  exact hy _ (G.mul_mem hτ hσ)

lemma stable_locus {σ : Gal X.K} (hσ : σ.val ∈ G) :
    t.Stable (t.locus G f) σ := by
  intro y
  refine ⟨fun hy => ?_, fun hy => map_locus t G hσ hy⟩
  have := t.map_locus G (σ := σ⁻¹) (G.inv_mem hσ) hy
  rwa [go_inv_go] at this

lemma proper (hf : f.IsHomogeneous l) {y z} (hz : X.Coords y z) (hne : f.eval z ≠ 0) :
    t.locus G f ≠ Set.univ := by
  intro he
  have hy : y ∈ t.locus G f := he.symm ▸ Set.mem_univ y
  have hn := hy 1 G.one_mem
  rw [go_one] at hn
  exact hne ((eval_coords_iff hf (X.coords_spec _) hz).mp hn)

lemma act_go_inv (σ y) : X.act σ (t.go σ⁻¹ y) = y + -t.c σ := by
  rw [← sub_eq_add_neg]
  exact eq_sub_of_add_eq (t.go_go_inv σ y)

lemma vanish_pull_iff (L : Laws X) (hl : 0 < l) (hf : f.IsHomogeneous l)
    {σ} {w} (hw : X.Coords (-t.c σ) w) {a} (ha : a ≠ 0)
    {y z} (hz : X.Coords y z) :
    (∀ j, (pull L (map σ.val.toRingHom f) w a j).eval z = 0) ↔
      f.eval (X.coords (t.go σ⁻¹ y)) = 0 := by
  have hv := (X.coords_spec (t.go σ⁻¹ y)).act σ
  rw [act_go_inv] at hv
  rw [pull_vanish L (hf.map _) hl hz hw hv ha]
  conv_rhs => rw [← map_eq_zero σ.val.toRingHom, map_eval]
  rfl

lemma groove_map (hg : ∀ i u, Groove u (x i u) k f) {σ : Gal X.K}
    (he : ∀ i u, x i (σ.val • u) = t.go σ (x i u)) (i u) :
    Groove u (x i u + -t.c σ) k (map σ.val.toRingHom f) := by
  obtain ⟨v,rfl⟩ : ∃ v : Above p, σ.val • v = u := ⟨_,smul_inv_smul _ _⟩
  rw [he, go, add_neg_cancel_right]
  exact (hg i v).act σ

end Twist

/-- Fullness criterion. The form from `Initial` has degree l, the spanning
takes place in (higher) degree d. `D` and `c` are fixed constants; `B` is
the log-house needed for the initial form; `A` the cost of representing
the translating points, in degree L.e*l. -/
theorem full {A D : ℝ} {c : ℕ} (E : Equations X) (L : Laws X)
    (hL : LawCost L D) (hi : IndexLemma X c) (hF : X.K ≤ F)
    (good : X.Good p) (t : Twist X) (G : Subgroup GQ)
    (hl : 0 < l) (hd : X.n * (E.d + L.d*l) ≤ d)
    (init : Initial F x l k B)
    (equiv : ∀ σ : Gal X.K, σ.val ∈ G → ∀ i u, x i (σ.val • u) = t.go σ (x i u))
    (period : ∀ T : Set X.Pt, T.Finite → T.Nonempty →
      (∀ σ : Gal X.K, σ.val ∈ G → ∀ y ∈ T, t.go σ y ∈ T) → (L.d*l+2)^c < T.ncard)
    (scaled : ∀ σ : Gal X.K, σ.val ∈ G → Scaled F (-t.c σ) (L.e*l) A)
    (hE : EqCost E H) (hH : A + (B + l*(D + X.n)) ≤ H) :
    Full F x d k H := by
  obtain ⟨f,hh,hb,hs,hg,_,_,hv,hn⟩ := init
  let Z := t.locus G f
  have sep (y z) (hy : y ∉ Z) (hz : X.Coords y z) :
      ∃ f', Correction F x (L.d*l) k H f' ∧ Vanish Z f' ∧ f'.eval z ≠ 0 := by
    obtain ⟨τ,hτ⟩ := not_forall.mp hy
    obtain ⟨hτ,hn⟩ := Classical.not_imp.mp hτ
    let σ := τ⁻¹
    have hσ : σ.val ∈ G := G.inv_mem hτ
    obtain ⟨w,a,hw,hw',ha,ha',hbox⟩ := scaled σ hσ
    have he := t.vanish_pull_iff L hl hh hw ha hz
    rw [show σ⁻¹ = τ by simp [σ]] at he
    obtain ⟨j,hj⟩ := not_forall.mp (mt he.mp hn)
    have hh' := hh.map σ.val.toRingHom
    refine ⟨_, ⟨hom_pull L hh' .., based_pull L (Level.le_iff.mp hF) (based_map hb _)
      hw' ha' j, (small_pull L hL hh' (hs.act _) hbox j).mono hH, ?_⟩, ?_, hj⟩
    · intro i u
      exact pull_tubeZero L good hh' (t.groove_map hg (equiv σ hσ) i u) hbox j
    · intro y' z' hy' hz'
      exact (t.vanish_pull_iff L hl hh hw ha hz').mpr (hy' _ (G.inv_mem hσ)) j
  have hc : Cut X (L.d*l) Z :=
    cut_of fun y z hy hz =>
      let ⟨_,hf,hv,hn⟩ := sep y z hy hz
      ⟨_,hf.hom,hv,hn⟩
  have hempty : ¬Z.Nonempty := by
    intro h
    obtain ⟨T,hT,hne,hcard,hact⟩ := hi t (Nat.mul_pos L.dpos hl) Z hc
      (t.proper G hh hv hn) h
    exact (period T hT hne fun σ hσ => hact σ (t.stable_locus G hσ)).not_ge hcard
  refine full_of_free (by have := E.pos; omega) hd ?_
  intro z hz
  by_cases hx : ∃ y, X.Coords y z
  · obtain ⟨y,hy⟩ := hx
    obtain ⟨_,hf,_,hn⟩ := sep y z (fun h => hempty ⟨y,h⟩) hy
    exact ⟨_,_,⟨Nat.le_add_left ..,hf⟩,hn⟩
  · rw [← E.locus hz] at hx
    push Not at hx
    obtain ⟨_,hf,hn⟩ := hx
    exact ⟨_,_,⟨Nat.le_add_right ..,eq_correction hF hE hf⟩,hn⟩

end Seed.Switch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
