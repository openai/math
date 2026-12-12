import OAI.Geometry.Manifold.Sard
import OAI.Geometry.Skein.FramedFamily.SmoothExtension

/-!
Almost every parameter gives a regular slice of a transverse family. Local perturbations can
preserve prescribed jets.
-/

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology

open MeasureTheory Measure

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def haarAE : Filter E := by
  borelize E
  exact ae addHaar

instance : CountableInterFilter (haarAE E) := by
  borelize E
  unfold haarAE
  infer_instance

variable {E}

lemma haarAE_frequently {p : E → Prop} (h : ∀ᶠ x in haarAE E, p x) (y : E) :
    ∃ᶠ x in 𝓝 y, p x := by
  borelize E
  exact fun a => (addHaar.measure_pos_of_mem_nhds a).ne' h

instance : (haarAE E).NeBot := by
  borelize E
  exact ae_neBot.mpr (NeZero.ne addHaar)

/-- A bad set has parameter-image zero if locally so. -/
lemma haarAE_local {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    (bad : X → Prop) (f : X → E)
    (h : ∀ x, bad x → ∃ s ∈ 𝓝 x, ∀ᶠ p in haarAE E, ∀ y ∈ s, bad y → f y ≠ p) :
    ∀ᶠ p in haarAE E, ∀ y, bad y → f y ≠ p := by
  borelize E
  have a := Manifold.Sard.image_null_of_locally_null addHaar f {x | bad x} (by
    intro x hx
    obtain ⟨s, hs, hp⟩ := h x hx
    refine ⟨s, hs, measure_mono_null ?_ hp⟩
    rintro _ ⟨y, ⟨hy, by'⟩, rfl⟩ n
    exact n _ hy by' rfl)
  exact eventually_of_mem (compl_mem_ae_iff.mpr a)
    fun _ hp y hy e => hp ⟨y, hy, e⟩

lemma haarAE_patch {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    {good : E → X → Prop}
    (h : ∀ p x, ¬ good p x → ∃ s ∈ 𝓝 (p, x), ∀ᶠ q in haarAE E, ∀ y, (q, y) ∈ s → good q y) :
    ∀ᶠ p in haarAE E, ∀ x, good p x := by
  refine (haarAE_local (fun z : E × X => ¬ good z.1 z.2) Prod.fst ?_).mono
    (fun p hp x => not_not.mp fun n => hp (p, x) n rfl)
  rintro ⟨p, x⟩ n
  obtain ⟨s, hs, d⟩ := h p x n
  refine ⟨s, hs, d.mono ?_⟩
  rintro q hq y hy ny rfl
  exact ny (hq _ hy)

variable {k m n : ℕ} (dim : Module.finrank ℝ E = k)
open Skein TangleCategory

theorem haarAE_regular (M : OpenManifold m) [SecondCountableTopology M.X] (f : M.X → E) :
    ∀ᶠ p in haarAE E, ∀ x, f x = p → SmoothAt M (.self E dim) f x →
      Surjective (derivAt M (.self E dim) f x) := by
  borelize E
  refine (haarAE_local (fun x => SmoothAt M (.self E dim) f x ∧ ¬ Surjective
        (derivAt M (.self E dim) f x)) f ?_).mono
    (fun p hp x e sx => not_not.mp fun ns => hp x ⟨sx, ns⟩ e)
  rintro x ⟨sx, _⟩
  obtain ⟨c, hc⟩ : ∃ c : PartialDiffeo M (TangleCategory.Euclidean m), x ∈ c.source :=
    M.atlas.exists_euclidean_chart x
  let g := f ∘ c.symm
  let u := {z | SmoothAt (TangleCategory.Euclidean m) (.self E dim) g z}
  have o : IsOpen u := isOpen_iff_mem_nhds.mpr fun _ h => SmoothAt.near h
  have hp := Manifold.Sard.measure_critical_values_zero addHaar g u o (fun y hy =>
    ((smoothAt_self_iff _ _ _ _).mp hy).self_of_nhds)
  refine ⟨_, c.open_source.mem_nhds hc, eventually_of_mem (compl_mem_ae_iff.mpr hp) ?_⟩
  rintro p h y hy ⟨sy, n⟩ rfl
  have e : c.symm (c y) = y := c.left_inv hy
  rw [← e] at sy n
  have sc := (localDiffeoAt_partialDiffeo c.symm (c.map_source hy)).smoothAt
  refine h ⟨c y, ⟨sy.comp sc, ?_⟩, congrArg f e⟩
  change ¬ Surjective _
  erw [← d_self (TangleCategory.Euclidean m).atlas.dim dim, sy.d_comp sc]
  exact fun sur => n (Surjective.of_comp sur)

variable {P : OpenManifold k} {M : OpenManifold m} {N : OpenManifold n}

lemma SmoothAt.surjective_slice_of {p : P.X} {x : M.X} {f : P.X × M.X → N.X}
    (hf : SmoothAt (P.prod M) N f (p, x)) (sur : Surjective (derivAt (P.prod M) N f (p, x)))
    {l} {Z : OpenManifold l} {z : Z.X} {g : Z.X → P.X × M.X}
    (hz : g z = (p, x)) (hg : SmoothAt Z (P.prod M) g z)
    {y} (e : f ∘ g =ᶠ[𝓝 z] fun _ => y)
    (hs : Surjective (derivAt Z P (Prod.fst ∘ g) z)) :
    Surjective (derivAt M N (fun a => f (p, a)) x) := by
  intro v
  obtain ⟨⟨b, w⟩, rfl⟩ := sur v
  rw [smoothAt_fst.d_comp hg, d_fst] at hs
  obtain ⟨t, ht⟩ := hs b
  let u := derivAt Z (P.prod M) g z t
  refine ⟨w - u.2, ?_⟩
  have eu :
      ((0, w - u.2) : ModelSpace (P.prod M)) = @HSub.hSub (ModelSpace (P.prod M))
        (ModelSpace (P.prod M)) (ModelSpace (P.prod M)) _ (b, w) u :=
    Prod.ext (sub_eq_zero.mpr ht.symm).symm rfl
  rw [hf.d_slice, eu, map_sub]
  rw [← hz] at hf ⊢
  rw [show derivAt (P.prod M) N f (g z) u = 0 from DFunLike.congr_fun
    ((hf.d_comp hg).symm.trans ((d_congr e).trans (d_const _))) t, sub_zero]

variable (M N) [SecondCountableTopology M.X]

theorem haarAE_slice (f : E × M.X → N.X) (y : N.X) :
    ∀ᶠ p in haarAE E, ∀ x, f (p, x) = y →
      SmoothAt ((OpenManifold.self E dim).prod M) N f (p, x) →
      Surjective (derivAt ((OpenManifold.self E dim).prod M) N f (p, x)) →
      Surjective (derivAt M N (fun a => f (p, a)) x) := by
  apply haarAE_patch
  intro p x nbad
  push Not at nbad
  obtain ⟨e, hf, s, _⟩ := nbad
  obtain ⟨k', h⟩ := hf.split s
  let Z := TangleCategory.Euclidean (k + m - n)
  let g := fun z : Z.X => h.inv (z, y)
  have a := h.continuous.eventually (h.localDiffeoAt_inv.smoothAt.near.and h.right.eventually_nhds)
  refine ⟨_, h.left.and a, (haarAE_regular dim Z (Prod.fst ∘ g)).mono ?_⟩
  rintro q hq t ⟨hz, hz', eq⟩ ey ht st
  let z := k' (q, t)
  change h.inv (k' (q, t), f (q, t)) = (q, t) at hz
  dsimp only at hz' eq
  rw [ey] at hz hz' eq
  have sg : SmoothAt Z ((OpenManifold.self E dim).prod M) g z :=
    hz'.comp (A := Z) (B := Z.prod N) (x := z) (f := fun w => (w, y)) (smoothAt_id.pair (smoothAt_const _))
  refine ht.surjective_slice_of (y := y) st hz sg ?_ (hq z (congrArg Prod.fst hz) sg.fst)
  exact ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually eq).mono
    fun _ e => congrArg Prod.snd e

theorem haarAE_avoid {good : E → M.X → Prop}
    (h : ∀ p x, ¬ good p x →
      ∃ (n : ℕ) (_ : m < n) (N : OpenManifold n) (f : E × M.X → N.X),
        SmoothAt ((OpenManifold.self E dim).prod M) N f (p, x) ∧
        Surjective (derivAt ((OpenManifold.self E dim).prod M) N f (p, x)) ∧
        ∀ᶠ z in 𝓝 (p, x), ¬ good z.1 z.2 → f z = f (p, x)) :
    ∀ᶠ p in haarAE E, ∀ x, good p x := by
  apply haarAE_patch
  intro p x hp
  obtain ⟨n, hm, N, f, hf, s, l⟩ := h p x hp
  refine ⟨_, (l.and hf.near).and (hf.surjective_near s),
    (haarAE_slice dim M N f (f (p, x))).mono ?_⟩
  rintro q hq y ⟨⟨e, t⟩, r⟩
  by_contra bad
  have k := LinearMap.finrank_le_finrank_of_surjective
    (show Surjective (derivAt M N (fun a => f (q, a)) y).toLinearMap from hq y (e bad) t r)
  rw [M.atlas.dim, N.atlas.dim] at k
  exact hm.not_ge k

end

end OAI.Geometry.Skein.FramedFamily

/-! Local finite-dimensional perturbations for smooth general position. -/

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology
open scoped ContDiff
open Skein TangleCategory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {a b : ℕ} (A : OpenManifold a) (B : OpenManifold b)

def SameJet (f g : A.X → B.X) (y : A.X) :=
  g y = f y ∧ (SmoothAt A B f y → derivAt A B g y = derivAt A B f y)

/-- Freedom to vary a map and its derivative. -/
structure PerturbationAt (s : Set A.X) (n : ℕ) (g : E → A.X → B.X) (p : E) : Prop where
  smoothAt (x : A.X) : x ∈ s → SmoothAt ((vec E).prod A) B (uncurry g) (p, x)
  move (x : A.X) : x ∈ s → ∀ (L : Finset A.X), L.card ≤ n → x ∉ L → ∀ v : ModelSpace B,
    ∃ q : E, derivAt (vec E) B (fun r => g r x) p q = v ∧
      ∀ t : ℝ, ∀ y ∈ L, SameJet A B (g p) (g (p+t • q)) y
  varyDerivative (x : A.X) : x ∈ s → ∀ (L : Finset A.X), L.card ≤ n → x ∉ L →
    ∀ w : ModelSpace A, w ≠ 0 → ∀ v : ModelSpace B,
      ∃ q : E, ∀ t : ℝ,
        g (p+t • q) x = g p x ∧
        derivAt A B (g (p+t • q)) x w = derivAt A B (g p) x w + t • v ∧
        ∀ y ∈ L, SameJet A B (g p) (g (p+t • q)) y

structure Perturbation (f : A.X → B.X) (s : Set A.X) (n : ℕ) (g : E → A.X → B.X) : Prop where
  zero : g 0 = f
  fixed (p : E) (x : A.X) : x ∉ s → g p x = f x
  smoothAt : ∀ᶠ p in 𝓝 0, ∀ x, SmoothAt A B f x → SmoothAt ((vec E).prod A) B (uncurry g) (p, x)
  perturbation : ∀ᶠ p in 𝓝 0, PerturbationAt A B s n g p

end

end OAI.Geometry.Skein.FramedFamily

/-! Build a `Perturbation` by smooth polynomial perturbation in surrounding vector spaces. -/

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology
open scoped ContDiff
open Skein TangleCategory

namespace JetInterpolation
open ContinuousLinearMap

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

omit [FiniteDimensional ℝ E] in
private lemma clip {x : E} {n : ℕ} (S : Finset E) (hs : S.card ≤ n+1) (hx : x ∉ S) :
    ∃ (L : ℝ × E →L[ℝ] ℝ) (T : Finset E), L (1, x) = 1 ∧ T.card ≤ n ∧ x ∉ T ∧
      ∀ y ∈ S, y ∈ T ∨ L (1, y) = 0 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨y,hy⟩
  · refine ⟨fst .., ∅, rfl, ?_, by simp, by simp⟩
    simp
  obtain ⟨f, h⟩ := SeparatingDual.exists_eq_one (R := ℝ)
    (sub_ne_zero.mpr (show x ≠ y from fun e => hx (e ▸ hy)))
  refine ⟨f.comp (snd ..) - (f y) • fst .., S.erase y, ?_, ?_,
    fun hx' => hx (Finset.mem_of_mem_erase hx'), ?_⟩
  · simpa [map_sub] using h
  · rw [Finset.card_erase_of_mem hy]; omega
  intro z hz
  by_cases e : z = y
  · subst z; right; simp
  left; exact Finset.mem_erase.mpr ⟨e, hz⟩

private def euclideanEquiv (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] :
    Skein.Euclidean (Module.finrank ℝ G) ≃L[ℝ] G :=
  .ofFinrankEq (TangleCategory.Euclidean _).atlas.dim

private lemma exists_affine_family (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    ∃ (k : ℕ) (w : E → Skein.Euclidean k →L[ℝ] F), ContDiff ℝ ∞ w ∧
      ∀ L : ℝ × E →L[ℝ] F, ∃ p, ∀ z, w z p = L (1, z) := by
  have d : ContDiff ℝ ∞ (fun z : E => ((1 : ℝ), z)) := contDiff_const.prodMk contDiff_id
  let e := euclideanEquiv (ℝ × E →L[ℝ] F)
  refine ⟨_, _, ((apply ℝ F).contDiff.comp d).clm_comp (contDiff_const
        (c := e.toContinuousLinearMap)), ?_⟩
  refine fun L => ⟨e.symm L, fun z => ?_⟩
  change e (e.symm L) (1, z) = _
  rw [e.apply_symm_apply]

private lemma exists_jet_family (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (n : ℕ) :
    ∃ (k : ℕ) (w : E → Skein.Euclidean k →L[ℝ] F), ContDiff ℝ ∞ w ∧
      ∀ (x : E) (S : Finset E), S.card ≤ n → x ∉ S →
        ∃ c : E → ℝ, ContDiff ℝ ∞ c ∧ c x = 1 ∧ (∀ y ∈ S, c y = 0) ∧
          ∀ L : ℝ × E →L[ℝ] F,
            ∃ p, ∀ z, w z p = c z • c z • L (1, z) := by
  have d : ContDiff ℝ ∞ (fun z : E => ((1 : ℝ), z)) := contDiff_const.prodMk contDiff_id
  induction n with
  | zero =>
    obtain ⟨k, w, hw, H⟩ := exists_affine_family E F
    refine ⟨k, w, hw, ?_⟩
    rintro x S hc _
    simp only [Nat.le_zero, Finset.card_eq_zero] at hc
    subst S
    refine ⟨fun _ => 1, contDiff_const, rfl, by simp, ?_⟩
    simpa using H
  | succ n ih =>
    obtain ⟨k, w, ds, we⟩ := ih
    obtain ⟨k₁, w₁, d₁, h₁⟩ := exists_affine_family E (Skein.Euclidean k)
    obtain ⟨k₂, w₂, d₂, h₂⟩ := exists_affine_family E (Skein.Euclidean k₁)
    refine ⟨k₂, _, ds.clm_comp (d₁.clm_comp d₂), ?_⟩
    intro x S hs hx
    obtain ⟨L, T, hx', ht, hx, hST⟩ := clip S hs hx
    obtain ⟨c, cd, hxc, hc, h⟩ := we x T ht hx
    refine ⟨fun z => L (1, z) * c z, (L.contDiff.comp d).mul cd, by simp [hx', hxc], ?_, ?_⟩
    · intro y hy
      exact (hST y hy).elim (fun a => mul_eq_zero_of_right _ (hc y a))
        (fun a => mul_eq_zero_of_left a _)
    intro l
    obtain ⟨p, hp⟩ := h l
    obtain ⟨p₁, hp₁⟩ := h₁ (L.smulRight p)
    obtain ⟨p₂, hp₂⟩ := h₂ (L.smulRight p₁)
    refine ⟨p₂, fun z => ?_⟩
    change w z (w₁ z (w₂ z p₂)) = _
    rw [hp₂, smulRight_apply, map_smul, hp₁, smulRight_apply,
      map_smul, map_smul, hp, mul_smul, mul_smul, smul_comm (L (1, z)) (c z)]

end JetInterpolation

namespace JetInterpolation
open ContinuousLinearMap

variable {a b k r n : ℕ} {A : OpenManifold a} {B : OpenManifold b}
variable {s : Set A.X}

private lemma smulJet {x : A.X} {c : A.X → ℝ} {h : A.X → Skein.Euclidean r}
    (hc : SmoothAt A R c x) (hs : SmoothAt A (TangleCategory.Euclidean r) h x) (hz : h x = 0) :
    derivAt A (TangleCategory.Euclidean r) (fun y => c y • h y) x = c x • derivAt A
      (TangleCategory.Euclidean r) h x := by
  erw [hc.d_smul hs]
  apply ContinuousLinearMap.ext; intro v
  rw [add_apply, smulRight_apply]
  rw [hz]; simp; rfl

private def ZeroJet (K : A.X → Skein.Euclidean k →L[ℝ] Skein.Euclidean r)
    (p : Skein.Euclidean k) (x : A.X) :=
  K x p = 0 ∧ derivAt A (TangleCategory.Euclidean r) (fun y => K y p) x = 0

private structure LinearJetFamily (A : OpenManifold a) (s : Set A.X) (n k r : ℕ) where
  eval : A.X → Skein.Euclidean k →L[ℝ] Skein.Euclidean r
  smoothAt (z) : SmoothAt ((vec (Skein.Euclidean k)).prod A) (TangleCategory.Euclidean r) (fun w => eval w.2 w.1) z
  zero (x) : x ∉ s → eval x = 0
  free : ∀ x ∈ s, ∀ L : Finset A.X, L.card ≤ n → x ∉ L → ∀ b : Skein.Euclidean r,
    (∃ q, eval x q = b ∧ ∀ y ∈ L, y ∈ closure s → ZeroJet eval q y) ∧
    (∀ w : ModelSpace A, w ≠ 0 →
      ∃ q, eval x q = 0 ∧ derivAt A (TangleCategory.Euclidean r) (fun z => eval z q) x w = b ∧
        ∀ y ∈ L, y ∈ closure s → ZeroJet eval q y)

private theorem exists_linearJetFamily
    [T2Space A.X] [SecondCountableTopology A.X] [Nonempty A.X]
    (ho : IsOpen s) (hk : IsCompact (closure s))
    (n r : ℕ) : ∃ k, Nonempty (LinearJetFamily A s n k r) := by
  classical
  obtain ⟨v⟩ := EuclideanRetraction.exists_euclideanRetraction hk
  obtain ⟨m, hm, _, mask, _⟩ := exists_smooth_separator A ho.isClosed_compl isClosed_empty (by simp)
  obtain ⟨k, u, hu, hit⟩ := exists_jet_family (Skein.Euclidean v.rank) (Skein.Euclidean r) n
  let K x := m x • u (v.lift x)
  refine ⟨k, ⟨K, ?_, ?_, ?_⟩⟩
  · intro z
    have h := (v.smooth_lift z.2).comp smoothAt_snd
    exact ((hm _).comp smoothAt_snd).smul
      ((h.prodVec smoothAt_fst).post (fun y => u y.1 y.2)
        ((hu.comp contDiff_fst).clm_apply contDiff_snd) (TangleCategory.Euclidean r).atlas.dim)
  · intro x hx
    simp [K, (mask x).mp hx]
  intro x hx L hl hxL b
  let T := (L.filter (· ∈ closure s)).image v.lift
  have hT : v.lift x ∉ T := by
    intro e
    obtain ⟨y, hy, h⟩ := Finset.mem_image.mp e
    have l := Finset.mem_filter.mp hy
    have eq : y = x := by
      rw [← v.at_drop l.2, h, v.at_drop (subset_closure hx)]
    exact hxL (eq ▸ l.1)
  obtain ⟨d₀, dc, dt, dz, spin⟩ :=
    hit _ T (Finset.card_image_le.trans ((Finset.card_filter_le ..).trans hl)) hT
  let c y := d₀ (v.lift y)
  have hc y : SmoothAt A R c y := (v.smooth_lift y).post d₀ dc R.atlas.dim
  have cx : c x = 1 := dt
  let spt y := ((1 : ℝ), v.lift y)
  have hs y := (smoothAt_const (B := R) (1 : ℝ)).prodVec (v.smooth_lift y)
  have stencil (l : ℝ × Skein.Euclidean v.rank →L[ℝ] Skein.Euclidean r) :
      ∃ q, K x q = m x • l (spt x) ∧
        (l (spt x) = 0 → ∀ w, derivAt A (TangleCategory.Euclidean r) (fun z => K z q) x w = m x • l (0, v.liftDeriv x w)) ∧
        ∀ y ∈ L, y ∈ closure s → ZeroJet K q y := by
    obtain ⟨q, e⟩ := spin l
    let h y := l (spt y)
    have e' : (fun z => K z q) = (fun z => m z • c z • c z • h z) := by
      funext z; rw [show K z = _ from rfl, smul_apply, e]
    have hh y : SmoothAt A (TangleCategory.Euclidean r) h y :=
      (hs y).post l l.contDiff (TangleCategory.Euclidean r).atlas.dim
    refine ⟨q, by simpa [cx, h] using congrFun e' x, ?_, ?_⟩
    · intro hz w
      change h x = 0 at hz
      erw [e', smulJet (hm x) ((hc x).smul ((hc x).smul (hh x))) (by simp [hz]),
        smulJet (hc x) ((hc x).smul (hh x)) (by simp [hz]),
        smulJet (hc x) (hh x) hz, cx, one_smul, one_smul]
      erw [(hs x).d_post l (TangleCategory.Euclidean r).atlas.dim,
        (smoothAt_const (B := R) (1 : ℝ)).d_prodVec (v.smooth_lift x), d_const]; rfl
    · intro y hy hys
      have cy : c y = 0 := dz _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hy, hys⟩))
      constructor
      · simpa [cy] using congrFun e' y
      · erw [e', smulJet (hm y) ((hc y).smul ((hc y).smul (hh y))) (by simp [cy]),
          smulJet (hc y) ((hc y).smul (hh y)) (by simp [cy]),
          cy, zero_smul, smul_zero]
  have mn : m x ≠ 0 := fun e => ((mask x).mpr e) hx
  let b' := (m x)⁻¹ • b
  have eq : m x • b' = b := smul_inv_smul₀ mn b
  constructor
  · obtain ⟨q, h, _, hq⟩ := stencil ((fst ..).smulRight b')
    exact ⟨q, h.trans (by simpa [spt] using eq), hq⟩
  intro w hw
  have nz := (v.left (subset_closure hx)).injective.ne_iff.mpr hw
  rw [map_zero] at nz
  obtain ⟨z, hz⟩ := SeparatingDual.exists_eq_one (R := ℝ) nz
  let l := z.comp (snd ℝ ℝ _) - z (v.lift x) • fst ..
  obtain ⟨q, h, dq, hq⟩ := stencil (l.smulRight b')
  have hz' : l.smulRight b' (spt x) = 0 := by simp [l,spt]
  refine ⟨q, h.trans (by rw [hz', smul_zero]), ?_, hq⟩
  simpa [l, hz, eq] using dq hz' w

/-- Local formula building a variation in the vector enclosure. -/
private structure ManifoldPerturbation (A : OpenManifold a) (B : OpenManifold b) (s : Set A.X)
    (n k r : ℕ)
    extends LinearJetFamily A s n k r where
  lift : A.X → Skein.Euclidean r
  retract : Skein.Euclidean r → B.X
  g : Skein.Euclidean k → A.X → B.X
  ps : ∀ x ∈ closure s, SmoothAt A (TangleCategory.Euclidean r) lift x
  eqn : ∀ x ∈ closure s, ∀ᶠ y in 𝓝 x, ∀ p, g p y = retract (lift y + eval y p)
  off (p) (x) : x ∉ s → g p x = g 0 x

variable (j : ManifoldPerturbation A B s n k r)

private def ManifoldPerturbation.target (p : Skein.Euclidean k) (x : A.X) := j.lift x + j.eval x p

private lemma ManifoldPerturbation.os (p : Skein.Euclidean k) (x : A.X) (hx : x ∈ closure s) :
    SmoothAt ((vec (Skein.Euclidean k)).prod A) (TangleCategory.Euclidean r) (uncurry j.target)
      (p, x) :=
  ((j.ps x hx).comp smoothAt_snd).add (j.smoothAt _)

private lemma ManifoldPerturbation.promote (p : Skein.Euclidean k)
    (live : ∀ x ∈ closure s, SmoothAt (TangleCategory.Euclidean r) B j.retract (j.target p x) ∧
      Surjective (derivAt (TangleCategory.Euclidean r) B j.retract (j.target p x))) :
    (∀ x ∈ closure s, SmoothAt ((vec (Skein.Euclidean k)).prod A) B (uncurry j.g) (p, x)) ∧
      PerturbationAt A B s n j.g p := by
  have hsmooth x (hx : x ∈ closure s) :
      SmoothAt ((vec (Skein.Euclidean k)).prod A) B (uncurry j.g) (p, x) := by
    have hs : SmoothAt (TangleCategory.Euclidean r) B j.retract (uncurry j.target (p, x)) :=
      (live x hx).1
    refine (SmoothAt.comp (A := (vec (Skein.Euclidean k)).prod A) (B := TangleCategory.Euclidean r)
        (f := uncurry j.target) (x := (p, x)) hs (j.os p x hx)).congr ?_
    filter_upwards [(continuousAt_snd (p := (p, x))).eventually (j.eqn x hx)] with z h
    exact (h z.1).symm
  have dx (q : Skein.Euclidean k) (t : ℝ) (x : A.X) (hx : x ∈ closure s) (hz : j.eval x q = 0) :
      j.g (p+t • q) x = j.g p x ∧
      ∀ w, derivAt A B (j.g (p+t • q)) x w =
        derivAt A B (j.g p) x w + t • derivAt (TangleCategory.Euclidean r) B j.retract (j.target p x)
          (derivAt A (TangleCategory.Euclidean r) (fun y => j.eval y q) x w) := by
    have e : j.target (p+t • q) x = j.target p x := by simp [target,hz]
    have h z : j.g z =ᶠ[𝓝 x] j.retract ∘ j.target z :=
      (j.eqn x hx).mono fun _ h => h z
    constructor
    · exact (h _).eq_of_nhds.trans
        ((congrArg j.retract e).trans (h _).eq_of_nhds.symm)
    intro w
    have hp z (ez : j.target z x = j.target p x) (w) :
        derivAt A B (j.g z) x w =
          derivAt (TangleCategory.Euclidean r) B j.retract (j.target p x) (derivAt A (TangleCategory.Euclidean r) (j.target z) x w) := by
      have ho : SmoothAt A (TangleCategory.Euclidean r) (j.target z) x := (j.os z x hx).slice
      have hs : SmoothAt (TangleCategory.Euclidean r) B j.retract (j.target z x) :=
        ez.symm ▸ (live x hx).1
      rw [d_congr (h z), hs.d_comp ho, ez]; rfl
    have ho : j.target (p+t • q) = fun y => j.target p y + t • j.eval y q := by
      funext y; simp [target, add_assoc]
    have hs : SmoothAt A (TangleCategory.Euclidean r) (j.target p) x := (j.os p x hx).slice
    have hr : SmoothAt A (TangleCategory.Euclidean r) (fun y => j.eval y q) x :=
      (j.smoothAt _).slice
    have ht := smoothAt_const (A := A) (B := R) (x := x) t
    erw [hp _ e, hp _ rfl, ho, hs.d_add (ht.smul hr), smulJet ht hr hz,
      add_apply, smul_apply, map_add, map_smul]
    rfl
  have still (q : Skein.Euclidean k) (y : A.X) (hy : y ∈ closure s → ZeroJet j.eval q y) (t : ℝ) :
      SameJet A B (j.g p) (j.g (p+t • q)) y := by
    by_cases h : y ∈ closure s
    · obtain ⟨hz, dr⟩ := hy h
      obtain ⟨h, d⟩ := dx q t y h hz
      refine ⟨h, fun _ => ContinuousLinearMap.ext fun w => ?_⟩
      simp [d, dr]
    have e : j.g (p+t • q) =ᶠ[𝓝 y] j.g p := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with z hz
      exact (j.off _ z (fun h => hz (subset_closure h))).trans
        (j.off _ z (fun h => hz (subset_closure h))).symm
    exact ⟨e.eq_of_nhds, fun _ => d_congr e⟩
  refine ⟨hsmooth, fun x hx => hsmooth x (subset_closure hx), ?_, ?_⟩
  · intro x hx L hl hxL v
    have hx' := subset_closure hx
    obtain ⟨b, rfl⟩ := (live x hx').2 v
    obtain ⟨q, hq, hy⟩ := (j.free x hx L hl hxL b).1
    refine ⟨q, ?_, fun t y h => still q y (hy y h) t⟩
    have ho :
        SmoothAt (vec (Skein.Euclidean k)) (TangleCategory.Euclidean r) (fun z => j.target z x) p :=
      (j.os p x hx').slice_left
    have e : (fun z => j.g z x) = j.retract ∘ fun z => j.target z x :=
      funext (j.eqn x hx').self_of_nhds
    have dm :
        derivAt (vec (Skein.Euclidean k)) (TangleCategory.Euclidean r) (fun z => j.target z x) p =
          j.eval x := by
      erw [d_self]; exact ((j.eval x).hasFDerivAt.const_add _).fderiv
    erw [e, SmoothAt.d_comp (A := vec (Skein.Euclidean k)) (B := TangleCategory.Euclidean r)
        (f := fun z => j.target z x) (x := p) (live x hx').1 ho, dm, ← hq]
    rfl
  · intro x hx L hl hxL w hw v
    have hx' := subset_closure hx
    obtain ⟨b, rfl⟩ := (live x hx').2 v
    obtain ⟨q, hq, hb, hy⟩ := (j.free x hx L hl hxL b).2 w hw
    refine ⟨q, fun t => ?_⟩
    obtain ⟨h, d⟩ := dx q t x hx' hq
    exact ⟨h, by rw [d, hb], fun y h => still q y (hy y h) t⟩

end JetInterpolation

open JetInterpolation in

/-- Perturb in an open set with compact closure, preserving smoothness elsewhere. -/
theorem exists_perturbation {a b : ℕ} (A : OpenManifold a) (B : OpenManifold b)
    [T2Space A.X] [SecondCountableTopology A.X]
    [T2Space B.X] [SecondCountableTopology B.X]
    {f : A.X → B.X} {s : Set A.X}
    (ho : IsOpen s) (hk : IsCompact (closure s)) (hf : ∀ x ∈ closure s, SmoothAt A B f x)
    (n : ℕ) :
    ∃ (m : ℕ) (g : Skein.Euclidean m → A.X → B.X), Perturbation A B f s n g := by
  classical
  cases isEmpty_or_nonempty A.X
  · exact ⟨0, fun _ => f, rfl, fun _ _ _ => rfl, Eventually.of_forall fun _ x => isEmptyElim x,
      Eventually.of_forall fun _ => ⟨fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x⟩⟩
  have : Nonempty B.X := Nonempty.map f inferInstance
  obtain ⟨v⟩ := EuclideanRetraction.exists_euclideanRetraction
    (hk.image_of_continuousOn fun x hx => (hf x hx).continuous.continuousWithinAt)
  obtain ⟨m, ⟨pulse⟩⟩ := exists_linearJetFamily ho hk n v.rank
  let base := v.lift ∘ f
  let g p x := if x ∈ s then v.drop (base x + pulse.eval x p) else f x
  have off p x (hx : x ∉ s) : g p x = f x := ite_eq_right hx
  have gz : g 0 = f := by
    funext x
    by_cases h : x ∈ s
    · rw [show g 0 x = _ from ite_eq_left h, map_zero, add_zero]
      exact v.at_drop ⟨x, subset_closure h, rfl⟩
    exact off _ _ h
  let j : ManifoldPerturbation A B s n m v.rank :=
    { pulse with
      lift := base
      retract := v.drop
      g := g
      ps := fun x hx => (v.smooth_lift _).comp (hf x hx)
      eqn := by
        intro x hx
        filter_upwards [(hf x hx).continuous.eventually (v.round _ ⟨x, hx, rfl⟩)] with y h
        intro p
        by_cases hy : y ∈ s
        · exact ite_eq_left hy
        rw [off p y hy, pulse.zero y hy, zero_apply, add_zero]
        exact h.symm
      off := by intro p x hx; rw [off p x hx, off 0 x hx]
    }
  have live : ∀ᶠ p in 𝓝 0, ∀ x ∈ closure s,
      SmoothAt (TangleCategory.Euclidean v.rank) B j.retract (j.target p x) ∧ Surjective (derivAt (TangleCategory.Euclidean v.rank) B j.retract (j.target p x)) := by
    apply hk.eventually_forall_of_forall_eventually
    intro x hx
    have ez : j.target 0 x = base x := by unfold ManifoldPerturbation.target; rw [map_zero, add_zero]
    have sl : SmoothAt (TangleCategory.Euclidean v.rank) B j.retract (j.target 0 x) :=
      ez.symm ▸ v.smooth_drop _ ⟨x, hx, rfl⟩
    have sj : Surjective (derivAt (TangleCategory.Euclidean v.rank) B j.retract (j.target 0 x)) :=
      ez.symm ▸ (v.left ⟨x, hx, rfl⟩).surjective
    exact (j.os 0 x hx).continuous.eventually (sl.near.and (sl.surjective_near sj))
  refine ⟨m, g, gz, off, ?_, live.mono fun p hp => (j.promote p hp).2⟩
  filter_upwards [live] with p hp
  intro x hs
  by_cases hx : x ∈ closure s
  · exact (j.promote p hp).1 x hx
  refine (hs.comp smoothAt_snd).congr ?_
  filter_upwards [continuousAt_snd (isClosed_closure.isOpen_compl.mem_nhds hx)] with z hz
  exact (off z.1 z.2 (fun h => hz (subset_closure h))).symm

end

end OAI.Geometry.Skein.FramedFamily
