module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Sub
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Order
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ChangeOps
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A specialization rank argument
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace GM
open Module Matrix Topology Filter

variable {U : Set ℂ} {V E : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E]

structure Regular (S : U → E →ₗ[ℂ] V) : Prop where
  hol (L : V →ₗ[ℂ] ℂ) (x : E) (b : U) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (b : ℂ) ∧ ∀ᶠ z : U in 𝓝 b, g z = L (S z x)
  divide (b : U) (x : E) : S b x = 0 →
    ∃ y, ∀ z, S z x = ((z : ℂ) - b) • S z y

namespace Regular
variable {S : U → E →ₗ[ℂ] V}

/-- If every section specializing to zero admits division by the local parameter,
the rank is constant. -/
theorem rank_le [Module.Finite ℂ V] (h : Regular S)
    (ho : IsOpen U) (hc : IsPreconnected U) (a b : U) :
    finrank ℂ (S a).range ≤ finrank ℂ (S b).range := by
  classical
  let n := finrank ℂ (S a).range
  let B : Basis (Fin n) ℂ _ := Module.finBasis ℂ (S a).range
  choose L hL using fun i => (B.coord i).exists_extend
  let j (z : ℂ) : U := if hz : z ∈ U then ⟨z,hz⟩ else b
  have hj (w : U) : j w = w := _root_.dite_eq_left w.property
  let M (x : Fin n → E) (z : ℂ) := Matrix.of fun i k => L k (S (j z) (x i))
  let D x z := (M x z).det
  let ord x := analyticOrderAt (D x) b
  have hd (x) : AnalyticOnNhd ℂ (D x) U := by
    intro u hu
    simp only [D, det_apply']
    refine Finset.analyticAt_fun_sum _ (fun σ _ =>
      analyticAt_const.mul (Finset.analyticAt_fun_prod _ (fun k _ => ?_)))
    obtain ⟨g,hg,he⟩ := h.hol (L k) (x (σ k)) ⟨u,hu⟩
    refine hg.congr ?_
    rw [← ho.isOpenEmbedding_subtypeVal.map_nhds_eq]
    change ∀ᶠ w : U in 𝓝 (⟨u,hu⟩ : U), g w = L k (S (j w) (x (σ k)))
    simpa only [hj]
  -- Minimize order at b among determinants of tuples; finite by identity theorem and the rank at a.
  obtain ⟨_, ⟨x,rfl⟩, hx⟩ := wellFounded_lt.has_min (Set.range ord) (Set.range_nonempty _)
  have hmin (y) : ord x ≤ ord y := le_of_not_gt (hx _ (Set.mem_range_self _))
  have hn : ord x < ⊤ := by
    choose y hy using fun i => (B i).property
    apply lt_of_le_of_lt (hmin y)
    apply lt_top_iff_ne_top.mpr
    intro e
    have e' : D y a = 0 :=
      (hd y).eqOn_zero_of_preconnected_of_eventuallyEq_zero hc b.property
        (analyticOrderAt_eq_top.mp e) a.property
    have m : M y a = 1 := by
      ext i k
      change L k (S (j a) (y i)) = _
      rw [hj, hy]
      change (L k ∘ₗ (S a).range.subtype) (B i) = _
      rw [hL]
      simp [Basis.coord_apply, Finsupp.single_apply,Matrix.one_apply]
    unfold D at e'
    rw [m,det_one] at e'
    exact one_ne_zero e'
  -- Any dependence yields another tuple reducing determinant order, by division.
  suffices LinearIndependent ℂ (fun i => (S b).rangeRestrict (x i)) by
    simpa only [Fintype.card_fin] using this.fintype_card_le_finrank
  rw [Fintype.linearIndependent_iff]
  intro c hrel k
  by_contra hk
  obtain ⟨y,hy⟩ := h.divide b (∑ i, c i • x i) (by
    change ((S b).rangeRestrict (∑ i, c i • x i) : V) = 0
    simp only [map_sum,map_smul,hrel]
    rfl)

  let x' := Function.update x k y
  let t (z : ℂ) := z - b
  have e : (fun _ => c k) * D x =ᶠ[𝓝 (b : ℂ)] t * D x' := by
    filter_upwards [ho.mem_nhds b.property] with z hz
    have hzj : (j z : ℂ) = z := by rw [show j z = _ from _root_.dite_eq_left hz]
    let v i := L i (S (j z) y)
    have ev : ∑ i, c i • M x z i = t z • v := by
      ext l
      simpa only [M,Finset.sum_apply,Pi.smul_apply,of_apply,map_sum,map_smul,hzj]
        using congrArg (L l) (hy (j z))
    have eu : (M x z).updateRow k v = M x' z := by
      ext i l
      by_cases hi : i = k
      · simp [hi,v,M,x']
      · simp [hi,M,x']
    change c k • (M x z).det = t z * (M x' z).det
    rw [← det_updateRow_sum, ev, det_updateRow_smul, eu]
  have ht : AnalyticAt ℂ t (b : ℂ) := analyticAt_id.sub analyticAt_const
  have he := analyticOrderAt_congr e
  rw [analyticOrderAt_mul analyticAt_const (hd x _ b.property),
    (analyticOrderAt_eq_zero (f := fun _ : ℂ => c k)).mpr (.inr hk), zero_add,
    analyticOrderAt_mul ht (hd x' _ b.property)] at he
  have hpos := pos_iff_ne_zero.mpr (ht.analyticOrderAt_ne_zero.mpr (sub_self _))

  exact ((ENat.lt_add_left hn.ne hpos).trans_le (by gcongr; exact hmin x')).ne he
end Regular

variable {A B : DG} [Module ℂ A] [Module ℂ B]
  [A.Linear ℂ] [B.Linear ℂ]

/-- A filtered degree-piece as a submodule of the whole space. -/
def box (G : A.Sub) [G.Linear ℂ] (n : ℤ) : Submodule ℂ A :=
  A.sliceSubmodule ℂ n ⊓ G.toSubmodule ℂ

def Balanced (F : ℤ → A.Sub) [∀ p, (F p).Linear ℂ] : Prop :=
  ∀ n p, finrank ℂ (box (F p) n) + finrank ℂ (box (F (n+1-p)) n) =
    finrank ℂ (A.sliceSubmodule ℂ n)

open DG Function

lemma box_finrank {φ : ℂ →+* ℂ} (hs : Surjective φ)
    (f : A.Hom B) (hf : f.Semilinear φ) (hb : Bijective f)
    (F : A.Sub) (G : B.Sub) [F.Linear ℂ] [G.Linear ℂ]
    (e : ∀ x, f x ∈ G ↔ x ∈ F) (n : ℤ) :
    finrank ℂ (box G n) = finrank ℂ (box F n) := by
  have ee (x) : f x ∈ box G n ↔ x ∈ box F n :=
    and_congr ⟨fun d => hb.1 ((f.part_apply₀ n x).symm.trans d), fun d => f.deg₀ d⟩ (e x)
  let g : box F n → box G n := fun x => ⟨f x, (ee _).mpr x.property⟩
  apply IsBC.finrank_eq (σ:=φ) (f:=g)
  apply IsBC.of_bijective hs
  · exact ⟨fun x y => Subtype.ext (map_add f x.val y.val), fun c x => Subtype.ext (hf c x)⟩
  · refine ⟨fun x y e => Subtype.ext (hb.1 (congrArg Subtype.val e)), ?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := hb.2 y
    exact ⟨⟨x,(ee _).mp hy⟩, rfl⟩

lemma box_top (n) : box (⊤ : A.Sub) n = A.sliceSubmodule ℂ n :=
  Submodule.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

lemma Balanced.transfer {F : ℤ → A.Sub} {G : ℤ → B.Sub}
    [∀ p, (F p).Linear ℂ] [∀ p, (G p).Linear ℂ]
    (h : Balanced F)
    (f : A.Hom B) (hf : f.Linear ℂ) (hb : Bijective f)
    (e : ∀ p x, f x ∈ G p ↔ x ∈ F p) :
    Balanced G := by
  intro n p
  have m := box_finrank (φ:=.id ℂ) surjective_id f hf hb
  rw [m _ _ (e p), m _ _ (e _), h n p, ← box_top, ← box_top]
  exact (m ⊤ ⊤ (fun _ => ⟨fun _ => trivial, fun _ => trivial⟩) _).symm

/-- Criterion by a conjugation splitting each degree. -/
lemma balanced_of_split [Module.Finite ℂ A]
    {φ : ℂ →+* ℂ} (hs : Surjective φ)
    {F : ℤ → A.Sub} (G : ℤ → A.Sub)
    [∀ p, (F p).Linear ℂ] [∀ p, (G p).Linear ℂ]
    (f : A.Hom A) (hf : f.Semilinear φ) (hb : Bijective f)
    (e : ∀ p x, f x ∈ F p ↔ x ∈ G p)
    (split : ∀ n p x, A.Deg n x →
      ∃ y ∈ F p, ∃ z ∈ G (n+1-p), x = y + z)
    (disj : ∀ n p x, A.Deg n x → x ∈ F p → x ∈ G (n+1-p) → x = 0) :
    Balanced F := by
  intro n p
  have hi : box (F p) n ⊓ box (G (n+1-p)) n = ⊥ :=
    le_bot_iff.mp fun _ hx => disj n p _ hx.1.1 hx.1.2 hx.2.2
  have hu : box (F p) n ⊔ box (G (n+1-p)) n = A.sliceSubmodule ℂ n := by
    apply le_antisymm (sup_le inf_le_left inf_le_left)
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := split n p x hx
    exact Submodule.mem_sup.mpr
      ⟨A.part n y, ⟨A.deg_part .., (F p).part_mem hy _⟩,
        A.part n z, ⟨A.deg_part .., DG.Sub.part_mem _ hz _⟩,
        (map_add ..).symm.trans hx⟩
  rw [box_finrank hs f hf hb _ _ (e (n+1-p)),
    ← Submodule.finrank_sup_add_finrank_inf_eq, hi, hu]
  simp

section Project

variable (n : ℤ)
    (f : U → B.Hom A) (hf : ∀ z, (f z).Linear ℂ)

def project (z : U) : B →ₗ[ℂ] A where
  toFun x := f z (B.part n x)
  map_add' x y := by simp
  map_smul' c x := by
    rw [part_smul]; exact hf z c _

lemma Regular.project (h : Regular (fun z => (hf z).map)) :
    Regular (GM.project n f hf) where
  hol L x := h.hol L (B.part n x)
  divide b x e := by
    obtain ⟨y,hy⟩ := h.divide b (B.part n x) e
    refine ⟨y,fun z => ?_⟩
    change f z (B.part n x) = _ • f z (B.part n y)
    rw [← (f z).part_apply₀ n y, ← part_smul]
    exact ((f z).deg₀ (B.deg_part n x)).eq.symm.trans (congrArg _ (hy z))

lemma project_le (z : U) (G : A.Sub) [G.Linear ℂ]
    (h : ∀ x, f z x ∈ G) :
    (project n f hf z).range ≤ box G n := by
  rintro _ ⟨x,rfl⟩
  exact ⟨(f z).deg₀ (B.deg_part n x), h _⟩

lemma project_ge (z : U) (G : A.Sub) [G.Linear ℂ]
    (h : ∀ x ∈ G, ∃ y, f z y = x) :
    box G n ≤ (project n f hf z).range := by
  intro x hx
  obtain ⟨y,rfl⟩ := h x hx.2
  exact ⟨y, ((f z).part_apply₀ n y).symm.trans hx.1⟩

end Project

/-- A balanced filtration generated generically is generated everywhere,
if the generators admit division. -/
theorem generate [Module.Finite ℂ A] (ho : IsOpen U) (hc : IsPreconnected U)
    (F : U → ℤ → A.Sub) [∀ z p, (F z p).Linear ℂ]
    (symm : ∀ z, Balanced (F z))
    {D : ℤ → DG} [∀ p, Module ℂ (D p)] [∀ p, (D p).Linear ℂ]
    (g : ∀ p, U → (D p).Hom A) (lin : ∀ p z, (g p z).Linear ℂ)
    (reg : ∀ p, Regular (fun z => (lin p z).map))
    (maps : ∀ p z x, g p z x ∈ F z p)
    (gen : ∃ a : U, ∀ p, ∀ x ∈ F a p, ∃ y, g p a y = x) :
    ∀ b p, ∀ x ∈ F b p, ∃ y, g p b y = x := by
  intro b
  obtain ⟨a,ha⟩ := gen
  have le (n p : ℤ) :
      finrank ℂ (box (F a p) n) ≤ finrank ℂ (project n (g p) (lin p) b).range :=
    (Submodule.finrank_mono (project_ge n _ _ a _ (ha p))).trans
      (((reg p).project n _ _).rank_le ho hc a b)
  have incl (n p : ℤ) := project_le n (g p) (lin p) b _ (maps p b)
  have mono (n p : ℤ) :
      finrank ℂ (box (F a p) n) ≤ finrank ℂ (box (F b p) n) :=
    (le n p).trans (Submodule.finrank_mono (incl n p))

  intro p x hx
  obtain ⟨s,es⟩ := A.sum_part x
  change x ∈ (lin p b).map.range
  rw [← es]
  refine Submodule.sum_mem _ (fun n _ => ?_)
  have eq : (project n (g p) (lin p) b).range = box (F b p) n := by
    apply Submodule.eq_of_le_of_finrank_le (incl n p)
    apply le_trans _ (le n p)
    have := symm a n p
    have := symm b n p
    have := mono n (n+1-p)
    omega
  obtain ⟨y,e⟩ := eq.ge (show A.part n x ∈ box (F b p) n from
    ⟨A.deg_part n x, (F b p).part_mem hx _⟩)
  exact ⟨_, e⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GM
