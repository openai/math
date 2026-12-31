module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.Ingress
public import OAI.AlgebraicGeometry.Langlands.Affinoid.Spoke
import OAI.AlgebraicGeometry.Langlands.DegreeRegular
import OAI.AlgebraicGeometry.Langlands.Stability.Cartesian
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# A value-circle near an irrational ingress
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]


open Filter

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def sizes (a : ι → K) : ι → ℝ := fun i => ‖a i‖

lemma sizes_mul (a b : ι → K) : sizes (a*b) = sizes a * sizes b := by ext; simp [sizes]
lemma sizes_spoke (M : Matrix ι ι ℤ) (a : ι → K) :
    sizes (spoke M a) = spoke M (sizes a) := funext (norm_spoke M a)

lemma continuousAt_spoke_real (M : Matrix ι ι ℤ) {x : ι → ℝ} (hx : ∀ i, x i ≠ 0) :
    ContinuousAt (spoke M) x :=
  continuousAt_pi.mpr fun _ => tendsto_finsetProd _ fun j _ =>
    (continuous_apply j).continuousAt.zpow₀ _ (.inl (hx j))

namespace Ingress

variable {Y : ι → A} {y : Berk A} (I : Ingress (K := K) Y y) {N : Matrix ι ι ℤ} {m : ℕ}

lemma r_pos (i) : 0 < I.r i :=
  (norm_pos_iff.mpr (I.inside.1 i)).trans_le ((mem_of_mem_nhds I.inside.2) i).1

lemma c_ne (hy : ∀ i, 0 < y (Y i)) (i) : I.c i ≠ 0 := by
  intro h
  exact (hy i).ne' (by rw [← I.size,h,norm_zero,zero_mul])

private def shift (N : Matrix ι ι ℤ) (m : ℕ) (s : ι → ℝ) : ι → ℝ :=
  fun j => spoke N (s / sizes I.c) j ^ ((m:ℝ)⁻¹)

private lemma shift_eq (hy : ∀ i, 0 < y (Y i)) (hm : 0 < m)
    (h : N * I.M = (m:ℤ) • 1) {s r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (e : sizes I.c * spoke I.M r = s) : I.shift N m s = r := by
  have ee : s / sizes I.c = spoke I.M r := by
    ext i
    rw [← e,Pi.div_apply,Pi.mul_apply,mul_div_cancel_left₀ _
      (show sizes I.c i ≠ 0 from norm_ne_zero_iff.mpr (I.c_ne hy _))]
  ext i
  unfold shift
  rw [ee,spoke_power _ _ h (fun i => (hr i).ne'), Pi.pow_apply,
    Real.pow_rpow_inv_natCast (hr i).le hm.ne']

private lemma shift_near (hy : ∀ i, 0 < y (Y i)) (hm : 0 < m)
    (h : N * I.M = (m:ℤ) • 1) :
    ∀ᶠ s in nhds (y ∘ Y), Inside I.Q (I.shift N m s) := by
  have hc i : sizes I.c i ≠ 0 := norm_ne_zero_iff.mpr (I.c_ne hy i)
  have ha : ContinuousAt (I.shift N m) (y ∘ Y) := by
    have hd : ContinuousAt (fun s => spoke N (s / sizes I.c)) (y ∘ Y) :=
      (continuousAt_spoke_real _ (fun i => div_ne_zero (hy i).ne' (hc i) )).comp (f := fun s => s / sizes I.c)
        (continuousAt_pi.mpr fun i => (continuous_apply i).continuousAt.div continuousAt_const (hc i))
    exact continuousAt_pi.mpr fun i =>
      ((continuous_apply i).continuousAt.comp hd).rpow_const (.inr (by positivity))
  rw [ContinuousAt,I.shift_eq (s := y ∘ Y) hy hm h I.r_pos (funext I.size)] at ha
  exact (ha.eventually (eventually_eventually_nhds.mpr I.inside.2)).mono fun _ => And.intro I.inside.1

private lemma scale (hy : ∀ i, 0 < y (Y i)) (hm : 0 < m)
    (h : I.M * N = (m:ℤ) • 1) {a : ι → K} (ha : ∀ i, a i ≠ 0) :
    ∃ b, (∀ i, b i ≠ 0) ∧ I.c * spoke I.M b = a := by
  choose t ht using fun i => IsAlgClosed.exists_pow_nat_eq (a i / I.c i) hm
  have hne i : t i ≠ 0 := by
    intro e; exact div_ne_zero (ha i) (I.c_ne hy i) (by rw [← ht,e,zero_pow hm.ne'])
  refine ⟨spoke N t, spoke_ne _ hne, ?_⟩
  rw [spoke_power _ _ h hne]
  ext i
  rw [Pi.mul_apply,Pi.pow_apply, ht,mul_div_cancel₀ _ (I.c_ne hy _)]

lemma sizes_eq (z : I.Q.A →ₐ[K] K) :
    sizes I.c * spoke I.M (sizes (z ∘ I.Q.X)) = sizes (z ∘ I.bind ∘ Y) := by
  rw [←sizes_spoke,←sizes_mul]
  ext i
  exact Stability.nclose (I.close z i)

end Ingress

lemma hoop_scaled (P : Polybox K ι) {b : ι → K} (hb : ∀ i, b i ≠ 0) (hm : P.Mem b) :
    ∃ f : P.A →ₐ[K] Hoop K ι, (∀ i, f (P.X i) = b i • rim K i) ∧ TestsUnique f ∧
      ∀ z : P.A →ₐ[K] K, sizes (z ∘ P.X) = sizes b → ∃ x : HoopPt K ι, x.comp f = z := by
  obtain ⟨f,hf⟩ := P.exists_hom (x := fun i => b i • rim K i) (Polybox.fits_pt (fun z => by
    intro i; simpa [hoop_norm] using hm i))
  refine ⟨f,hf,?_,fun z hz => ?_⟩
  · intro T g g' he
    refine hoop_ext fun i => smul_right_injective _ (hb i) ?_
    simpa [hf] using DFunLike.congr_fun he (P.X i)
  · obtain ⟨x,hx⟩ := hoop_pt (x := fun i => z (P.X i) / b i) (fun i => by
      have e : ‖z (P.X i)‖ = ‖b i‖ := congrFun hz i
      rw [norm_div,e,div_self (norm_ne_zero_iff.mpr (hb i))])
    exact ⟨x,P.hom_ext fun i => by simp [hf,hx,mul_div_cancel₀ _ (hb i)]⟩

variable {P : Polybox K ι} (f : P.A →ₐ[K] A) {y : Berk A}

structure Ringlet (I : Ingress (K := K) (f ∘ P.X) y) (a : ι → K) where
  b : ι → K
  nz : ∀ i, b i ≠ 0
  scale : I.c * spoke I.M b = a
  interior : Inside I.Q (sizes b)
  N : Matrix ι ι ℤ
  m : ℕ
  pos : 0 < m
  stretch : I.M * N = (m:ℤ) • 1
  tap : I.Q.A →ₐ[K] Hoop K ι
  rim (i) : tap (I.Q.X i) = b i • Affinoid.rim K i
  unique : TestsUnique tap
  catches (z : I.Q.A →ₐ[K] K) (h : sizes (z ∘ I.bind ∘ f ∘ P.X) = sizes a) :
    ∃ x : HoopPt K ι, x.comp tap = z
  color : Hoop K ι →ₐ[K] Hoop K ι
  paint (i) : tap (I.bind (f (P.X i))) = a i • color (Affinoid.rim K i)
  n : ℕ
  glass : Glass color n
  enlarge : Hoop K ι →ₐ[K] Hoop K ι
  e : ℕ
  slip : Degree enlarge e
  stamp (x : HoopPt K ι) : x ∘ enlarge ∘ Affinoid.rim K = spoke N (x ∘ Affinoid.rim K)
  factor : n * e = m ^ Nat.card ι
  tint (x : HoopPt K ι) :
    Blur (x ∘ enlarge ∘ color ∘ Affinoid.rim K) ((x ∘ Affinoid.rim K) ^ m)

variable {f} {a b : ι → K} {D : ℕ}

lemma Ingress.stir (I : Ingress (K := K) (f ∘ P.X) y)
    (he : I.c * spoke I.M b = a)
    (z : I.Q.A →ₐ[K] K) {t} (h : z ∘ I.Q.X = b * t) (i) :
    let u := z (I.bind (f (P.X i)))
    ‖u - a i * spoke I.M t i‖ < ‖u‖ ∧ ‖u‖ = ‖a i‖ * ‖spoke I.M t i‖ := by
  have hh := I.close z i
  have eq : I.c i * spoke I.M (z ∘ I.Q.X) i = a i * spoke I.M t i := by
    rw [h,spoke_mul,← he,Pi.mul_apply,Pi.mul_apply,mul_assoc]
  constructor
  · rw [← eq]; exact hh
  · rw [← norm_mul, ← eq]; exact (Stability.nclose hh).symm

private lemma dye (I : Ingress (K := K) (f ∘ P.X) y)
    (ha : ∀ i, a i ≠ 0) (he : I.c * spoke I.M b = a)
    {tap : I.Q.A →ₐ[K] Hoop K ι}
    (ht : ∀ i, tap (I.Q.X i) = b i • rim K i) :
    ∃ g : Hoop K ι →ₐ[K] Hoop K ι, (∀ i, tap (I.bind (f (P.X i))) = a i • g (rim K i)) ∧
      ∀ x : HoopPt K ι, Blur (x ∘ g ∘ rim K) (spoke I.M (x ∘ rim K)) := by
  let v i := tap (I.bind (f (P.X i)))
  have hh (x : HoopPt K ι) i :
      ‖x (v i) - a i * spoke I.M (x ∘ rim K) i‖ < ‖x (v i)‖ ∧ ‖x (v i)‖ = ‖a i‖ := by
    have h := I.stir he (x.comp tap) (t := x ∘ rim K) (by ext; simp [ht]) i
    rw [(hoop_pt_spin x).spoke I.M i,mul_one] at h
    exact h
  obtain ⟨g,hg⟩ := hoop_hom (K := K) (fun i => (a i)⁻¹ • v i) (fun x i => by
    rw [map_smul,norm_smul,(hh x i).2,norm_inv,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (ha i))])
  refine ⟨g,fun i => by rw [hg,smul_inv_smul₀ (ha i)],fun x i => ?_⟩
  apply lt_of_mul_lt_mul_left ?_ (norm_nonneg (a i))
  rw [Function.comp_apply,Function.comp_apply,hg,map_smul,smul_eq_mul,
    ← norm_mul, mul_sub,mul_inv_cancel_left₀ (ha i),mul_one]
  exact (hh x i).1.trans_eq (hh x i).2

lemma Glass.ringlet (h : Glass f D) (I : Ingress (K := K) (f ∘ P.X) y)
    (hy : ∀ i, 0 < y (f (P.X i))) :
    ∀ᶠ s in nhds (y ∘ f ∘ P.X), ∀ a, sizes a = s → P.Mem a → (∀ i, a i ≠ 0) →
      Nonempty (Ringlet f I a) := by
  obtain ⟨m,N,hp,hN,hN'⟩ := spoke_partner I.M I.det
  filter_upwards [I.shift_near hy hp hN'] with s hs a ha hm hn
  obtain ⟨b,hb,he⟩ := I.scale hy hp hN hn
  have eq := I.shift_eq hy hp hN' (r := sizes b) (s := sizes a)
    (fun i => norm_pos_iff.mpr (hb i)) (by rw [← sizes_spoke,← sizes_mul,he])
  rw [← ha,eq] at hs
  obtain ⟨t,ht,u,c⟩ := hoop_scaled I.Q hb (mem_of_mem_nhds hs.2)
  obtain ⟨g,hg,hg'⟩ := dye I hn he ht
  obtain ⟨l,n,e,dg,dl,ne,hl⟩ := spoke_degree (f := g) hp hN hN'
    (t := 1) (fun _ => norm_one) (by simpa)
  refine ⟨⟨b,hb,he,hs,N,m,hp,hN,t,ht,u,?_,g,hg,n,?_,l,e,dl,hl,ne,?_⟩⟩
  · intro z hz
    refine c z ((I.shift_eq hy hp hN' ?_ ((I.sizes_eq z).trans hz)).symm.trans eq)
    exact fun i => (norm_pos_iff.mpr (I.inside.1 i)).trans_le (I.Q.mem z i).1
  · obtain ⟨i,hi,-⟩ := hoop_scaled P hn hm
    refine h.localize dg (i := i) (j := t.comp I.bind) (P.hom_ext ?_) ?_
    · simp [hg,hi]
    · intro C v w E
      exact u C v w (I.dom.testsUnique C _ _ (by simpa [AlgHom.comp_assoc]))
  · intro x
    have H := hg' (x.comp l)
    rw [show (x.comp l) ∘ rim K = _ from hl x,
      spoke_power _ _ hN (hoop_pt_spin x).ne] at H
    exact H

end OAI.AlgebraicGeometry.Langlands.Affinoid
