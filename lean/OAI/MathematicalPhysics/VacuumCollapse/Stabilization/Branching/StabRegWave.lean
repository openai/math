module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegWaveDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Algebra of physical wave operators

Sum formula for acceleration on mixed jets.
Locality on inward domains. Intertwining on fields and jets.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching

open Branching.WJ SmoothBranching.WJ
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

namespace Micro.WaveChoice
open SmoothBranching.Micro SmoothBranching.Micro.WaveChoice

section
variable [ParaPhysAPI] {n : ℕ} {E F E' F' : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']

theorem physMul_natural (m : Option (ParaCfg n))
    (a : V n → E →L[ℝ] F) (a' : V n → E' →L[ℝ] F')
    (p : E →L[ℝ] E') (q : F →L[ℝ] F')
    (h : ∀ x e, q (a x e) = a' x (p e)) (f : V n → E) :
    q ∘ physMul m a f = physMul m a' (p ∘ f) := by
  cases m with
  | none => exact funext (fun x => h x (f x))
  | some c => exact c.phys_natural a a' p q h f

theorem physMul_comp_right (m : Option (ParaCfg n))
    (a : V n → E →L[ℝ] F) (p : E' →L[ℝ] E) (f : V n → E') :
    physMul m (fun x => (a x).comp p) f = physMul m a (p ∘ f) :=
  physMul_natural m _ a p (ContinuousLinearMap.id _ _) (fun _ _ => rfl) f

theorem physMul_comp_left (m : Option (ParaCfg n))
    (a : V n → E →L[ℝ] F) (q : F →L[ℝ] F') (f : V n → E) :
    physMul m (fun x => q.comp (a x)) f = q ∘ physMul m a f :=
  (physMul_natural m a _ (ContinuousLinearMap.id _ _) q (fun _ _ => rfl) f).symm

end

variable {I K : Type} [Fintype I] [NormedRing K] [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]

variable (I K) in
def coeffA (i j : Fin 4) : LC I K →L[ℝ] (I → K) →L[ℝ] I → K :=
  bundle₂ (fun l v => l.a i j • v)
    (fun l m v => add_smul (l.a i j) (m.a i j) v)
    (fun l r v => mul_smul r (l.a i j) v)
    (fun _ => smul_add _)
    (fun _ => smul_comm _)

variable (I K) in
def coeffB (i : Fin 4) : LC I K →L[ℝ] (I → K) →L[ℝ] I → K :=
  bundle₂ (fun l v => l.b i *ᵥ v)
    (fun l m v => Matrix.add_mulVec (l.b i) (m.b i) v)
    (fun l r v => Matrix.smul_mulVec r (l.b i) v)
    (fun _ => Matrix.mulVec_add _)
    (fun _ => Matrix.mulVec_smul _)

variable (I K) in
def coeffPot : LC I K →L[ℝ] (I → K) →L[ℝ] I → K :=
  bundle₂ (fun l v => l.c *ᵥ v)
    (fun l m v => Matrix.add_mulVec l.c m.c v)
    (fun l r v => Matrix.smul_mulVec r l.c v)
    (fun _ => Matrix.mulVec_add _)
    (fun _ => Matrix.mulVec_smul _)

theorem coeffA_apply (i j : Fin 4) (l : LC I K) (v) :
    coeffA I K i j l v = l.a i j • v := rfl

theorem coeffB_apply (i : Fin 4) (l : LC I K) (v) :
    coeffB I K i l v = l.b i *ᵥ v := rfl

theorem coeffPot_apply (l : LC I K) (v) :
    coeffPot I K l v = l.c *ᵥ v := rfl

section
variable [ParaPhysAPI] (c : WaveChoice 3)
  (l : V 3 → LC I K) (j : V 3 → Jet2 (I → K))

theorem physMul_resid (m : Option (ParaCfg 3)) :
    physMul m (LC.residL I K ∘ l) j =
    -((∑ i, ∑ k, physMul m (coeffA I K i k ∘ l) (fun x => (j x).2 i k)) +
      ((∑ i, physMul m (coeffB I K i ∘ l) (fun x => (j x).1.2 i)) +
        physMul m (coeffPot I K ∘ l) (fun x => (j x).1.1))) := by
  let H (i k : Fin 4) : Jet2 (I → K) →L[ℝ] I → K :=
    LinearMap.toContinuousLinearMap ⟨⟨fun e => e.2 i k, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let D (i : Fin 4) : Jet2 (I → K) →L[ℝ] I → K :=
    LinearMap.toContinuousLinearMap ⟨⟨fun e => e.1.2 i, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let V : Jet2 (I → K) →L[ℝ] I → K :=
    (LinearMap.fst .. ∘ₗ LinearMap.fst ..).toContinuousLinearMap
  have h : LC.residL I K ∘ l =
      -((∑ i, ∑ k, (fun x => ((coeffA I K i k ∘ l) x).comp (H i k))) +
        ((∑ i, (fun x => ((coeffB I K i ∘ l) x).comp (D i))) +
          (fun x => ((coeffPot I K ∘ l) x).comp V))) := by
    funext x
    refine ContinuousLinearMap.ext fun e => ?_
    simp only [Pi.neg_apply, Pi.add_apply, Finset.sum_apply, neg_apply, add_apply, sum_apply]
    rfl
  simp only [h, map_neg, map_add, map_sum, LinearMap.neg_apply, LinearMap.add_apply,
    LinearMap.sum_apply, physMul_comp_right]
  rfl

theorem physAccel_sum :
    c.physAccel l j =
      ((∑ i : Fin 3, ∑ k : Fin 3,
          physMul c.mainT (coeffA I K i.succ k.succ ∘ l) (fun x => (j x).2 i.succ k.succ)) +
       (∑ i : Fin 3,
          physMul c.mainT (coeffB I K i.succ ∘ l) (fun x => (j x).1.2 i.succ)) +
       physMul c.potT (coeffPot I K ∘ l) (fun x => (j x).1.1)) +
      ((∑ i : Fin 3,
          physMul c.mainT (coeffA I K 0 i.succ ∘ l) (fun x => (j x).2 0 i.succ)) +
       (∑ i : Fin 3,
          physMul c.mainT (coeffA I K i.succ 0 ∘ l) (fun x => (j x).2 i.succ 0)) +
       physMul c.mainT (coeffB I K 0 ∘ l) (fun x => (j x).1.2 0)) := by
  rw [physAccel_apply, physMul_resid, physMul_resid]
  simp only [Fin.sum_univ_succ (n := 3), Function.comp_apply, jetPot_apply, jetMain_apply,
    noTT_apply, Fin.succ_ne_zero, and_self, and_false, false_and, ↓reduceIte, Pi.zero_apply,
    show (fun _ : V 3 => (0 : I → K)) = 0 from rfl, map_zero, zero_add, add_zero,
    Finset.sum_const_zero, Finset.sum_add_distrib]
  abel

/-- Sum formula on actual field jets (mixed Hessian doubled if symmetric). -/
theorem physAccel_j2x_sum (hs : ∀ x, (l x).a.IsSymm)
    {T : Set ℝ} {u : Ground (I → K)} (hu : u.Class 2 T) {t} (ht : t ∈ T) :
    c.physAccel l (u.j2x t) =
      ((∑ i : Fin 3, ∑ k : Fin 3,
          physMul c.mainT (coeffA I K i.succ k.succ ∘ l) (pd i (pd k (u t)))) +
       (∑ i : Fin 3, physMul c.mainT (coeffB I K i.succ ∘ l) (pd i (u t))) +
       physMul c.potT (coeffPot I K ∘ l) (u t)) +
      ((2 : ℝ) • (∑ i : Fin 3,
          physMul c.mainT (coeffA I K 0 i.succ ∘ l) (pd i (u.dt t))) +
       physMul c.mainT (coeffB I K 0 ∘ l) (u.dt t)) := by
  have ha (i : Fin 3) : coeffA I K i.succ 0 ∘ l = coeffA I K 0 i.succ ∘ l :=
    funext fun x => ContinuousLinearMap.ext fun v => congrArg (· • v) ((hs x).apply 0 i.succ)
  have hb (x i) : (u.j2 t x).1.2 i = u.derivSlice i t x :=
    (hu.of_le (by decide)).grad ht x i
  rw [Ground.j2x, physAccel_noTT, physAccel_sum]
  simp only [ha, hb, hu.hess_symm ht _ 0]
  simp only [hu.hess ht, Ground.derivSlice_succ, two_smul ℝ]
  rfl

end

/-! ## Locality -/

open Set

section
variable {n : ℕ}

def inwardT (m : Option (ParaCfg n)) (O : Set (V n)) : Prop :=
  ∀ d ∈ m, d.stencil.Inward O

def inward (c : WaveChoice n) (O : Set (V n)) : Prop :=
  inwardT c.mainT O ∧ inwardT c.potT O

theorem inward_actual (O : Set (V n)) : actual.inward O := by
  simp [inward, inwardT, mainT, potT]

theorem inward_para {d p : ParaCfg n} {O : Set (V n)} :
    (para d p).inward O ↔ d.stencil.Inward O ∧ p.stencil.Inward O := by
  simp [inward, inwardT, mainT, potT]

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem tor_clm {r : ℝ} {f : V n → E} (h : (torGauge (sob r)).mem f)
    (A : E →L[ℝ] F) : (torGauge (sob r)).mem (A ∘ f) :=
  let ⟨_, hf⟩ := h
  ⟨_, TorBall.clm hf A⟩

variable [ParaPhysAPI] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {m : Option (ParaCfg n)} {O : Set (V n)} {r s : ℝ}

theorem physMul_local (h : inwardT m O)
    (hr : n + 3 ≤ r) (hs : n + 2 ≤ s)
    {a b : V n → E →L[ℝ] F} (ha : (torGauge (sob r)).mem a)
    (hb : (torGauge (sob r)).mem b) (he : EqOn a b O)
    {f g : V n → E} (hf : (torGauge (sob s)).mem f)
    (hg : (torGauge (sob s)).mem g) (he' : EqOn f g O) :
    EqOn (physMul m a f) (physMul m b g) O := by
  cases m with
  | none =>
      intro x hx
      show a x (f x) = b x (g x)
      rw [he hx, he' hx]
  | some d =>
      have hd := h d rfl
      have hd' : d.stencil.Samples O O :=
        ⟨hd.torOpen, fun i _ hx => hd.sub i (subset_closure hx)⟩
      have e₁ := d.phys_local hd' hd.torOpen hr hs ((torGauge_valid _).sub_mem ha hb) hf
        (.inl fun _ hx => sub_eq_zero.mpr (he hx))
      have e₂ := d.phys_local hd' hd.torOpen hr hs hb ((torGauge_valid _).sub_mem hf hg)
        (.inr fun _ hx => sub_eq_zero.mpr (he' hx))
      rw [map_sub, LinearMap.sub_apply] at e₁
      rw [map_sub] at e₂
      intro x hx
      exact (sub_eq_zero.mp (e₁ hx)).trans (sub_eq_zero.mp (e₂ hx))

end

namespace inward

variable [ParaPhysAPI] {c : WaveChoice 3} {O : Set (V 3)}
  {l m : V 3 → LC I K} {j k : V 3 → Jet2 (I → K)} {r s : ℝ}

theorem physAccel_local (h : c.inward O) (hr : 6 ≤ r) (hs : 5 ≤ s)
    (hl : (torGauge (sob r)).mem l) (hm : (torGauge (sob r)).mem m) (he : EqOn l m O)
    (hj : (torGauge (sob s)).mem j) (hk : (torGauge (sob s)).mem k) (he' : EqOn j k O) :
    EqOn (c.physAccel l j) (c.physAccel m k) O := by
  rw [physAccel_apply, physAccel_apply]
  have aux {d} (hd : inwardT d O) (p : Jet2 (I → K) →ₗ[ℝ] Jet2 (I → K)) :
      EqOn (physMul d (LC.residL I K ∘ l) (p ∘ j)) (physMul d (LC.residL I K ∘ m) (p ∘ k)) O :=
    physMul_local hd (by norm_num; exact hr) (by norm_num; exact hs)
      (tor_clm hl _) (tor_clm hm _) he.comp_left
      (tor_clm hj p.toContinuousLinearMap) (tor_clm hk p.toContinuousLinearMap) he'.comp_left
  intro x hx
  simp only [Pi.neg_apply, Pi.add_apply]
  rw [aux h.1 jetMain hx, aux h.2 jetPot hx]

theorem resid_local (h : c.inward O) (hr : 6 ≤ r) (hs : 5 ≤ s)
    (hl : (torGauge (sob r)).mem l) (hm : (torGauge (sob r)).mem m) (he : EqOn l m O)
    (hj : (torGauge (sob s)).mem (noTT ∘ j)) (hk : (torGauge (sob s)).mem (noTT ∘ k))
    (he' : EqOn j k O) :
    EqOn (c.resid l j) (c.resid m k) O := by
  have e := h.physAccel_local hr hs hl hm he hj hk he'.comp_left
  rw [physAccel_noTT, physAccel_noTT] at e
  intro x hx
  rw [resid_apply, resid_apply, e hx, he hx, he' hx]

theorem op_local (h : c.inward O) (hr : 6 ≤ r) (hs : 5 ≤ s)
    {l m : Ground (LC I K)} {u v : Ground (I → K)} {t : ℝ}
    (hl : (torGauge (sob r)).mem (l t)) (hm : (torGauge (sob r)).mem (m t))
    (he : EqOn (l t) (m t) O)
    (hu : (torGauge (sob s)).mem (u.j2x t)) (hv : (torGauge (sob s)).mem (v.j2x t))
    (he' : EqOn (u.j2 t) (v.j2 t) O) :
    EqOn (c.op l u t) (c.op m v t) O :=
  h.resid_local hr hs hl hm he hu hv he'

end inward

end Micro.WaveChoice

/-! ## Intertwining on jets -/

namespace WJ

section
open ContinuousLinearMap
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  (L : E →L[ℝ] F) (j : Jet2 E)

/-- Functoriality of jets for linear maps. -/
def jetMap : Jet2 E →L[ℝ] Jet2 F :=
  (L.prodMap (piMap fun _ => L)).prodMap (piMap fun _ => piMap fun _ => L)

theorem jetMap_apply :
    jetMap L j = ((L j.1.1, fun i => L (j.1.2 i)), fun i k => L (j.2 i k)) := rfl

theorem j2_clm_comp {f : V 4 → E} {z} (hf : ContDiffAt ℝ 2 f z) :
    j2 (L ∘ f) z = jetMap L (j2 f z) :=
  Prod.ext (Prod.ext rfl (funext fun i => pds_clm_comp (l := [i]) L (hf.of_le (by simp))))
    (funext fun i => funext fun j => pds_clm_comp (l := [i,j]) L hf)

theorem jetMap_noTT : jetMap L (noTT j) = noTT (jetMap L j) := by
  simp [noTT_apply, jetMap_apply, apply_ite]

theorem jetMap_jetTT : jetMap L (jetTT j) = jetTT (jetMap L j) := by
  simp only [jetTT, LinearMap.sub_apply, LinearMap.id_apply, map_sub, jetMap_noTT]

theorem jetMap_jetPot : jetMap L (jetPot j) = jetPot (jetMap L j) := by
  rw [jetPot_apply, jetPot_apply, jetMap_apply]
  exact Prod.ext (Prod.ext rfl (funext fun _ => map_zero _))
    (funext fun _ => funext fun _ => map_zero _)

theorem jetMap_jetMain : jetMap L (jetMain j) = jetMain (jetMap L j) := by
  simp only [jetMain, LinearMap.sub_apply, map_sub, jetMap_noTT, jetMap_jetPot]

end

namespace LC
open SmoothBranching.WJ.LC

variable {I J K R : Type*} [Fintype I] [Fintype J]
  [NormedRing K] [NormedAlgebra ℝ K] [NormedRing R] [NormedAlgebra ℝ R]

def Intertwines (l : LC I K) (m : LC J R) (L : (I → K) →L[ℝ] J → R) : Prop :=
  ∀ j, L (l.resid j) = m.resid (jetMap L j)

theorem intertwines_of_coeff {l : LC I K} {m : LC J R} {L : (I → K) →L[ℝ] J → R}
    (ha : l.a = m.a)
    (hb : ∀ i v, L (l.b i *ᵥ v) = m.b i *ᵥ L v)
    (hc : ∀ v, L (l.c *ᵥ v) = m.c *ᵥ L v) :
    l.Intertwines m L := by
  intro j
  simp only [jetMap_apply, resid, boxJet, lower, ha, map_neg, map_add, map_sum, map_smul, hb, hc]

open ContinuousLinearMap

theorem intertwines_pi {l : LC I K} {m : LC I R} {L : K →L[ℝ] R}
    (ha : l.a = m.a)
    (hb : ∀ i h k v, L (l.b i h k * v) = m.b i h k * L v)
    (hc : ∀ h k v, L (l.c h k * v) = m.c h k * L v) :
    l.Intertwines m (piMap fun _ => L) := by
  refine intertwines_of_coeff ha (fun i v => funext fun h => ?_) (fun v => funext fun h => ?_)
  · change L (∑ k, _) = ∑ k, m.b i h k * L (v k)
    simp only [map_sum, hb]
  · change L (∑ k, _) = ∑ k, m.c h k * L (v k)
    simp only [map_sum, hc]

theorem intertwines_toComplex (l : LC I ℝ) (L : ℝ →L[ℝ] ℂ) :
    l.Intertwines l.toComplex (piMap fun _ => L) :=
  intertwines_pi rfl
    (fun i h k v => map_smul L (l.b i h k) v)
    (fun h k v => map_smul L (l.c h k) v)

theorem intertwines_ofComplex (l : LC I ℝ) (L : ℂ →L[ℝ] ℝ) :
    l.toComplex.Intertwines l (piMap fun _ => L) :=
  intertwines_pi rfl
    (fun i h k v => map_smul L (l.b i h k) v)
    (fun h k v => map_smul L (l.c h k) v)

theorem intertwines_smul (l : LC I ℂ) (z : ℂ) :
    l.Intertwines l (lsmul ℝ ℂ z) :=
  fun j => (l.resid_smul z j).symm

end LC
end WJ

namespace Ground
open SmoothBranching.Ground

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {u : Ground E} {T : Set ℝ} {t : ℝ}

theorem Class.j2_clm (hu : u.Class 2 T) (ht : t ∈ T) (L : E →L[ℝ] F) :
    Ground.j2 (fun μ => L ∘ u μ) t = jetMap L ∘ u.j2 t :=
  funext fun x => WJ.j2_clm_comp L (hu t ht x)

theorem Class.j2x_clm (hu : u.Class 2 T) (ht : t ∈ T) (L : E →L[ℝ] F) :
    Ground.j2x (fun μ => L ∘ u μ) t = jetMap L ∘ u.j2x t := by
  rw [Ground.j2x, hu.j2_clm ht L]
  exact funext fun _ => (jetMap_noTT ..).symm

end Ground

namespace Micro.WaveChoice
open SmoothBranching.Micro SmoothBranching.Micro.WaveChoice

variable [ParaPhysAPI] {I J K R : Type} [Fintype I] [Fintype J]
  [NormedRing K] [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]
  [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  (c : WaveChoice 3) {l : V 3 → LC I K} {m : V 3 → LC J R}
  {L : (I → K) →L[ℝ] J → R} (j : V 3 → Jet2 (I → K))

theorem physAccel_intertwine (h : ∀ x, (l x).Intertwines (m x) L) :
    L ∘ c.physAccel l j = c.physAccel m (jetMap L ∘ j) := by
  rw [physAccel_apply, physAccel_apply]
  have aux (d f) := physMul_natural d (LC.residL I K ∘ l) (LC.residL J R ∘ m)
    (jetMap L) L h f
  rw [show jetMain ∘ (jetMap L ∘ j) = jetMap L ∘ (jetMain ∘ j) from
      funext fun _ => (jetMap_jetMain ..).symm,
    show jetPot ∘ (jetMap L ∘ j) = jetMap L ∘ (jetPot ∘ j) from
      funext fun _ => (jetMap_jetPot ..).symm, ← aux, ← aux]
  funext x
  simp only [Function.comp_apply, Pi.neg_apply, Pi.add_apply, map_neg, map_add]

theorem resid_intertwine (h : ∀ x, (l x).Intertwines (m x) L) :
    L ∘ c.resid l j = c.resid m (jetMap L ∘ j) := by
  funext x
  rw [Function.comp_apply, resid_apply, resid_apply, Function.comp_apply,
    ← LC.resid_jetTT, ← LC.resid_jetTT, map_sub, h x, jetMap_jetTT,
    ← c.physAccel_intertwine j h]
  rfl

theorem op_intertwine {l : Ground (LC I K)} {m : Ground (LC J R)}
    {u : Ground (I → K)} {T : Set ℝ} (hu : u.Class 2 T) {t} (ht : t ∈ T)
    (h : ∀ x, (l t x).Intertwines (m t x) L) :
    L ∘ c.op l u t = c.op m (fun μ => L ∘ u μ) t := by
  rw [op_apply, op_apply, hu.j2_clm ht, resid_intertwine c _ h]

theorem op_complex_smul (l : Ground (LC I ℂ)) {u : Ground (I → ℂ)}
    {T : Set ℝ} (hu : u.Class 2 T) (z : ℂ) :
    Set.EqOn (c.op l (z • u)) (z • c.op l u) T :=
  fun t ht => (c.op_intertwine hu ht (fun x => (l t x).intertwines_smul z)).symm

end Micro.WaveChoice

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
