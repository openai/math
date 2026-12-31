module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Coeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Singular
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Top
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusEmb
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsComm
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsPara
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobRCover
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRGrid
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearEq.EvolutionClosed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionGenerator
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionGeneratorMore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveEvolutionState
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportCos
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportDefect
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHigh
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHighOps
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.WaveTransportStrongAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportWeak

/-!
# Differentiating the system

Ambient torus part of [V], L2.3 and L7.3. Also contains some
ordinary comparison estimates. See `Convergence` (lifting API)
and `SupplyAPI` (outflow propagation).

* Lifting reaches the "top system" for one spatial derivative (see
  `Top`). It retains all potentials as well (in the singular application
  the potential may already be replaced). The axis hypotheses are stable
  under repeated lifting (`Strong.repeatUp`).
* `compare` compares evolutions by Duhamel, via the non-intertwining
  of generators (the leak). We apply this to commute one spatial
  derivative: `grad_compare`. The differentiated paradifferential
  evolution compares to the paradifferential evolution of the lifted
  system with a lower-order error (`grad_bound`). By commuting
  one derivative at a time we need only the one-derivative paraproduct
  commutator, on arbitrary high levels.
* `unlift`: given weakly null endpoints, if the lifted system at
  one level lower relates their gradients by HF (the sign defect
  transport relation), we recover HF on the original system.
  Instead of differentiating WKB to check compatibility of the two
  transport laws, we test against an actual reference evolution.
* `Chain.travel`: for singular perturbations as above, we inductively
  get polynomial propagation estimates and also (for very-high input)
  HF itself, at each integer level ≥ 1. At level one we use `Strong`
  (module) on the raw system and the small raw-versus-para error.
  To go up a level we commute one derivative: appeal to the previous
  level both for this system (on the error) and for the lift (main term).
  For HF, the error is negligible since the input has negligible norm
  one level down. Hence on gradients we have HF at the previous level;
  thus HF here by `unlift`.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Steps

set_option autoImplicit false

section

open Set Filter Topology MeasureTheory Wave Wave.HF Torus
open scoped Accelerate

variable {ι : Type} [Fintype ι]

variable {K : Scale} {I : ℋ (Set ℝ)}
variable {L : LinearEq ι} {a : ℋ (LinearEq ι)}

/-! ### Stability of lifts

Strengthen Reference/Singular with an extra derivative of principal
coefficients, forming Score/Strong. Then lifting preserves these
hypotheses: the new terms in the lift only cost a principal derivative
and lifting doesn't change the principals. -/

structure Score (L : LinearEq ι) : Prop where
  ref : Reference 101 L
  prin : COn 102 L.wp univ

structure Strong (K : Scale) (I : ℋ (Set ℝ)) (a : ℋ (LinearEq ι)) (L : LinearEq ι) : Prop
    extends Singular K I a L where
  score : Score L
  prin : Ev (COn 6 a.wp {x | x 0 ∈ I})
  poly (x : ℋ (X 4)) : Ev (x 0 ∈ I) → ∀ w : List (Fin 4), w.length ≤ 6 →
    K.Modt (pds w a.wp x)

-- Bundle the three spatial derivatives (product convenient for estimates).
-- The lifted coefficients depend linearly on these ("spring") and
-- the original coefficients, by the "hop" map.

abbrev Trip := WP × WP × WP

def triple (f : Fin 3 → WP) : Trip := (f 0, f 1, f 2)

def pick (k : Fin 3) : Trip →L[ℝ] WP :=
  ![.fst _ _ _, (ContinuousLinearMap.fst _ _ _).comp (.snd _ _ _),
    (ContinuousLinearMap.snd _ _ _).comp (.snd _ _ _)] k

lemma pick_triple (k : Fin 3) (f) : pick k (triple f) = f k := by
  fin_cases k <;> rfl

abbrev J := Fin 3
abbrev Slot := Option (Fin 4)
abbrev Lag (ι : Type) := Slot → ι → ι → ℝ

def dK (j : J) : WP →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun p => p.d j, fun _ _ => rfl⟩, fun _ _ => rfl⟩

def cK (i j : J) : WP →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun p => p.c i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩

def kick (b : Slot) (j : J) : WP →L[ℝ] ℝ :=
  b.elim 0 (Fin.cases ((2:ℝ) • dK j) (fun i => cK i j))

def entry (b : Slot) (r s : ι) : Lag ι →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun p => p b r s, fun _ _ => rfl⟩, fun _ _ => rfl⟩

def spring (L : LinearEq ι) (x) := triple (fun k => pd k.succ L.wp x)

omit [Fintype ι] in
lemma kick_eq (L : LinearEq ι) (x) (b : Slot) (k j) :
    kick b j (pick k (spring L x)) = extra L.wp x b k j := by
  rw [spring, pick_triple]
  cases b with
  | none => rfl
  | some i => cases i using Fin.cases <;> rfl

section
variable [DecidableEq ι]

def boost : Lag ι × Trip →L[ℝ] Lag (J × ι) :=
  .pi fun b => .pi fun o => .pi fun u =>
    (if o.1 = u.1 then (entry b o.2 u.2).comp (.fst _ _ _) else 0) +
    (if o.2 = u.2 then (kick b u.1).comp ((pick o.1).comp (.snd _ _ _)) else 0)

open ContinuousLinearMap in
def hop : Coeff ι × Trip →L[ℝ] Coeff (J × ι) :=
  ((fst ..).comp (.fst _ _ _)).prod
    (boost.comp (((snd ..).comp (.fst _ _ _)).prod (.snd _ _ _)))

lemma hop_eq (L : LinearEq ι) (x) : lift L x = hop (L x, spring L x) := by
  refine Prod.ext rfl ?_
  funext b o u
  change (if o.1 = u.1 then _ else 0) + (if o.2 = u.2 then _ else 0) =
    boost ((L x).low, spring L x) b o u
  simp only [boost, ContinuousLinearMap.pi_apply, add_apply]
  rw [← kick_eq]
  split_ifs <;> rfl

end

abbrev principal (ι : Type) [Fintype ι] : Coeff ι →L[ℝ] WP :=
  .fst ..

variable {x : X 4} {k : ℕ∞}

lemma smooth_wp (h : CAt k L x) : CAt k L.wp x := h.clm (principal ι)

omit [Fintype ι] in
lemma smooth_spring (hp : CAt (k+1) L.wp x) : CAt k (spring L) x :=
  (hp.pd _ le_rfl).prodMk ((hp.pd _ le_rfl).prodMk (hp.pd _ le_rfl))

section
variable [DecidableEq ι]

lemma smooth_lift (h : CAt k L x) (hp : CAt (k+1) L.wp x) : CAt k (lift L) x := by
  rw [funext (hop_eq L)]
  exact CAt.clm (h.prodMk (smooth_spring hp)) hop

lemma per_lift {t} (h : Per (slice L t)) (hp : ∀ x, CAt 1 L.wp (X.cons t x)) :
    Per (slice (lift L) t) := by
  have hw : Per (slice L.wp t) := fun x z => congrArg Prod.fst (h x z)
  intro x z
  rw [slice, slice, hop_eq, hop_eq]
  refine congrArg _ (Prod.ext (h x z) ?_)
  dsimp only [spring]
  refine congrArg triple (funext fun j => ?_)
  rw [← pd_slice j (hp _).diff1, ← pd_slice j (hp _).diff1]
  exact hw.pd j x z

lemma Score.up (h : Score L) : Score (lift L) :=
  ⟨⟨fun x hx => smooth_lift (h.ref.smooth x hx) (h.prin x hx),
    fun t => per_lift (h.ref.per t) (fun _ => (h.prin _ (mem_univ _)).lower (by decide)),
    h.ref.good⟩, h.prin⟩

-- Tooth = differential of principals, and lower coefficients.
-- This pair figures in Contrast; show it transforms linearly under lift.

abbrev Bite := X 4 →L[ℝ] WP

def spur : Bite →L[ℝ] Trip :=
  let f := fun k : J => ContinuousLinearMap.apply ℝ WP (Pi.single k.succ 1 : X 4)
  (f 0).prod ((f 1).prod (f 2))

open ContinuousLinearMap in
def chomp : Bite × Lag ι →L[ℝ] Bite × Lag (J × ι) :=
  (fst ..).prod (boost.comp ((snd ..).prod (spur.comp (.fst ..))))

def tooth (L : LinearEq ι) (x) := (fderiv ℝ L.wp x, (L x).low)

lemma chomp_eq (L : LinearEq ι) (x) : chomp (tooth L x) = tooth (lift L) x :=
  Prod.ext rfl (congrArg Prod.snd (hop_eq L x)).symm

end

lemma pw_transfer {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] {w : ℋ ℝ} {x y : ℋ E} {u v : ℋ F}
    (A : E →L[ℝ] F) (hu : Ev (A x = u)) (hv : Ev (A y = v))
    (h : Pw K (w • (x-y))) : Pw K (w • (u-v)) := by
  apply (h.map A).congr
  evt [hu, hv] with hx hy
  rw [map_smul, map_sub, hx, hy]

lemma contrast_up [DecidableEq ι] {D} (h : Contrast K D a L) :
    Contrast K D (lift a) (lift L) := by
  refine ⟨h.wp, fun p => ?_⟩
  obtain ⟨z, hz, h⟩ := h.node p
  refine ⟨z, hz, fun y hy hy' => ?_⟩
  let w : ℋ ℝ := wrad K.val z y
  have g : Pw K (w • (tooth a y - tooth L y)) := h y hy hy'
  change Pw K (w • (tooth (lift a) y - tooth (lift L) y))
  refine pw_transfer chomp ?_ ?_ g
  · exact Ev.all (chomp_eq a y)
  · exact Ev.all (chomp_eq L y)

lemma cmod_step {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℋ (X 4)} {m : ℕ} {f : ℋ (X 4 → E)}
    (h : CMod K (m+1) f x) (i) : CMod K m (pd i f) x :=
  ⟨h.reg.mono fun h => h.pd i (by simp), fun w hw =>
    (h.bound (w ++ [i]) (by simpa using hw)).congr (Ev.all (congrFun (pds_append ..) _))⟩

lemma cmod_cost {m} (h : Cost K m I a) (x : ℋ (X 4)) (hx : Ev (x 0 ∈ I)) : CMod K m a x :=
  ⟨(h.smooth.and hx).mono fun h => h.1 _ h.2, h.poly x hx⟩

lemma score (h : Reference 102 L) : Score L :=
  ⟨⟨h.smooth.lower (by decide), h.per, h.good⟩,
    fun x hx => smooth_wp (h.smooth x hx)⟩

lemma strong (h : SingularTop K I a L) : Strong K I a L := by
  have hc : Cost K 5 I a :=
    ⟨h.cost.smooth.mono fun h => h.lower (by decide), h.cost.per, h.cost.symm,
      fun x hx w hw => h.cost.poly x hx w (by omega)⟩
  exact ⟨⟨h.window, (score h.ref).ref, hc, h.contrast⟩, score h.ref,
    h.cost.smooth.mono fun h x hx => smooth_wp (h x hx),
    fun x hx => ((cmod_cost h.cost x hx).map (principal ι)).bound⟩

section
variable [DecidableEq ι]

lemma Strong.up (h : Strong K I a L) : Strong K I (lift a) (lift L) := by
  refine ⟨⟨h.window, h.score.up.ref, ⟨?_, ?_, h.cost.symm, ?_⟩, contrast_up h.contrast⟩,
    h.score.up, h.prin, h.poly⟩
  · exact (h.cost.smooth.and h.prin).mono fun h x hx => smooth_lift (h.1 _ hx) (h.2 _ hx)
  · exact (h.cost.per.and h.prin).mono fun h _ ht =>
      per_lift (h.1 _ ht) (fun _ => (h.2 _ ht).lower (by decide))
  · intro x hx w hw
    have hp : CMod K (5+1) a.wp x :=
      ⟨(h.prin.and hx).mono fun h => h.1 _ h.2, h.poly x hx⟩
    have g := cmod_step hp
    have hs : CMod K 5 (spring a) x := (g _).prodMk ((g _).prodMk (g _))
    refine ((((cmod_cost h.cost x hx).prodMk hs).map hop).bound w hw).congr (Ev.all fun [_] => ?_)
    rw [funext (hop_eq a)]

lemma Strong.repeatUp (h : Strong K I a L) (d : ℕ) :
    Strong K I (liftN d a) (liftN d L) := by
  induction d with
  | zero => exact h
  | succ d ih => exact ih.up

lemma Score.repeatUp (h : Score L) (d : ℕ) : Score (liftN d L) := by
  induction d with
  | zero => exact h
  | succ d ih => exact ih.up

end

lemma prod_bd {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] {u : X 3 → E} {v : X 3 → F}
    {s a b} (hu : Bd s u a) (hv : Bd s v b) : Bd s (fun x => (u x, v x)) (a+b) := by
  let U := ContinuousLinearMap.inl ℝ E F
  let V := ContinuousLinearMap.inr ℝ E F
  rw [show (fun x => (u x, v x)) = (fun x => U (u x)) + (fun x => V (v x)) by
    ext <;> simp [U, V]]
  exact ((hu.clm U).add (hv.clm V)).mono (add_le_add
    (mul_le_of_le_one_left hu.nonneg (U.opNorm_le_bound zero_le_one (by simp [U])))
    (mul_le_of_le_one_left hv.nonneg (V.opNorm_le_bound zero_le_one (by simp [V]))))

lemma lift_bd [DecidableEq ι] {t M} (h : Bd 5 (slice L t) M)
    (hw : Bd 6 (slice L.wp t) M) (hp : ∀ x, CAt 1 L.wp (X.cons t x)) :
    Bd 5 (slice (lift L) t) ((‖hop (ι := ι)‖ * 4) * M) := by
  have hd (k : J) : Bd 5 (slice (pd k.succ L.wp) t) M := by
    rw [← show pd k (slice L.wp t) = slice (pd k.succ L.wp) t from
      funext (fun x => pd_slice k (hp x).diff1)]
    convert hw.pd (by norm_num) k using 1; norm_num
  rw [funext (hop_eq L), show ‖hop (ι := ι)‖ * 4 * M = ‖hop (ι := ι)‖ * (M+(M+(M+M))) by ring]
  exact (prod_bd h (prod_bd (hd _) (prod_bd (hd _) (hd _)))).clm hop

/-! ### Gradients -/

variable {s : ℝ} {z : State ι}

lemma grad_has (h : (Y ι).Has s z) : (Y (J × ι)).Has (s-1) (grad z) :=
  Y.has_iff.mpr ⟨fun (k, i) => (op_dp _ k).has (h.y1 i), fun (k, i) => (op_dp _ k).has (h.y2 i)⟩

lemma down (s : ℝ) : s-1 ≤ s := sub_le_self _ zero_le_one

lemma depth {v : ι → D 3} (h : ∀ i, (tor 3).Has s (v i)) :
    ∑ i, (tor 3).norm s (v i)^2 = ∑ i, (tor 3).norm (s-1) (v i)^2 +
      ∑ j : J × ι, (tor 3).norm (s-1) (dp j.1 (v j.2))^2 := by
  rw [Fintype.sum_prod_type_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    simpa using norm_sq_dp (s := s-1) (u := v i) (by simpa using h i)

lemma energy (h : (Y ι).Has s z) :
    (Y ι).norm s z ^ 2 =
      (Y ι).norm (s-1) z ^ 2 + (Y (J × ι)).norm (s-1) (grad z) ^ 2 := by
  rw [Y.norm_sq h, Y.norm_sq (h.lower (down _)), Y.norm_sq (grad_has h),
    depth h.y1, depth h.y2]
  exact add_add_add_comm _ _ _ _

lemma op_grad (s : ℝ) : (Y ι).Op s (Y (J × ι)) (s-1) grad 1 := by
  constructor
  · exact fun _ _ => Prod.ext (funext fun (_, _) => dp_add ..) (funext fun (_, _) => dp_add ..)
  · exact fun c _ _ =>
      Prod.ext (funext fun (_, _) => dp_smul _ c _) (funext fun (_, _) => dp_smul _ c _)
  · intro x r h
    rw [one_mul]
    refine (grad_has h.has).bd.mono (le_trans ?_ h.norm_le)
    apply le_of_sq_le_sq _ h.has.bd.nonneg
    rw [energy h.has]
    exact le_add_of_nonneg_left (sq_nonneg _)

variable {z : ℋ (State ι)}

lemma weak_grad (h : Weak (Y ι) s z) : Weak (Y (J × ι)) (s-1) (grad z) :=
  h.op (Ev.all (op_grad _)) (Ev.all (op_grad _))

lemma weak_gradN (h : Weak (Y ι) s z) (d : ℕ) : Weak (Y (Aux ι d)) (s-d) (gradN d z) := by
  induction d with
  | zero => rw [Nat.cast_zero, sub_zero]; exact h
  | succ d ih => rw [Nat.cast_add_one, ← sub_sub]; exact weak_grad ih

/-! ### Comparing evolutions -/

section
variable {σ : Type} [Fintype σ]

variable {D : LinearEq σ} {m n : Mode} {I : Set ℝ} {t : ℝ}

def leak (L : LinearEq ι) (m) (D : LinearEq σ) (n) (F : State ι → State σ) (p) (u) :=
  F (L.gen m p u) - D.gen n p (F u)

variable {F : State ι → State σ} {Q : State σ → State σ} {c d q : ℝ}
variable {x : State ι} {a b : ℝ}

/-- We need an estimate after a projection Q (or with Q=id). Take
the bound one level above the one where we apply Duhamel. -/
lemma compare (hL : L.Valid m I s) (hD : D.Valid n I t) (ht : 0 ≤ t)
    (hc : (Y ι).Op s (Y σ) t F c) (hd : (Y ι).Op (s-1) (Y σ) (t-1) F d)
    (hq : (Y σ).Op (t-1) (Y σ) (t-1) Q q)
    (ha : a ∈ I) (hb : b ∈ I) (hx : (Y ι).Has s x)
    {R} (hlen : |b-a| ≤ R) {B}
    (hB : ∀ p ∈ uIcc a b, (Y σ).Bd t (Q (D.U n b p (leak L m D n F p (L.U m p a x)))) B) :
    (Y σ).Bd t (Q (F (L.U m b a x)) - Q (D.U n b a (F x))) (R * B) := by
  let u p := L.U m p a x
  let g p := L.gen m p (u p)
  let f p := leak L m D n F p (u p)
  have hu := hL.cont_U ha hx
  have hv := hc.contOn hu
  have hg := hL.cont_gen hu
  have he : (Y ι).Prim u g I := by
    simpa [LinearEq.Solves] using hL.solves_U ha hx
  have hv' : D.Solves n I (fun p => F (u p)) f := by
    rw [LinearEq.Solves, show (fun p => D.gen n p _ + f p) = fun p => F (g p) from
      funext fun _ => add_sub_cancel _ _]
    exact hd.prim hL.interval (hg.intble hL.compact)
      (fun _ hp => (hu.has hp).lower (down _)) he
  have hf : (Y σ).Intble (t-1) f (volume.restrict I) :=
    ((hd.contOn hg).sub (hD.cont_gen hv)).intble hL.compact
  have ht' : t-1 ≤ t := down _
  have h := hD.lower ht' (by intros; linarith only [ht])
  have hu' := h.duhamel (hv.lower ht') hv' hf ha hb
  have hi := (h.intble_U hb hf).subset (h.interval.uIcc_subset ha hb)
  obtain ⟨_, op⟩ := h.op_U
  rw [hL.U_self ha hx] at hu'
  rw [← hq.sub ((hv.has hb).lower ht') ((op _ hb _ ha).has ((hc.has hx).lower ht')),
    hu', LinearEq.run, add_sub_cancel_left, hq.intv hi]
  refine HScale.Bd.mono ?_ (mul_le_mul_of_nonneg_right hlen (hB a left_mem_uIcc).nonneg)
  have hB := (ae_restrict_mem (μ := volume) (measurableSet_uIcc (a := a) (b := b))).mono hB
  exact HScale.Mass.intv_bd (HScale.Mble.mass_const
    ⟨hB.mono fun _ h => h.has, (hq.intble hi).mble.meas⟩ (hB.mono fun _ h => h.norm_le))

end

/-! ### Commuting a spatial derivative -/

variable (c : ConeCover 3) (n : ℕ)

def A (f : X 3 → ℝ) := para c n (fcr f)

lemma A_zero (u) : A c n (fun _ => 0) u = 0 := by
  simp [A, fcr, para_zero_left]

lemma A_two (f) (u) : A c n (fun x => 2*f x) u = (2:ℂ) • A c n f u := by
  simp only [A, fcr, Complex.ofReal_mul, Complex.ofReal_ofNat, fc_const_mul, para_smul_left]

lemma A_add {f g} (hf : Continuous f) (hg : Continuous g) {u} (hu : Slow u) :
    A c n (fun x => f x + g x) u = A c n f u + A c n g u := by
  simp only [A, fcr, Complex.ofReal_add]
  rw [fc_add]
  · exact para_add_left _ _ (slow_fc _) (slow_fc _) hu
  · exact integrable_μ (Complex.continuous_ofReal.comp hf)
  · exact integrable_μ (Complex.continuous_ofReal.comp hg)

lemma A_split (p q : Prop) [Decidable p] [Decidable q] {f g}
    (hf : Continuous f) (hg : Continuous g) {u} (hu : Slow u) :
    A c n (fun x => (if p then f x else 0) + (if q then g x else 0)) u =
      (if p then A c n f u else 0) + (if q then A c n g u else 0) := by
  by_cases a : p <;> by_cases b : q <;> simp [a, b, A_add _ _ hf hg hu, A_zero]

-- Principal part of acceleration written as head(w,j)
-- contracted against ∂j jet(w). Lifting adds ∂k head to tail.

def head (w : Slot) (j : J) : Coeff ι →L[ℝ] ℝ := (kick w j).comp (principal ι)

def tail (w : Slot) (i j : ι) : Coeff ι →L[ℝ] ℝ := (entry w i j).comp (.snd ..)

def hi (B : X 3 → Coeff ι) (x : State ι) (i : ι) :=
  ∑ w, ∑ j, A c n (head w j ∘ B) (dp j (x.jet w i))

def lo (B : X 3 → Coeff ι) (x : State ι) (i : ι) :=
  ∑ w, ∑ j, A c n (tail w i j ∘ B) (x.jet w j)

lemma acc (B : X 3 → Coeff ι) (x : State ι) (i : ι) :
    (Mode.para c n).acc B x i = hi c n B x i + lo c n B x i := by
  unfold Mode.acc
  refine congrArg₂ (· + ·) ?_ rfl
  unfold hi
  rw [Fintype.sum_option, Fin.sum_univ_succ (n := 3),
    Finset.sum_eq_zero (f := fun j => A c n (head none j ∘ B) (dp j (x.jet none i)))
      (fun _ _ => A_zero ..), zero_add, add_comm]
  rw [Finset.smul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
    (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_)
  · exact (A_two _ _ (fun y => (B y).p.d j) _).symm
  · rw [dp_comm]
    rfl

omit [Fintype ι] in
lemma grad_jet (x : State ι) (w : Slot) (k : J) (i) :
    (grad x).jet w (k, i) = dp k (x.jet w i) := by
  cases w with
  | none => rfl
  | some j =>
    cases j using Fin.cases
    · rfl
    · exact dp_comm ..

section
variable [DecidableEq ι] {t : ℝ}

lemma tail_up (w k i j u) (hp : ∀ x, CAt 1 L.wp (X.cons t x)) :
    tail w (k, i) (j, u) ∘ slice (lift L) t = fun x =>
      (if k = j then (tail w i u ∘ slice L t) x else 0) +
      (if i = u then pd k (head w j ∘ slice L t) x else 0) := by
  funext x
  suffices h : pd k (head w j ∘ slice L t) x = extra L.wp (X.cons t x) w k j by
    rw [h]
    rfl
  change pd k (fun y => kick w j (slice L.wp t y)) x = _
  rw [pd_clm, pd_slice k (hp _).diff1, ← kick_eq, spring, pick_triple]
  exact (CAt.diff1 (cAt_slice (hp x)))

variable (hp : ∀ x, CAt 1 L.wp (X.cons t x))
variable (hB : Has 5 (slice L t))
variable {x : State ι} {s : ℝ} (hx : (Y ι).Has s x)
include hp hB hx

lemma lo_up (k : J) (i) :
    lo c n (slice (lift L) t) (grad x) (k, i) =
      ∑ w, ∑ u, A c n (tail w i u ∘ slice L t) (dp k (x.jet w u)) +
      ∑ w, ∑ j, A c n (pd k (head w j ∘ slice L t)) (dp j (x.jet w i)) := by
  rw [lo, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_prod_type]
  have e (j u) := A_split c n (k=j) (i=u)
    (hB.clm (tail w i u)).cont
    (((hB.clm (head w j)).pd (by norm_num) k).cont)
    ((op_dp _ j).has (hx.bd.jet w u).has).slow
  simp_rw [tail_up _ _ _ _ _ hp, grad_jet, Function.comp_def, e, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    simp
  · simp

-- One-derivative commutator for paraproduct; "dent" also subtracts
-- the expected differentiated-coefficient term.

def nick (k : J) (f : X 3 → ℝ) (u) := dp k (A c n f u) - A c n f (dp k u)
def dent (k : J) (f : X 3 → ℝ) (u) := nick c n k f u - A c n (pd k f) u

lemma leak_grad (k : J) (i) :
    (leak L (.para c n) (lift L) (.para c n) grad t x).2 (k, i) =
      ∑ w, ∑ j, dent c n k (head w j ∘ slice L t) (dp j (x.jet w i)) +
      ∑ w, ∑ u, nick c n k (tail w i u ∘ slice L t) (x.jet w u) := by
  have hh :
      hi c n (slice (lift L) t) (grad x) (k, i) =
      ∑ w, ∑ j, A c n (head w j ∘ slice L t) (dp k (dp j (x.jet w i))) := by
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun j _ => ?_
    rw [grad_jet, dp_comm]
    rfl
  simp only [leak, LinearEq.gen, Prod.snd_sub, Pi.sub_apply, acc, hh, lo_up c n hp hB hx]
  change dp k ((Mode.para _ _).acc _ _ _) - _ = _
  rw [acc]
  simp only [hi, lo, dp_add, dp_sum, dent, nick, Finset.sum_sub_distrib]
  abel

end

-- Also prepare a lower-order estimate for changing just the potential.

structure Same (B G : X 3 → Coeff ι) : Prop where
  wp (x : X 3) : (B x).p = (G x).p
  low (x : X 3) (w) : (B x).low (some w) = (G x).low (some w)

lemma Same.diff {B G : X 3 → Coeff ι} (h : Same B G) (x : State ι) (i) :
    (Mode.para c n).acc B x i - (Mode.para c n).acc G x i =
      ∑ u, (A c n (tail none i u ∘ B) (x.1 u) - A c n (tail none i u ∘ G) (x.1 u)) := by
  have hh (w j) : head w j ∘ B = head w j ∘ G := funext fun y =>
    congrArg (kick w j) (h.wp y)
  have hl (w j) : tail (some w) i j ∘ B = tail (some w) i j ∘ G := funext fun y =>
    congrFun (congrFun (h.low y w) i) j
  simp_rw [acc, hi, hh]
  rw [add_sub_add_left_eq_sub, lo, lo, Fintype.sum_option, Fintype.sum_option]
  simp_rw [hl]
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  rfl

/-! ### Quantitative commutation -/

/-- A loss, depending on the cutoff n, tolerable when 2^n has polynomial size. -/
def Fee (d : ℕ → ℝ) :=
  ∀ (K : Scale) (n : ℋ ℕ), K.Modt ((2:ℝ)^n) → K.Modt (d n)

lemma Fee.scale {f} (hf : Fee f) (r : ℝ) : Fee (fun n => r * f n) :=
  fun K n h => (K.const_bd r).modt.mul (hf K n h)

lemma fee (N : ℕ) (C : ℝ) : Fee (fun n => C * (c.cost N * 2^n)^N) :=
  Fee.scale (fun K _ h => ((K.const_bd _).modt.mul h).pow _) _

lemma scalar (t : ℝ) : ∃ d, Fee d ∧
    ∀ (n : ℕ) {M f}, Bd 5 f M → ∀ {u N},
      ((tor 3).Bd (t-1) u N → ∀ k, (tor 3).Bd t (dent c n k f u) (d n * M * N)) ∧
      ((tor 3).Bd t u N → ∀ k, (tor 3).Bd t (nick c n k f u) (d n * M * N)) ∧
      ((tor 3).Bd t u N → (tor 3).Bd t (A c n f u) (d n * M * N)) := by
  obtain ⟨n₁, C₁, _, dp⟩ := bd_dp_para 3 5 (t-1) t (by norm_num) (by linarith)
  obtain ⟨n₂, C₂, h₂, par⟩ := bd_para_sob 3 4 t (by norm_num)
  have bill : Fee (fun n => C₁ * (c.cost n₁ * 2^n)^n₁ + C₂ * (c.cost n₂ * 2^n)^n₂) :=
    fun K n h => (fee c _ _ K n h).add (fee c _ _ K n h)
  refine ⟨_, bill, ?_⟩
  intro n M f hf u N
  have hd (hu : (tor 3).Bd (t-1) u N) (k) := dp c n hf.fcr hu k
  simp_rw [← fcr_pd_real hf.has.per (hf.has.contDiff (k := 1) (by norm_num))] at hd
  rw [add_mul, add_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro hu k
    refine (hd hu k).mono (le_add_of_nonneg_right (mul_nonneg (mul_nonneg ?_ hf.nonneg) hu.nonneg))
    have := c.one_le_cost n₂
    positivity
  · intro hu k
    rw [← sub_add_cancel (nick c n k f u) (A c n (pd k f) u)]
    have hp : Bd 4 (pd k f) M := by
      convert hf.pd (by norm_num) k using 1; norm_num
    exact (hd (hu.lower (down _)) k).add (par c n hp.fcr hu)
  · intro hu
    exact (par c n (hf.fcr.lower (by norm_num)) hu).mono (le_add_of_nonneg_left
      (hd (hu.lower (sub_le_self _ zero_le_one)) 0).nonneg)

variable (ι)

lemma entries : ∃ C, ∀ {B : X 3 → Coeff ι} {M}, Bd 5 B M →
    (∀ w j, Bd 5 (head w j ∘ B) (C*M)) ∧
    (∀ w i j, Bd 5 (tail w i j ∘ B) (C*M)) := by
  let f : (Slot × J) ⊕ (Slot × ι × ι) → (Coeff ι →L[ℝ] ℝ) :=
    Sum.elim (fun z => head z.1 z.2) (fun z => tail z.1 z.2.1 z.2.2)
  refine ⟨‖f‖, fun {B M} h => ?_⟩
  have hh (i) := (h.clm (f i)).mono (mul_le_mul_of_nonneg_right (norm_le_pi_norm f i) h.nonneg)
  exact ⟨fun w j => hh (.inl (w, j)), fun w i j => hh (.inr (w, i, j))⟩

abbrev count : ℝ := Fintype.card ι

variable {ι}

lemma bill_sum {f : ι → D 3} {t M} (h : ∀ i, (tor 3).Bd t (f i) M) :
    (tor 3).Bd t (∑ i, f i) (count ι * M) := by
  simpa using HScale.bd_sum (p := Finset.univ) (fun i _ => h i)

lemma only_velocity {x : State ι} {R r} (h : x.1 = 0)
    (h₂ : ∀ i, (tor 3).Bd (s-1) (x.2 i) r) (hR : 2 * count ι * r = R) :
    (Y ι).Bd s x R := by
  rw [← hR]
  refine Y.bd (fun i => ?_) h₂
  rw [h]
  exact ((tor 3).bd_zero _).mono (h₂ i).nonneg

variable (ι)

/-- Differentiating across the generator: the error *preserves*
level. Regroup using the dent, which wins a derivative. -/
lemma grad_bound [DecidableEq ι] (t : ℝ) : ∃ d, Fee d ∧
    ∀ n {L : LinearEq ι} {p M}, (∀ y, CAt 1 L.wp (X.cons p y)) → Bd 5 (slice L p) M →
    ∀ {x N}, (Y ι).Bd t x N →
      (Y (J × ι)).Bd t (leak L (.para c n) (lift L) (.para c n) grad p x) (d n * M * N) := by
  obtain ⟨d, hd, hb⟩ := scalar c (t-1)
  obtain ⟨C, h⟩ := entries ι
  let r := 2 * count (J × ι) * count Slot * (count J + count ι) * C
  refine ⟨_, hd.scale r, ?_⟩
  intro n L p M hp hL x N hx
  have hdent (k w j i) := (hb n ((h hL).1 w j)).1
    (((op_dp _ j).bd (hx.jet w i)).mono (le_of_eq (one_mul _))) k
  have hnick (k w i j) := (hb n ((h hL).2 w i j)).2.1 (hx.jet w j) k
  have hvel (i : J × ι) := (bill_sum fun w => bill_sum fun j => hdent i.1 w j i.2).add
    (bill_sum fun w => bill_sum fun j => hnick i.1 w i.2 j)
  simp_rw [← leak_grad c n hp hL.has hx.has] at hvel
  exact only_velocity (sub_self _) hvel (by unfold r; ring)

/-- Changing potential: the error gains one level. -/
lemma lower_bound (t : ℝ) : ∃ d, Fee d ∧
    ∀ n {L G : LinearEq ι} {p M}, Bd 5 (slice L p) M → Bd 5 (slice G p) M →
    Same (slice L p) (slice G p) →
    ∀ {x N}, (Y ι).Bd (t-1) x N →
      (Y ι).Bd t (leak L (.para c n) G (.para c n) id p x) (d n * M * N) := by
  obtain ⟨d, hd, hb⟩ := scalar c (t-1)
  obtain ⟨C, h⟩ := entries ι
  let r := 4 * count ι ^ 2 * C
  refine ⟨_, hd.scale r, ?_⟩
  intro n L G p M hL hG hs x N hx
  have hvel (i) := bill_sum fun j => ((hb n ((h hL).2 none i j)).2.2 (hx.y1 j)).sub
    ((hb n ((h hG).2 none i j)).2.2 (hx.y1 j))
  simp_rw [← hs.diff] at hvel
  exact only_velocity (sub_self _) hvel (by unfold r; ring)

variable {ι}

lemma op_id {t} (h : t ≤ s) : (Y ι).Op s (Y ι) t id 1 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun hx => (hx.lower h).mono (one_mul _).ge⟩

def Op (I : Set ℝ) (L : LinearEq ι) (m : Mode) (s C : ℝ) :=
  ∀ b ∈ I, ∀ a ∈ I, (Y ι).Op s (Y ι) s (L.U m b a) C

/-- Comparing the gradient of a para evolution to the lifted
evolution. Costs only propagation bounds one level down. -/
lemma grad_compare [DecidableEq ι] (s : ℝ) (hs : 0 ≤ s-1) : ∃ d, Fee d ∧
    ∀ n, let m := Mode.para c n
    ∀ {L : LinearEq ι} {T : Set ℝ} {M B C},
    L.Valid m T s → (lift L).Valid m T (s-1) →
    (∀ p ∈ T, ∀ y, CAt 1 L.wp (X.cons p y)) →
    (∀ p ∈ T, Bd 5 (slice L p) M) →
    Op T L m (s-1) B → Op T (lift L) m (s-1) C →
    ∀ {a b}, a ∈ T → b ∈ T → ∀ {R}, |b-a| ≤ R → ∀ {x}, (Y ι).Has s x →
    (Y (J × ι)).Bd (s-1) (grad (L.U m b a x) - (lift L).U m b a (grad x))
      (R * (C * (d n * M * (B * (Y ι).norm (s-1) x)))) := by
  obtain ⟨d, hd, h⟩ := grad_bound ι c (s-1)
  refine ⟨d, hd, ?_⟩
  intro n m L T M B C hL hV hp hm hB hC a b ha hb R hlen x hx
  apply compare hL hV hs (op_grad _) (op_grad _) (op_id le_rfl) ha hb hx hlen
  intro p hp'
  have ht := hL.interval.uIcc_subset ha hb hp'
  exact (hC b hb p ht).bd
    (h n (hp p ht) (hm p ht) ((hB p ht a ha).bd (hx.lower (down _)).bd))

end

section

open Set Filter Topology Wave Wave.HF Torus PDO Ray
open scoped Accelerate Matrix.Norms.Elementwise

/-! ### Defect of a gradient

At the normalized level this is an application of the defect law
for a Fourier multiplier. Test after selecting one component of
the spatial gradient; summing over these recovers each sign of the
original defect separately. -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Echo

def r (k : J) (ξ : X 3) := brR 1 ξ ^ (-1:ℝ) * ξ k
def q (k : J) (z : Phase 3) := freq z ^ (-1:ℝ) * z.2 k

lemma principal (k : J) : Principal 0 (fun z => r k z.2) (q k) := by
  rw [principal_iff, ← neg_add_cancel (1:ℝ)]
  let A : X 3 →L[ℝ] ℝ := .proj k
  refine ⟨?_, (cos_freq_rpow _).smul (cos_momentum.clm A), fun p => ?_⟩
  · have h := ((plan.strong_weight (-1)).mul (plan.strong_coord k)).sy
    rw [mul_one] at h
    exact h
  · unfold q
    rw [p.freq_q, Real.one_rpow]
    exact (p.shows_weight _).smul (p.shows_fiber.clm A)

/-- Matrix extracting selected coordinates. -/
def row {α β : Type} [DecidableEq β] (f : α → β) : Matrix α β ℂ :=
  Matrix.of fun i j => if f i = j then 1 else 0

lemma row_apply {α β : Type} [DecidableEq β] [Fintype β] (f : α → β) (i : α) (v : β → ℂ) :
    ∑ j, row f i j * v j = v (f i) := by simp [row]

abbrev Tag (ι : Type) := ι ⊕ ι
abbrev big (ι : Type) := J × ι

abbrev insert (k : J) : Tag ι → Tag (big ι) := Sum.map (k, ·) (k, ·)

abbrev key (k : J) : Matrix (Tag ι) (Tag (big ι)) ℂ := row (insert k)
abbrev single (k : J) : Matrix ι (big ι) ℂ := row (k, ·)

lemma projection_key (L : LinearEq ι) (e : Bool) (t : ℝ) (k : J) (z) :
    projection L e t z * key k = single k * projection (lift L) e t z := by
  rw [projection, projection, Matrix.smul_mul, Matrix.mul_smul]
  change _ • _ = _ • _
  refine congrArg (_ • ·) ?_
  ext i u
  rw [Matrix.mul_apply, Matrix.mul_apply, single, row_apply]
  rw [Fintype.sum_sum_type]
  simp only [Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  cases u <;> simp [key, row, insert, show (lift L).prin = L.prin from rfl]

def dia (y : ℝ) : EndMat (Tag ι) := (y * Complex.I) • 1

lemma dia_principal (k : J) :
    Principal 0 (fun z => dia (ι := ι) (r k z.2)) (dia ∘ q k) := by
  let g : ℝ →L[ℝ] EndMat (Tag ι) :=
    (LinearMap.toContinuousLinearMap (LinearMap.toSpanSingleton ℝ _
      (Complex.I • (1 : EndMat (Tag ι)))))
  have h : dia = ⇑g := by
    funext y
    change (y * Complex.I) • (1 : EndMat (Tag ι)) = y • Complex.I • 1
    rw [mul_smul, Complex.coe_smul]
  rw [h]
  exact (principal k).map g

lemma dia_sq (y : ℝ) (M : EndMat (Tag ι)) :
    (dia y).conjTranspose * M * dia y = y ^ 2 • M := by
  rw [dia, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, one_mul,
    Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, ← Complex.coe_smul (y^2)]
  congr 1
  simp
  ring_nf
  simp

lemma mode_eq (x : D 3) (s : ℝ) (k : J) (p : Z 3) :
    let b := brR 1 (lat p)
    b^(s-1) • dp k x p = ((r k (lat p):ℂ) * Complex.I) * (b^s • x p) := by
  intro b
  have hb : 0 < b := br_pos _
  rw [dp, r, show s-1 = s + (-1) from rfl, Real.rpow_add hb]
  change _ = ((↑(b^(-1:ℝ) * ↑(p k)):ℂ) * _) * _
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_intCast]
  ring

lemma grad_mode (s : ℝ) (x : State ι) (k i) (p : Z 3) :
    ∑ j, key k i j * normalized (s-1) (grad x) j p =
    ∑ j, dia (r k (lat p)) i j * normalized s x j p := by
  rw [key, row_apply]
  simp only [dia, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, ite_mul,
    mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  cases i with
  | inl i => exact mode_eq (x.1 i) s k p
  | inr i => exact mode_eq (x.2 i) (s-1) k p

def sandwich {α β : Type} [Fintype α] (M : Symb 3 (Matrix α β ℂ))
    (a : Symb 3 (EndMat α)) : Symb 3 (EndMat β) :=
  fun z => (M z).conjTranspose * a z * M z

omit [DecidableEq ι] in
lemma obs {β : Type} [Fintype β] {M : Symb 3 (Matrix ι β ℂ)} (h : Obs M)
    {a} (ha : Obs a) : Obs (sandwich M a) :=
  (h.conjTranspose.mm0 ha).mm0 h

variable {x : ℋ (State ι)} {s : ℝ}

-- Normalized gradient, component k selected via key, compared to
-- original state via scalar symbol dia. defect_fourier is the rule
-- that applying a Fourier multiplier sandwiches the observable.

lemma change_defect (hx : Weak (Y ι) s x) {a : Symb 3 (EndMat (Tag ι))} (ha : Obs a) (k : J) :
    defect (normalized (s-1) (grad x)) (sandwich (fun _ => key k) a) =
    defect (normalized s x) (sandwich (dia ∘ q k) a) := by
  have e₁ := defect_fourier (weak_grad hx).normalized
    (f := fun _ => key k) (principal_const _) ha
  have e₂ := defect_fourier hx.normalized (f := dia ∘ r k) (dia_principal k) ha
  unfold Function.comp at e₂
  simp_rw [grad_mode] at e₁
  exact e₁.symm.trans e₂

lemma q_sum (z : Phase 3) (hz : z.2 ≠ 0) : ∑ k, q k z ^ 2 = 1 := by
  simp_rw [q, mul_pow, Real.rpow_neg_one, ← Finset.mul_sum, inv_pow]
  rw [← len_sq]
  exact inv_mul_cancel₀ (pow_ne_zero _ (len_pos.mpr hz).ne')

lemma deflect (hx : Weak (Y ι) s x) {a : Symb 3 (EndMat (Tag ι))} (ha : Obs a) :
    defect (normalized s x) a =
    ∑ k, defect (normalized (s-1) (grad x)) (sandwich (fun _ => key k) a) := by
  have hk (k : J) := obs (dia_principal k).cos ha
  simp_rw [change_defect hx ha, ← defect_sum hx.normalized (fun k _ => hk k)]
  refine defect_congr_off_zero fun z hz => ?_
  simp only [Finset.sum_apply, sandwich, Function.comp_apply, dia_sq]
  rw [← Finset.sum_smul, q_sum z hz, one_smul]

lemma flip (L : LinearEq ι) (e t k) (a) :
    sandwich (fun _ => key k) (sandwich (projection L e t) a) =
    sandwich (projection (lift L) e t) (sandwich (fun _ => single k) a) := by
  funext z
  simp only [sandwich]
  generalize a z = M
  simp only [Matrix.mul_assoc]
  rw [projection_key, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, projection_key]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma at_sign (hx : Weak (Y ι) s x) {L : LinearEq ι} (h : Score L)
    (e t) (a) (ha : Obs a) :
    atSign L s e t x a =
      ∑ k, atSign (lift L) (s-1) e t (grad x) (sandwich (fun _ => single k) a) := by
  have hπ := (h.ref.ready (by decide) univ).projection (mem_univ t) e
  have g := deflect hx (obs hπ ha)
  simp_rw [flip] at g
  exact g

end Echo

/-! ### Comparison with fixed-reference evolution -/

/- Given x,y with HF on gradients, we can compare y with z from
a fixed para evolution on x instead. That evolution satisfies HF.
And its gradient has the lifted HF from the gradient of x (by
gradient commutation; the error is small). So the sign defects on
gradients for y and z agree at final time. Thus so do their own
sign defects (`Echo.at_sign`). This gives `unlift`, and we iterate. -/

def chart : ConeCover 3 := grid ∅ 1

def fixed := Mode.para chart 0

variable {L : LinearEq ι} {x : ℋ (State ι)} {s : ℝ}

omit [DecidableEq ι] in
lemma Score.valid (h : Score L) (s a b : ℝ) : L.Valid fixed (uIcc a b) s :=
  (h.ref.valid (by decide) _ _).para _ _ _

lemma baseline (h : Score L) (hx : Weak (Y ι) s x) (a b : ℝ) :
    HF L s a b x (L.U fixed b a x) := by
  obtain ⟨M, N, hv⟩ := h.valid s a b
  refine HF.evolve (h.ref.ready (by decide) _) ?_ (Ev.all hv) ?_ (Ev.all fun h => by cases h) hx
  · refine Approx.of_cv tendsto_const_nhds tendsto_const_nhds (fun u y hy _ => ?_)
    have hs (y) : CAt 100 L y := (h.ref.smooth _ (mem_univ _)).lower (by decide)
    exact ⟨fun _ hh => Ev.all ((hs u).lower hh), hs _, fun w hw =>
      ((hs y).pds (l := 0) w (by simpa using hw)).continuousAt.tendsto.comp hy⟩
  · intro n
    exact Gauge.Dom.of_const (C := ‖fixed.cost n‖) (Ev.all (by simp))

lemma scratch (h : Score L) (hx : Weak (Y ι) s x) (a b : ℝ) (hs : 0 ≤ s-1) :
    HF (lift L) (s-1) a b (grad x) (grad (L.U fixed b a x)) := by
  apply HF.upgrade (baseline h.up (weak_grad hx) a b)
  · simpa only [sub_self] using (Small.zero (Y (J × ι)) (s-1))
  obtain ⟨d, _, hgrad⟩ := grad_compare (ι := ι) chart s hs
  obtain ⟨B, hB⟩ := (h.valid (s-1) a b).op_U
  obtain ⟨C, hC⟩ := (h.up.valid (s-1) a b).op_U
  obtain ⟨M, hM⟩ := (h.valid s a b).low
  have hp {z} := hgrad 0 (h.valid s a b) (h.up.valid _ a b)
    (fun _ _ _ => (h.prin _ (mem_univ _)).lower (by decide)) hM.bd hB hC
    left_mem_uIcc right_mem_uIcc le_rfl (x := z)
  have he := (((hx.low.const_mul B).const_mul (d 0 * M)).const_mul C).const_mul |b-a|
  rw [mul_zero, mul_zero, mul_zero, mul_zero] at he
  exact Small.of_bd (hx.has.mono (fun hx => hp hx)) he

lemma unlift (h : Score L) (hx : Weak (Y ι) s x) {y : ℋ (State ι)} (hy : Weak (Y ι) s y)
    {a b} (hs : 0 ≤ s-1) (g : HF (lift L) (s-1) a b (grad x) (grad y)) :
    HF L s a b x y := by
  have h₁ := baseline h hx a b
  have h₂ := scratch h hx a b hs
  refine ⟨h₁.ready, h₁.mask, hx, hy, fun e f hf => ?_⟩
  rw [← h₁.pull e _ hf, Echo.at_sign hy h _ _ _ hf, Echo.at_sign h₁.right h _ _ _ hf]
  exact Finset.sum_congr rfl fun k _ =>
    (g.pull _ _ (Echo.obs (Cos.const _) hf)).trans
      (h₂.pull _ _ (Echo.obs (Cos.const _) hf)).symm

lemma unwind (h : Score L) (hx : Weak (Y ι) s x) {y : ℋ (State ι)} (hy : Weak (Y ι) s y)
    (d : ℕ) {a b} (hs : 0 ≤ s-d)
    (g : HF (liftN d L) (s-d) a b (gradN d x) (gradN d y)) :
    HF L s a b x y := by
  induction d with
  | zero =>
    rw [Nat.cast_zero, sub_zero] at g
    exact g
  | succ d ih =>
    rw [Nat.cast_add_one, ← sub_sub] at g hs
    exact ih (hs.trans (down _))
      (unlift (h.repeatUp d) (weak_gradN hx d) (weak_gradN hy d) hs g)

end

open Set Filter Topology MeasureTheory Wave Wave.HF Torus
open scoped Accelerate

variable {ι : Type} [Fintype ι]

/-! ### Polynomial estimates on a chain of singular systems -/

def cut (n : ℕ) := ((2:ℝ)^n) ^ (-0.25 : ℝ)

/-- Hypotheses preserved by lifting (with M changed by at most
a constant factor). "fade": cutoff high enough for a small
raw-versus-para error. -/
structure Chain (K : Scale) (n : ℋ ℕ) (I : ℋ (Set ℝ)) (a : ℋ (LinearEq ι))
    (L : LinearEq ι) (M : ℋ ℝ) : Prop extends Strong K I a L where
  cap : K.Modt M
  bd : Ev (∀ t ∈ I, Bd 5 (slice a t) M ∧ Bd 6 (slice a.wp t) M)
  fade : Cv (cut n * M) 0
  mode : K.Modt ((2:ℝ)^n)

variable {K : Scale} {n : ℋ ℕ} {I : ℋ (Set ℝ)} {a : ℋ (LinearEq ι)}
  {L : LinearEq ι} {M : ℋ ℝ} (h : Chain K n I a L M)
include h

lemma Chain.c1 : Ev (∀ t ∈ I, ∀ y, CAt 1 a.wp (X.cons t y)) :=
  h.prin.mono fun h _ ht _ => (h _ ht).lower (by decide)

lemma Chain.up [DecidableEq ι] : ∃ M', Chain K n I (lift a) (lift L) M' := by
  let B := ‖hop (ι := ι)‖ * 4
  let C := max B 1
  refine ⟨C*M, h.toStrong.up, (K.const_bd C).modt.mul h.cap, ?_, ?_, h.mode⟩
  · evt [h.bd, h.c1] with hb hp
    intro t ht
    obtain ⟨ht₁, ht₂⟩ := hb t ht
    exact ⟨(lift_bd ht₁ ht₂ (hp _ ht)).mono (mul_le_mul_of_nonneg_right (le_max_left ..) ht₁.nonneg),
      ht₂.mono (le_mul_of_one_le_left ht₂.nonneg (le_max_right ..))⟩
  · have g := h.fade.const_mul C
    rw [mul_zero] at g
    exact g.congr (fun _ => mul_left_comm ..)

omit h

/-- Polynomial propagation bound (operator norm on level s),
and defect relation on endpoints from very-high inputs. -/
structure Travel [DecidableEq ι] (K : Scale) (m : ℋ Mode) (I : ℋ (Set ℝ))
    (a : ℋ (LinearEq ι)) (L : LinearEq ι) (s : ℝ) : Prop where
  op : ∃ C : ℋ ℝ, K.Modt C ∧ Ev (Op I a m s C)
  defect {p q : ℋ ℝ} {r t : ℝ} (hp : Ev (p ∈ I)) (hq : Ev (q ∈ I)) (hp' : Cv p r) (hq' : Cv q t)
      {x : ℋ (State ι)} (hx : Weak (Y ι) s x) (h₀ : K.Negl ((Y ι).norm (s-1) x)) :
    HF L s r t x (a.U m q p x)

/-- Difference of endpoints controlled by a small generator leak. -/
lemma starting {a : LinearEq ι} {m : Mode} {I : Set ℝ} {B e C}
    (h : a.Valid .raw I 1) (hg : a.Valid m I 1)
    (hb : ∀ t ∈ I, |t| ≤ B) (hc : Op I a .raw 1 C)
    (hf : ∀ t ∈ I, (Y ι).Op 0 (Y ι) 1 (fun x => a.gen .raw t x - a.gen m t x) e)
    (he : (B+B)*C*e ≤ 1/2) :
    Op I a m 1 (2*C) ∧
    ∀ p ∈ I, ∀ q ∈ I, ∀ x N, (Y ι).Bd 1 x N → (Y ι).Bd 1
      (a.U m q p x - a.U .raw q p x) ((B+B)*C*e*(2*C*N)) := by
  have err {p q} (hp : p ∈ I) (hq : q ∈ I) {x} (hx : (Y ι).Has 1 x) {D}
      (hD : ∀ t ∈ I, (Y ι).Bd 1 (a.U m t p x) D) :
      (Y ι).Bd 1 (a.U m q p x - a.U .raw q p x) ((B+B)*C*e*D) := by
    rw [mul_assoc, mul_assoc]
    refine compare hg h zero_le_one (op_id le_rfl) (op_id le_rfl)
      (op_id le_rfl) hp hq hx ((abs_sub ..).trans (add_le_add (hb _ hq) (hb _ hp))) ?_
    intro t ht
    have ht := h.interval.uIcc_subset hp hq ht
    apply (hc _ hq _ ht).bd
    unfold leak
    rw [id_eq, id_eq, ← neg_sub]
    exact ((hf _ ht).bd ((hD _ ht).lower zero_le_one)).neg
  suffices g : Op I a m 1 (2*C) from ⟨g, fun _ hp _ hq _ _ hx =>
    err hp hq hx.has (fun _ ht => (g _ ht _ hp).bd hx)⟩
  obtain ⟨_, hop⟩ := hg.op_U
  intro q hq p hp
  refine {hop _ hq _ hp with bd := ?_}
  intro x R hx
  have hu := hg.cont_U hp hx.has
  obtain ⟨t, ht, hmax⟩ := hg.compact.exists_isMaxOn ⟨_, hp⟩ hu.norm
  have hD (q) (hq : q ∈ I) := (hu.has hq).bd.mono (hmax hq)
  have he' := ((err hp ht hx.has hD).mono
    (mul_le_mul_of_nonneg_right he (hD t ht).nonneg)).add ((hc t ht p hp).bd hx)
  rw [sub_add_cancel] at he'
  exact (hD q hq).mono (by linarith only [he'.norm_le])

lemma ceiling (c : ConeCover 3) :
    ∃ D : ℝ, ∀ {a : LinearEq ι} {t M}, Bd 5 (slice a t) M →
      ∀ n, (Y ι).Op 0 (Y ι) 1 (fun x => a.gen .raw t x - a.gen (.para c n) t x) (D * (cut n * M)) := by
  obtain ⟨l, H, _, h⟩ := LinearEq.op_rem_small ι
  refine ⟨H * c.cost l ^ l, fun ha n => ?_⟩
  rw [← mul_assoc]
  exact h ha c n

variable (c : ConeCover 3)

include h

lemma Chain.valid (s : ℝ) : Ev (a.Valid (.para c n) I s) :=
  h.toSingular.valid.mono (fun h => h.para c n s)

variable [DecidableEq ι]

lemma Chain.base : Travel K (.para c n) I a L 1 := by
  obtain ⟨C, _, hC⟩ := h.toSingular.op
  obtain ⟨B, hB⟩ := h.window.bd
  obtain ⟨D, hd⟩ := ceiling (ι := ι) c
  let eps : ℋ ℝ := (B+B)*C*(D * (cut n * M))
  have he : Cv eps 0 := by
    simpa only [mul_zero] using (h.fade.const_mul D).const_mul ((B+B)*C)
  let m : ℋ Mode := .para c n
  have hop : Ev (Op I a m 1 (2*C) ∧
      ∀ p ∈ I, ∀ q ∈ I, ∀ x N, (Y ι).Bd 1 x N → (Y ι).Bd 1
        (a.U m q p x - a.U .raw q p x) (eps * (2*C*N))) := by
    have hl : Ev (eps ≤ 1/2) := he (ge_mem_nhds (by norm_num))
    evt [h.toSingular.valid, h.valid c 1, hB, hC, hl, h.bd] with hr hg hb hc he hbd
    exact starting hr hg hb (fun _ ht _ hs => hc _ hs _ ht) (fun _ ht => hd (hbd _ ht).1 _) he
  refine ⟨⟨_, (K.const_bd _).modt, hop.mono (fun h => h.1)⟩, ?_⟩
  intro p q r t hp hq hp' hq' x hx _
  refine HF.upgrade (h.toSingular.hf hp hq hp' hq' hx) ?_ ?_
  · simpa only [sub_self] using Small.zero (Y ι) 1
  obtain ⟨N, hx⟩ := hx.bd
  have he' := he.mul_const (2*C*N)
  rw [zero_mul] at he'
  refine Small.of_bd ?_ he'
  evt [hop, hp, hq, hx] with g hp hq hx
  exact g.2 _ hp _ hq _ _ hx

omit h

omit [DecidableEq ι] in
lemma strength {s : ℝ} {x : State ι} {N M}
    (hx : (Y ι).Has s x) (hl : (Y ι).Bd (s-1) x N)
    (hg : (Y (J × ι)).Bd (s-1) (grad x) M) :
    (Y ι).Bd s x (N+M) := by
  refine hx.bd.mono (le_of_sq_le_sq ?_ (add_nonneg hl.nonneg hg.nonneg))
  rw [energy hx, add_sq]
  exact add_le_add
    ((pow_le_pow_left₀ hl.has.bd.nonneg hl.norm_le _).trans
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) hl.nonneg) hg.nonneg)))
    (pow_le_pow_left₀ hg.has.bd.nonneg hg.norm_le _)

omit [DecidableEq ι] in
lemma weak_strength {s : ℝ} {x : ℋ (State ι)} (hx : Ev ((Y ι).Has s x))
    (hl : Cv ((Y ι).norm (s-1) x) 0) (hg : Weak (Y (J × ι)) (s-1) (grad x)) :
    Weak (Y ι) s x := by
  obtain ⟨M, hg⟩ := hg.bd
  refine ⟨⟨1+M, ?_⟩, hl⟩
  have hl : Ev ((Y ι).norm (s-1) x ≤ 1) := hl (ge_mem_nhds zero_lt_one)
  evt [hx, hl, hg] with hx hl hg
  exact strength hx ((hx.lower (down _)).bd.mono hl) hg

-- Packaged gradient comparison error estimate.

def Guided (I : Set ℝ) (a : LinearEq ι) (m : Mode) (s E : ℝ) :=
  ∀ p ∈ I, ∀ q ∈ I, ∀ x, (Y ι).Has s x →
    (Y (J × ι)).Bd (s-1) (grad (a.U m q p x) - (lift a).U m q p (grad x))
      (E * (Y ι).norm (s-1) x)

lemma up_op {I : Set ℝ} {a : LinearEq ι} {m s B C E}
    (h : a.Valid m I s) (hb : Op I a m (s-1) B)
    (hc : Op I (lift a) m (s-1) C) (hg : Guided I a m s E) :
    Op I a m s (B+(|E|+C)) := by
  obtain ⟨_, hop⟩ := h.op_U
  intro q hq p hp
  refine {hop q hq p hp with bd := ?_}
  intro x N hx
  have hx' := hx.lower (down _)
  have h₂ := ((hg p hp q hq x hx.has).mono
    (mul_le_mul (le_abs_self _) hx'.norm_le hx'.has.bd.nonneg (abs_nonneg _))).add
    ((hc _ hq _ hp).bd (((op_grad _).bd hx).mono (one_mul _).le))
  rw [sub_add_cancel] at h₂
  rw [add_mul, add_mul]
  exact strength ((hop q hq p hp).has hx.has) ((hb _ hq _ hp).bd hx') h₂

section
include h
variable {s : ℝ} (hs : 0 ≤ s-1)

include hs

lemma Chain.guided {B C : ℋ ℝ} (hb : K.Modt B) (hc : K.Modt C)
    (hB : Ev (Op I a (.para c n) (s-1) B))
    (hC : Ev (Op I (lift a) (.para c n) (s-1) C)) :
    ∃ E : ℋ ℝ, K.Modt E ∧ Ev (Guided I a (.para c n) s E) := by
  obtain ⟨_, hu⟩ := h.up
  obtain ⟨d, hd, hg⟩ := grad_compare (ι := ι) c s hs
  obtain ⟨D, hD⟩ := h.window.bd
  refine ⟨(D+D)* (C * (d n * M * B)),
    (K.const_bd _).modt.mul (hc.mul (((hd K n h.mode).mul h.cap).mul hb)), ?_⟩
  evt [h.valid c s, hu.valid c (s-1), h.c1, h.bd, hD, hB, hC] with v w hp hM hD hB hC
  intro p hp' q hq x hx
  rw [mul_assoc, mul_assoc, mul_assoc]
  exact hg n v w hp (fun _ ht => (hM _ ht).1) hB hC hp' hq
    ((abs_sub ..).trans (add_le_add (hD q hq) (hD p hp'))) hx

lemma Chain.step (h₁ : Travel K (.para c n) I a L (s-1))
    (h₂ : Travel K (.para c n) I (lift a) (lift L) (s-1)) :
    Travel K (.para c n) I a L s := by
  obtain ⟨B, hb, hB⟩ := h₁.op
  obtain ⟨C, hc, hC⟩ := h₂.op
  obtain ⟨E, he, hg⟩ := h.guided c hs hb hc hB hC
  refine ⟨⟨_, hb.add (he.norm.add hc), ?_⟩, ?_⟩
  · evt [h.valid c s, hB, hC, hg] with v b k g
    exact up_op v b k g
  intro p q r t hp hq hp' hq' x hx h₀
  let y : ℋ (State ι) := a.U (.para c n) q p x
  have hx' := hx.has.mono fun hx => hx.lower (down _)
  have hgrad : HF (lift L) (s-1) r t (grad x) (grad y) := by
    refine HF.upgrade (h₂.defect hp hq hp' hq' (weak_grad hx) ?_) ?_ ?_
    · apply h₀.mono_norm
      evt [hx'] with hx
      rw [Real.norm_of_nonneg (HScale.norm_nonneg ..)]
      simpa using ((op_grad _).bd hx.bd).norm_le
    · simpa only [sub_self] using Small.zero (Y (J × ι)) (s-1)
    · refine Small.of_bd ?_ (he.mul_negl h₀).cv
      evt [hg, hp, hq, hx.has] with g hp hq hx
      exact g p hp q hq x hx
  apply unlift h.score hx _ hs hgrad
  refine weak_strength ?_ ?_ hgrad.right
  · evt [h.valid c s, hp, hq, hx.has] with v hp hq hx
    exact (v.cont_U hp hx).has hq
  · refine (Small.of_bd ?_ (hb.mul_negl h₀).cv).norm
    evt [hB, hp, hq, hx'] with hop hp hq hx
    exact (hop q hq p hp).bd hx.bd

omit hs in
lemma Chain.travel (d : ℕ) (hd : 1 ≤ d) : Travel K (.para c n) I a L d := by
  induction d, hd using Nat.le_induction generalizing ι M with
  | base => rw [Nat.cast_one]; exact h.base c
  | succ d hd ih =>
    obtain ⟨_, g⟩ := h.up
    apply h.step c
    · simp
    · simpa using ih h
    · simpa using ih g
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Steps
