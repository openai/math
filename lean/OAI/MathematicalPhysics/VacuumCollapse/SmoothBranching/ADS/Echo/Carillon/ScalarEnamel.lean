module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Carillon.ScalarLift

/-!
# The chiral propagator in the zoom field

Extend the transfer to vector fields by the same wire method. Also use
the short echo identity to obtain projective symmetry of free waves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Carillon

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
@[expose] public section
noncomputable section

open Matrix WCart ZoomCalc Set
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable [Zoom]

section

variable {M : Type} [AddCommGroup M] [Module K M]

def kRead [Prices M] (f : KESU → M) (x : KESU) : Round M := (f x, TT.kJet f x)

def kSecond [Prices M] (f : KESU → M) (x : KESU) (μ ν) := kEderiv μ (kEderiv ν f) x

def kSquare [Prices M] [Module KC M] (f : KESU → M) (x : KESU) :=
  D2.wave KC.I (f x) (TT.kJet f x) (kSecond f x)

def kWallJet (b : KChoir M) (p : KCyl) : Round M :=
  (0, fun μ => kJump b μ p)

end

/-! ## Half-cylinder jet utilities -/

section

variable {M R : Type} [AddCommGroup M] [Module K M] [Prices M] [Arcs M] [Cart M]
  [Reps M R] [AddCommGroup R] [Module ℝ R] [RepsCart M R]
  {f g : KESU → M} {s : Set KESU}

lemma kSecond_jet [KBridgeTheory] (hf : SmoothZ f s) {x} (hx : x ∈ s) :
    D2.Jet (TT.kJet f x) (kSecond f x) :=
  jet_of_bracket K.real (fun i j => kEderiv_comm i j hf hx)

variable [KmanTheory]

lemma kRead_smooth (hf : SmoothZ f s) : SmoothZ (kRead f) s :=
  hf.pair (.pi (fun i => hf.op (kEderiv i)))

omit [AddCommGroup R] [Module ℝ R] [RepsCart M R] in
lemma kD_congr (hf : SmoothZ f KESU.half) (hg : SmoothZ g KESU.half)
    (h : EqOn f g KESU.half) (i) :
    EqOn (kEderiv i f) (kEderiv i g) KESU.half := by
  obtain ⟨r,hr,hf⟩ := hf.exists_regularZ_ge 0
  obtain ⟨t,ht,hg⟩ := hg.exists_regularZ_ge r
  intro x hx
  have e := ((throughSet_kesu (hr.trans ht)).through x hx).unique
    ((hf.weaken ht).hol x hx) (hg.hol x hx) (fun _ hy => h hy.2)
  exact (WidthOp.get (kEderiv i)).congr e mem_kBall

variable [ArcTheory]

omit [AddCommGroup R] [Module ℝ R] [RepsCart M R] in
lemma kD_linearK {N : Type} [AddCommGroup N] [Module K N] [Prices N] [Arcs N] [Cart N]
    (hf : SmoothZ f s) (L : M →ₗ[K] N) (μ) :
    EqOn (kEderiv μ (L ∘ f)) (L ∘ (kEderiv μ f)) s :=
  let ⟨_,h⟩ := hf
  fun _ hx => (((h.hol _ hx).has_kEderiv μ).linear L).difZ

lemma kRead_d (hf : SmoothZ f s) (μ) {x} (hx : x ∈ s) :
    kEderiv μ (kRead f) x = (TT.kJet f x μ, kSecond f x μ) :=
  Prod.ext
    (kD_linearK (kRead_smooth hf) (LinearMap.fst K M (Fin 4 → M)) μ hx).symm
    (funext fun ν => (kD_linearK (kRead_smooth hf)
      ((LinearMap.proj ν).comp (LinearMap.snd K M (Fin 4 → M))) μ hx).symm)

variable [Module KC M] [IsScalarTower K KC M]
variable {N S : Type} [AddCommGroup N] [Module K N] [Prices N] [Arcs N] [Cart N]
  [Reps N S] [AddCommGroup S] [Module ℝ S] [RepsCart N S]
  [Module KC N] [IsScalarTower K KC N]

omit [KmanTheory] [ArcTheory] in
lemma kSmooth_linear (hf : SmoothZ f s) (L : M →ₗ[KC] N) : SmoothZ (L ∘ f) s :=
  hf.linear (L.restrictScalars K)

omit [AddCommGroup R] [Module ℝ R] [RepsCart M R] in
lemma kD_linear (hf : SmoothZ f s) (L : M →ₗ[KC] N) (μ) :
    EqOn (kEderiv μ (L ∘ f)) (L ∘ kEderiv μ f) s :=
  kD_linearK hf (L.restrictScalars K) μ

include S in
lemma kD_linear_vanish (hf : SmoothZ f KESU.half) (L : M →ₗ[KC] N)
    (h : ∀ x ∈ KESU.half, L (f x) = 0) (μ x) (hx : x ∈ KESU.half) :
    L (kEderiv μ f x) = 0 :=
  (kD_linear hf L μ hx).symm.trans ((kD_congr (kSmooth_linear hf L)
    (.const 0) (fun _ hx => h _ hx) μ hx).trans (HasDifZ.const _).difZ)

include S in
lemma kLinear_square (hf : SmoothZ f KESU.half) (L : M →ₗ[KC] N) (x)
    (hx : x ∈ KESU.half) :
    L (kSquare f x) = kSquare (L ∘ f) x := by
  unfold kSquare
  rw [map_wave]
  refine congrArg₂ (D2.wave KC.I (L (f x))) (funext fun μ => (kD_linear hf L μ hx).symm)
    (funext fun μ => funext fun ν => ?_)
  exact ((kD_congr ((kSmooth_linear hf L).op _) (kSmooth_linear (hf.op _) L)
    (kD_linear hf L ν) μ hx).trans (kD_linear (hf.op _) L μ hx)).symm

end

/-! ## Transport -/

variable [KBridgeTheory] [RenderIntegrationTheory] [KS3.SineTheory]

section
variable {M R : Type} [AddCommGroup M] [Module K M] [Prices M] [Arcs M] [Cart M]
  [Reps M R] [AddCommGroup R] [Module ℝ R] [RepsCart M R]
  [Module KC M] [IsScalarTower K KC M]

structure KConcert (τ : Tap) (b v : KChoir M) : Prop where
  src (i) : SmoothZ (b i) KESU.half
  recv (i) : SmoothZ (v i) KESU.half
  signal : (kWire τ).Signal b v 0

variable [KmanTheory] [GenericTheory] [Gate] [HalfTheory]
variable {τ : Tap} {b v : KChoir M}

lemma KConcert.reply (h : KConcert τ b v) (L : M →ₗ[KC] KC) :
    KReply τ (fun i => L ∘ b i) (fun i => L ∘ v i) :=
  (KRel.weak (h.signal.rel_zero L)).reply
    (fun i => kSmooth_linear (h.src i) L)
    (fun i => kSmooth_linear (h.recv i) L)

variable [ArcTheory]

lemma KConcert.jet (h : KConcert τ b v) :
    (kWire τ).Signal (fun i => kRead (b i)) (fun i => kRead (v i)) (kWallJet b) := by
  have hμ (μ) : (kWire τ).Signal (fun i => kEderiv μ (b i)) (fun i => kEderiv μ (v i))
      (kJump b μ) := by
    intro L
    have e : L ∘ kJump b μ = kJump (fun i => L ∘ b i) μ := by
      funext p
      rw [Function.comp_apply, kJump, LinearMap.map_smul_of_tower, map_sub]; rfl
    rw [e]
    exact ((h.reply L).jet μ).congr
      (fun i => kD_linear (h.src i) L μ)
      (fun i => kD_linear (h.recv i) L μ)
  exact h.signal.prod (.pi hμ)

lemma KConcert.seam (h : KConcert τ b v) (x) (hx : KESU.z x = 0) :
    kRead (v false) x = kRead (v true) (KESU.opposite x) :=
  Prod.ext (dual_ext (F := KC) (fun L => (h.reply L).seam x hx))
    (funext fun μ => dual_ext (F := KC) (fun L =>
      (kD_linear (h.recv false) L μ (half_mem hx)).symm.trans
        (((h.reply L).seam_jet μ x hx).trans (kD_linear (h.recv true) L μ (half_mem_opp hx)))))

lemma KConcert.equation (h : KConcert τ b v) (i x) (hx : x ∈ KESU.half) :
    kSquare (v i) x = kDelta τ b i x := by
  refine dual_ext (F := KC) fun L => ?_
  rw [kLinear_square (h.recv i) L x hx]
  refine ((h.reply L).equation i hx).trans ?_
  cases τ <;> simp only [kDelta, Function.comp_apply, LinearMap.map_smul_of_tower, map_sub, map_neg]

omit [GenericTheory] [Gate] [HalfTheory] in
lemma KConcert.vanish_second {N S : Type}
    [AddCommGroup N] [Module K N] [Prices N] [Arcs N] [Cart N]
    [Reps N S] [AddCommGroup S] [Module ℝ S] [RepsCart N S]
    [Module KC N] [IsScalarTower K KC N]
    (h : KConcert τ b v) (L : M →ₗ[KC] N)
    (hl : ∀ i x, x ∈ KESU.half → L (b i x) = 0) (i x) (hx : x ∈ KESU.half) :
    L (v i x) = 0 ∧
    (∀ μ, L (TT.kJet (v i) x μ) = 0) ∧
    (∀ μ ν, L (kSecond (v i) x μ ν) = 0) := by
  have hz := h.signal.transport L hl (fun _ => map_zero _) i
  have hd := kD_linear_vanish (h.recv i) L hz
  exact ⟨hz _ hx, fun μ => hd μ _ hx,
    fun μ ν => kD_linear_vanish ((h.recv i).op _) L (hd ν) μ x hx⟩

lemma KConcert.vanish_first {N S : Type}
    [AddCommGroup N] [Module K N] [Prices N] [Arcs N] [Cart N]
    [Reps N S] [AddCommGroup S] [Module ℝ S] [RepsCart N S]
    [Module KC N] [IsScalarTower K KC N]
    (h : KConcert τ b v) (L : Round M →ₗ[KC] N)
    (hl : ∀ i x, x ∈ KESU.half → L (kRead (b i) x) = 0)
    (hw : ∀ p, L (kWallJet b p) = 0)
    (i x) (hx : x ∈ KESU.half) :
    L (kRead (v i) x) = 0 ∧
    ∀ μ, L (TT.kJet (v i) x μ, kSecond (v i) x μ) = 0 := by
  have hz := h.jet.transport L hl hw i
  refine ⟨hz _ hx, fun μ => ?_⟩
  rw [← kRead_d (h.recv i) μ hx]
  exact kD_linear_vanish (kRead_smooth (h.recv i)) L hz μ x hx

end

section

variable [KmanTheory] [GenericTheory] [Gate] [HalfTheory]

lemma KConcert.of_soundVec {b v : KChoir (RHS KC)}
    (h : ChimeK.SoundVec (b false) (b true) (v false) (v true)) :
    KConcert .long b v := by
  have hm (i j) := of_sound (b := fun t x => (b t x).1 i j)
    (v := fun t x => (v t x).1 i j) (h.matrix i j)
  have hu i := of_sound (b := fun t x => (b t x).2 i)
    (v := fun t x => (v t x).2 i) (h.vector i)
  exact ⟨fun t => .pair (.matrix (fun i j => (hm i j).1 t)) (.pi (fun i => (hu i).1 t)),
    fun t => .pair (.matrix (fun i j => (hm i j).2.1 t)) (.pi (fun i => (hu i).2.1 t)),
    Wire.signal_rhs
      (fun i j => (reply_of_sound (h.matrix i j)).rel)
      (fun i => (reply_of_sound (h.vector i)).rel)⟩

omit [KmanTheory] in
lemma exists_concert_mat {b : KChoir (M3 KC)} (h : ∀ i, SmoothZ (b i) KESU.half) (τ) :
    ∃ v, KConcert τ b v := by
  choose v hv hv' using fun i j => exists_reply (b := fun k x => b k x i j) τ
    (fun k => (h k).entry i j)
  exact ⟨fun k x => .of (fun i j => v i j k x), h, fun k => .matrix (fun i j => hv i j k),
    Wire.signal_mat (fun i j => (hv' i j).rel)⟩

structure KCompatible (b : KChoir (RHS KC)) : Prop where
  stf : ∀ i x, x ∈ KESU.half → Stf (b i x).1
  eq : ∀ i x, x ∈ KESU.half → TT.kQ KC.I (b i) x = 0
  flux : ∀ p, compatL KC.I (kWallJet b p) = 0

variable [ArcTheory]

lemma KConcert.solve {b v : KChoir (RHS KC)}
    (h : KConcert .long b v) (hg : KCompatible b)
    (i x) (hx : x ∈ KESU.half) :
    Stf (ChimeK.plus (v i) x) ∧
    TT.kD KC.I (ChimeK.plus (v i)) x = ChimeK.difference (b i) x := by
  obtain ⟨hz,hd,hdd⟩ := h.vanish_second
    (flaw.comp (LinearMap.fst KC (M3 KC) (V3 KC)))
    (fun j y hy => (flaw_eq _).mpr (hg.stf j y hy)) i x hx
  have h0 := (flaw_eq _).mp hz
  have h1 μ := (flaw_eq _).mp (hd μ)
  have h2 μ ν := (flaw_eq _).mp (hdd μ ν)
  refine ⟨D2.back_stf _ h0 h1, ?_⟩
  obtain ⟨hq,hdq⟩ := h.vanish_first (compatL KC.I) hg.eq hg.flux i x hx
  have e := dirac_back_compat KC.I_sq h0 h1 h2 (kSecond_jet (h.recv i) hx) hq hdq
  have he : TT.kJet (ChimeK.plus (v i)) x = fun μ =>
      D2.back KC.I (TT.kJet (v i) x μ) (kSecond (v i) x μ) := funext fun μ =>
    (kD_linear (kRead_smooth (h.recv i)) (backL KC.I) μ hx).trans
      (congrArg (backL KC.I) (kRead_d (h.recv i) μ hx))
  rw [TT.kD, he]
  exact e.trans (h.equation i x hx)

/-- On matched free fields in common chirality, short echo
gives projective symmetry, even without time hypotheses. -/
lemma short_echo {b : KChoir (M3 KC)}
    (hb : ∀ i, SmoothZ (b i) KESU.half)
    (hb₀ : ∀ i x, x ∈ KESU.half → Stf (b i x))
    (hb₁ : ∀ i x, x ∈ KESU.half → TT.kD KC.I (b i) x = 0)
    (hs : ∀ x, KESU.z x = 0 → b false x = b true (KESU.opposite x))
    (i x) (hx : x ∈ KESU.half) :
    b (!i) (KESU.shift K.pi x) = -b i x := by
  obtain ⟨v,h⟩ := exists_concert_mat hb .short
  have hw p : diracL KC.I (kWallJet b p) = 0 := by
    simp only [kWallJet, kJump, hs _ (kZ_embed p), sub_self, smul_zero]
    exact map_zero _
  have he (i x) (hx : x ∈ KESU.half) : kSquare (v i) x = 0 := by
    obtain ⟨hz,hd,hdd⟩ := h.vanish_second flaw
      (fun j y hy => (flaw_eq _).mpr (hb₀ j y hy)) i x hx
    obtain ⟨hq,hdq⟩ := h.vanish_first (diracL KC.I) hb₁ hw i x hx
    rw [kSquare, ← D2.back_dirac KC.I_sq ((flaw_eq _).mp hz)
      (fun _ => (flaw_eq _).mp (hd _))
      (fun _ _ => (flaw_eq _).mp (hdd ..)) (kSecond_jet (h.recv i) hx)]
    have hr : ((diracL KC.I) (kRead (v i) x), fun μ =>
        (diracL KC.I) (TT.kJet (v i) x μ, kSecond (v i) x μ)) = 0 := Prod.ext hq (funext hdq)
    exact (congrArg (backL KC.I) hr).trans (map_zero _)
  have e := (h.equation (!i) (KESU.shift K.pi x) hx).symm.trans (he _ _ hx)
  simp only [kDelta,Tap.len,Bool.not_not] at e
  rw [show KESU.shift (-K.pi) (KESU.shift K.pi x) = x from
    Prod.ext (add_neg_cancel_right ..) rfl] at e
  exact sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_left
    (inv_ne_zero (mul_ne_zero two_ne_zero K.pi_pos.ne')))

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Carillon
