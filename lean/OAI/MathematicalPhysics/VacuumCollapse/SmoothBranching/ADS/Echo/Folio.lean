module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Rays.Wall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoRaysWallAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.RaysPhaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTorusTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.BoxStep

/-!
# Echo signal calculus

Face momentum and drive tensors in the lab frame, resolved into phase coefficients.
See qecho. Detection, packet structure, time differentiation and primitives.

Provider of `FaceWallTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Folio

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc Wave Wave.Lab Pack
open scoped ComplexConjugate Matrix

variable [Request] [Design] [Block] [Loom]

variable {P : Plan} {k w : ℝ} {p : WallTen} {ν : Phase}
variable {X R : Type} [Reps X R] {F : Family X}

/-! ## Complex entries and ATF equations -/

section
omit [Loom]

abbrev M := Matrix (Fin 3) (Fin 3) KC

def emb : KMat 3 3 →ₗ[K] M where
  toFun := (Matrix.map · KC.ofK)
  map_add' _ _ := Matrix.ext fun _ _ => KC.ofK_add _ _
  map_smul' _ _ := Matrix.ext fun _ _ => (KC.ofK_mul _ _).trans (KC.smul_def _ _).symm

lemma inj : Function.Injective emb := Matrix.map_injective KC.ofK_injective

lemma price_emb {a} : Price w (emb a) ↔ Price w a :=
  forall_congr' fun _ => forall_congr' fun _ => price_ofK_iff

def fix (n : KS2) : M →ₗ[KC] M where
  toFun := atf n.1
  map_add' := atf_add n.1
  map_smul' := atf_smul n.1

lemma fix_iff {n : KS2} {a : M} : fix n a = a ↔ IsATF n.1 a :=
  ⟨fun h => h ▸ (isATF_atf n.2 a : IsATF n.1 (fix n a)), fun h => h.atf_eq⟩

lemma fix_emb {n : KS2} {a} :
    fix n (emb a) = emb a ↔ a.IsSymm ∧ a *ᵥ n.1 = 0 ∧ a.trace = 0 := by
  let i := algebraMap K KC
  rw [fix_iff, IsATF, IsSTF]
  change (emb aᵀ = emb a ∧ (a.map i).trace = 0) ∧ _ ↔ _
  rw [inj.eq_iff, ← AddMonoidHom.map_trace, map_eq_zero,
    and_assoc, @and_comm (a.trace = _)]
  apply and_congr Iff.rfl
  refine and_congr ?_ Iff.rfl
  rw [funext_iff, funext_iff]
  refine forall_congr' fun j => ?_
  change (a.map i *ᵥ i ∘ n.1) j = 0 ↔ _
  rw [← RingHom.map_mulVec, map_eq_zero]
  rfl

end

/-! ## Taking phase coefficients -/

lemma at_point (ν : Phase) (p : WallTen) (x : KCyl) :
    signalCoeff ν p x = Phase.coeff (fun θ => emb (p θ x)) ν :=
  signalCoeff_apply ν p x

lemma section_emb (l : Lifts (Function.uncurry p)) (x : KCyl) :
    Lifts (fun θ => emb (p θ x)) :=
  (l.linear emb).comp (LiftsOn.id.pair (.const x)) (fun _ _ => trivial)

section
variable [TorusTheory]

lemma signalCoeff_neg_label (ν : Phase) (p : WallTen) :
    signalCoeff (-ν) p = wconj (signalCoeff ν p) := by
  funext x
  apply Matrix.ext
  intro i j
  change Phase.coeff _ (-ν) = conj (Phase.coeff _ ν)
  simpa only [KC.conj_ofK, neg_neg] using Phase.coeff_conj (fun θ => ↑(p θ x i j)) (-ν)

lemma liftsOn_signalCoeff {p : X → WallTen} {s : Set X} (l : JointW p s) :
    LiftsOn (fun x : X × Phase × KCyl => signalCoeff x.2.1 (p x.1) x.2.2) (s ×ˢ Set.univ) := by
  simp only [at_point]
  exact Phase.liftsOn_coeff ((LiftsOn.linear l emb).comp
    (LiftsOn.id.fst.fst.pair (LiftsOn.id.snd.pair LiftsOn.id.fst.snd.snd))
    (fun _ h => ⟨h.1.1, trivial⟩)) LiftsOn.id.snd.fst

lemma price_signalCoeff (h : SmoothW p) (hw : Price w p) (ν) :
    Price w (signalCoeff ν p) := by
  intro x
  rw [at_point]
  exact Phase.price_coeff (section_emb h.smooth.liftsOn x) (fun θ => price_emb.mpr (hw θ x)) ν

lemma arc_signalCoeff {p : X → WallTen} (h : F.Face w p) (v : F.Valid)
    {μ f} (g : F.paths μ f) (ν) :
    Arc (fun t x => signalCoeff ν (p (μ t)) (Box.turnW (f t) x)) := by
  intro x
  simp only [at_point]
  exact Phase.arc_coeff (fun _ ht =>
    section_emb (h.face _ (v.mapsTo g ht)).smoothW.smooth.liftsOn _)
    (fun θ => (h.arc g θ x).linear emb) ν

lemma regular_signalCoeff (h : P.Face k p) (ν) :
    RegularZ (2 * k) (signalCoeff ν p) Set.univ where
  lifts := by
    have e := funext (at_point ν p)
    rw [e]
    exact Phase.liftsOn_coeff ((h.regularZ.liftsOn.linear emb).comp
      (LiftsOn.id.snd.pair LiftsOn.id.fst) (fun _ _ => trivial)) (.const ν)
  hol x _ u a d := by
    simp only [at_point]
    apply Phase.arc_coeff (fun _ _ => section_emb h.regularZ.liftsOn _)
    intro θ
    apply Arc.linear _ emb
    apply h.regularZ.hol (θ, x) trivial ((Arc.const θ).pair a)
    rw [kBall_prod]
    exact fun _ ht => ⟨mem_kBall, d ht⟩

end

lemma brush (h : P.Face k p) (hn : Phase.Label ν) (i j) :
    P.Brush ν (fun x => signalCoeff ν p x i j) :=
  h.brush ⟨i, j, ()⟩ ν hn

section
variable [PhasePaletteTheory]

lemma mk_signalCoeff {p : X → WallTen}
    (v : F.Valid) (hs : ∀ a ∈ F.dom, (F.plan a).Signal F.k w (p a))
    (l : JointW p F.dom)
    (ha : ∀ {μ f}, F.paths μ f → ∀ ν, Phase.Label ν → ∀ x,
      Arc (fun t => signalCoeff ν (p (μ t)) (Box.turnW (f t) x))) :
    F.Signal w p := by
  refine ⟨fun _ h => (hs _ h).signal,
    .mk (fun _ h => (hs _ h).face) (fun _ h => (hs _ h).price) l ?_⟩
  intro μ f g θ x
  refine (Plan.Face.arc_iff (fun _ h => (hs _ (v.mapsTo g h)).face)
    (fun _ h => v.plan _ (v.mapsTo g h))).mpr ?_ θ
  rintro ⟨i, j, _⟩ ν n
  exact ha g ν n x i j

lemma price_of_signalCoeff [TorusTheory] (h : P.Face k p) (v : P.Valid k)
    (hw : ∀ ν, Phase.Label ν → Price w (signalCoeff ν p)) :
    Price (w - 2 * Jj) p := by
  intro θ x
  rw [← price_emb, ← Nat.cast_ofNat (n := 2)]
  refine Phase.price_of_coeff (section_emb h.smoothW.smooth.liftsOn x)
    ((h.perW.phase x).comp emb) ((h.order x).map emb) ?_ ?_ θ
  · exact fun _ n z i => (h.short v n
      (.of_map emb (Phase.signal_complex.mpr (.inl z))) i).price
  · intro ν n
    rw [← at_point]
    exact hw ν n x

end

/-! ## Forward symmetry transfer -/

section

variable (s : SignalW p) (ν : Phase)
include s

lemma even : Pack.wEven (signalCoeff ν p) := by
  intro t n
  simp only [at_point, s.invt _ _ _]

lemma period (t n) {j} (h : IntK j) :
    signalCoeff ν p (t+2*K.pi*j, n) = signalCoeff ν p (t, n) := by
  simp only [at_point, s.time _ _ _ _ h]

lemma parity (t n) :
    signalCoeff ν p (t+K.pi, -n) = -signalCoeff ν p (t, n) := by
  rw [even s]
  simp only [at_point, s.odd _ _ _, map_neg, Phase.coeff_neg]

lemma atf_coeff (x) : IsATF x.2.1 (signalCoeff ν p x) := by
  rw [← fix_iff, at_point, Phase.map_coeff]
  simp only [fix_emb.mpr (s.atf _ x)]

variable [TorusTheory] {ν}

lemma red (hn : Phase.Label ν) (nz : signalCoeff ν p ≠ 0) : Phase.Red ν := by
  apply hn.red_iff.mpr
  intro h
  apply nz
  funext ⟨t, n⟩
  have eq (θ) : p (θ + Phase.deck) (t, n) = -p θ (t, n) := by
    rw [← s.deck θ t n, s.odd, neg_neg]
  rw [at_point]
  have e := Phase.coeff_translate (section_emb s.smooth.liftsOn (t, n))
    ((s.phase (t, n)).comp emb) hn Phase.deck
  simp only [eq, map_neg, Phase.coeff_neg, h, one_smul] at e
  exact Matrix.ext fun i j => neg_eq_self.mp (congrArg (fun m => m i j) e)

lemma coeff_zero : signalCoeff 0 p = 0 :=
  by_contra fun nz => (Phase.Label.zero.red_iff.mp (red s .zero nz)) (Phase.zero_wave _)

end

/-! ## Shot and tube detection -/

section
open Rays

variable [Box.ChartTheory] [Box.LocalTheory]

lemma brush_shot {f} (b : P.Brush ν f) (v : P.Valid k)
    (l : Lifts f) (n : ν ≠ 0) (z : f ≠ 0) :
    ∃ i u, P.g.u i ≠ 0 ∧ (P.c i).Shot u ∧ ν = Phase.single i u := by
  obtain ⟨i, u, h, e⟩ := v.ready.needle l b n z
  exact ⟨i, u, h.present, h.shot, e⟩

lemma iff_wTube [ElemTheory] [ArcTheory] {i u f}
    (v : P.Valid k) (hi : P.g.u i ≠ 0) (hu : (P.c i).Shot u) :
    Lifts f ∧ P.Brush (Phase.single i u) f ↔
      (P.c i).WTube (P.useExt i) (P.g.q i) (P.g.u i) P.p u f :=
  Needle.iff_tube ⟨⟨v.ready, hi⟩, hu⟩

variable [TorusTheory]

lemma marked (h : P.Signal k w p) (v : P.Valid k)
    (hn : Phase.Label ν) {x} (hx : signalCoeff ν p x ≠ 0) :
    ∃ r, Marked P r x ∧ ν = charge r := by
  have n : ν ≠ 0 := by
    rintro rfl
    rw [coeff_zero h.signal] at hx
    exact hx rfl
  obtain ⟨i, j, z⟩ : ∃ i j, signalCoeff ν p x i j ≠ 0 := by
    by_contra! hz
    exact hx (Matrix.ext hz)
  exact v.ready.marked n ((regular_signalCoeff h.face ν).liftsOn.entry i j)
    (brush h.face hn i j) z

lemma shot (h : P.Signal k w p) (v : P.Valid k)
    (hn : Phase.Label ν) (nz : signalCoeff ν p ≠ 0) :
    ∃ i u, P.g.u i ≠ 0 ∧ (P.c i).Shot u ∧ OddWord u ∧ ν = Phase.single i u := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp nz
  obtain ⟨r, m, rfl⟩ := marked h v hn hx
  exact ⟨r.i, r.w, m.present, m.active.shot, Phase.red_single.mp (red h.signal hn nz), rfl⟩

lemma single_shot (h : P.Signal k w p) (v : P.Valid k)
    {i u} (hu : IntWord u) (nz : signalCoeff (Phase.single i u) p ≠ 0) :
    P.g.u i ≠ 0 ∧ (P.c i).Shot u ∧ OddWord u := by
  obtain ⟨j, b, p, s, o, e⟩ := shot h v (Phase.label_single.mpr hu) nz
  have g : Needle P j b := ⟨⟨v.ready, p⟩, s⟩
  obtain ⟨rfl, rfl⟩ := site_of_single e g.charge_ne
  exact ⟨p, s, o⟩

lemma support (h : P.Signal k w p) (v : P.Valid k)
    {i u} (hu : IntWord u) {x} (hx : signalCoeff (Phase.single i u) p x ≠ 0) :
    Price 0 (K.sin (x.1 - K.pi / 2 - P.g.q i) / P.g.u i) := by
  obtain ⟨r, m, e⟩ := marked h v (Phase.label_single.mpr hu) hx
  rw [(site_of_single e m.active.charge_ne_zero).1]
  simpa only [sub_self, mid, onWall] using m.phase.div m.scale.low

lemma markTube [ElemTheory] [ArcTheory] (h : P.Signal k w p) (v : P.Valid k)
    {i u} (hi : P.g.u i ≠ 0) (hu : (P.c i).Shot u) :
    MarkTube (P.g.q i) (P.g.u i) P.p ((P.c i).row false u) ((P.c i).row (P.useExt i) u)
      (signalCoeff (Phase.single i u) p) where
  periodic := period h.signal _
  parity := parity h.signal _
  atf := atf_coeff h.signal _
  tube a b := (iff_wTube v hi hu).mp
    ⟨(regular_signalCoeff h.face _).liftsOn.entry a b,
     brush h.face (Phase.label_single.mpr hu.1.1) a b⟩

end

/-! ## Synthesis -/

/-- Component rules on a mode. -/
structure Form (P : Plan) (ν : Phase) (c : WallFn) : Prop where
  period (t n) {j} : IntK j → c (t + 2*K.pi*j, n) = c (t, n)
  odd (t n) : c (t+K.pi, n) = -c (t, n)
  even : Pack.wEven c
  atf (x) : fix x.2 (c x) = c x
  red : c ≠ 0 → Phase.Red ν
  brush (i j) : P.Brush ν (fun x => c x i j)

/-- Fourier-complete class for the signal criteria. -/
structure Surface (p : WallTen) : Prop where
  per (x) : Phase.Per (fun θ => p θ x)
  lifts : Lifts (Function.uncurry p)
  spectral (x) : Phase.Spectral (fun θ => p θ x)

namespace Surface

variable (s : Surface p)

include s

lemma spec (x) : Phase.Spectral (fun θ => emb (p θ x)) := by
  obtain ⟨n, h⟩ := s.spectral x
  exact ⟨n, h.map emb⟩

variable [TorusTheory]

lemma of_coeff {x y} (L : M →ₗ[KC] M)
    (eq : ∀ ν, Phase.Label ν → signalCoeff ν p x = L (signalCoeff ν p y)) (θ) :
    emb (p θ x) = L (emb (p θ y)) := by
  refine congrFun (Phase.eq_of_coeff
    (section_emb s.lifts x) ((s.per x).comp emb) (s.spec x)
    ((section_emb s.lifts y).linear (L.restrictScalars K))
    (((s.per y).comp emb).comp L) ?_ ?_) θ
  · obtain ⟨n, h⟩ := s.spec y
    exact ⟨n, h.map L⟩
  · intro ν hn
    have g := eq ν hn
    rw [at_point, at_point, Phase.map_coeff] at g
    exact g

lemma signal [PhasePaletteTheory] (v : P.Valid k)
    (c : ∀ ν, Phase.Label ν → Form P ν (signalCoeff ν p))
    (hw : Price w p) : P.Signal k w p := by
  have t : PerW p := ⟨s.per, fun θ _ _ _ j => inj
    (s.of_coeff LinearMap.id (fun ν n => (c ν n).period _ _ j) θ)⟩
  have o : OddW p := by
    intro θ a x
    apply inj
    rw [map_neg]
    exact s.of_coeff (-LinearMap.id) (fun ν n => (c ν n).odd _ _) θ
  have f := Plan.Face.of_closed v t s.lifts s.spectral
    (by rintro ⟨i, j, _⟩ ν n; exact (c ν n).brush i j)
  refine ⟨⟨f.smoothW, ?_, o, ?_, ?_⟩, f, hw⟩
  · exact fun θ x => fix_emb.mp
      (s.of_coeff _ (fun ν n => ((c ν n).atf x).symm) θ).symm
  · intro θ a x
    have e := (Phase.eigen_iff (section_emb s.lifts (a, x)) ((s.per (a, x)).comp emb)
      (s.spec _) (φ := Phase.deck) (c := -1)).mpr
      (fun ν n z => (c ν n).red (fun h => z (by rw [← at_point, h]; rfl))) θ
    apply inj
    rw [o, map_neg, e, neg_one_smul, neg_neg]
  · exact fun θ _ _ => inj
      (s.of_coeff LinearMap.id (fun ν n => (c ν n).even _ _) θ)

end Surface

lemma of_signalCoeff [TorusTheory] [PhasePaletteTheory] [ElemTheory] [ArcTheory]
    [Box.ChartTheory] [Box.LocalTheory] (v : P.Valid k)
    (per : ∀ x, Phase.Per (fun θ => p θ x)) (l : Lifts (Function.uncurry p))
    (s : ∀ x, Phase.Spectral (fun θ => p θ x))
    (c : ∀ ν, Phase.Label ν → signalCoeff ν p ≠ 0 →
      ∃ i u, P.g.u i ≠ 0 ∧ (P.c i).Shot u ∧ OddWord u ∧ ν = Phase.single i u ∧
        MarkTube (P.g.q i) (P.g.u i) P.p ((P.c i).row false u) ((P.c i).row (P.useExt i) u)
          (signalCoeff ν p) ∧
        Pack.wEven (signalCoeff ν p))
    (hw : Price w p) :
    P.Signal k w p := by
  refine Surface.signal ⟨per, l, s⟩ v ?_ hw
  intro ν hn
  by_cases z : signalCoeff ν p = 0
  · rw [z]
    exact ⟨fun _ _ _ _ => rfl, fun _ _ => neg_zero.symm, fun _ _ => rfl,
      fun _ => map_zero _, fun h => (h rfl).elim, fun _ _ => .zero⟩
  obtain ⟨i, u, hi, hu, o, rfl, m, e⟩ := c ν hn z
  exact ⟨m.periodic, fun t n => (e _ _).symm.trans (m.parity t n), e,
    fun x => fix_iff.mpr (m.atf x), fun _ => Phase.red_single.mpr o,
    fun a b => ((iff_wTube v hi hu).mpr (m.tube a b)).2⟩

/-! ## Time differentiation -/

lemma hol_time (h : SmoothW p) :
    ∃ r, ∀ θ n t, Hol (fun z => p θ (z, n)) (disc r t) := by
  obtain ⟨r, g⟩ := h.smooth
  refine ⟨r, ?_⟩
  intro θ n t u a m
  apply g.hol (θ, t, n) trivial ((Arc.const θ).pair (a.pair (.const n)))
  rw [kBall_prod, kBall_prod, kBall_eq_disc (x := t)]
  exact fun _ ht => ⟨mem_kBall, m ht, mem_kBall⟩

lemma hasDifZ_time [ArcTheory] (h : SmoothW p) (θ n t) :
    HasDifZ (fun z => p θ (z, n)) t 1 (wTime p θ (t, n)) := by
  obtain ⟨r, g⟩ := hol_time h
  exact HolAt.hasDifZ ⟨r, g _ _ _⟩ 1

lemma lifts_time [TransferTheory] [FilterTheory] (h : SmoothW p) :
    Lifts (Function.uncurry (wTime p)) := by
  obtain ⟨r, g⟩ := hol_time h
  exact LiftsOn.difZ_family (r := r) (h.smooth.liftsOn.comp
    (LiftsOn.id.fst.fst.pair (LiftsOn.id.snd.pair LiftsOn.id.fst.snd.snd)) (fun _ _ => trivial))
    (fun _ _ => g _ _ _) LiftsOn.id.snd.fst (.const 1)

lemma signalCoeff_wTime [TorusTheory] [IntegrationTheory] [ArcTheory]
    [TransferTheory] [FilterTheory]
    (h : SmoothW p) (ν) :
    signalCoeff ν (wTime p) = wdt (signalCoeff ν p) := by
  funext x
  have l {p : WallTen} (lp : Lifts (Function.uncurry p)) :
      LiftsOn (fun z : K × Phase => (-ν).wave z.2 • emb (p z.2 (z.1, x.2)))
        (Set.univ ×ˢ Phase.haar.set) :=
    (Phase.lifts_wave.comp ((LiftsOn.const (-ν)).pair LiftsOn.id.snd)
      (fun _ _ => trivial)).smul
      ((lp.linear emb).comp (LiftsOn.id.snd.pair (LiftsOn.id.fst.pair (.const x.2)))
        (fun _ _ => trivial))
  simp only [wdt, at_point, Phase.coeff]
  symm
  apply HasDifZ.difZ
  exact hasDifZ_integralZ
    (f := fun t θ => (-ν).wave θ • emb (p θ (t, x.2)))
    (g := fun t θ => (-ν).wave θ • emb (wTime p θ (t, x.2)))
    .univ (l h.smooth.liftsOn) (l (lifts_time h)) fun _ _ θ _ =>
    (hasDifZ_time h θ x.2 _).linear ((-ν).wave θ • emb)

lemma lifts_section (l : Lifts (Function.uncurry p)) (θ n) : Lifts (fun t => p θ (t, n)) :=
  l.comp ((LiftsOn.const θ).pair (LiftsOn.id.pair (.const n))) (fun _ _ => trivial)

omit [Loom] in
lemma halve (a : KMat 3 3) : (-1 / 2 : K) • (-a-a) = a := by
  rw [← neg_add', ← two_smul K, smul_neg, smul_smul, div_mul_cancel₀ _ two_ne_zero,
    neg_one_smul, neg_neg]

section
variable [IntegrationTheory]

lemma wPrim_wTime [ArcTheory] [TransferTheory] [FilterTheory] (s : SignalW p) :
    wPrim (wTime p) = p := by
  funext θ x
  rw [wPrim, integralZ_eq_sub
    ((lifts_section s.smooth.liftsOn θ x.2).mono (Set.subset_univ _))
    ((lifts_section (lifts_time s.toSmoothW) θ x.2).mono (Set.subset_univ _))
    (fun _ _ => hasDifZ_time s.toSmoothW _ _ _), s.odd, halve]

lemma wPrim_anchor (s : SignalW p) (θ n) :
    (fun t => wPrim p θ (t, n)) =
    fun t => wPrim p θ (0, n) + ∫ᶻ z in 0..t, p θ (z, n) := by
  funext t
  let I a b := ∫ᶻ z in a..b, p θ (z, n)
  have l := lifts_section s.smooth.liftsOn θ n
  have cut (a b c) : I a b + I b c = I a c := boxZ_add_k (l.mono (Set.subset_univ _))
  have e := boxZ_translate (a := 0) (b := t) (t := K.pi) (l.mono (Set.subset_univ _))
  simp only [s.odd _ _ _, integralZ_neg] at e
  change -I 0 t = I _ _ at e
  have z : I t (t + K.pi) = I 0 (0 + K.pi) + (-I 0 t - I 0 t) := by
    rw [← add_sub_assoc]
    apply eq_sub_of_add_eq
    rw [add_comm, cut, e, cut]
  change (-1 / 2 : K) • I t (t + K.pi) = _
  rw [z, smul_add, halve]
  rfl

lemma wTime_wPrim (s : SignalW p) : wTime (wPrim p) = p := by
  funext θ x
  rw [wTime, wPrim_anchor s]
  have g := (HasDifZ.const (wPrim p θ (0, x.2))).add
    (hasDifZ_primitive (a := 0) (b := x.1)
      (lifts_section s.smooth.liftsOn θ x.2) (Set.subset_univ _) .univ)
  rw [g.difZ, zero_add]

end

/-! ## Primitive on one plan -/

lemma signalCoeff_wPrim [IntegrationTheory] [TorusTheory] (h : SmoothW p) (ν) :
    signalCoeff ν (wPrim p) = wprim (signalCoeff ν p) := by
  funext x
  let μ := boxZ x.1 (x.1+K.pi)
  let f (t : K) (θ) := emb (p θ (t, x.2))
  have l : LiftsOn (Function.uncurry f) (μ.set ×ˢ Set.univ) :=
    (h.smooth.liftsOn.linear emb).comp (LiftsOn.id.snd.pair
      (LiftsOn.id.fst.pair (.const x.2))) (fun _ _ => trivial)
  let e : M →ₗ[KC] M := (-1/2 : K) • LinearMap.id
  simp only [at_point, wPrim, map_smul, map_integralZ, wprim]
  change Phase.coeff (fun θ => e (∫ᶻ t, f t θ ∂μ)) ν = _
  rw [← Phase.map_coeff, Phase.coeff_integralZ l]
  rfl

lemma liftsOn_wPrim [IntegrationTheory]
    {p : X → WallTen} {s : Set X} {θ : X → Phase} {x : X → KCyl}
    (l : LiftsOn (fun z : X × KCyl => p z.1 (θ z.1) z.2) (s ×ˢ Set.univ))
    (m : LiftsOn x s) :
    LiftsOn (fun a => wPrim (p a) (θ a) (x a)) s := by
  have l2 : LiftsOn (fun z : X × K => p z.1 (θ z.1) (z.2, (x z.1).2)) (s ×ˢ Set.univ) :=
    l.comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.pair
      (m.snd.comp LiftsOn.id.fst (fun _ h => h.1)))) (fun _ h => ⟨h.1, trivial⟩)
  exact (LiftsOn.const _).smul (liftsOn_boxZ m.fst (m.fst.add (.const K.pi))
    (l2.mono (fun _ h => ⟨h.1, trivial⟩)))

lemma brush_wPrim [TorusTheory] [IntegrationTheory] [ElemTheory] [ArcTheory]
    [Box.ChartTheory] [Box.LocalTheory] (h : P.Signal k w p) (v : P.Valid k)
    (n : Phase.Label ν) (i j) :
    P.Brush ν (fun x => signalCoeff ν (wPrim p) x i j) := by
  rw [signalCoeff_wPrim h.signal.toSmoothW]
  by_cases a : ν = 0
  · rw [a, coeff_zero h.signal]
    simp only [wprim, Pi.zero_apply, integralZ_zero, smul_zero]
    exact Plan.Brush.zero
  have s := v.ready.brush_sweep ((regular_signalCoeff h.face ν).liftsOn.entry i j)
    (brush h.face n i j) a
  let e : M →ₗ[K] KC := ⟨⟨fun m => m i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  change P.Brush _ (fun x => e (wprim (signalCoeff ν p) x))
  simp only [wprim, map_smul, map_integralZ, KC.smul_def]
  exact s.const_mul _

section
variable [IntegrationTheory]

lemma prim_shift (s : SignalW p) (θ t n) :
    wPrim p θ (t, n) = (-1 / 2 : K) • ∫ᶻ z in 0..K.pi, p θ (z+t, n) := by
  rw [boxZ_translate ((lifts_section s.smooth.liftsOn θ n).mono (Set.subset_univ _)),
    zero_add, add_comm K.pi]
  rfl

lemma prim_per (s : SignalW p) : PerW (wPrim p) where
  phase x θ ν hn := by simp only [wPrim, s.phase _ _ _ hn]
  time θ t n j h := by
    simp only [prim_shift s, ← add_assoc, s.time _ _ _ _ h]

lemma prim_signal (s : SignalW p) (h : SmoothW (wPrim p)) : SignalW (wPrim p) where
  toSmoothW := h
  atf θ x := by
    apply fix_emb.mp
    change (fix x.2).restrictScalars K _ = _
    simp only [wPrim, map_smul, map_integralZ]
    congr 1
    exact integralZ_congr fun t _ => fix_emb.mpr (s.atf θ (t, x.2))
  odd θ t n := by
    simp only [prim_shift s, ← add_assoc, s.odd _ _ _, integralZ_neg, smul_neg]
  deck θ t n := by
    simp only [prim_shift s, ← add_assoc, s.deck _ _ _]
  invt θ t n := by
    simp only [prim_shift s, s.invt _ _ _]

lemma plan_prim [GenericTheory] [PhasePaletteTheory] [TorusTheory] [ElemTheory] [ArcTheory]
    [Box.ChartTheory] [Box.LocalTheory] (h : P.Signal k w p) (v : P.Valid k) :
    P.Signal k w (wPrim p) := by
  have l := h.signal.smooth.liftsOn
  have f : P.Face k (wPrim p) := by
    apply Plan.Face.of_closed v (prim_per h.signal)
    · exact liftsOn_wPrim (l.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd)
        (fun _ _ => trivial)) LiftsOn.id.snd
    · intro x
      let L : KMat 3 3 →ₗ[K] KMat 3 3 := (-1/2 : K) • LinearMap.id
      exact ((Phase.Order.integralZ (fun _ _ => h.face.order _)).map L).spectral
    · rintro ⟨i, j, _⟩ ν n
      exact brush_wPrim h v n i j
  refine ⟨prim_signal h.signal f.smoothW, f, ?_⟩
  intro θ x
  have c : Price 0 (-1 / 2 : K) :=
    (Price.one.neg.div Rays.exactPrice_two.low).mono (by norm_num)
  have m : Price 0 (boxZ x.1 (x.1+K.pi)).mass := by
    rw [boxZ_mass_k, add_sub_cancel_left]
    exact .pi_const
  exact (c.smul (price_integralZ_finite m
    ((lifts_section l θ x.2).mono (Set.subset_univ _)) (fun _ _ => h.price θ _))).mono
      (by rw [zero_add, zero_add])

end

/-! ## Primitive on moving plans

Reconstruct it by FTC in reparametrized time (centered to remove the half-pi
shift in `turnW`). This preserves family arc tests along varying strips.
-/

section
open Box

variable [StepTheory] {f : K → K}

omit [Loom] in
lemma hol_step (s : Step f) (t) : Hol f (disc (3*Jj) t) :=
  kBall_eq_disc (3*Jj) t ▸ s.regularZ.hol t trivial

variable [TransferTheory] [FilterTheory]

lemma lifts_flow (h : SmoothW p) (s : Step f) (θ n) :
    Lifts (fun z => difZ f z 1 • p θ (f z + K.pi/2, n)) :=
  ((s.lifts.difZ_local (fun z _ => ⟨Set.subset_univ _, hol_step s z⟩)).comp
    (LiftsOn.id.pair (.const _)) (fun _ _ => ⟨trivial, trivial⟩)).smul
    ((lifts_section h.smooth.liftsOn θ n).comp (s.lifts.add (.const _)) (fun _ _ => trivial))

variable [IntegrationTheory] [ArcTheory]

lemma reflow {q : WallTen} (g : SignalW q)
    (h : SmoothW p) (e : wTime q = p) (s : Step f) (θ t n) :
    q θ (f t + K.pi/2, n) =
    (-1/2 : K) • ∫ᶻ z in t..(t+K.pi), difZ f z 1 • p θ (f z + K.pi/2, n) := by
  obtain ⟨r, a⟩ := hol_time g.toSmoothW
  have d (z) : HasDifZ (fun z => q θ (f z + K.pi/2, n)) z 1
      (difZ f z 1 • p θ (f z + K.pi/2, n)) := by
    have x := (hasDifZ_time g.toSmoothW θ n (f z + K.pi/2)).dir_smul (difZ f z 1)
    rw [e, smul_eq_mul, mul_one] at x
    rw [← x.difZ]
    have y := (HolAt.hasDifZ ⟨_, hol_step s z⟩ 1).add (.const (K.pi/2))
    rw [add_zero] at y
    exact y.comp ⟨r, a _ _ _⟩
  have c : f (t+K.pi) + K.pi/2 = f t + K.pi/2 + K.pi := by
    obtain ⟨_, _, z⟩ := s.close (t+K.pi) t
    rw [add_sub_cancel_left, K.sin_pi, zero_mul, add_zero, sub_eq_iff_eq_add] at z
    rw [z]
    abel
  rw [integralZ_eq_sub
    ((lifts_section g.smooth.liftsOn θ n).comp
      ((s.lifts.add (.const (K.pi/2))).mono (Set.subset_univ _)) (fun _ _ => trivial))
    ((lifts_flow h s θ n).mono (Set.subset_univ _)) (fun z _ => d z),
    c, g.odd, halve]

end

open Box

variable [IntegrationTheory] [TransferTheory] [FilterTheory] [ArcTheory]
variable [PhasePaletteTheory] [TorusTheory] [ElemTheory] [GenericTheory]
variable [StepTheory] [ChartTheory] [LocalTheory]

lemma family_prim {p : X → WallTen} (h : F.Signal w p) (v : F.Valid) :
    F.Signal w (fun a => wPrim (p a)) := by
  have u := fun a ha => plan_prim (h.eval a ha) (v.plan a ha)
  refine ⟨fun a ha => (u a ha).signal, .mk (fun a ha => (u a ha).face)
    (fun a ha => (u a ha).price) ?_ ?_⟩
  · refine liftsOn_wPrim ?_ LiftsOn.id.snd.snd
    exact LiftsOn.comp h.face.joint
      (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.fst.pair LiftsOn.id.snd))
      (fun _ h => ⟨h.1.1, trivial⟩)
  intro μ f g θ x
  have r := (v.slide g).step
  have s : Walk f := ⟨r.ok, r.arc⟩
  let b := x.1 - K.pi/2
  have a : Arc (fun t => ∫ᶻ z in b..(b+K.pi),
      difZ (f t) z 1 • p (μ t) θ (f t z + K.pi/2, x.2)) := by
    apply arc_integralZ_finite
    · intro z _
      apply (s.arc_dif z 1).smul
      simpa only [turnW, add_sub_cancel_right] using h.face.arc g θ (z+K.pi/2, x.2)
    · exact fun _ ht => (lifts_flow (h.signal _ (v.mapsTo g ht)).toSmoothW
        (s.ok ht) θ x.2).mono (Set.subset_univ _)
  refine ((Arc.const (-1/2 : K)).smul a).congr ?_
  intro t ht
  have m := v.mapsTo g ht
  have w := h.signal _ m
  exact (reflow (u _ m).signal w.toSmoothW (wTime_wPrim w) (s.ok ht) θ b x.2).symm

theorem theory : FaceWallTheory where
  brush_shot := brush_shot
  iff_wTube := iff_wTube
  signalCoeff_neg_label := signalCoeff_neg_label
  signalCoeff_wTime := signalCoeff_wTime
  signalCoeff_wPrim := signalCoeff_wPrim
  liftsOn_signalCoeff := liftsOn_signalCoeff
  price_signalCoeff := price_signalCoeff
  arc_signalCoeff h v _ _ := arc_signalCoeff h v
  regular_signalCoeff := regular_signalCoeff
  wEven := even
  coeff_zero s := coeff_zero s
  shot h v _ := shot h v
  single_shot h v _ _ := single_shot h v
  markTube h v _ _ := markTube h v
  support h v _ _ hu _ := support h v hu
  price_of_signalCoeff h v _ := price_of_signalCoeff h v
  of_signalCoeff := of_signalCoeff
  mk_signalCoeff := mk_signalCoeff
  wTime_wPrim := wTime_wPrim
  wPrim_wTime := wPrim_wTime
  wPrim := family_prim

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Echo.Folio.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Folio
