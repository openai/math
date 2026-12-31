module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.KCube.SecondKernelCircuit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelRayTests
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Germ
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Valid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Finite
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Deck.SecondKernelClearWedge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Listening
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack

/-!
# Stringing via weak tests

Common finish of forward and adjoint continuation arguments (`Coda` and
`Back` respectively). Both produce an `Ensemble`: in fixed mode coordinates,
we already have estimates for the fields, in Whisper form, when given a
quiet cube of mode vectors (not necessarily dark). We also have a criterion
for darkness at a single station (`Audition`).

* To get `Stringing` we use this criterion, in weak-test form, as a family
  of separating equations. They continue because the geometry persists
  (can test on a common patch across the cube) and we have the estimates.
* To get the signals (for a continued dark vector), we use the same Whisper
  estimates directly, as well as single-station facts on common patches.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.KCube

set_option autoImplicit false
open Filter Set
open scoped Topology

noncomputable section

open Station Beat Wedge Cyl Weak ER Ray Kernel Source
open scoped Accelerate FastAdditive Aug.SpectralMemo

variable {K : Scale} {δ : ℋ ℝ} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {c : Config}
  {s : Station c} {D : Drum} {R : ℝ} {q : ℋ (Cube (Station c))} {U : Set Z}

/-! ## Lifting constraints by finite tests -/

section
variable [FiniteDimensional ℝ V]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open CompleteLattice in
lemma factor {ι : Type} (g : ι → V →ₗ[ℝ] ℝ) (f : V →ₗ[ℝ] F)
    (h : ⨅ i, (g i).ker ≤ f.ker) :
    ∃ t : Finset ι, ∃ L : (t → ℝ) →ₗ[ℝ] F, ∀ x, L (fun i => g i x) = f x := by
  -- Only a finite subsystem of equations is needed; now factor through it.
  have : WellFoundedLT (Submodule ℝ V) := Submodule.finrank_strictMono.wellFoundedLT
  have hc := isSupFiniteCompact_iff_all_elements_compact.mp
    (WellFoundedGT.isSupFiniteCompact (α := _)) (OrderDual.toDual f.ker)
  obtain ⟨t, ht⟩ := hc.exists_finset_of_le_iSup (fun i => OrderDual.toDual (g i).ker) h
  let G := LinearMap.pi (fun i : t => g i)
  have hk : G.ker ≤ f.ker := by rw [LinearMap.ker_pi, iInf_subtype]; exact ht
  let I := G.ker.liftQ G le_rfl
  refine ⟨t, G.ker.liftQ f hk ∘ₗ I.leftInverse, fun x => ?_⟩
  exact congrArg (G.ker.liftQ f hk) (I.leftInverse_apply_of_inj
    (G.ker.ker_liftQ_eq_bot' G rfl) (G.ker.mkQ x))

/-- A continued equation (specified as a function at all stations). -/
structure Sound (K : Scale) (δ : ℋ ℝ) (q : ℋ (Cube (Station c)))
    (W : Station c → Submodule ℝ V) (u : Station c → V → ℝ) : Prop where
  corner : Ev (∀ i j, IsLinearMap ℝ (u (q i j)) ∧ ∀ x ∈ W (q i j), u (q i j) x = 0)
  bound (x) : CubeModt K δ (fun i j => u (q i j) x)

/-- If the equations that can be continued detect membership, then
every linear map killing that space can be continued. -/
lemma lift {W : Station c → Submodule ℝ V} (hs : Ev (q.center = s))
    (h : ∀ x, (∀ u, Sound K δ q W u → u s x = 0) → x ∈ W s)
    (f : V →L[ℝ] F) (hf : W s ≤ f.ker) :
    ∃ A : ℋ (Cube (V →L[ℝ] F)), CubeModt K δ A ∧
      Ev (A.center = f ∧ ∀ i j, W (q i j) ≤ (A i j).ker) := by
  let ι := {u // Sound K δ q W u}
  have hn (a : ι) : IsLinearMap ℝ (a.val s) := Ev.const_iff.mp (by
    evt [a.property.corner, hs] with h e
    rw [← e]
    exact (h _ _).1)
  obtain ⟨t, L, hL⟩ := factor (fun a => (hn a).mk' _) f.toLinearMap (fun x hx =>
    hf (h x (fun u hu => (Submodule.mem_iInf _).mp hx ⟨u, hu⟩)))
  let u r x (a : t) := a.val.val r x
  -- Sample test values on this basis. The continued map is reconstructed
  -- from these values by a fixed continuous linear map A.
  let b := Module.finBasis ℝ V
  let read := (LinearMap.llcomp ℝ V _ _ L).comp (b.constr ℝ).toLinearMap
  let A := (LinearMap.toContinuousLinearMap.toLinearMap.comp read).toContinuousLinearMap
  have hb : CubeModt K δ (fun i j => u (q i j) ∘ b) :=
    .pi fun _ => .pi fun a => a.val.property.bound _
  refine ⟨_, hb.clm A, ?_⟩
  evt [eventually_all.mpr fun a : t => a.val.property.corner, hs] with he hs
  have eq (i j x) : A (u (q i j) ∘ b) x = L (u (q i j) x) := by
    have : b.constr ℝ (u (q i j) ∘ b) = LinearMap.pi fun a => (he a i j).1.mk' _ :=
      b.ext fun k => b.constr_basis ℝ _ _
    exact congrArg (fun f => L (f x)) this
  refine ⟨ContinuousLinearMap.ext fun x => ?_, fun i j x hx => ?_⟩
  · refine (eq none none x).trans ?_
    rw [show q none none = s from hs]
    exact hL x
  · refine (eq i j x).trans ?_
    rw [show u (q i j) x = 0 from funext fun a => (he a i j).2 x hx, map_zero]

end

/-! ## Coefficients -/

/-- Region for ray coefficients. -/
@[expose] public def skyBase (D : Drum) : Set Z :=
  {z | z.1 ∈ interior D.wedge ∧ z.2 ≠ 0}

public lemma Circuit.pull_chord (C : Circuit s D R K δ q) (r : Rest K δ) {x}
    (hx : x ∈ interior D.wedge) :
    Chord r.τ ⊤ (fun i j => (q i j).orbit.pull) x s.orbit.pull :=
  r.chord (C.metric x hx) (C.center.mono (congrArg (fun s : Station c => s.orbit.pull)))

section
variable [c.Ready] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : Mat 4 × X 3 → F} (hp : ∀ {g y}, Temporal g → y ≠ 0 → CAt ⊤ p (g, y))
include hp

lemma sky_reg (h : s.Deck D) : COn ⊤ (fun z => p (s.glass z.1, z.2)) (skyBase D) := by
  intro z hz
  have ht := temporal_clear (h.clear_wedge hz.1)
  exact ((hp ht.temporal hz.2).comp z
    ((ht.smooth.comp z contDiffAt_fst).prodMk contDiffAt_snd) :)

public lemma Circuit.gloss (C : Circuit s D R K δ q) (r : Rest K δ) :
    Gloss r.τ (skyBase D)
      (fun i j z => p ((q i j).glass z.1, z.2))
      (fun z => p (s.glass z.1, z.2)) where
  smooth := C.corners.mono fun h i j => sky_reg hp (h i j).1
  chord z hz := by
    have h := C.pull_chord r hz.1
    have v := Chord.id (k := ⊤) (x := z) (τ := r.τ)
    have ht := temporal_clear (C.base.1.clear_wedge hz.1)
    exact (((v.fst.seq (l := ⊤) (h.clm unpackCLM)).prod v.snd).post
      (l := ⊤) (hp ht.temporal hz.2) :)

end

/-! ## Interface -/

/-- Single-station darkness test after identifying coordinates with a
fixed vector space. Includes also some data passed to the final output;
the vacuum claim is gated since for adjoints it requires that forward
darkness be already ruled out. -/
public structure Audition (D : Drum) (R : ℝ) (s : Station c)
    (U : Set Z) (f : V → Dark) (W : Submodule ℝ V) (gate : Prop) : Prop where
  sky : U ⊆ skyBase D
  reads {z} : z ∈ U → ∀ x, (f x).Reads z
  vac {z} : z ∈ U → gate → ∀ x, (f x).Vac z.1
  lobby {z} : z ∈ U → rad z.1 < R → ∀ x ∈ W, (f x).Linear z
  linear [Tick] (z) : z ∈ U → IsLinearMap ℝ (fun x => (f x).y z)
  criterion (x) : x ∈ W ↔
    ∀ z ∈ U, rad z.1 < R → ∀ i j, WEq (s.listen i j (f x).y) 0 z

public lemma Audition.comap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V → Dark} {W gate} (A : Audition D R s U f W gate)
    (J : E →ₗ[ℝ] V) : Audition D R s U (fun x => f (J x)) (W.comap J) gate where
  sky := A.sky
  reads hz x := A.reads hz (J x)
  vac hz hp x := A.vac hz hp (J x)
  lobby hz hr x := A.lobby hz hr (J x)
  linear _ hz := (((A.linear _ hz).mk' _).comp J).isLinear
  criterion x := A.criterion (J x)

@[expose] public def play (f : Station c → V → Dark) (q : Cube (Station c))
    (b : Cube V) : Cube Dark := fun i j => f (q i j) (b i j)

/-- Cube estimates for an ensemble of stations as in `Audition`, in
the weak form of testing against varying tests. -/
public structure Ensemble (C : Circuit s D R K δ q)
    (U : Station c → Set Z) (f : Station c → V → Dark)
    (W : Station c → Submodule ℝ V) (gate : Station c → Prop) : Prop where
  metric (a x) : (f a x).g = a.orbit.pull
  audition {a} : a.Deck D → a.Lobby R → Audition D R a (U a) (f a) (W a) (gate a)
  patch (z) : z ∈ U s →
    ∃ S ∈ 𝓝 z, Ev (∀ i j, S ⊆ U (q i j)) ∧
      ∀ (r : Rest K δ) {b : ℋ (Cube V)} {x}, Ev (b none none = x) → Chime r.τ b x →
        Whisper r.τ (Prod.fst '' S) (play f q b).field ∧ Whisper r.τ S (play f q b).transform

/-! ## Listener

Two things we need under the proportionality-minor test (`listen`):
Whisper passes to it; and its weak value tests are linear in mode vectors. -/

abbrev earpiece (s : Station c) := fun z : Z => z.q s.glass 0

lemma gloss_vert {τ : Gap} {g : ℋ (Cube (Z → ℝ))} {g₀}
    (hg : Gloss τ U g g₀) (i : PairIdx) :
    Gloss τ U (fun p q => vert i (g p q)) (vert i g₀) where
  smooth := hg.smooth.mono fun h p q z hz => ((h p q z hz).pd _ le_top).pd _ le_top
  chord z hz := ((hg.chord z hz).pd' _ le_top).pd' _ le_top

lemma hush_listen {τ : Gap} {y : ℋ (𝒲 (Cube (Z → ℝ)))}
    (hg : Gloss τ U (fun i j => earpiece (q i j)) (earpiece s))
    (hy : Whisper τ U y) (i j) :
    Whisper τ U (fun a b => (q a b).listen i j (y a b)) :=
  (((hy.pd' _).pd' _).smul (gloss_vert hg i)).sub
    (((hy.pd' _).pd' _).smul (gloss_vert hg j))

lemma ear_linear (hg : COn ⊤ (earpiece s) U) {y : 𝒲 (V → Z → ℝ)}
    (hv : ∀ x, Weak.Valid U (y x))
    (hl : ∀ [Tick], ∀ z ∈ U, IsLinearMap ℝ (fun x => y x z)) (i j) :
    (∀ x, Weak.Valid U (s.listen i j (y x))) ∧
      ∀ {φ}, Test U φ →
        IsLinearMap ℝ (fun x => pair (s.listen i j (y x)) φ) := by
  have h {φ} (ht : Test U φ) : IsLinearMap ℝ (fun x => pair (y x) φ) := by
    constructor
    · exact fun x z => Eq.trans (pair_congr (by
        intro _ w hw; exact (hl w hw).map_add x z) ht)
        ((hv x).pair_add (hv z) ht)
    · intro a x
      let L := a • ContinuousLinearMap.id ℝ ℝ
      exact Eq.trans (pair_congr (by
        intro _ w hw; exact (hl w hw).map_smul a x) ht) ((hv x).pair_clm L ht)
  let g i := vert i (earpiece s)
  have gc (i) : COn ⊤ (g i) U := fun z hz =>
    ((hg z hz).pd _ le_top).pd _ le_top
  let w (i j : PairIdx) (x : V) : 𝒲 (Z → ℝ) := fun z => g i z • vert j (y x) z
  have v i j x : Weak.Valid U (w i j x) :=
    (((hv x).pd _).pd _).smul (gc i)
  refine ⟨fun x => (v i j x).sub (v j i x), fun {φ} ht => ?_⟩
  have l i j : IsLinearMap ℝ (fun x => pair (w i j x) φ) := by
    have hp : Test U (fun z => g i z * φ z) := ht.smul (gc i)
    unfold w vert
    simp_rw [(((hv _).pd _).pd _).pair_smul (gc i) ht, ((hv _).pd _).pair_pd _ hp,
      (hv _).pair_pd _ (hp.pd _), neg_neg]
    exact h ((hp.pd _).pd _)
  rw [show (fun x => pair (s.listen i j (y x)) φ) = (fun x =>
    pair (w i j x) φ - pair (w j i x) φ) from
    funext fun x => (v i j x).pair_sub (v j i x) ht]
  exact ((l i j).mk' _ - (l j i).mk' _).isLinear

lemma Audition.tests [c.Ready] {f : V → Dark} {W gate}
    (A : Audition D R s U f W gate) (hd : s.Deck D)
    {S : Set Z} (hs : S ⊆ U) (hr : ∀ z ∈ S, rad z.1 < R)
    (i j) :
    let m : 𝒲 (V → Z → ℝ) := fun x => s.listen i j (f x).y
    (∀ x, Valid S (m x)) ∧
      ∀ {φ}, Test S φ →
        IsLinearMap ℝ (fun x => pair (m x) φ) ∧ ∀ x ∈ W, pair (m x) φ = 0 := by
  have hg : COn ⊤ (earpiece s) S :=
    fun z hz => sky_reg Listening.hamilton hd z (A.sky (hs hz))
  have hv x : Valid S (f x).y :=
    WOn.valid fun _ hz => (A.reads (hs hz) x).transform
  obtain ⟨hv, hl⟩ := ear_linear hg hv (fun z hz => A.linear z (hs hz)) i j
  exact ⟨hv, fun ht => ⟨hl ht, fun x hx =>
    (WEqOn.pair_eq (fun z hz => (A.criterion x).mp hx z (hs hz) (hr z hz) i j) ht).trans
      (pair_zero _)⟩⟩

/-! ## Common finish -/

lemma lobby_nhds {z : Z} (h : rad z.1 < R) :
    {w : Z | rad w.1 < R} ∈ 𝓝 z :=
  (continuous_rad.comp continuous_fst).continuousAt.eventually (gt_mem_nhds h)

variable {P : Station c → Set Z}

public lemma Circuit.base_sub (C : Circuit s D R K δ q)
    (h : Ev (∀ i j, U ⊆ P (q i j))) : U ⊆ P s := Ev.const_iff.mp (by
  evt [h, C.center] with h e
  rw [← e]
  exact h _ _)

namespace Ensemble
variable {C : Circuit s D R K δ q} {f : Station c → V → Dark}
  {W : Station c → Submodule ℝ V} {gate} (E : Ensemble C P f W gate)
include E

lemma base : Audition D R s (P s) (f s) (W s) (gate s) :=
  E.audition C.base.1 C.base.2

/-- Continue the equations of darkness. At the center, the weak
`listen` tests in the lobby jointly detect darkness. They still give
constraints at the corners and obey polynomial bounds via Whisper.
Hence `lift` applies. -/
public theorem stringing [c.Ready] [FiniteDimensional ℝ V] {n : Station c → ℕ}
    (hr : Ev (∀ i j, Module.finrank ℝ (W (q i j)) = n (q i j))) :
    Stringing K δ q (W s) n (fun i j => W (q i j)) := by
  refine ⟨C.center.mono (congrArg W), hr, lift C.center ?_⟩
  intro x hx
  rw [E.base.criterion]
  intro z hz hrad i j
  obtain ⟨S, hS, hs, hw⟩ := E.patch z hz
  obtain ⟨A, ha, ho, hz⟩ := mem_nhds_iff.mp (inter_mem hS (lobby_nhds hrad))
  have sub : A ⊆ S := ha.trans inter_subset_left
  have lobby : ∀ w ∈ A, rad w.1 < R := fun _ hw => (ha hw).2
  have h₀ := C.base_sub hs
  apply (wEqOn_iff ho).mpr _ z hz
  refine ⟨(E.base.tests C.base.1 (sub.trans h₀) lobby i j).1 x, Valid.zero, fun φ ht => ?_⟩
  refine Eq.trans ?_ (pair_zero φ).symm
  refine hx (fun a y => pair (a.listen i j (f a y).y) φ) ⟨?_, fun y => ?_⟩
  · evt [C.corners, hs] with g hs
    exact fun p q => ((E.audition (g p q).1 (g p q).2.1).tests (g p q).1
      (sub.trans (hs p q)) lobby i j).2 ht
  · refine whisper_test C.step (fun r => hush_listen (s := s) ?_
      (hw r (Ev.all rfl) (Chime.fixed y)).2 i j) (ht.mono sub)
    exact (C.gloss Listening.hamilton r).mono (h₀.trans E.base.sky)

public theorem signal (hv : Ev (∀ i j, gate (q i j)))
    {b : ℋ (Cube V)} (hb : CubeModt K δ b)
    {x} (hx : Ev (b.center = x ∧ ∀ i j, b i j ∈ W (q i j)))
    {z} (hz : z ∈ P s) :
    Signal (f s x) K δ (play f q b) z ∧
      (rad z.1 < R → AllLinear (play f q b) z) := by
  obtain ⟨S, hs, hS, hw⟩ := E.patch z hz
  have ht := isOpenMap_fst.image_mem_nhds hs
  have ha := C.corners.mono fun g i j => E.audition (g i j).1 (g i j).2.1
  have he := hx.mono And.left
  have hc (r : Rest K δ) := hw r he (r.chime hb (cv_const.congr_ev (he.mono Eq.symm)))
  refine ⟨⟨⟨?_, whisper_patches C.step (fun r => (hc r).1) ht,
    whisper_patches C.step (fun r => (hc r).2) hs⟩,
    ⟨S, hs, ?_⟩, ⟨S, hs, ?_⟩, ⟨_, ht, ?_⟩⟩, fun hr => ⟨_, inter_mem hs (lobby_nhds hr), ?_⟩⟩
  · have met [Cur] : (play f q b).metric = fun i j => (q i j).orbit.pull :=
      funext fun i => funext fun j => E.metric _ _
    simp_rw [met]
    exact C.metric z.1 (E.base.sky hz).1
  · evt [he, C.center] with hx e
    intro w hw
    rw [show (play f q b).center = f s x from congr (congrArg f e) hx]
    have h := E.base.reads (C.base_sub hS hw) x
    exact ⟨rfl, h.field.refl, h.transform.refl⟩
  · evt [ha, hS] with h hS
    exact fun w hw i j => (h i j).reads (hS i j hw) _
  · evt [ha, hS, hv] with h hS hv
    rintro _ ⟨w, hw, rfl⟩ i j
    exact (h i j).vac (hS i j hw) (hv i j) _
  · evt [ha, hS, hx] with h hS hx
    exact fun w hw i j => (h i j).lobby (hS i j hw.1) hw.2 _ (hx.2 i j)

end Ensemble

public lemma comap_rank {E F : Type} [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]
    (e : E ≃ₗ[ℝ] F) (W : Submodule ℝ F) :
    Module.finrank ℝ (W.comap e.toLinearMap) = Module.finrank ℝ W := by
  rw [Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.KCube
