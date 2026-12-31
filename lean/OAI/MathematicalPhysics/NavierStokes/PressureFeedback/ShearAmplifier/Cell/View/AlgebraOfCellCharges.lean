module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Window
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.ColorAlgebra
public import OAI.Analysis.AsymptoticField.MovingDomain.ArcContinuation


open OAI.Analysis.AsymptoticField AnalyticDisc
open SeparatedParameters
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Cell.View

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol Estimates Costs

variable [Scale]
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
variable {w : View X}

namespace Rate

variable {M N : ℝ}

section

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

section
variable {f : X → Cloth E}

lemma wrap (hf : w.Rate f M) {x} (hx : x ∈ w.dom) : Wrap w.I (f x) :=
  ⟨hf.joint.holdLeft hx, hf.loops x hx⟩

lemma angle (hf : w.Rate f M) {S : Set 𝓡} :
    NearlyInternalOn (fun p : (X × 𝓡 × 𝓡) × 𝓡 => f p.1.1 p.1.2.1 p.2)
      ((w.dom ×ˢ (w.I ×ˢ univ)) ×ˢ S) :=
  hf.joint.comp (NearlyInternalOn.id.fst.fst.prod
    (NearlyInternalOn.id.fst.snd.fst.prod NearlyInternalOn.id.snd))
    (fun _ hp => ⟨hp.1.1, hp.1.2.1, trivial⟩)

lemma mono (hf : w.Rate f M) (h : M ≤ N) : w.Rate f N where
  nonneg := hf.nonneg.trans h
  joint := hf.joint
  loops := hf.loops
  bound x hx t ht y := (hf.bound x hx t ht y).trans h
  lines := hf.lines
  fare x hx t ht d hd y := (hf.fare x hx t ht d hd y).mono h

lemma congr [p : Params] {g : X → Cloth E} (hf : w.Rate f M) (hw : w.Valid)
    (e : ∀ x ∈ w.dom, EqOn (g x) (f x) w.I) : w.Rate g M where
  nonneg := hf.nonneg
  joint := hf.joint.congr (fun _ hp => congrFun (e _ hp.1 hp.2.1) _)
  loops x hx t ht := by rw [e x hx ht]; exact hf.loops x hx t ht
  bound x hx t ht y := by rw [e x hx ht]; exact hf.bound x hx t ht y
  lines l hl := by
    have j := hw.lines l hl
    refine ⟨fun t ht y v hv => ((hf.lines l hl).disc t ht y v hv).congr (fun z hz =>
      congrFun (e _ (j.stays z hz) (j.sub ht)).symm _), ?_⟩
    intro a b H h y v hv
    exact ((hf.lines l hl).glow h y v hv).congr (fun _ hp =>
      congrFun (e _ (j.stays _ hp.2) ((j.prefix_ok h).2.2 hp.1).1) _)
  fare x hx t ht d hd y := (hf.fare x hx t ht d hd y).congr
    (fun z hz => congrFun (e x hx ((hw.arc t ht d hd).2 z hz)) _)

end

lemma const (w : View X) (x : E) : w.Rate (fun _ _ _ => x) ‖x‖ :=
  ⟨norm_nonneg _, NearlyInternalOn.const _, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => le_rfl,
    fun _ _ => ⟨fun _ _ _ _ _ => .const _, fun _ _ _ _ => .const _⟩,
    fun _ _ _ _ _ _ _ => .const _ _⟩

variable {F : Type} {F₀ : ℕ → Type} [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]

/-- Transport componentwise, provided a binary operation respects
the three tests. We don't posit a separate size estimate: it's already
in the Fare rule (even on constant arcs). -/
lemma binary {G : Type} {G₀ : ℕ → Type} [Model G G₀] [NormedAddCommGroup G] [NormedSpace 𝓡 G]
    {A : ℝ} {f : X → Cloth E} {g : X → Cloth F}
    (hf : w.Rate f M) (hg : w.Rate g N)
    (B : E → F → G)
    (ni : NearlyInternal (Function.uncurry B))
    (disc : ∀ {x y}, Disc x → Disc y → Disc (fun z => B (x z) (y z)))
    (glow : ∀ {a b : 𝓡} {H : Hue a b} {x y}, Glow H x → Glow H y →
      Glow H (fun p => B (x p) (y p)))
    (fare : ∀ {x y}, Fare x M → Fare y N → Fare (fun z => B (x z) (y z)) A) :
    w.Rate (fun x t y => B (f x t y) (g x t y)) A where
  nonneg := (fare ((LineExtensionBound.const _ 0).mono (by simpa using hf.nonneg))
    ((LineExtensionBound.const _ 0).mono (by simpa using hg.nonneg))).nonneg
  joint := ni.after (hf.joint.prod hg.joint)
  loops x hx t ht y := by dsimp only; rw [hf.loops x hx t ht, hg.loops x hx t ht]
  bound x hx t ht y :=
    (fare ((LineExtensionBound.const _ _).mono (hf.bound x hx t ht y))
      ((LineExtensionBound.const _ _).mono
        (hg.bound x hx t ht y))).bound MovingDomain.zero_mem_slit
  lines l hl := ⟨fun t ht y v hv =>
      disc ((hf.lines l hl).disc t ht y v hv) ((hg.lines l hl).disc t ht y v hv),
    fun h y v hv => glow ((hf.lines l hl).glow h y v hv) ((hg.lines l hl).glow h y v hv)⟩
  fare x hx t ht d hd y := fare (hf.fare x hx t ht d hd y) (hg.fare x hx t ht d hd y)

lemma prod {f : X → Cloth E} {g : X → Cloth F}
    (hf : w.Rate f M) (hg : w.Rate g N) :
    w.Rate (fun x t y => (f x t y, g x t y)) (max M N) :=
  hf.binary hg Prod.mk NearlyInternalOn.id
    (fun h k => h.prodMk k) (fun h k => h.prod k) (fun h k => h.prod k)

variable {ι : Type} [Fintype ι]

lemma pi {f : X → Cloth (ι → E)} (hM : 0 ≤ M)
    (hf : ∀ i, w.Rate (fun x t y => f x t y i) M) : w.Rate f M where
  nonneg := hM
  joint := NearlyInternalOn.pi (fun i => (hf i).joint)
  loops x hx t ht y := funext fun i => (hf i).loops x hx t ht y
  bound x hx t ht y := (pi_norm_le_iff_of_nonneg hM).mpr (fun i => (hf i).bound x hx t ht y)
  lines l hl := ⟨fun t ht y v hv => .pi (fun i => ((hf i).lines l hl).disc t ht y v hv),
    fun h y v hv => .pi (fun i => ((hf i).lines l hl).glow h y v hv)⟩
  fare x hx t ht d hd y := .pi hM (fun i => (hf i).fare x hx t ht d hd y)

variable [ModelVectorSpace E E₀] [ModelVectorSpace F F₀]

lemma smul {p : X → Cloth 𝓡} {f : X → Cloth E}
    (hp : w.Rate p M) (hf : w.Rate f N) :
    w.Rate (fun x t y => p x t y • f x t y) (M * N) :=
  hp.binary hf (· • ·) (NearlyInternalOn.id.fst.smul NearlyInternalOn.id.snd)
    (fun h k => h.smul k) (fun h k => h.smul_base k) (fun h k => h.smul k)

lemma add {f g : X → Cloth E} (hf : w.Rate f M) (hg : w.Rate g N) :
    w.Rate (fun x t y => f x t y + g x t y) (max M N) :=
  hf.binary hg (· + ·) (NearlyInternalOn.id.fst.add NearlyInternalOn.id.snd)
    (fun h k => h.add k) (fun h k => h.add k) (fun h k => h.add k)

lemma neg {f : X → Cloth E} (hf : w.Rate f M) : w.Rate (fun x t y => -f x t y) M := by
  simpa using (const w (-1 : 𝓡)).smul hf

lemma sub {f g : X → Cloth E} (hf : w.Rate f M) (hg : w.Rate g N) :
    w.Rate (fun x t y => f x t y - g x t y) (max M N) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

variable [FiniteDimensional 𝓡 E]

lemma clm {f : X → Cloth E} (hf : w.Rate f M)
    (L : E →L[𝓡] F) (h : ∀ x : E, ‖x‖ ≤ M → ‖L x‖ ≤ N) :
    w.Rate (fun x t y => L (f x t y)) N :=
  hf.binary hf (fun x _ => L x) (NearlyInternalOn.id.fst.clm L)
    (fun g _ => g.map L) (fun g _ => g.clm L) (fun g _ => g.clm_of L h)

variable [FiniteDimensional 𝓡 F]

lemma fst {f : X → Cloth (E × F)} (hf : w.Rate f M) :
    w.Rate (fun x t y => (f x t y).1) M :=
  hf.clm (.fst ..) (fun _ h => (norm_fst_le _).trans h)

lemma snd {f : X → Cloth (E × F)} (hf : w.Rate f M) :
    w.Rate (fun x t y => (f x t y).2) M :=
  hf.clm (.snd ..) (fun _ h => (norm_snd_le _).trans h)

lemma apply {f : X → Cloth (ι → E)} (hf : w.Rate f M) (i : ι) :
    w.Rate (fun x t y => f x t y i) M :=
  hf.clm (.proj i) (fun z h => (norm_le_pi_norm z i).trans h)

end

/-! ### Scalars, vectors and matrices -/

variable {𝕜 : Type} [RCLike 𝕜]

lemma mul {f g : X → Cloth (Col 𝕜)} (hf : w.Rate f M) (hg : w.Rate g N) :
    w.Rate (fun x t y => f x t y * g x t y) (M * N) :=
  letI : NormedAlgebra 𝓡 (Col 𝕜) := colNormedAlgebra
  hf.binary hg (· * ·) (NearlyInternalOn.id.fst.mul NearlyInternalOn.id.snd)
    (fun h k => h.mul k) (fun h k => h.mul k) (fun h k => h.mul k)

lemma div_const {f : X → Cloth (Col 𝕜)} (hf : w.Rate f M) (z) :
    w.Rate (fun x t y => f x t y / z) (M / ‖z‖) := by
  simpa [div_eq_mul_inv] using hf.mul (.const w z⁻¹)

lemma ofReal {f : X → Cloth 𝓡} (hf : w.Rate f M) :
    w.Rate (fun x t y => (f x t y : 𝓒)) M := by
  simpa [Algebra.smul_def] using hf.smul (.const w (1 : 𝓒))

lemma square {f : X → Cloth 𝓡} (hf : w.Rate f M) :
    w.Rate (fun x t y => f x t y ^ 2) (M ^ 2) := by
  simpa only [sq] using hf.mul hf

open scoped Matrix Matrix.Norms.Elementwise

lemma dot {f g : X → Cloth (Fin 3 → Col 𝕜)}
    (hf : w.Rate f M) (hg : w.Rate g N) :
    w.Rate (fun x t y => f x t y ⬝ᵥ g x t y) (M * N) := by
  simp only [dotProduct, Fin.sum_univ_three]
  have p i := (hf.apply i).mul (hg.apply i)
  exact (((p 0).add (p 1)).add (p 2)).mono (by simp)

lemma mulVec {f : X → Cloth AsymptoticMatrix3} {g : X → Cloth AsymptoticVector3}
    (hf : w.Rate f M) (hg : w.Rate g N) :
    w.Rate (fun x t y => f x t y *ᵥ g x t y) (M * N) := by
  have h : w.Rate (fun x t y i => f x t y i) M := hf
  exact pi (mul_nonneg hf.nonneg hg.nonneg) (fun i => (h.apply i).dot hg)

lemma smul_vec {f : X → Cloth 𝓒} {g : X → Cloth SeedResponse.VecC}
    (hf : w.Rate f M) (hg : w.Rate g N) :
    w.Rate (fun x t y => f x t y • g x t y) (M * N) :=
  pi (mul_nonneg hf.nonneg hg.nonneg) (fun i => hf.mul (hg.apply i))

end Rate

/-! ## Freezing and integrating -/

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]
variable [p : Params]
variable {l : Scan X}

lemma ValidScan.center (hl : w.ValidScan l) : l.point 0 ∈ w.dom :=
  hl.stays _ (by simp)

include E₀
/-- At launch, including by the endpoint rule. -/
lemma ValidScan.start {f : X → Cloth E} (hl : w.ValidScan l) (hs : w.start ∈ w.I)
    (hf : l.Sees f) :
    Sifts l.dirs (fun z => f (l.point z) w.start) := by
  rcases hl.reach with h | ⟨a, b, H, h⟩
  · exact hf.disc _ (by rwa [h])
  intro y v hv
  obtain ⟨e, -⟩ := hl.prefix_ok h
  subst a
  obtain ⟨_, d⟩ := (hf.glow h y v hv).ends (Set.mem_insert _ _)
  exact d.disc

variable {M : ℝ}

/-- Charge for a static row. Disc test suffices (gives Glow). -/
lemma Rate.static (hw : w.Valid) {g : X → 𝓡 → E}
    (hm : 0 ≤ M)
    (hn : NearlyInternalOn (Function.uncurry g) (w.dom ×ˢ univ))
    (hp : ∀ x ∈ w.dom, Function.Periodic (g x) 1)
    (hb : ∀ x ∈ w.dom, ∀ y, ‖g x y‖ ≤ M)
    (hd : ∀ l ∈ w.line, Sifts l.dirs (fun z => g (l.point z))) :
    w.Rate (fun x _ => g x) M where
  nonneg := hm
  joint := hn.comp (NearlyInternalOn.id.fst.prod NearlyInternalOn.id.snd.snd)
    (fun _ h => ⟨h.1, trivial⟩)
  loops x hx _ _ := hp x hx
  bound x hx _ _ := hb x hx
  lines l hl := ⟨fun _ _ => hd l hl, fun _ y v hv =>
    .static ((hd l hl y v hv).bdisc (fun z hz => hb _ ((hw.lines l hl).stays z hz) _))⟩
  fare x hx _ _ _ _ y := (LineExtensionBound.const _ _).mono (hb x hx y)

variable {f : X → Cloth E}

lemma Rate.at_time (hw : w.Valid) (hf : w.Rate f M)
    {t} (ht : ∀ x ∈ w.dom, t ∈ w.I)
    (hd : ∀ l ∈ w.line, Sifts l.dirs (fun z => f (l.point z) t)) :
    w.Rate (fun x _ => f x t) M :=
  .static hw hf.nonneg (hf.joint.comp
    (NearlyInternalOn.id.fst.prod ((NearlyInternalOn.const _).prod NearlyInternalOn.id.snd))
    (fun _ h => ⟨h.1, ht _ h.1, trivial⟩)) (fun x hx => hf.loops x hx _ (ht x hx))
    (fun x hx => hf.bound x hx _ (ht x hx)) hd

variable {φ : X → Focus} {s : X → Path} (h : w.Guided φ s)
include h

lemma Rate.start (hf : w.Rate f M) : w.Rate (fun x _ => f x w.start) M := by
  refine hf.at_time h.valid (fun x hx => (h.run x hx).span.start) fun l hl => ?_
  have v := h.valid.lines l hl
  exact v.start (h.run _ v.center).span.start (hf.lines l hl)

lemma Rate.stop (hf : w.Rate f M) : w.Rate (fun x _ => f x w.stop) M := by
  refine hf.at_time h.valid (fun x hx => (h.run x hx).span.stop) fun l hl => ?_
  have v := h.valid.lines l hl
  have r := (h.run _ v.center).span
  exact (hf.lines l hl).disc _ (v.late ⟨r.stop, r.order'⟩)

/-- Memory from launch. In the Disc test for late times we may need
to split off the prefix. In that case use Glow stability of the prefix
integral at its far endpoint. -/
lemma Rate.prim [Separated p] (hf : w.Rate f M) :
    w.Rate (fun x t y => intervalIntegral w.start t (fun u => f x u y)) M := by
  have seg x (hx : x ∈ w.dom) {t t'} (ht : t ∈ w.I) (ht' : t' ∈ w.I) :
      uIcc t t' ⊆ w.I := (h.run x hx).span.ord.uIcc_subset ht ht'
  have start x hx := (h.run x hx).span.start
  have ni x hx t ht y := ((hf.wrap hx).time y).mono (seg x hx (start x hx) (t' := t) ht)
  have b x (hx : x ∈ w.dom) t (ht : t ∈ w.I) y :
    ‖intervalIntegral w.start t (fun u => f x u y)‖ ≤ M := by
    have l := short_norm ((h.run x hx).span.short _ (start x hx) t ht)
    exact norm_intervalIntegral_le_short (ni x hx t ht y) l (fun _ hu =>
      hf.bound x hx _ (seg x hx (start x hx) ht hu) y)
  refine ⟨hf.nonneg, ?_, ?_, b, ?_, ?_⟩
  · refine NearlyInternalOn.ci ?_ (.const _) NearlyInternalOn.id.snd.fst
    exact hf.joint.comp (NearlyInternalOn.id.fst.fst.prod
      (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst.snd.snd))
      (fun _ hp => ⟨hp.1.1, seg _ hp.1.1 (start _ hp.1.1) hp.1.2.1 hp.2, trivial⟩)
  · exact fun x hx => ((hf.wrap hx).prim (start x hx) (h.run x hx).span.ord).periodic
  · intro l hl
    have j := h.valid.lines l hl
    have lf := hf.lines l hl
    refine ⟨fun t ht y v hv => ?_, ?_⟩
    · let g z u := f (l.point z) u (y + z * v)
      have ng z hz : NearlyInternalOn (g z) w.I := (hf.wrap (j.stays z hz)).time _
      have endseg a (ha : a ∈ l.clear) : Disc (fun z => intervalIntegral a t (g z)) := by
        have k := j.ord.uIcc_subset ha ht
        exact Disc.ci (fun _ hu => lf.disc _ (k hu) y v hv)
          (fun z hz => (ng z hz).mono (k.trans j.sub))
      rcases j.reach with e | ⟨a, b, H, hue⟩
      · exact endseg _ (e.symm ▸ start _ j.center)
      obtain ⟨e, hb, -⟩ := j.prefix_ok hue
      subst a
      obtain ⟨_, d⟩ := (lf.glow hue y v hv).prim.ends (t := b) (by simp)
      refine (d.disc.add (endseg b hb)).congr fun z hz => ?_
      exact intervalIntegral_add_adjacent
        (ni _ (j.stays z hz) b (j.sub hb) (y + z * v)) ((ng z hz).mono
        ((j.ord.uIcc_subset hb ht).trans j.sub))
    · intro a b H hue y v hv
      rw [← (j.prefix_ok hue).1]
      exact (lf.glow hue y v hv).prim
  · intro x hx t ht d hd y
    have a := h.valid.arc t ht d hd
    have m := (LineExtensionBound.const MovingDomain.solo d).smul
      (hf.fare x hx t ht d hd y).fare_primitive
    have k := (LineExtensionBound.const MovingDomain.solo _).mono (b x hx t ht y)
    refine ((k.add m).mono (by trop [hf.nonneg, a.1])).congr fun z hz => ?_
    exact intervalIntegral_affine_split ((hf.wrap hx).time y) (h.run x hx).span.ord
      (start x hx) ht (a.2 z hz)

omit h in
lemma Rate.mean (hw : w.Valid) (hf : w.Rate f M) :
    w.Rate (fun x t _ => intervalIntegral 0 1 (f x t)) M where
  nonneg := hf.nonneg
  joint := NearlyInternalOn.intervalIntegral_const hf.angle
  loops _ _ _ _ _ := rfl
  bound x hx t ht _ := norm_intervalIntegral_le_unit
    (((hf.wrap hx).loop ht).ni.mono (subset_univ _)) (fun y _ => hf.bound x hx t ht y)
  fare x hx t ht d hd _ := LineExtensionBound.avg
    ((hf.wrap hx).pull ((NearlyInternalOn.const _).add
      (NearlyInternalOn.id.fst.mul (.const _))) NearlyInternalOn.id.snd
      (fun _ hp => (hw.arc t ht d hd).2 _ hp.1))
    (fun y _ => hf.fare x hx t ht d hd y)
  lines l hl := by
    have v := hw.lines l hl
    have lf := hf.lines l hl
    refine ⟨?_, ?_⟩
    · intro t ht _ _ _
      refine Disc.ci (fun y _ => ?_) fun z hz =>
        ((hf.wrap (v.stays z hz)).loop (v.sub ht)).ni.mono (subset_univ _)
      simpa using lf.disc t ht y 0 v.zero
    · intro a b H hue _ _ _
      have sub := (v.prefix_ok hue).2.2
      refine Glow.paramCI (f := fun y p => f (l.point p.2) p.1 y) (A := M)
        (fun y _ => ?_) ?_ (fun y _ p hp => hf.bound _ (v.stays _ hp.2) _ (sub hp.1).1 y)
      · simpa using lf.glow hue y 0 v.zero
      · exact fun z hz => (hf.wrap (v.stays z hz)).pull
          NearlyInternalOn.id.snd NearlyInternalOn.id.fst
          (fun _ hp => (sub hp.2).1)

end PressureFeedback.ShearAmplifier.Cell.View

end

end OAI.MathematicalPhysics.NavierStokes
