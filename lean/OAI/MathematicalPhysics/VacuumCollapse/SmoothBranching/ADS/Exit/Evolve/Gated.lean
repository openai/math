module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanInitialAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Propagation
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNearJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Gated compact Cauchy problem

One large step of the evolution ADd1: solve on a compact core, from a
seed and an outer patch. This file formulates the input and result.

* Everything converges to a reference solution; we ask for regularity,
  convergence etc. with a margin.
* We have freedom to introduce a forcing in a reduced system outside
  the region of interest. The goal is exact solution on retained pieces;
  error elsewhere is allowed, of a size set by an infinitesimal gate
  rate β. For retention we have to stay above a threshold at scale β.
* We want an exact match to an outer patch near a distinguished part
  of the bottom. In application the patch itself is from a splice:
  the equations may fail on a set very thin even on scale β. The hypothesis
  `Outer` here is geared precisely to this situation.
* We also want control of the actual CEFE seed data on the rest of
  the bottom.

This is in one Cartesian chart; time is temporal, but verticals needn't
be timelike. Logically we separate off getting verticals timelike
(`ThreadedAPI` vs `GatedAPI`).

## Utilities for smooth limits with negligible errors

* We track jet convergence to any order (possibly infinite) at once,
  including actual regularity at that order. Operations with through-room
  (at `𝓝ˢ K`) are especially convenient in the presence of monad tests.
* We also need some operations on negligible errors. In particular,
  if an error (say, PDE residual) vanishes except on a very thin set,
  while all derivatives stay bounded, it's negligible even in high jets.
  And negligible errors can pay for differentiating cutoff gates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Evolve

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll

open _root_.Filter _root_.Set Ultra
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

section Calculus
open Ultra.Extensions

/-! ### Monads and through-room -/

section
variable {E : Type*} [TopologicalSpace E] {K : Set E} {p : E}

/-- An internal condition on a monad. -/
def Throughout (p : E) (P : Hy (E → Prop)) : Prop :=
  ∀ x : Hy E, Near (𝓝 p) x → Ev (P x)

variable {P : Hy (E → Prop)}

lemma Throughout.and {Q : Hy (E → Prop)} (hP : Throughout p P) (hQ : Throughout p Q) :
    Throughout p (fun x => P x ∧ Q x) :=
  fun x hx => (hP x hx).and (hQ x hx)

lemma throughout_std {Q : E → Prop} (h : ∀ᶠ x in 𝓝 p, Q x) : Throughout p Q :=
  fun _ hx => hx.ev h

variable [FirstCountableTopology E]

lemma Throughout.room (h : Throughout p P) :
    ∃ U ∈ 𝓝 p, Ev (∀ x ∈ U, P x) :=
  exists_set_of_near P h

lemma Throughout.eventually (h : Throughout p P) :
    ∀ᶠ q in 𝓝 p, Throughout q P := by
  obtain ⟨U,hU,he⟩ := h.room
  filter_upwards [eventually_eventually_nhds.mpr hU] with q hq
  exact fun x hx => (hx.mem hq).mp (he.all x)

lemma Throughout.germ (h : Throughout p P) :
    Throughout p (fun x => ∀ᶠ y in 𝓝 x, P y) := by
  obtain ⟨U,hU,he⟩ := h.room
  intro x hx
  exact filter_all _ => (¡(hx.ev (eventually_eventually_nhds.mpr hU))).mono ¡he

lemma throughout_margin (h : ∀ p ∈ K, Throughout p P) :
    ∀ᶠ p in 𝓝ˢ K, Throughout p P :=
  eventually_nhdsSet_iff_forall.mpr fun p hp => (h p hp).eventually

lemma compact_room (hK : IsCompact K) (P : Hy (E → Prop))
    (h : ∀ p ∈ K, Throughout p P) :
    ∃ U ∈ 𝓝ˢ K, Ev (∀ x ∈ U, P x) := by
  have e : ∀ᶠ z in uf ×ˢ 𝓝ˢ K, @P z.1 z.2 :=
    hK.mem_prod_nhdsSet_of_forall fun p hp => (eventually_prod_near P).mpr (h p hp)
  obtain ⟨_,ea,_,eb,h⟩ := eventually_prod_iff.mp e
  exact ⟨_,eb,ea.mono fun _ hi _ hx => h hi hx⟩

end

/-! ### Convergence with possibly infinite order -/

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {k m : ℕ∞} {n : ℕ} {x : Hy E} {p : E} {f : Hy (E → F)} {f₀ : E → F}

/-- Like `NearJet`, through order k including actual regularity at k. -/
structure JetClose (k : ℕ∞) (f : Hy (E → F)) (f₀ : E → F) (x : Hy E) (p : E) : Prop where
  cd : Ev (ContDiffAt ℝ k f x)
  jet (n : ℕ) (hn : n ≤ k) : NearJet n f f₀ x p

lemma cast_enat_le : (n : ℕ∞ω) ≤ k ↔ (n : ℕ∞) ≤ k :=
  WithTop.coe_le_coe

lemma coe_le_smooth : (k : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

namespace JetClose
open Ultra.NearJet.Extensions

section
variable (hf : JetClose k f f₀ x p)
include hf

lemma ref_cd : ContDiffAt ℝ k f₀ p := by
  cases k
  · exact contDiffAt_infty.mpr fun n => (hf.jet n le_top).cd₀
  · exact (hf.jet _ le_rfl).cd₀

lemma point : Near (𝓝 p) x :=
  (hf.jet 0 (by simp)).point

lemma near : Near (𝓝 (f₀ p)) (f x) :=
  (hf.jet 0 (by simp)).near

lemma of_le (hm : m ≤ k) : JetClose m f f₀ x p :=
  let h := WithTop.coe_le_coe.mpr hm
  ⟨hf.cd.mono fun h' => h'.of_le h, fun n hn => hf.jet n (hn.trans hm)⟩

lemma congr {g : Hy (E → F)} {g₀ : E → F}
    (hg : Ev (f =ᶠ[𝓝 x] g)) (hg₀ : f₀ =ᶠ[𝓝 p] g₀) : JetClose k g g₀ x p where
  cd := filter_all _ => (¡hf.cd).congr_of_eventuallyEq (¡hg).symm
  jet n hn := (hf.jet n hn).congr hg hg₀

lemma congr_left {g : Hy (E → F)}
    (hg : Ev (f =ᶠ[𝓝 x] g)) : JetClose k g f₀ x p :=
  hf.congr hg .rfl

lemma congr_right {g₀ : E → F}
    (hg₀ : f₀ =ᶠ[𝓝 p] g₀) : JetClose k f g₀ x p :=
  hf.congr (.of_forall .rfl) hg₀

lemma congr_point {y : Hy E} {q : E}
    (he : Ev (x = y)) (he₀ : p = q) : JetClose k f f₀ y q where
  cd := filter_all _ => (¡he) ▸ ¡hf.cd
  jet n hn := (hf.jet n hn).congr_point he he₀

lemma fderiv_right (h : m+1 ≤ k) : JetClose m (fderiv ℝ f) (fderiv ℝ f₀) x p where
  cd := hf.cd.mono fun hf => hf.fderiv_right (WithTop.coe_le_coe.mpr h)
  jet n hn := (hf.jet (n+1) (by push_cast; exact (add_le_add_left hn 1).trans h)).fderiv_right le_rfl

@[elab_without_expected_type]
lemma andThen {g : Hy (F → G)} {g₀ : F → G}
    (hg : JetClose k g g₀ (f x) (f₀ p)) :
    JetClose k (fun y => g (f y)) (fun y => g₀ (f₀ y)) x p where
  cd := filter_all _ => (¡hg.cd).comp x ¡hf.cd
  jet n hn := (hf.jet n hn).andThen (hg.jet n hn)

end

lemma fixed (hf₀ : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ k f₀ q)
    (hx : Near (𝓝 p) x) : JetClose k f₀ f₀ x p where
  cd := hx.ev hf₀
  jet _ hn := (hf₀.self_of_nhds.of_le (cast_enat_le.mpr hn)).nearJet hx

lemma smooth (hf₀ : ContDiff ℝ ∞ f₀)
    (hx : Near (𝓝 p) x) : JetClose k f₀ f₀ x p :=
  .fixed (.of_forall fun _ => hf₀.contDiffAt.of_le coe_le_smooth) hx

lemma id (hx : Near (𝓝 p) x) : JetClose k (fun y => y) (fun y => y) x p :=
  .smooth contDiff_id hx

lemma const {c : Hy F} {c₀ : F} (hc : Near (𝓝 c₀) c)
    (hx : Near (𝓝 p) x) : JetClose k (fun _ => c) (fun _ => c₀) x p where
  cd := .of_forall contDiffAt_const
  jet _ _ := .const hc hx

lemma prodMk {g : Hy (E → G)} {g₀ : E → G}
    (hf : JetClose k f f₀ x p) (hg : JetClose k g g₀ x p) :
    JetClose k (fun y => (f y, g y)) (fun y => (f₀ y, g₀ y)) x p where
  cd := filter_all _ => (¡hf.cd).prodMk ¡hg.cd
  jet n hn := (hf.jet n hn).prodMk (hg.jet n hn)

@[elab_without_expected_type]
lemma post {g : F → G} (hf : JetClose k f f₀ x p)
    (hg : ∀ᶠ q in 𝓝 (f₀ p), ContDiffAt ℝ ∞ g q) :
    JetClose k (fun y => g (f y)) (fun y => g (f₀ y)) x p :=
  hf.andThen (.fixed (hg.mono fun _ h => h.of_le coe_le_smooth) hf.near)

@[elab_without_expected_type]
lemma map {g : F → G} (hf : JetClose k f f₀ x p) (hg : ContDiff ℝ ∞ g) :
    JetClose k (fun y => g (f y)) (fun y => g (f₀ y)) x p :=
  hf.andThen (.smooth hg hf.near)

lemma add {g : Hy (E → F)} {g₀ : E → F}
    (hf : JetClose k f f₀ x p) (hg : JetClose k g g₀ x p) :
    JetClose k (fun y => f y + g y) (fun y => f₀ y + g₀ y) x p :=
  (hf.prodMk hg).map contDiff_add

lemma sub {g : Hy (E → F)} {g₀ : E → F}
    (hf : JetClose k f f₀ x p) (hg : JetClose k g g₀ x p) :
    JetClose k (fun y => f y - g y) (fun y => f₀ y - g₀ y) x p :=
  (hf.prodMk hg).map (contDiff_fst.sub contDiff_snd)

lemma smul {a : Hy (E → ℝ)} {a₀ : E → ℝ}
    (ha : JetClose k a a₀ x p) (hf : JetClose k f f₀ x p) :
    JetClose k (fun y => a y • f y) (fun y => a₀ y • f₀ y) x p :=
  (ha.prodMk hf).map (contDiff_fst.smul contDiff_snd)

lemma of_tends (hx : Near (𝓝 p) x) (hf : TendsCAt k uf @f f₀ p)
    (hcd : Ev (ContDiffAt ℝ k f x)) : JetClose k f f₀ x p where
  cd := hcd
  jet _ hn := (hf.of_le (cast_enat_le.mpr hn)).nearJet hx

end JetClose

/-- Jet convergence on a monad with actual regularity. -/
def JetTracks (k : ℕ∞) (f : Hy (E → F)) (f₀ : E → F) (p : E) : Prop :=
  ∀ x : Hy E, Near (𝓝 p) x → JetClose k f f₀ x p

namespace JetTracks

lemma of_le (h : JetTracks k f f₀ p) (hm : m ≤ k) : JetTracks m f f₀ p :=
  fun x hx => (h x hx).of_le hm

lemma self (h : JetTracks k f f₀ p) : JetClose k f f₀ p p :=
  h _ (.const _)

lemma cd (h : JetTracks k f f₀ p) :
    Throughout p (fun x => ContDiffAt ℝ k f x) :=
  fun x hx => (h x hx).cd

lemma tends (h : JetTracks k f f₀ p) : TendsCAt k uf @f f₀ p :=
  .of_near_jet h.self.ref_cd fun x hx =>
    ⟨(h x hx).cd, fun n hn => ((h x hx).jet n (cast_enat_le.mp hn)).iter n le_rfl⟩

lemma of_tends (h : TendsCAt k uf @f f₀ p)
    (hc : Throughout p (fun x => ContDiffAt ℝ k f x)) :
    JetTracks k f f₀ p :=
  fun x hx => .of_tends hx h (hc x hx)

lemma fixed (h : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ k f₀ q) :
    JetTracks k f₀ f₀ p :=
  fun _ hx => .fixed h hx

end JetTracks

/-! ### Negligibility -/

variable {b : Budget}

lemma limited_of_near {x : Hy ℝ} {c : ℝ} (hx : Near (𝓝 c) x) : x ≲ 1 := by
  obtain ⟨C,_,h⟩ := hx.bounded
  exact bound_one_iff.mpr ⟨C, h.mono fun hx => hx.le⟩

lemma JetClose.jnorm_limited (h : JetClose k f f₀ x p) (n : ℕ) (hn : n ≤ k) :
    jnorm n f x ≲ 1 :=
  limited_of_near (h.jet n hn).jnorm

lemma JetClose.jetAt (h : JetClose k f f₀ x p) (n : ℕ) (hn : n ≤ k) (b : Budget) :
    JetAt b n 1 f x :=
  ⟨(h.jet n hn).cd, b.of_bound (h.jnorm_limited n hn)⟩

lemma JetClose.allJetAt (h : JetClose ⊤ f f₀ x p) (b : Budget) :
    AllJetAt b 1 f x :=
  fun n => h.jetAt n le_top b

/-- Negligible relative to a loss budget. -/
def Negligible (b : Budget) (x : Hy ℝ) : Prop := x ≺[b] 1

namespace Negligible
variable {x y : Hy ℝ}

lemma strictBound (hx : Negligible b x) : x ≺[b] 1 := hx
lemma strict (hx : Negligible b x) : x ≺ 1 := hx.strictBound.strict
lemma near (hx : Negligible b x) : Near (𝓝 0) x := near_zero_iff.mpr hx.strict

lemma mono {c : Budget} (hx : Negligible b x) (hle : c ≤ b) : Negligible c x :=
  fun h => hx (h.mono hle)

lemma small (hx : Negligible b x) (hy : 1 ≲[b] y) : x ≺ y :=
  fun h => hx (hy.trans (b.of_bound h))

lemma zero : Negligible b 0 := by
  intro h
  have : Ev ((0 : ℝ) ≠ 0) := h.nz (.of_forall one_ne_zero)
  exact ev_const.mp this rfl

lemma of_bound (hx : Negligible b x) (h : y ≲[b] x) : Negligible b y :=
  fun hy => hx (hy.trans h)

lemma of_limited (hx : Negligible b x) (h : y ≲ x) : Negligible b y :=
  hx.of_bound (b.of_bound h)

lemma of_le (hx : Negligible b x) (hy : Ev (0 ≤ y)) (h : Ev (y ≤ x)) :
    Negligible b y :=
  hx.of_bound (.of_le hy h)

lemma add (hx : Negligible b x) (hy : Negligible b y) : Negligible b (x+y) :=
  (b.total x y).elim
    (fun h => hy.of_bound (h.add .rfl))
    (fun h => hx.of_bound (.add .rfl h))

lemma of_ev_eq (hx : Negligible b x) (h : Ev (y = x)) : Negligible b y :=
  hx.of_bound (.of_ev_eq h)

end Negligible

/-- Smooth with negligible jets. -/
structure TinyJet (b : Budget) (f : Hy (E → F)) (x : Hy E) : Prop where
  cd : Ev (ContDiffAt ℝ ∞ f x)
  tiny (n : ℕ) : Negligible b (jnorm n f x)

namespace TinyJet

lemma val (h : TinyJet b f x) : Negligible b ‖f x‖ :=
  (h.tiny 0).of_ev_eq (.of_forall jnorm_zero.symm)

lemma congr {g : Hy (E → F)} (h : TinyJet b f x) (he : Ev (f =ᶠ[𝓝 x] g)) :
    TinyJet b g x where
  cd := filter_all _ => (¡h.cd).congr_of_eventuallyEq (¡he).symm
  tiny n := (h.tiny n).of_ev_eq (he.mono fun he => jnorm_congr he.symm)

lemma close (h : TinyJet b f x) (hx : Near (𝓝 p) x) :
    JetClose ⊤ f (fun _ => 0) x p where
  cd := h.cd
  jet n hn := .of_jnorm hx (h.cd.mono fun h => h.of_le (cast_enat_le.mpr hn)) (h.tiny n).near

lemma jet (h : TinyJet b f x) (n : ℕ) : JetAt b n (jnorm n f x) f x :=
  ⟨h.cd.mono fun h => h.of_le (cast_enat_le.mpr le_top), .rfl⟩

lemma base (h : TinyJet b f x) {a : Hy ℝ} (ha : 1 ≲[b] a) :
    AllJetAt .base a f x :=
  fun n => ⟨(h.jet n).cd, Budget.base.of_bound ((h.tiny n).small ha).bound⟩

lemma zero : TinyJet b (fun _ => (0 : F)) x where
  cd := .of_forall contDiffAt_const
  tiny _ := Negligible.zero.of_bound JetAt.zero.bound

end TinyJet

/-- Smooth with jets bounded given the loss budget. -/
structure ModerateJet (b : Budget) (f : Hy (E → F)) (x : Hy E) : Prop where
  cd : Ev (ContDiffAt ℝ ∞ f x)
  jet : AllJetAt b 1 f x

lemma JetClose.moderate (h : JetClose ⊤ f f₀ x p) (b : Budget) : ModerateJet b f x :=
  ⟨h.cd, h.allJetAt b⟩

namespace ModerateJet

lemma val (h : ModerateJet b f x) : ‖f x‖ ≲[b] 1 := h.jet.val

lemma const {c : Hy F} (hc : ‖c‖ ≲[b] 1) : ModerateJet b (fun _ => c) x :=
  ⟨.of_forall contDiffAt_const,.const hc⟩

lemma congr {g : Hy (E → F)} (h : ModerateJet b f x) (he : Ev (f =ᶠ[𝓝 x] g)) :
    ModerateJet b g x where
  cd := filter_all _ => (¡h.cd).congr_of_eventuallyEq (¡he).symm
  jet := h.jet.congr (he.mono fun h => h.symm)

@[elab_without_expected_type]
lemma andThen {g : Hy (F → G)} (hf : ModerateJet b f x) (hg : ModerateJet b g (f x)) :
    ModerateJet b (fun y => g (f y)) x where
  cd := filter_all _ => (¡hg.cd).comp x ¡hf.cd
  jet := hf.jet.comp_left hg.jet

lemma smul {a : Hy (E → ℝ)} (ha : ModerateJet b a x) (hf : ModerateJet b f x) :
    ModerateJet b (fun y => a y • f y) x where
  cd := filter_all _ => (¡ha.cd).smul ¡hf.cd
  jet := (ha.jet.smul hf.jet).mono (.of_ev_eq (.of_forall (one_mul _)))

lemma sub {g : Hy (E → F)} (hf : ModerateJet b f x) (hg : ModerateJet b g x) :
    ModerateJet b (fun y => f y - g y) x where
  cd := filter_all _ => (¡hf.cd).sub ¡hg.cd
  jet := hf.jet.sub hg.jet

end ModerateJet

namespace TinyJet

@[elab_without_expected_type]
lemma comp {g : Hy (F → G)} (hg : TinyJet b g (f x)) (hf : ModerateJet b f x) :
    TinyJet b (fun y => g (f y)) x where
  cd := filter_all _ => (¡hg.cd).comp x ¡hf.cd
  tiny n := (hg.tiny n).of_bound ((hf.jet n).comp_left (hg.jet n) (.const n)).bound

lemma smul {a : Hy (E → ℝ)} (hf : TinyJet b f x) (ha : ModerateJet b a x) :
    TinyJet b (fun y => a y • f y) x where
  cd := filter_all _ => (¡ha.cd).smul ¡hf.cd
  tiny n :=
    (hf.tiny n).of_bound (((ha.jet n).smul (hf.jet n) (.const n)).bound.trans
      (.of_ev_eq (.of_forall (one_mul _))))

end TinyJet

/-! ### Transfer from thin-near points -/

omit [NormedSpace ℝ E] in
lemma dist_negligible_near {y : Hy E} (hx : Near (𝓝 p) x)
    (h : Negligible b (dist x y)) : Near (𝓝 p) y :=
  hx.trans_dist h.near

/-- Both point- and jet-level mean value estimates in the form used below. -/
lemma dist_iter_le_of_jnorm {f : E → F} {x y : E} {C : ℝ} {s : Set E} (hs : Convex ℝ s)
    (hf : ∀ z ∈ s, ContDiffAt ℝ ((n+1 : ℕ) : ℕ∞ω) f z ∧ jnorm (n+1) f z ≤ C)
    (hx : x ∈ s) (hy : y ∈ s) {i : ℕ} (hi : i ≤ n) :
    dist (iteratedFDeriv ℝ i f x) (iteratedFDeriv ℝ i f y) ≤ C * dist x y := by
  rw [dist_eq_norm_sub, dist_eq_norm_sub]
  refine hs.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z hz =>
    (hf z hz).1.differentiableAt_iteratedFDeriv (Nat.cast_lt.mpr (Nat.lt_succ_of_le hi))) ?_ hy hx
  intro z hz
  rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
  exact (iteratedFDeriv_le_jnorm (Nat.succ_le_succ hi)).trans (hf z hz).2

lemma JetTracks.mvt (h : JetTracks k f f₀ p) (n : ℕ) (hn : (n+1 : ℕ) ≤ k)
    {y : Hy E} (hx : Near (𝓝 p) x) (hy : Near (𝓝 p) y) :
    ∃ C : ℝ, Ev (∀ i ≤ n,
      dist (iteratedFDeriv ℝ i f x) (iteratedFDeriv ℝ i f y) ≤ C * dist x y) := by
  let C := jnorm (n+1) f₀ p + 1
  have hj : Throughout p (fun z =>
      ContDiffAt ℝ ((n+1 : ℕ) : ℕ∞ω) f z ∧ jnorm (n+1) f z ≤ C) := by
    intro z hz
    have h := (h z hz).jet _ hn
    exact h.cd.and (h.jnorm.ev (ge_mem_nhds (lt_add_one _)))
  obtain ⟨s,hs,e⟩ := hj.room
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hs
  have hb := Metric.ball_mem_nhds p hr
  use C
  filter_upwards [e, hx.mem hb, hy.mem hb] with _ hf hx hy
  exact fun _ hi => dist_iter_le_of_jnorm (convex_ball p r) (fun z hz => hf z (hr' hz)) hx hy hi

lemma JetTracks.lip (h : JetTracks k f f₀ p) (hk : 1 ≤ k)
    {y : Hy E} (hx : Near (𝓝 p) x) (hy : Near (𝓝 p) y) :
    dist (f x) (f y) ≲ dist x y := by
  obtain ⟨C,hC⟩ := h.mvt 0 hk hx hy
  refine .of_at C ?_
  filter_upwards [hC] with _ hC
  rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.dist_map]
    using hC 0 le_rfl

/-- If there's a negligible move to a point of jet negligibility,
the jet here is also negligible. In particular applies if there's
actual germ vanishing after the move. -/
lemma JetTracks.tiny (h : JetTracks ⊤ f f₀ p) (hx : Near (𝓝 p) x)
    {y : Hy E} (hd : Negligible b (dist x y)) (hy : TinyJet b f y) :
    TinyJet b f x where
  cd := (h x hx).cd
  tiny n := by
    obtain ⟨C,hC⟩ := h.mvt n le_top hx (dist_negligible_near hx hd)
    have e : Negligible b (C * dist x y) := hd.of_limited (.const_mul _ .rfl)
    refine ((hy.tiny n).add e).of_le (.of_forall (jnorm_nonneg ..)) ?_
    filter_upwards [hC] with _ hC
    refine jnorm_le_iff.mpr fun i hi => ?_
    have hC := hC i hi
    rw [dist_eq_norm_sub] at hC
    exact le_trans (norm_le_insert' _ _) (add_le_add (iteratedFDeriv_le_jnorm hi) hC)

/-! ### Gate rates -/

/-- Positive infinitesimal scale, typically used in a cutoff. -/
structure Rate (a : Hy ℝ) : Prop where
  pos : Ev (0 < a)
  tiny : a ≺ 1

/-- Losses polynomial in the inverse scale are allowed. -/
def losses (a : Hy ℝ) := Budget.poly 0 a⁻¹

section
variable {a t u : Hy ℝ}

namespace Rate
variable (ha : Rate a)
include ha

lemma near : Near (𝓝 0) a :=
  near_zero_iff.mpr ha.tiny

lemma lt_one : Ev (a < 1) :=
  ha.near.ev_lt (.const _) one_pos

lemma pow_pos (n : ℕ) : Ev (0 < a^n) :=
  ha.pos.mono fun ha => _root_.pow_pos ha n

lemma huge : Huge 0 a⁻¹ := by
  intro x hx
  obtain ⟨c,hc⟩ := std_zero_iff.mp hx
  have e : Near (𝓝 0) (c * a) := by simpa only [mul_zero] using (Near.const c).mul ha.near
  filter_upwards [ha.pos,hc,e.ev_lt (.const _) one_pos] with _ ha he h
  rwa [he, ← one_div, lt_div_iff₀ ha]

lemma inv_bound : a⁻¹ ≲[losses a] 1 :=
  ha.huge.same_poly.1

lemma one_bound : 1 ≲[losses a] a := by
  refine Budget.Bound.trans (.of_ev_eq ?_) (ha.inv_bound.mul_left .rfl)
  exact ha.pos.mono fun ha => (inv_mul_cancel₀ ha.ne').symm

lemma pow_bound (n : ℕ) : 1 ≲[losses a] a^n := by
  simpa only [one_pow] using ha.one_bound.pow n

lemma pow_small (h : Negligible (losses a) u) (n : ℕ) : u ≺ a^n :=
  h.small (ha.pow_bound n)

lemma pow_lt (h : Negligible (losses a) u) (n : ℕ) : Ev (|u| < a^n) := by
  filter_upwards [(ha.pow_small h n).lt,ha.pow_pos n] with _ h hp
  rwa [abs_of_pos hp] at h

lemma negligible_of_pow (h : ∀ n : ℕ, Ev (|u| < a^n)) : Negligible (losses a) u := by
  apply ha.huge.strict_poly_iff.mpr
  intro d hd
  obtain ⟨c,hc⟩ := std_zero_iff.mp hd
  obtain ⟨n,hn⟩ := exists_nat_gt c
  filter_upwards [ha.pos,ha.lt_one,hc,h n] with _ hp hs he hlt
  rw [he, abs_one]
  refine lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
      ((one_lt_inv₀ hp).mpr hs).le hn.le) (abs_nonneg _)) ?_
  rwa [Real.rpow_natCast, inv_pow, inv_mul_lt_iff₀ (_root_.pow_pos hp _), mul_one]

lemma losses_mono (ht : Rate t) (h : Ev (t ≤ a)) : losses a ≤ losses t := by
  apply (ha.huge.poly_le_iff (Budget.poly_powers 0 _)).mpr
  refine Budget.Bound.trans (.of_le (ha.pos.mono fun hp => (inv_pos.mpr hp).le) ?_)
    ht.inv_bound
  exact filter_all _ => inv_anti₀ ¡ht.pos ¡h

lemma losses_le (ht : Rate t) (h : Negligible (losses a) t) : losses a ≤ losses t := by
  apply ha.losses_mono ht
  filter_upwards [ha.pow_lt h 1] with _ h
  simpa only [pow_one] using (le_abs_self _).trans h.le

/-- Diagonalize out to a gate rate negligible relative to every power.
We may impose countably many internal restrictions if we can accommodate
them using arbitrary but fixed powers. -/
lemma thinner (P : Hy (ℕ → ℝ → Prop)) (h : ∀ m n : ℕ, Ev (P n (a^(m+1)))) :
    ∃ t : Hy ℝ, Rate t ∧ Negligible (losses a) t ∧ ∀ n : ℕ, Ev (P n t) := by
  obtain ⟨t,ht⟩ := sat (fun n t => 0 < t ∧ |t| < a^n ∧ P n t) fun m => by
    have e : Ev (∀ n ≤ m, P n (a^(m+1))) := (finite_Iic m).eventually_all.mpr fun n _ => h m n
    filter_upwards [ha.pos,ha.lt_one,e] with _ hp hs hm
    refine ⟨a^(m+1), fun n hn => ⟨_root_.pow_pos hp _, ?_, hm n hn⟩⟩
    rw [abs_of_pos (_root_.pow_pos hp _)]
    exact pow_lt_pow_right_of_lt_one₀ hp hs (Nat.lt_succ_of_le hn)
  have hneg := ha.negligible_of_pow fun n => (ht n).right.left
  exact ⟨t, ⟨(ht 0).left,hneg.strict⟩, hneg, fun n => (ht n).right.right⟩

lemma between (hu : Negligible (losses a) u) :
    ∃ t : Hy ℝ, Rate t ∧ Negligible (losses a) t ∧ Negligible (losses t) u := by
  obtain ⟨t,ht,hneg,h⟩ := ha.thinner (fun n t => |u| < t^n) fun m n => by
    simpa only [← pow_mul] using ha.pow_lt hu ((m+1)*n)
  exact ⟨t,ht,hneg,ht.negligible_of_pow h⟩

end Rate

lemma Negligible.large_inv (h : Negligible b u) (hu : Ev (u ≠ 0)) :
    1 ≺[b] u⁻¹ :=
  fun hb => h (Budget.Bound.trans
    (.of_ev_eq (hu.mono fun hu => (inv_mul_cancel₀ hu).symm)) (hb.mul_left .rfl))

end

/-- The cutoff used on the conformal factor or its trial value. The gate
is open (=1) for arguments at least twice the rate, closed for arguments
at most the rate. -/
def gate (a t : ℝ) : ℝ :=
  Real.smoothTransition (a⁻¹ * t - 1)

lemma gate_zero {a t : ℝ} (ha : 0 < a) (ht : t ≤ a) : gate a t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  rwa [sub_nonpos, inv_mul_le_iff₀ ha, mul_one]

lemma gate_one {a t : ℝ} (ha : 0 < a) (ht : 2*a ≤ t) : gate a t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rwa [le_sub_iff_add_le, le_inv_mul_iff₀ ha, one_add_one_eq_two, mul_comm]

lemma gate_cd (a : ℝ) : ContDiff ℝ ∞ (gate a) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma ModerateJet.fixed (c : F) : ModerateJet b (fun _ => c) x :=
  .const (.const _)

lemma ModerateJet.real_const {c : Hy ℝ} (hc : c ≲[b] 1) :
    ModerateJet b (fun _ => c) x :=
  .const hc.abs

lemma moderateTransition (b : Budget) (y : Hy ℝ) :
    ModerateJet b Real.smoothTransition y := by
  by_cases h : Ev (y < 0)
  · refine (ModerateJet.fixed 0).congr ?_
    exact filter_all _ => (gt_mem_nhds ¡h).mono fun _ h => (Real.smoothTransition.zero_of_nonpos h.le).symm
  by_cases k : Ev (1 < y)
  · refine (ModerateJet.fixed 1).congr ?_
    exact filter_all _ => (lt_mem_nhds ¡k).mono fun _ k => (Real.smoothTransition.one_of_one_le k.le).symm
  have e : Ev (y ∈ Icc 0 1) :=
    filter_all _ => ⟨le_of_not_gt ¡(ev_not.mpr h), le_of_not_gt ¡(ev_not.mpr k)⟩
  obtain ⟨p,-,hp⟩ := isCompact_Icc.exists_near e
  exact (JetClose.smooth Real.smoothTransition.contDiff hp).moderate _

lemma Rate.gate_moderate {a : Hy ℝ} (ha : Rate a) {f : Hy (E → ℝ)}
    (hf : ModerateJet (losses a) f x) :
    ModerateJet (losses a) (fun y => gate a (f y)) x :=
  (((ModerateJet.real_const ha.inv_bound).smul hf).sub (.fixed 1)).andThen
    (moderateTransition _ _)

end Calculus

/-! ## Formulation of the gated evolution result -/

set_option genSizeOf false
set_option genInjectivity false

open CEFE Sweep

/-- CEFE fields. -/
abbrev Fields := V 4 → Raw

def lor (u : Fields) : Lor (flat 4) := Lor.ofSlice (cap u).g

/-- Exact CEFE equations in a neighborhood. -/
def ExactNear (u : Fields) (κ : ℝ) (p : V 4) : Prop :=
  ∀ᶠ q in 𝓝 p, Exact u κ q 0

/-- The defect relative to zero cosmological constant. -/
def flaw (u : Fields) (p : V 4) :=
  ‖unsplitAt u p 0‖ + |(u p).I.dot (u p).I|

/-- The bottom map. -/
def base : V 3 → V 4 := tx 0

/-- Regularity bill. -/
def cost (k : ℕ∞) := 10 * k + 1010

/-- Data of the gated evolution problem. -/
structure Setup where
  /-- Target order -/
  k : ℕ∞
  /-- Compactum -/
  K : Set (V 4)
  /-- Distinguished part of the bottom -/
  patch : Set (V 3)
  /-- Reference fields -/
  ref : Fields
  /-- Actual spatial seed -/
  seed : Hy (V 3 → RawSp)
  /-- Spacetime patch -/
  outer : Hy Fields
  /-- Gate rate -/
  β : Hy ℝ
  /-- Target cosmological parameter -/
  κ : Hy ℝ

namespace Setup
variable (s : Setup)

def feet := base ⁻¹' s.K
def rim := base '' s.patch

/-- Conditions on the outer patch (at a point).

It's exact above the gate threshold.
We allow a transition to a region with zero cosmological constant;
so long as we can move a negligible distance (on gate scale)
to find a neighborhood where one or the other equation is exact. -/
structure Outer (p : V 4) : Prop where
  tracks : JetTracks ⊤ s.outer s.ref p
  high : Throughout p (fun y =>
    s.β ≤ (cap s.outer).Ω y → ExactNear s.outer s.κ y)
  dense (y : Hy (V 4)) (hy : Near (𝓝 p) y) :
    ∃ z : Hy (V 4), Negligible (losses s.β) (dist y z) ∧
      Ev (ExactNear s.outer s.κ z ∨ ExactNear s.outer 0 z)

/-- The hypotheses of the gated evolution problem. -/
structure Valid : Prop where
  low : 4 ≤ s.k
  rate : Rate s.β
  tiny : Negligible (losses s.β) s.κ
  drained : Drained .space (lor s.ref) s.K
  reference : ∀ᶠ p in 𝓝ˢ s.K, ContDiffAt ℝ (cost s.k) s.ref p ∧
    TimeFrame (s.ref p).cof ∧ Exact s.ref 0 p 0
  compact_patch : IsCompact s.patch
  sub : s.patch ⊆ s.feet
  outer : ∀ᶠ p in 𝓝ˢ s.rim, s.Outer p
  seed : ∀ᶠ x in 𝓝ˢ s.feet, JetTracks (cost s.k) s.seed (cutSp s.ref 0) x
  patch_match : ∀ x ∈ s.patch, Throughout x (fun y => cutSp s.outer 0 y = s.seed y)
  exact_sp : ∀ x ∈ s.feet \ s.patch, Throughout x (fun y => ExactSp s.seed s.κ y 0)

def Threaded : Prop :=
  ∀ p ∈ s.K, Thread (s.ref p).cof 0

end Setup

/-- Exact recovery, conditional on retention. -/
def Retains (u : Fields) (κ β : ℝ) (O : Set (V 4)) : Prop :=
  ∀ L ⊆ O, Drained .space (lor u) L → (∀ p ∈ L, 4*β ≤ (cap u).Ω p) →
    ∀ p ∈ L, ExactNear u κ p

/-- Match of the solution with the prescribed patch. Always on g, Ω;
and on null-tractor exact patches we ask for a complete match too. -/
structure Match (u outer : Fields) (p : V 4) : Prop where
  g : (cap u).g p = (cap outer).g p
  Ω : (cap u).Ω p = (cap outer).Ω p
  full : Exact outer 0 p 0 → u p = outer p

structure Setup.Solution (s : Setup) (u : Hy Fields) : Prop where
  tracks : ∀ᶠ p in 𝓝ˢ s.K, JetTracks s.k u s.ref p
  flaw : ∀ p ∈ s.K, ∀ y : Hy (V 4), Near (𝓝 p) y → flaw u y ≲ s.β
  seed : ∀ x ∈ s.feet, Throughout x (fun y => cutSp u 0 y = s.seed y)
  outer : ∀ p ∈ s.rim, Throughout p (Match u s.outer)
  retains : ∃ O ∈ 𝓝ˢ s.K, Ev (Retains u s.κ s.β O)

class ThreadedAPI : Prop where
  solve {s : Setup} (h : s.Valid) (vert : s.Threaded) :
    ∃ u : Hy Fields, s.Solution u

class GatedAPI : Prop where
  solve {s : Setup} (h : s.Valid) :
    ∃ u : Hy Fields, s.Solution u

/-! ### Elementary tools and consequences -/

lemma smooth_base : ContDiff ℝ ∞ base := contDiff_const.tx contDiff_id
lemma continuous_base : Continuous base := smooth_base.continuous
lemma closed_base : Topology.IsClosedEmbedding base :=
  Isometry.isClosedEmbedding (isometry_iff_dist_eq.mpr fun x y => by
    rw [base, dist_tx, dist_self, max_eq_right dist_nonneg])

@[simp] lemma sp_base (x : V 3) : sp (base x) = x := sp_tx ..
@[simp] lemma base_zero (x : V 3) : base x 0 = 0 := rfl

lemma near_base {x : Hy (V 3)} {a : V 3} (hx : Near (𝓝 a) x) :
    Near (𝓝 (base a)) (base x) :=
  hx.map_nhds continuous_base.continuousAt

lemma base_margin {K : Set (V 4)} {P : V 3 → Prop}
    (h : ∀ᶠ x in 𝓝ˢ (base ⁻¹' K), P x) :
    ∀ᶠ p in 𝓝ˢ K, ∀ x, base x = p → P x := by
  rw [← eventually_comap, closed_base.isClosedMap.comap_nhdsSet_eq continuous_base]
  exact h

lemma le_cost (k : ℕ∞) : k ≤ cost k :=
  (le_mul_of_one_le_left' (by decide : (1:ℕ∞) ≤ 10)).trans le_self_add

variable {s : Setup}

lemma Setup.feet_tendsto (s : Setup) : Tendsto base (𝓝ˢ s.feet) (𝓝ˢ s.K) :=
  continuous_base.tendsto_nhdsSet (fun _ hx => hx)

lemma Setup.patch_tendsto (s : Setup) : Tendsto base (𝓝ˢ s.patch) (𝓝ˢ s.rim) :=
  continuous_base.tendsto_nhdsSet (fun _ hx => ⟨_,hx,rfl⟩)

namespace Setup.Valid
variable (h : s.Valid)
include h

lemma compact : IsCompact s.K := h.drained.compact
lemma compact_feet : IsCompact s.feet := closed_base.isCompact_preimage h.compact
lemma compact_rim : IsCompact s.rim := h.compact_patch.image continuous_base
lemma rim_sub : s.rim ⊆ s.K := image_subset_iff.mpr h.sub
lemma rim_le : 𝓝ˢ s.rim ≤ 𝓝ˢ s.K := nhdsSet_mono h.rim_sub

end Setup.Valid

variable {k : ℕ∞} {u : Hy Fields} {u₀ : Fields} {x : Hy (V 4)} {p : V 4}

namespace JetClose
variable (h : JetClose k u u₀ x p)
include h

lemma metric : JetClose k (cap u).g (cap u₀).g x p :=
  h.map (g := Raw.metric) (contDiff_iff_contDiffAt.mpr fun _ => cd_rawmetric contDiffAt_id)

lemma Ω : JetClose k (cap u).Ω (cap u₀).Ω x p :=
  h.map (g := fun a => a.I.Ω) (contDiff_iff_contDiffAt.mpr fun _ => cd_rawIΩ contDiffAt_id)

lemma cof : JetClose k (fun y => (u y).cof) (fun y => (u₀ y).cof) x p :=
  h.map (g := Raw.cof) (contDiff_iff_contDiffAt.mpr fun _ => cd_rawcof contDiffAt_id)

lemma time (ht : TimeFrame (u₀ p).cof) : Ev (TimeFrame (u x).cof) :=
  h.cof.near.ev ht.eventually

end JetClose

lemma flaw_margin (h : s.Solution u) :
    ∀ᶠ p in 𝓝ˢ s.K, ∀ y : Hy (V 4), Near (𝓝 p) y → flaw u y ≲ s.β := by
  refine eventually_nhdsSet_iff_forall.mpr fun p hp => ?_
  obtain ⟨C,_,A,hA,e⟩ := uniformizeBound_near (l := 𝓝 p)
    (fun _ => True) (flaw u) (fun _ => s.β) fun y hy _ => h.flaw p hp y hy
  exact (eventually_eventually_nhds.mpr hA).mono fun q hq y hy =>
    .of_at C (filter_all _ => (¡e) y ¡(hy.mem hq) trivial)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Evolve
