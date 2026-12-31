module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Ray.Beacon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.SteadyAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraMove
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIOptics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Stability in thin sleeves

Clock change, width selection and stability around a
**fixed** smooth real pattern.

* `Light`: finite-order convergence + zoom estimates;
  `Shimmer`: the control near one label.
* `Sleeve`, `Width`: a good positive width; `Quiver`: stability.
* `Lens`: framing the final chart in slab time.
  Chart coordinates: slab time, longitude label, transverse
  coordinates. Sleeve labels use the u coordinate instead
  of slab time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Ray

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealLinear Ultra.Grow VRing

open _root_.Set _root_.Filter _root_.Matrix Hamilton
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

open Ultra Ultra.March Billing

/-!
## Stable flows with zoom control at high orders
-/

section

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {T : Hy ℝ} {f : Hy (E → F)} {f₀ : E → F} {x : E} {p y : Hy E}
    {g : Hy (F → G)} {g₀ : F → G}

/-- Full control for flow and coordinate changes. -/
structure Light (T : Hy ℝ) (f : Hy (E → F)) (f₀ : E → F) (x : E) : Prop where
  low : TendsCAt 60 uf @f f₀ x
  zoom {p : Hy E} (hp : p ≈≫ x) (n : ℕ) : ZoomAt .base n T f p

lemma nat_real {j : Hy ℕ} {n : ℕ} (h : Ev (j ≤ n)) : ∃ k : ℕ, Ev (j = k) := by
  obtain ⟨k,_,e⟩ := (finite_Iic n).isCompact.exists_near h
  exact ⟨k,e.ev (by simp : ∀ᶠ v in 𝓝 k, v = k)⟩

lemma steady_zoom (ht : Ev (1 ≤ T)) (h : SteadyAt 1 T f p) (n : ℕ) :
    ZoomAt .base n T f p := by
  constructor
  intro j hj
  obtain ⟨k,e⟩ := nat_real hj
  exact ((h (k-1)).of_le (e.mono fun h => by omega)).mono (.of_ev_eq (by
    filter_upwards [ht,e] with _ t r; rw [max_eq_right t,r]))

namespace Light

lemma near (h : Light T f f₀ x) (hp : p ≈≫ x) : f p ≈≫ f₀ x := h.low.near hp

lemma jet (h : Light T f f₀ x) (hp : p ≈≫ x) : NearJet 60 f f₀ p x := h.low.nearJet hp

lemma fixed (h : ContDiffAt ℝ ∞ f₀ x) : Light T f₀ f₀ x :=
  ⟨(h.of_le (by decide)).tendsCAt, fun hp n =>
    .of_near (h.of_le (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))) hp⟩

lemma id : Light T (fun z => z) (fun z => z) x := fixed contDiffAt_id

lemma const {c : Hy F} {a : F} (hc : c ≈≫ a) : Light T (fun _ => c) (fun _ => a) x :=
  ⟨tendsCAt_const hc, fun _ _ => .const (Budget.bound_base.mpr (whole hc))⟩

lemma prodMk {g : Hy (E → G)} {g₀ : E → G} (h : Light T f f₀ x) (k : Light T g g₀ x) :
    Light T (fun y => (f y,g y)) (fun y => (f₀ y,g₀ y)) x :=
  ⟨h.low.prodMk k.low, fun e n => (h.zoom e n).prodMk (k.zoom e n)⟩

lemma andThen (h : Light T f f₀ x) (k : Light T g g₀ (f₀ x)) :
    Light T (fun z => g (f z)) (fun z => g₀ (f₀ z)) x :=
  ⟨h.low.andThen k.low, fun e n =>
    (h.zoom e n).comp_left (k.zoom (h.near e) n) (.const _)⟩

lemma post (h : Light T f f₀ x) (k : ContDiffAt ℝ ∞ g₀ (f₀ x)) :
    Light T (fun z => g₀ (f z)) (fun z => g₀ (f₀ z)) x :=
  h.andThen (fixed k)

end Light

omit [NormedSpace ℝ E] in
lemma halo_up (P : Hy (E → Prop)) (h : ∀ p : Hy E, p ≈≫ x → Ev (P p))
    (hp : p ≈≫ x) : Ev (∀ᶠ z in 𝓝 p, P z) := by
  obtain ⟨s,hs,u⟩ := exists_set_of_near P h
  exact (u.and (hp.ev (eventually_eventually_nhds.mpr hs))).mono fun e =>
    e.2.mono fun _ hz => e.1 _ hz

namespace Light

lemma congr {f' : Hy (E → F)} {f₁ : E → F}
    (h : Light T f f₀ x) (d : ∀ p : Hy E, p ≈≫ x → Ev (f p = f' p))
    (d₀ : f₀ =ᶠ[𝓝 x] f₁) : Light T f' f₁ x where
  low := h.low.congr ((eventually_prod_near (fun z => f z = f' z)).mpr d) d₀
  zoom hp n := (h.zoom hp n).congr
    (halo_up (fun z => f' z = f z) (fun p hp => (d p hp).mono fun e => e.symm) hp)

lemma derivative (h : Light T f f₀ x) (hp : p ≈≫ x) :
    fderiv ℝ f p ≈≫ fderiv ℝ f₀ x :=
  (h.jet hp).near_fderiv (by decide)

lemma sec (h : Light T f f₀ x) (hp : p ≈≫ x) (hy : y ≈≫ x) :
    ‖f y - f p - fderiv ℝ f₀ x (y-p)‖ ≺₀ ‖y-p‖ :=
  secant fun _ s =>
    ⟨(h.jet (seg_slides hp hy s)).cd.mono (fun c => c.differentiableAt (by decide)),
     slides_iff.mp (h.derivative (seg_slides hp hy s))⟩

lemma lip (h : Light T f f₀ x) (hy : y ≈≫ x) (hp : p ≈≫ x) :
    ‖f y - f p‖ ≲ ‖y-p‖ := by
  vgrow! [h.sec hp hy]

variable [CompleteSpace E] [CompleteSpace F]

omit [CompleteSpace F] in
lemma unit (h : Light T f f₀ x) (d : (fderiv ℝ f₀ x).IsInvertible) (hp : p ≈≫ x) :
    UnitOn .base (fderiv ℝ f p) :=
  UnitOn.perturb (L:=fderiv ℝ f₀ x) ⟨.of_forall d,.const _⟩
    (by ugrow [slides_iff.mp (h.derivative hp)])

structure Return (T : Hy ℝ) (f : Hy (E → F)) (f₀ : E → F) (x : E)
    (g : Hy (F → E)) (g₀ : F → E) : Prop where
  light : Light T g g₀ (f₀ x)
  eq : g₀ (f₀ x) = x
  left {p : Hy E} : p ≈≫ x → Ev (g (f p) = p)
  right {q : Hy F} : q ≈≫ f₀ x → Ev (f (g q) = q)

lemma inverse (h : Light T f f₀ x) (d : (fderiv ℝ f₀ x).IsInvertible) :
    ∃ g g₀, Return T f f₀ x g g₀ ∧
      (∀ᶠ y in 𝓝 x, g₀ (f₀ y) = y) ∧ (∀ᶠ y in 𝓝 (f₀ x), f₀ (g₀ y) = y) := by
  obtain ⟨w,g₀,c,wl,l,wr,r⟩ := h.low.exists_inverse (by decide) d
  let g : Hy (F → E) := w inferInstance
  refine ⟨g,g₀,⟨⟨c,?_⟩,l.self_of_nhds,fun e => e.index_pair.ev wl,fun e => e.index_pair.ev wr⟩,l,r⟩
  intro q hq n
  have hp : g q ≈≫ x := by rw [← l.self_of_nhds]; exact c.near hq
  have i := (id (T:=T)).zoom (hq.prodMk hp) (n+1)
  have m := (i.snd.comp_left (h.zoom hp (n+1)) (.const _)).sub i.fst
  have v : ZoomAt .base (n+1) T (fun z => g z - g q) q := by
    refine m.implicit_hyper (.of_forall (Nat.succ_pos _)) ((h.unit d hp).congr ?_)
      ((c.ev_contDiffAt hq (by decide)).mono fun c => c.continuousAt)
      (halo_up (fun z => f (g z) - z = 0) (fun _ hz =>
        (hz.index_pair.ev wr).mono fun e => sub_eq_zero.mpr e) hq) (.const _)
    filter_upwards [(h.jet hp).cd] with _ e
    have z := (((e.differentiableAt (by decide)).hasFDerivAt.comp (f:=Prod.snd) (q,g q)
      hasFDerivAt_snd).sub hasFDerivAt_fst).fderiv
    change _ = (fderiv ℝ (f ∘ Prod.snd - Prod.fst) (q,g q)).comp _
    rw [z]
    ext; simp
  have k : ZoomAt .base (n+1) T (fun _ => g q) q :=
    .const (Budget.bound_base.mpr (whole hp))
  simpa using ((v.add k).of_le (.of_forall (Nat.le_succ n)))

omit [CompleteSpace E] [CompleteSpace F] in
lemma Return.near {g : Hy (F → E)} {g₀ : F → E} (r : Return T f f₀ x g g₀)
    {q : Hy F} (hq : q ≈≫ f₀ x) : g q ≈≫ x :=
  r.eq ▸ r.light.near hq -- avoid rewriting the center in hq

lemma by_left (h : Light T f f₀ x) (d : (fderiv ℝ f₀ x).IsInvertible)
    {g : Hy (F → E)} {g₀ : F → E}
    (hl : ∀ p : Hy E, p ≈≫ x → Ev (g (f p) = p))
    (hl₀ : ∀ᶠ z in 𝓝 x, g₀ (f₀ z) = z) :
    Light T g g₀ (f₀ x) := by
  obtain ⟨_,u,r,_,right⟩ := h.inverse d
  refine r.light.congr (fun q hq => ?_) ?_
  · filter_upwards [r.right hq,hl _ (r.near hq)] with _ e l
    rwa [e,eq_comm] at l
  · have tu := r.light.low.contDiffAt.continuousAt.tendsto
    rw [r.eq] at tu
    filter_upwards [right,tu.eventually hl₀] with _ e l
    rwa [e,eq_comm] at l

lemma inj (h : Light T f f₀ x) (d : (fderiv ℝ f₀ x).IsInvertible)
    (hp : p ≈≫ x) (hy : y ≈≫ x) (e : Ev (f p = f y)) : Ev (p = y) := by
  obtain ⟨_,_,r,_⟩ := h.inverse d
  filter_upwards [r.left hp,r.left hy,e] with _ l m e
  calc
    _ = _ := l.symm
    _ = _ := e.symm ▸ m

end Light
end

section Cargo
open Ultra.NearJet.Extensions

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {T : Hy ℝ} {f : Hy (E → F)} {f₀ : E → F} {x : E} {p : Hy E}

/-- Control as supplied on the slab, at a point near a standard one. -/
structure Load (T : Hy ℝ) (f : Hy (E → F)) (f₀ : E → F) (p : Hy E) (x : E) : Prop where
  size : Ev (1 ≤ T)
  low : NearJet 100 f f₀ p x
  steady : SteadyAt 2 T f p
  cd : Ev (ContDiffAt ℝ ∞ f p)

def Source (T : Hy ℝ) (f : Hy (E → F)) (f₀ : E → F) (x : E) :=
  ∀ p : Hy E, p ≈≫ x → Load T f f₀ p x

lemma Source.low (h : Source T f f₀ x) : TendsCAt 100 uf @f f₀ x :=
  .of_nearJet (n:=100) fun p hp => (h p hp).low

lemma Source.light (h : Source T f f₀ x) : Light T f f₀ x :=
  ⟨h.low.of_le (by decide), fun hp =>
    steady_zoom (h _ hp).size ((h _ hp).steady.of_le (by decide))⟩

namespace Load

lemma cost (h : Load T f f₀ p x) : 1 ≲ T := by ugrow [h.size]

end Load

def Warm (f : E → F) (x : E) := ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y

lemma warm (hf : ContDiff ℝ ∞ f₀) : Warm f₀ x :=
  .of_forall fun _ => hf.contDiffAt

lemma Warm.here (h : Warm f₀ x) : ContDiffAt ℝ ∞ f₀ x := Eventually.self_of_nhds h

lemma Warm.source (h : Warm f₀ x) (ht : Ev (1 ≤ T)) : Source T f₀ f₀ x :=
  fun _ hp => ⟨ht,(h.here.of_le (by decide)).nearJet hp,
    .of_all (.of_near h.here hp) (by ugrow [ht]), hp.ev h⟩

namespace Load

lemma post {g : F → G} (h : Load T f f₀ p x) (hg : Warm g (f₀ x)) :
    Load T (fun z => g (f z)) (fun z => g (f₀ z)) p x :=
  ⟨h.size,h.low.post (hg.here.of_le (by decide)), by
    have l := h.steady.of_le (show 1 ≤ 2 by decide)
    let d : Hy (E → E →L[ℝ] G) := fun z =>
      (fderiv ℝ g (f z)).comp (fderiv ℝ f z)
    have s : SteadyAt 1 T d p := by
      intro j
      have k := (steady_zoom h.size l (1+j)).comp_left
        (ZoomAt.of_jet ((AllJetAt.of_near hg.here h.low.near).fderiv _)) (.const _)
      simpa using (k.bilinear (ContinuousLinearMap.compL ℝ _ _ _)
        (steady_zoom h.size h.steady.fderiv _) (.const _)).jet' h.size (j:=1+j) (.of_forall le_rfl)
    refine s.step (whole (h.low.near.map_nhds hg.here.continuousAt)) ?_ h.cost
    filter_upwards [h.low.cd,h.low.near.ev hg] with _ c k
    filter_upwards [c.eventually (by decide),c.continuousAt.eventually
      ((k.of_le (show (1:ℕ∞ω) ≤ ∞ by decide)).eventually (by decide))] with z i j
    exact (j.differentiableAt (by decide)).hasFDerivAt.comp z
      (i.differentiableAt (by decide)).hasFDerivAt,
    (h.cd.and (h.low.near.ev hg)).mono fun h => h.2.comp _ h.1⟩

lemma pre {a : G → E} {q : Hy G} {y : G} (h : Load T f f₀ (a q) (a y))
    (hq : q ≈≫ y) (ha : Warm a y) :
    Load T (fun z => f (a z)) (fun z => f₀ (a z)) q y :=
  ⟨h.size,(ha.source h.size _ hq).low.andThen h.low,h.steady.pre (.of_near ha.here hq),
    (h.cd.and (hq.ev ha)).mono fun h => h.1.comp _ h.2⟩

lemma prodMk {g : Hy (E → G)} {g₀ : E → G} (h : Load T f f₀ p x)
    (k : Load T g g₀ p x) : Load T (fun z => (f z,g z)) (fun z => (f₀ z,g₀ z)) p x :=
  ⟨h.size,h.low.prodMk k.low,h.steady.prodMk k.steady,
    (h.cd.and k.cd).mono fun h => h.1.prodMk h.2⟩

lemma add {g : Hy (E → F)} {g₀ : E → F} (h : Load T f f₀ p x)
    (k : Load T g g₀ p x) : Load T (f+g) (f₀+g₀) p x :=
  (h.prodMk k).post (warm (contDiff_fst.add contDiff_snd))

lemma sub {g : Hy (E → F)} {g₀ : E → F} (h : Load T f f₀ p x)
    (k : Load T g g₀ p x) : Load T (f-g) (f₀-g₀) p x :=
  (h.prodMk k).post (warm (contDiff_fst.sub contDiff_snd))

end Load
end Cargo

section Transport

variable {g : Hy Form} {f : Form} {T : Hy ℝ} {a b : ℝ} {x : State} {z : Param}

lemma warm_tone {p : Mat 4 4 × V 3} (h : Allows p.1 p.2) : Warm tone p :=
  (isOpen_allows.eventually_mem h).mono fun _ hx => Allows.cd hx

lemma source_vector (s : Sound f z) (h : Source T g f (site z)) :
    Light T (vector g) (vector f) z where
  low := tends_vector s.allows (h.low.of_le (by decide))
  zoom hp := by
    have a := (h _ (hp.map_nhds (cd_site (k:=∞)).continuous.continuousAt)).pre hp
      (warm cd_site)
    have v := (a.prodMk ((warm (contDiff_snd.snd)).source a.size _ hp)).post (warm_tone s.allows)
    exact steady_zoom a.size (v.steady.fderiv.map hamGrad)

attribute [local irreducible] vector

/-- Source control along a single real flight. -/
def Wakes (T : Hy ℝ) (g : Hy Form) (f : Form) (a : ℝ) (x : State) (b : ℝ) :=
  Flight f a x b ∧ ∀ t ∈ uIcc a b, Source T g f (hit f a (t,x))

namespace Wakes

variable (h : Wakes T g f a x b)
include h

lemma first {t} (ht : t ∈ uIcc a b) : Wakes T g f a x t :=
  ⟨h.1.first ht, fun _ r => h.2 _ (uIcc_subset_uIcc_left ht r)⟩

lemma tends : TendsCAt 60 uf (fun _ => reach g a) (reach f a) (b,x) ∧
    ∀ᶠ z in uf ×ˢ 𝓝 (b,x), (dynamics (@g z.1)).Lives a z.2.2 z.2.1 :=
  h.1.tends (by decide) (by decide) fun t ht => (h.2 t ht).low.of_le (by decide)

variable {p : Hy Param} {u : Hy ℝ}

lemma along (hp : p ≈≫ (b,x)) (hu : Stop a p.1 u) :
    Ev (Sound g (reach g a (u,p.2))) ∧
      ∀ n : ℕ, ZoomAt .base n T (vector g) (reach g a (u,p.2)) := by
  obtain ⟨t,ht,v⟩ := shadowStop (Near.const a) hp.fst hu
  have n := (h.first ht).tends.1.near (v.prodMk hp.snd)
  have s := h.1.along _ ht
  have r := h.2 _ ht
  have l := r _ (n.map_nhds (cd_site (k:=∞)).continuous.continuousAt)
  exact ⟨(l.cd.and ((l.low.near.prodMk n.snd.snd).open isOpen_allows s.allows)).mono
    (fun e => ⟨e.1,e.2⟩),(source_vector s r).zoom n⟩

lemma flying (hp : p ≈≫ (b,x)) : Ev (Flight g a p.2 p.1) := by
  have e : Ev (∀ u ∈ uIcc a p.1, Sound g (reach g a (u,p.2))) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hu => (h.along hp hu).1
  exact ((hp.index_pair.ev h.tends.2).and e).mono fun l => ⟨l.1,l.2⟩

lemma leg (hp : p ≈≫ (b,x)) : Move.Leg .base
    {w | ContDiffAt ℝ 1 (vector g) w} (vector g) a p.2 p.1 :=
  .of_base (.of_forall (odeC_good _)) (hp.index_pair.ev h.tends.2)
    (scalar (hp.fst.sub (Near.const a))) fun _ hu =>
      ((h.along hp hu).2 1).jet_one (.of_forall le_rfl)

lemma light : Light T (reach g a) (reach f a) (b,x) where
  low := h.tends.1
  zoom {p} hp n := by
    have e := (h.leg hp).zoom (.of_forall (Nat.succ_pos n)) (.const _)
      (fun _ hu => (h.along hp hu).2 (n+1))
    have i : Light T (fun z : Param => (a,z.2,z.1)) _ (b,x) := .fixed (by fun_prop)
    have v : ZoomAt .base n T (fun z => (dynamics g).flow a z.2 z.1 - p.2) p :=
      (i.zoom hp n).comp_left (e.of_le (.of_forall (Nat.le_succ _))) (.const _)
    unfold reach
    refine ((Light.id (T:=T)).zoom hp n).fst.prodMk ?_
    simpa using (v.add (ZoomAt.const (c:=p.2) (Budget.bound_base.mpr (whole hp.snd))))

end Wakes
end Transport

section Shimmer

attribute [local irreducible] land Sail.run Sail.aim Sail.nav

def shift (u : ℝ) (q : V 4) : V 4 := tx u (sp q)

lemma shift_self (q : V 4) : shift (q 0) q = q := tx_sp _

lemma start_shift (S : Sail) (u : ℝ) (q : V 4) : S.start (shift u q) = S.start q := by
  rfl

lemma aim_shift (S : Sail) (u : ℝ) (q : V 4) :
    S.aim (shift u q) = hit S.g S.a (u,S.start q) := by
  unfold Sail.aim
  rfl

/-- Convergence near an optical label. -/
structure Shimmer (T : Hy ℝ) (S : Hy Sail) (S₀ : Sail) (q : V 4) : Prop where
  run : Light T S.run S₀.run q
  aim : Light T S.aim S₀.aim q
  source : Source T S.g S₀.g (S₀.aim q)
  flying {p : Hy (V 4)} : p ≈≫ q → Ev (S.Flying p)

attribute [local fun_prop] vec3_cd

lemma cd_send (a σ : ℝ) : ContDiff ℝ ∞ (fun z : ℝ × V 4 => send a σ z.1 z.2) := by
  unfold send; fun_prop

def Sail.set (S₀ : Sail) (g : Form) (c : ℝ) : Sail := { S₀ with g, c }

variable {T : Hy ℝ} {S₀ : Sail} {q : V 4}

lemma shimmer {g : Hy Form} {c : Hy ℝ} (f : S₀.Flying q) (hc : c ≈≫ S₀.c)
    (h : ∀ u ∈ uIcc S₀.a (q 0), Source T g S₀.g (S₀.aim (shift u q))) :
    Shimmer T (S₀.set g c) S₀ q := by
  have w : Wakes T g S₀.g S₀.a (S₀.start q) (q 0) :=
    ⟨f, fun _ hu => aim_shift S₀ _ _ ▸ h _ hu⟩
  have n : Light T (send S₀.a (face S₀.s) c) (send S₀.a (face S₀.s) S₀.c) q :=
    ((Light.const hc).prodMk Light.id).post (cd_send ..).contDiffAt
  have r := n.andThen w.light
  constructor
  · unfold Sail.run path; exact r.post contDiffAt_snd
  · unfold Sail.aim; exact r.post cd_site.contDiffAt
  · simpa only [shift_self] using! h _ right_mem_uIcc
  · exact fun hp => w.flying (n.near hp)

lemma Light.partialLim {f : Hy (V 4 → V 4)} {f₀ : V 4 → V 4} {p : Hy (V 4)}
    (h : Light T f f₀ q) (hp : p ≈≫ q) (i : Fin 4) :
    pd i f p ≈≫ pd i f₀ q :=
  (h.derivative hp).clm_apply (Near.const _)

lemma Light.jac {f : Hy (V 4 → V 4)} {f₀ : V 4 → V 4} {p : Hy (V 4)}
    (h : Light T f f₀ q) (hp : p ≈≫ q) :
    jacmat f p ≈≫ jacmat f₀ q :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => (h.partialLim hp j).apply i

lemma Light.det {f : Hy (V 4 → V 4)} {f₀ : V 4 → V 4} {p : Hy (V 4)}
    (h : Light T f f₀ q) (hp : p ≈≫ q) :
    (jacmat f p).det ≈≫ (jacmat f₀ q).det :=
  (h.jac hp).map_nhds continuous_id.matrix_det.continuousAt

namespace Shimmer

variable {S : Hy Sail} {p : Hy (V 4)} (h : Shimmer T S S₀ q)
include h

lemma metric (hp : p ≈≫ q) : S.g (S.aim p) ≈≫ S₀.g (S₀.aim q) :=
  h.source.low.near (h.aim.near hp)

lemma faces {R : Hy Sail} {R₀ : Sail} {q' : V 4} (j : Shimmer T R R₀ q')
    (b : Faces S₀ R₀ q q') {p' : Hy (V 4)} (hp : p ≈≫ q) (hp' : p' ≈≫ q') :
    Ev (Faces S R p p') :=
  (near_bil (h.metric hp) (h.aim.partialLim hp 0)
    (j.aim.partialLim hp' 0)).ev (eventually_ne_nhds b)

variable [SlabAPI] {D : Deck} (hD : D.Good)
include hD

lemma nav (b : Here (S₀.aim q)) : Light T (S.nav D) (S₀.nav D) q := by
  unfold Sail.nav
  exact h.aim.post (b.land_cd hD)

lemma tempo (b : Here (S₀.aim q)) (hp : p ≈≫ q) :
    Sail.tempo D (S.aim p) (pd 0 S.aim p) ≈≫ Sail.tempo D (S₀.aim q) (pd 0 S₀.aim q) :=
  (((h.aim.near hp).map_nhds
    ((b.land_cd hD).fderiv_right (by decide : 0+1 ≤ (∞:ℕ∞ω))).continuousAt).clm_apply
      (h.aim.partialLim hp 0)).apply 0

lemma bright (b : S₀.Bright D q) (hp : p ≈≫ q) : Ev (S.Bright D p) := by
  filter_upwards [h.flying hp,(h.aim.near hp).open (isOpen_room hD) b.room,
    (h.aim.det hp).ev (eventually_ne_nhds b.det),
    ((h.aim.partialLim hp 1).apply 1).ev (lt_mem_nhds b.points),
    (h.tempo hD b.room.1 hp).ev (lt_mem_nhds b.speed)] with _ f r d p t
  exact ⟨f,r,d,p,t⟩

end Shimmer
end Shimmer

section Ceiling

variable [Seeley.Theory]

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (c : Sweep.ExtCollar s) {x : E}

lemma tends_ceiling {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → E → F} {f₀ : E → F}
    (h : ∀ y ∈ c.touch x, TendsCAt ∞ l f f₀ y) :
    TendsCAt ∞ l (fun i => c.extend (f i)) (c.extend f₀) x := by
  refine .of_near (c.cd_extend le_rfl fun y hy =>
    (h y hy).contDiffAt.contDiffWithinAt) fun i hi => ?_
  exact .infty fun n => .of_nearJet fun _ hp =>
    c.nearJet_extend hp fun y hy _ hq =>
      (((h y hy).reindex hi.tendsto).of_le
        (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))).nearJet (hq.mono nhdsWithin_le_nhds)

lemma source_ceiling {T : Hy ℝ} (ht : Ev (1 ≤ T))
    {f : Hy (E → F)} {f₀ : E → F}
    (h : ∀ a ∈ c.touch x, ∀ q : Hy E, Near (𝓝[s] a) q → Load T f f₀ q a) :
    Source T (c.extend f) (c.extend f₀) x := by
  intro p hp
  refine ⟨ht,c.nearJet_extend hp (fun a ha q hq => (h a ha q hq).low),?_,?_⟩
  · refine fun j => c.jetAt_extend hp fun y hy => ?_
    obtain ⟨a,ha,r⟩ := c.near_touch hp hy
    exact (h a ha y r).steady j
  · have d : Ev (∀ y ∈ c.touch p, ContDiffAt ℝ ∞ f y) := by
      refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
      obtain ⟨a,ha,r⟩ := c.near_touch hp hy
      exact (h a ha y r).cd
    exact d.mono fun e => c.cd_extend le_rfl fun y hy => (e y hy).contDiffWithinAt

end

attribute [local irreducible] ceiling land

end Ceiling

attribute [local irreducible] ceiling land

def mixer (D : Deck) (z : V 4 × Mat 4 4) :=
  (scale D z.1 ^ 2)⁻¹ • pull z.2 (jacmat (land D) z.1)

variable {D : Deck} {q : V 4}

lemma sample_halo (r : Room D q)
    {a : V 4} (ha : a ∈ ceiling.touch (land D q))
    {p : Hy (V 4)} (hp : Near (𝓝[{x : V 4 | x 0 ≤ 0.25}] a) p) :
    Ev (p ∈ slab) := by
  obtain ⟨e,-,h⟩ := sample ha
  have t : 0 < a 0 := h.elim (fun g => g.symm ▸ r.2.1.1)
    (fun v => lt_trans (by norm_num) v.2)
  have v : R a < 0.29 := by
    rw [R,e]; exact r.2.2.trans (by norm_num)
  have n := hp.mono nhdsWithin_le_nhds
  filter_upwards [hp.mem self_mem_nhdsWithin,(n.apply 0).ev (lt_mem_nhds t),
    (n.map_nhds Deck.Slab.cR.continuousAt).ev (gt_mem_nhds v)] with _ h t v
  exact ⟨⟨t.le,h⟩,v.le⟩

variable [SlabAPI] (hD : D.Good)
include hD

lemma warm_land (h : Here q) : Warm (land D) q :=
  (isOpen_here.eventually_mem h).mono fun _ hp => Here.land_cd hp hD

lemma warm_mixer (h : Here q) {G : Mat 4 4} : Warm (mixer D) (q,G) := by
  filter_upwards [continuous_fst.continuousAt.eventually (isOpen_here.eventually_mem h)]
    with p hp
  change Here p.1 at hp
  exact ((((hp.scale_cd hD).pow 2).inv (pow_ne_zero _ (hp.scale_pos hD).ne')).comp p
    contDiffAt_fst).smul (contDiffAt_snd.pull
      (((hp.land_cd hD).jacmat (by decide)).comp p contDiffAt_fst))

lemma source_listen (h : Here q) {T : Hy ℝ} {g : Hy Form} {f : Form}
    (k : Source T g f (land D q)) :
    Source T (listen D g) (listen D f) q := by
  intro p hp
  have d := (k _ (hp.map_nhds (h.land_cd hD).continuousAt)).pre hp (warm_land hD h)
  exact (((warm contDiff_id).source d.size _ hp).prodMk d).post (warm_mixer hD h)

variable [Seeley.Theory]

lemma source_mast (r : Room D q) {T : Hy ℝ} (ht : Ev (1 ≤ T)) {g : Hy Form} {f : Form}
    (k : ∀ a ∈ slab, ∀ p : Hy (V 4), p ≈≫ a → Ev (p ∈ slab) → Load T g f p a) :
    Source T (mast D g) (mast D f) q := by
  have d (a) : Source T D.flat D.flat a := (warm hD.geometry.model.flat).source ht
  have n : Source T (ceiling.extend (g - D.flat)) (ceiling.extend (f - D.flat)) (land D q) := by
    refine source_ceiling _ ht fun a ha p hp => ?_
    have e := hp.mono nhdsWithin_le_nhds
    exact (k a (r.sample_slab ha) p e (sample_halo r ha hp)).sub (d a p e)
  exact source_listen hD r.1 (fun p hp => (d _ p hp).add (n p hp))

lemma tends_mast (r : Room D q) {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {g : ι → Form} {f : Form} (k : ∀ a ∈ slab, TendsCAt ∞ l g f a) :
    TendsCAt ∞ l (fun i => mast D (g i)) (mast D f) q := by
  have d (a) : TendsCAt ∞ l (fun _ => D.flat) D.flat a :=
    hD.geometry.model.flat.contDiffAt.tendsCAt
  have n : TendsCAt ∞ l (fun i => cover D (g i)) (cover D f) (land D q) :=
    (d _).add (tends_ceiling _ fun a ha => (k a (r.sample_slab ha)).sub (d a))
  exact (tendsCAt_id.prodMk ((r.1.land_cd hD).tendsCAt.andThen n)).post
    (warm_mixer hD r.1).here

end

/-!
## Positive sleeve width
-/

section

open Tube (transverse)

attribute [local irreducible] land Sail.aim Sail.nav vector path mainsail

/-! ### Cylindrical deck bookkeeping -/

def pack (t z : ℝ) (x : V 2) : V 4 := tx t (tx z x)

lemma pack_trans (t z : ℝ) (x : V 2) : transverse (pack t z x) = x := by
  simp [pack,Tube.transverse]

lemma pack_self (q : V 4) : pack (q 0) (q 1) (transverse q) = q := by vring

lemma pack_zero (t z : ℝ) : pack t z 0 = post t z := by vring

lemma pack_loop (t z : ℝ) (x : V 2) (k : ℤ) :
    pack t z x + loop k = pack t (z+lap k) x := by vring

lemma shift_trans (q : V 4) (u : ℝ) : transverse (shift u q) = transverse q := by vring

lemma post_trans (u z : ℝ) : transverse (post u z) = 0 := by vring

lemma time_loop (q : V 4) (k : ℤ) : (q + loop k) 0 = q 0 := add_zero _

lemma trans_loop (q : V 4) (k : ℤ) : transverse (q + loop k) = transverse q := by vring

lemma unloop (q : V 4) (k : ℤ) : q+loop k+loop (-k) = q := by rw [loop_neg]; simp

lemma deck_eq (k : ℤ) : Tube.deck k = loop k := by vring

lemma transverse_cd : ContDiff ℝ ∞ transverse :=
  contDiff_sp.comp contDiff_sp

section Limits

variable {p : Hy (V 4)} {q : V 4}

lemma near_transverse (n : p ≈≫ q) : transverse p ≈≫ transverse q :=
  n.map_nhds transverse_cd.continuous.continuousAt

lemma near_pack {u z : Hy ℝ} {t w : ℝ} {p : Hy (V 2)} {q : V 2}
    (hu : u ≈≫ t) (hz : z ≈≫ w) (hp : p ≈≫ q) : pack u z p ≈≫ pack t w q :=
  (hu.prodMk (hz.prodMk hp)).map_nhds (f:=fun v => pack v.1 v.2.1 v.2.2)
    (continuous_fst.tx (continuous_snd.fst.tx continuous_snd.snd)).continuousAt

lemma near_shift {u : Hy ℝ} {t : ℝ} (hu : u ≈≫ t) (n : p ≈≫ q) :
    shift u p ≈≫ shift t q :=
  near_tx hu (n.map_nhds continuous_sp.continuousAt)

lemma shadow_cylinder (ht : p 0 ≲ 1) (hx : ‖transverse p‖ ≲ 1) :
    ∃ (k : Hy ℤ) (q : V 4), p + loop k ≈≫ q := by
  obtain ⟨_,n⟩ := limit ht
  obtain ⟨_,v⟩ := shadow hx
  obtain ⟨k,h⟩ := lap_wrap (p 1)
  obtain ⟨_,s⟩ := limit h
  exact ⟨k,_,(near_pack n s v).congr (.of_forall (by intro; rw [← pack_loop,pack_self]))⟩

end Limits

lemma invert_deriv {f : V 4 → V 4} {x : V 4} (h : (jacmat f x).det ≠ 0) :
    (fderiv ℝ f x).IsInvertible := by
  have e : (jacmat f x).det = (fderiv ℝ f x).det :=
    LinearMap.det_toMatrix' (fderiv ℝ f x).toLinearMap
  rw [e] at h
  exact ⟨(fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero h,rfl⟩

lemma deriv_tx (u : ℝ) (x : V 3) :
    HasDerivAt (fun t => tx t x) (Pi.single 0 1) u := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa using hasDerivAt_id' u
  all_goals rw [Pi.single_eq_of_ne (by decide)]; exact hasDerivAt_const _ _

lemma deriv_pack (u z : ℝ) (x : V 2) :
    HasDerivAt (fun t => pack u t x) (Pi.single 1 1) z := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  all_goals first
    | rw [Pi.single_eq_of_ne (by decide)]; exact hasDerivAt_const _ _
    | rw [show (⟨_,_⟩ : Fin 4) = 1 from rfl,Pi.single_eq_same]; exact hasDerivAt_id' z

/-- Label sleeve (closed radius). -/
def berth (U r : ℝ) : Set (V 4) :=
  {q | q 0 ∈ span U ∧ ‖transverse q‖ ≤ r}

lemma berth_loop (U r : ℝ) (q : V 4) (k : ℤ) : q+loop k ∈ berth U r ↔ q ∈ berth U r := by
  simp only [berth,mem_ofPred,time_loop,trans_loop]

lemma berth_zero {U : ℝ} {q : V 4} (h : q ∈ berth U 0) : q = post (q 0) (q 1) := by
  simpa only [norm_le_zero_iff.mp h.2,pack_zero] using (pack_self q).symm

lemma shift_berth {U r u : ℝ} {q : V 4} (h : q ∈ berth U r) (hu : u ∈ span U) :
    shift u q ∈ berth U r :=
  ⟨hu,by rw [shift_trans]; exact h.2⟩

/-- A single sail with its nondegenerate label sleeve. -/
structure Sleeve (D : Deck) (U r : ℝ) (S : Sail) : Prop where
  repeats : Repeats S.g
  bright {q} : q ∈ berth U r → S.Bright D q
  cabin {q} : q ∈ berth U r → q 0 ≤ U → Cabin D (S.aim q)
  start {q} : q ∈ berth U r → q 0 = launch U → S.nav D q 0 < D.star - r
  stop {q} : q ∈ berth U r → q 0 = uEnd → 0.25 + r < S.nav D q 0
  single : InjOn S.aim (berth U r)

structure Width (D : Deck) (U r : ℝ) (sails : Bool → Sail) : Prop where
  sleeve (s) : Sleeve D U r (sails s)
  apart {q p} : q ∈ berth U r → p ∈ berth U r → q 0 = p 0 → U/2 ≤ q 0 →
    (sails true).aim q 2 < (sails false).aim p 2
  faces {s s' q p} : s ≠ s' → q ∈ berth U r → p ∈ berth U r → q 0 = p 0 → q 0 ≤ U →
    Faces (sails s) (sails s') q p

variable {D : Deck} {S : Sail} {q : V 4}

lemma bearing_strict {u : ℝ} {x : V 2}
    (h : ∀ z, S.Bright D (pack u z x)) :
    StrictMono (fun z => S.aim (pack u z x) 1) := by
  refine strictMono_of_deriv_pos fun z => ?_
  have d := (h z).flying.cd.differentiableAt (by decide)
  refine lt_of_lt_of_eq ?_ (deriv_elem (d.hasFDerivAt.comp_hasDerivAt z (deriv_pack u z x)) 1).deriv.symm
  exact (h z).points

section Clock
variable [SlabAPI] (hD : D.Good)
include hD

namespace Sail.Bright

variable (h : S.Bright D q)
include h

lemma cd_nav : ContDiffAt ℝ ∞ (S.nav D) q := by
  rw [Sail.nav]; exact (h.room.1.land_cd hD).comp q h.flying.cd

lemma dnav : DifferentiableAt ℝ (S.nav D) q :=
  (h.cd_nav hD).differentiableAt (by decide)

lemma jac (v : V 4) :
    fderiv ℝ (S.nav D) q v =
      fderiv ℝ (land D) (S.aim q) (fderiv ℝ S.aim q v) := by
  rw [Sail.nav,fderiv_comp q (h.room.1.land_diff hD)
    (h.flying.cd.differentiableAt (by decide))]; rfl

lemma pos : 0 < pd 0 (S.nav D) q 0 := by
  rw [pd,h.jac hD]; exact h.speed

lemma det_nav : (jacmat (S.nav D) q).det ≠ 0 := by
  rw [Sail.nav,jacmat_comp (h.room.1.land_diff hD)
    (h.flying.cd.differentiableAt (by decide)),det_mul]
  exact mul_ne_zero (h.room.1.land_det hD) h.det

end Sail.Bright

lemma clock_strict {a b : ℝ} {x : V 3}
    (h : ∀ t ∈ Icc a b, S.Bright D (tx t x)) :
    ContinuousOn (fun t => S.nav D (tx t x) 0) (Icc a b) ∧
    StrictMonoOn (fun t => S.nav D (tx t x) 0) (Icc a b) := by
  have d (t) (ht : t ∈ Icc a b) :=
    deriv_elem (((h t ht).dnav hD).hasFDerivAt.comp_hasDerivAt t (deriv_tx t x)) 0
  have c : ContinuousOn (fun t => S.nav D (tx t x) 0) (Icc a b) :=
    fun t ht => (d t ht).continuousAt.continuousWithinAt
  refine ⟨c,strictMonoOn_of_deriv_pos (convex_Icc a b) c fun t ht => ?_⟩
  refine lt_of_lt_of_eq ?_ (d t (interior_subset ht)).deriv.symm
  exact (h t (interior_subset ht)).pos hD

end Clock

lemma before_read {f : Form} {b : ℝ} (hb : 0 < b) (h : Sails b f)
    (r : Here q) (t : q 0 < 0) :
    read f =ᶠ[𝓝 q] model 1 0 := by
  filter_upwards [isOpen_here.mem_nhds r,(continuous_apply 0).continuousAt.eventually
    (gt_mem_nhds t)] with p rp tp
  rw [← read_schw rp,read,read,h.before (Here.harbor rp (tp.trans hb)) tp]

namespace Beacon
variable {b : Pattern} (h : Beacon D b)
include h

lemma zero : 0 ∈ span b.U := by rlinear (expand := [span,launch,uEnd]) [h.small]

lemma negative : launch b.U < 0 := by rlinear (expand := [launch]) [h.small]

variable [SlabAPI]

lemma before (r : Cabin D q) (t : q 0 < 0) :
    mainsail D b =ᶠ[𝓝 q] model 1 0 := by
  rw [mainsail]
  exact (r.pattern h.good h.basic (by rlinear [t,h.small])).1.trans
    (before_read (by rlinear [h.small]) h.wake.toSails r.1.1 t)

lemma ring_run (s : Bool) (z : ℝ) {u : ℝ} (hu : u ∈ Icc (launch b.U) 0) :
    (ship D b s).run (post u z) = ring (z+Chamber.speed s*u) (face s) := by
  rw [ship,course_spoke]
  have f := (course_fly _ _ _ _ _).mp (h.lights s 0 z h.zero).flying
  refine (same_circle (face_sq s) h.negative f ?_ hu).trans ?_
  · exact fun t ht => h.before (h.cabin t _ (Ico_subset_Icc_self ht)) ht.2
  · rw [circle,chamber_speed]; congr 1; ring

lemma ring_zero (s : Bool) (z : ℝ) : (ship D b s).aim (post 0 z) = axis 0 z (1/3) := by
  rw [Sail.aim_site,h.ring_run s z ⟨h.zero.1,le_rfl⟩,mul_zero,add_zero]; rfl

lemma time_zero (s : Bool) (z : ℝ) : (ship D b s).nav D (post 0 z) 0 = D.star := by
  rw [Sail.nav,Function.comp_apply,h.ring_zero]
  exact land_time_zero _ (ring_cabin h.good z).1.1 rfl rfl

lemma time_start (s : Bool) (z : ℝ) :
    (ship D b s).nav D (post (launch b.U) z) 0 < D.star := by
  let x := sp (post 0 z)
  have e (t) : tx t x = post t z := by change @Eq (V 4) _ _; unfold x; vring
  rw [← h.time_zero s z, ← e, ← e]
  exact (clock_strict h.good (a:=launch b.U) (b:=uEnd) (x:=x) (fun t ht => by
    rw [e]; exact (h.lights s t z ht).toBright)).2
      ⟨le_rfl,h.zero.1.trans h.zero.2⟩ h.zero h.negative

omit [SlabAPI] in
lemma strict (s : Bool) {u} (hu : u ∈ span b.U) :
    StrictMono (fun z => (ship D b s).aim (post u z) 1) := by
  simp only [←pack_zero]
  exact bearing_strict (fun z => by rw [pack_zero]; exact (h.lights s u z hu).toBright)

omit [SlabAPI] in
lemma lamp (s : Bool) (hq : q ∈ berth b.U 0) :
    (ship D b s).Lamp D b.U (rim b.W) q := by rw [berth_zero hq]; exact h.lights _ _ _ hq.1

lemma zeroSleeve (s : Bool) : Sleeve D b.U 0 (ship D b s) where
  repeats := ship_repeats D b s
  bright hq := (h.lamp s hq).toBright
  cabin hq := (h.lamp s hq).cabin
  start hq ht := by rw [berth_zero hq,ht,sub_zero]; exact h.time_start _ _
  stop hq ht := by rw [add_zero,Sail.nav]; exact (h.lamp s hq).above ht
  single {q} hq {p} hp e := by
    have t : q 0 = p 0 := by simpa [Sail.aim_time] using congrFun e 0
    rw [berth_zero hq,berth_zero hp,t] at e ⊢
    rw [(h.strict s hp.1).injective (congrFun e 1)]

lemma zeroWidth : Width D b.U 0 (ship D b) where
  sleeve := h.zeroSleeve
  apart hq hp e ht := by rw [berth_zero hq,berth_zero hp,← e]; exact h.apart _ _ _ hq.1 ht
  faces s hq hp e ht := by
    rw [berth_zero hq,berth_zero hp,← e]
    exact h.faces _ _ _ _ _ s ⟨hq.1.1,ht⟩

end Beacon

variable {U r : ℝ} {R : Hy ℝ} {p : Hy (V 4)}

lemma berth_limit (hr : R ≈≫ r) (hp : Ev (p ∈ berth U R)) (n : p ≈≫ q) :
    q ∈ berth U r :=
  ⟨(n.apply 0).closed isClosed_Icc (hp.mono fun h => h.1),
   (near_transverse n).norm.le hr (hp.mono fun h => h.2)⟩

lemma berth_wrap (hr : R ≈≫ r) (hp : Ev (p ∈ berth U R)) :
    ∃ k : Hy ℤ, ∃ q ∈ berth U r, p + loop k ≈≫ q := by
  obtain ⟨_,_,ht⟩ := isCompact_Icc.exists_near
    (show Ev (p 0 ∈ span U) from hp.mono fun h => h.1)
  have b : ‖transverse p‖ ≲ R :=
    .of_le (.of_forall (norm_nonneg _)) (hp.mono fun h => h.2)
  obtain ⟨k,q,n⟩ := shadow_cylinder (scalar ht) (b.trans (scalar hr))
  exact ⟨k,q, berth_limit hr (hp.mono fun h => (berth_loop ..).mpr h) n,n⟩

lemma berth_bounded (hr : R ≈≫ r) (hp : Ev (p ∈ berth U R)) (e : ‖p‖ ≲ 1) :
    ∃ q ∈ berth U r, p ≈≫ q := by
  obtain ⟨q,n⟩ := shadow e; exact ⟨_,berth_limit hr hp n,n⟩

structure Quiver (D : Deck) (U r : ℝ) (T : Hy ℝ) (S : Hy Sail) (S₀ : Sail) : Prop where
  good : D.Good
  sleeve : Sleeve D U r S₀
  repeats : Ev (Repeats S.g)
  shines {q : V 4} : q ∈ berth U r → Shimmer T S S₀ q

namespace Quiver

variable {T : Hy ℝ} {s : Hy Sail}
variable (h : Quiver D U r T s S) (hr : R ≈≫ r)
include h hr

lemma displacement (hp : Ev (p ∈ berth U R)) : ‖s.aim p - p‖ ≲ 1 := by
  obtain ⟨k,q,hq,n⟩ := berth_wrap hr hp
  refine whole (((h.shines hq).aim.near n).sub n |>.congr ?_)
  filter_upwards [h.repeats] with _ r
  rw [Sail.aim_loop r,add_sub_add_right_eq_sub]

lemma limited (hp : Ev (p ∈ berth U R)) (e : ‖s.aim p‖ ≲ 1) :
    ∃ q ∈ berth U r, p ≈≫ q :=
  berth_bounded hr hp (by vgrow! [e,h.displacement hr hp])

lemma injects : Ev (InjOn s.aim (berth U R)) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ev_forall.mpr fun y =>
    ev_imp.mpr fun hy => ev_imp.mpr fun e => ?_
  obtain ⟨k,q,hq,n⟩ := berth_wrap hr hp
  have e' : Ev (s.aim (p+loop k) = s.aim (y+loop k)) := by
    filter_upwards [h.repeats,e] with _ r e
    rw [Sail.aim_loop r,Sail.aim_loop r,e]
  have l := (h.shines hq).aim
  have a := (l.near n).congr e'
  obtain ⟨_,hz,m⟩ := h.limited hr (hy.mono fun e => (berth_loop ..).mpr e) (whole a)
  obtain rfl := h.sleeve.single hq hz (a.unique ((h.shines hz).aim.near m))
  exact (l.inj (invert_deriv (h.sleeve.bright hq).det) n m e').mono fun e => add_right_cancel e

variable [SlabAPI]

omit hr in
lemma nav (hq : q ∈ berth U r) : Light T (s.nav D) (S.nav D) q :=
  (h.shines hq).nav h.good (h.sleeve.bright hq).room.1

lemma transfer : Ev (Sleeve D U R s) := by
  have b : Ev (∀ p ∈ berth U R, s.Bright D p) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
    obtain ⟨k,_,q,n⟩ := berth_wrap hr hp
    filter_upwards [h.repeats,(h.shines q).bright h.good (h.sleeve.bright q) n] with _ r b
    simpa only [unloop] using b.loop r (-k)
  have c : Ev (∀ p ∈ berth U R, p 0 ≤ U → Cabin D (s.aim p)) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ev_imp.mpr fun e => ?_
    obtain ⟨k,_,q,n⟩ := berth_wrap hr hp
    have t := (n.apply 0).le (Near.const U) (by simpa only [time_loop])
    filter_upwards [h.repeats,((h.shines q).aim.near n).open (isOpen_cabin h.good)
      (h.sleeve.cabin q t)] with _ r b
    rwa [Sail.aim_loop r,cabin_loop] at b
  have start : Ev (∀ p ∈ berth U R, p 0 = launch U → s.nav D p 0 < D.star - R) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ev_imp.mpr fun e => ?_
    obtain ⟨k,_,q,n⟩ := berth_wrap hr hp
    have t := (n.apply 0).closed (isClosed_singleton (X:=ℝ)) (by simpa only [time_loop] using! e)
    filter_upwards [h.repeats, (((h.nav q).near n).apply 0 ).ev_lt ((Near.const D.star).sub hr)
      (h.sleeve.start q t)] with _ r v
    rwa [Sail.nav_period r D k p] at v
  have stop : Ev (∀ p ∈ berth U R, p 0 = uEnd → 0.25 + R < s.nav D p 0) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ev_imp.mpr fun e => ?_
    obtain ⟨k,_,q,n⟩ := berth_wrap hr hp
    have t := (n.apply 0).closed (isClosed_singleton (X:=ℝ)) (by simpa only [time_loop] using! e)
    filter_upwards [h.repeats, ((Near.const 0.25).add hr ).ev_lt (((h.nav q).near n).apply 0)
      (h.sleeve.stop q t)] with _ r v
    rwa [Sail.nav_period r D k p] at v
  filter_upwards [h.repeats,b,c,start,stop,h.injects hr] with _ r b c x y i
  exact ⟨r,b _,c _,x _,y _,i⟩

end Quiver

lemma near_eq {E : Type} [TopologicalSpace E] [T2Space E]
    {p q : Hy E} {x y : E} (n : p ≈≫ x) (m : q ≈≫ y)
    (e : Ev (p = q)) : x = y := (n.congr e).unique m

lemma Width.transfer [SlabAPI] {T : Hy ℝ} {s : Hy (Bool → Sail)} {s₀ : Bool → Sail}
    (w : Width D U r s₀)
    (h : ∀ i, Quiver D U r T (s i) (s₀ i)) (hr : R ≈≫ r) :
    Ev (Width D U R s) := by
  have a : Ev (∀ q p, q ∈ berth U R → p ∈ berth U R → q 0 = p 0 → U/2 ≤ q 0 →
      (s true).aim q 2 < (s false).aim p 2) := by
    refine ev_forall.mpr fun q => ev_forall.mpr fun p => ev_imp.mpr fun q' => ev_imp.mpr fun p' =>
      ev_imp.mpr fun e => ev_imp.mpr fun t => ?_
    obtain ⟨k,_,q₀,n⟩ := berth_wrap hr q'
    obtain ⟨l,_,p₀,m⟩ := berth_wrap hr p'
    have v := w.apart q₀ p₀ (near_eq (n.apply 0) (m.apply 0) (by simpa only [time_loop]))
      ((Near.const _).le (n.apply 0) (by simpa only [time_loop]))
    filter_upwards [(((h true).shines q₀).aim.near n).apply 2 |>.ev_lt
      ((((h false).shines p₀).aim.near m).apply 2) v,(h true).repeats,(h false).repeats] with _ e x y
    rw [Sail.aim_loop x,Sail.aim_loop y] at e; simpa [loop] using e
  have f : Ev (∀ i j q p, i ≠ j → q ∈ berth U R → p ∈ berth U R → q 0 = p 0 → q 0 ≤ U →
      Faces (s i) (s j) q p) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      ev_forall.mpr fun q => ev_forall.mpr fun p => ev_imp.mpr fun d =>
      ev_imp.mpr fun q' => ev_imp.mpr fun p' => ev_imp.mpr fun e => ev_imp.mpr fun t => ?_
    obtain ⟨k,_,q₀,n⟩ := berth_wrap hr q'
    obtain ⟨l,_,p₀,m⟩ := berth_wrap hr p'
    have v := w.faces d.exists.choose_spec q₀ p₀
      (near_eq (n.apply 0) (m.apply 0) (by simpa only [time_loop]))
      ((n.apply 0).le (Near.const _) (by simpa only [time_loop]))
    filter_upwards [((h i).shines q₀).faces ((h j).shines p₀) v n m,(h i).repeats,(h j).repeats]
      with _ e x y
    rwa [faces_loop x y] at e
  have g : Ev (∀ i, Sleeve D U R (s i)) := eventually_all.mpr fun i => (h i).transfer hr
  filter_upwards [a,f,g] with _ a f g
  exact ⟨g,a _ _,f _ _ _ _⟩

lemma Sleeve.quiver (w : Sleeve D U r S) (hD : D.Good) (ha : S.a ∈ span U)
    {T : Hy ℝ} {g : Hy Form} {c : Hy ℝ} (hc : c ≈≫ S.c)
    (hp : Ev (Repeats g)) (src : ∀ p, Room D p → Source T g S.g p) :
    Quiver D U r T (S.set g c) S := by
  refine ⟨hD,w,hp,?_⟩
  intro q h
  refine shimmer (w.bright h).flying hc fun t ht =>
    src _ (w.bright (shift_berth h ?_)).room
  rlinear (expand := [span,uIcc]) [ha,h.1,ht]

namespace Beacon
variable {b : Pattern} (h : Beacon D b)
include h

lemma launch_mem : launch b.U ∈ span b.U := ⟨le_rfl,h.zero.1.trans h.zero.2⟩

variable [SlabAPI] [Seeley.Theory]

lemma warm_mainsail (p : V 4) (r : Room D p) : Warm (mainsail D b) p :=
  ((isOpen_room h.good).eventually_mem r).mono fun _ => cd_pattern h.good h.basic

lemma width : ∃ r ∈ Ioc (0:ℝ) 0.001, Width D b.U r (ship D b) := by
  have k (s) : Quiver D b.U 0 1 (ship D b s) (ship D b s) :=
    (h.zeroSleeve s).quiver h.good h.launch_mem (Near.const _) (.of_forall (ship_repeats D b s))
      (fun p r => (h.warm_mainsail p r).source (.of_forall le_rfl))
  have e : ∀ᶠ r in 𝓝[>] (0:ℝ), Width D b.U r (ship D b) :=
    eventually_iff_near.mpr fun _ n => h.zeroWidth.transfer k (n.mono nhdsWithin_le_nhds)
  exact ((eventually_mem_set.mpr (Ioc_mem_nhdsGT (by norm_num))).and e).exists

end Beacon

end

/-!
## Changing to slab time for the sleeve chart
-/

section

open Tube (transverse disc)

attribute [local irreducible] land Sail.aim Sail.nav

/-! ### Radius and cutoffs -/

structure Lens (D : Deck) (U : ℝ) where
  good : D.Good
  small : U ∈ Ioc 0 0.01
  r : ℝ
  size : r ∈ Ioc 0 0.001
  band : ℝ → ℝ
  taper : V 2 → V 2
  times (t) : band t ∈ Ioo (D.star-r) (0.25+r)
  radii (x) : ‖taper x‖ < r
  cd_band : ContDiff ℝ ∞ band
  cd_taper : ContDiff ℝ ∞ taper
  band_id {t} : t ∈ Ioo (D.star-r/2) (0.25+r/2) → band t = t
  taper_id {x} : ‖x‖ < r/2 → taper x = x

lemma ribbon {a b r : ℝ} (h : a ≤ b) (hr : 0 < r) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, f t ∈ Ioo (a-r) (b+r)) ∧
      ∀ t ∈ Ioo (a-r/2) (b+r/2), f t = t := by
  let g (t) := Real.smoothTransition ((2*(t-a+r))/r) * Real.smoothTransition ((2*(b+r-t))/r)
  have c : ContDiff ℝ ∞ g :=
    (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  have e : a ∈ Ioo (a-r) (b+r) := by rlinear [h,hr]
  refine ⟨fun t => g t * (t-a) + a,by fun_prop,fun t => ?_,fun t ht => ?_⟩
  · rcases le_or_gt t (a-r) with x|x
    · simp only [g]; rw [Real.smoothTransition.zero_of_nonpos
        ((div_le_iff₀ hr).mpr (by linarith)),zero_mul,zero_mul,zero_add]; exact e
    rcases le_or_gt (b+r) t with y|y
    · have z : (2*(b+r-t))/r ≤ 0 := (div_le_iff₀ hr).mpr (by linarith)
      simp only [g]; rw [Real.smoothTransition.zero_of_nonpos z,mul_zero,zero_mul,zero_add]; exact e
    have z : g t ∈ Icc (0:ℝ) 1 :=
      ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
       (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
         (Real.smoothTransition.le_one _)⟩
    simpa [AffineMap.lineMap_apply] using
      (convex_Ioo ..).mapsTo_lineMap e (show t ∈ Ioo _ _ from ⟨x,y⟩) z
  · simp only [g]; rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hr).mpr (by linarith [ht.1])),
      Real.smoothTransition.one_of_one_le ((le_div_iff₀ hr).mpr (by linarith [ht.2]))]
    ring

variable {D : Deck} {U : ℝ} {q p z : V 4} {S : Sail}

lemma lens [SlabAPI] (h : D.Good) (hu : U ∈ Ioc 0 0.01)
    {r : ℝ} (hr : r ∈ Ioc 0 0.001) : ∃ L : Lens D U, L.r = r := by
  obtain ⟨b,c,t,i⟩ := ribbon (show D.star ≤ 0.25 by rlinear [h.geometry.peel.star]) hr.1
  obtain ⟨s,d,v,w⟩ := ribbon (le_refl 0) hr.1
  refine ⟨⟨h,hu,r,hr,b,fun x j => s (x j),t,fun x => (pi_norm_lt_iff hr.1).mpr fun j => ?_,
    c,contDiff_pi.mpr (fun j => d.comp (by fun_prop)),i _,?_⟩,rfl⟩
  · simpa [abs_lt] using v (x j)
  · intro x hx; ext j
    apply w; simpa [abs_lt] using (pi_norm_lt_iff (half_pos hr.1)).mp hx j

namespace Lens

variable (L : Lens D U)

lemma pos : 0 < L.r := L.size.1

def w := L.r/4

def gate : Set (V 4) := {z | z 0 ∈ Ioo (D.star-L.r) (0.25+L.r) ∧ ‖transverse z‖ < L.r}

/-- Glass portion actually used for optics. -/
def glass : Set (V 4) := {z | z 0 ∈ Icc (D.star-L.r/3) 0.25 ∧ ‖transverse z‖ ≤ L.w}

lemma op : IsOpen L.gate :=
  (isOpen_Ioo.preimage (continuous_apply 0)).inter
    (isOpen_lt transverse_cd.continuous.norm continuous_const)

lemma closed : IsClosed L.glass :=
  (isClosed_Icc.preimage (continuous_apply 0)).inter
    (isClosed_le transverse_cd.continuous.norm continuous_const)

lemma gate_loop (z : V 4) (k : ℤ) : z+loop k ∈ L.gate ↔ z ∈ L.gate := by
  simp only [gate,mem_ofPred,time_loop,trans_loop]

lemma glass_loop (z : V 4) (k : ℤ) : z+loop k ∈ L.glass ↔ z ∈ L.glass := by
  simp only [glass,mem_ofPred,time_loop,trans_loop]

lemma radius : L.w ∈ Ioc 0 1 := by rlinear (expand := [w]) [L.size]

lemma inside : L.glass ⊆ L.gate := by
  intro z h; exact ⟨by rlinear [L.pos,h.1],by rlinear (expand := [w]) [L.pos,h.2]⟩

def focus (z : V 4) := pack (L.band (z 0)) (z 1) (L.taper (transverse z))

lemma cd_focus : ContDiff ℝ ∞ L.focus :=
  (L.cd_band.comp (contDiff_apply ℝ ℝ 0)).tx
    ((contDiff_apply ℝ ℝ 1).tx (L.cd_taper.comp transverse_cd))

lemma focus_mem (z : V 4) : L.focus z ∈ L.gate :=
  ⟨L.times _,by rw [focus,pack_trans]; exact L.radii _⟩

lemma focus_loop (z : V 4) (k : ℤ) : L.focus (z+loop k) = L.focus z + loop k := by
  rw [focus,time_loop,trans_loop,focus,pack_loop]; rfl

lemma focus_near (hz : z ∈ L.glass) : L.focus =ᶠ[𝓝 z] id := by
  have h : z 0 ∈ Ioo (D.star-L.r/2) (0.25+L.r/2) := by rlinear [L.pos,hz.1]
  have g : ‖transverse z‖ < L.r/2 := by rlinear (expand := [w]) [L.pos,hz.2]
  filter_upwards [(continuous_apply 0).continuousAt.eventually (isOpen_Ioo.eventually_mem h),
    transverse_cd.continuous.norm.continuousAt.eventually (gt_mem_nhds g)] with p a b
  rw [id,focus,L.band_id a,L.taper_id b,pack_self]

lemma focus_sp (hz : ‖transverse z‖ < L.r/2) : sp (L.focus z) = sp z := by
  rw [focus,L.taper_id hz,pack,sp_tx]; exact tx_sp (sp z)

include L in
lemma order : launch U ≤ uEnd := by rlinear (expand := [launch,uEnd]) [L.small]

end Lens

lemma det_iff (f : V 4 → V 4) (x : V 4) :
    (jacmat f x).det ≠ 0 ↔ ∀ v, fderiv ℝ f x v = 0 → v = 0 := by
  simp only [Ne,←exists_mulVec_eq_zero_iff,jacmat_mulVec,and_comm (a:=¬ _),not_exists,
    not_and,not_not]

lemma time_of_sp (q : V 4) (h : sp q = 0) : q = q 0 • Pi.single 0 1 := by
  calc
    _ = tx (q 0) (sp q) := (tx_sp _).symm
    _ = _ := by rw [h]; change @Eq (V 4) _ _; vring

lemma tx_deriv {f g : ℝ → V 4} {v w : V 4} {t : ℝ}
    (hf : HasDerivAt f v t) (hg : HasDerivAt g w t) :
    HasDerivAt (fun x => shift (f x 0) (g x)) (shift (v 0) w) t := by
  refine hasDerivAt_pi.mpr (Fin.cases (deriv_elem hf 0) ?_)
  exact fun i => by simpa [shift] using! deriv_elem hg i.succ

/-! ### Clock map -/

def Sail.stamp (D : Deck) (S : Sail) (q : V 4) := shift (S.nav D q 0) q

lemma Sail.stamp_sp (D : Deck) (S : Sail) (q : V 4) : sp (S.stamp D q) = sp q := sp_tx ..

lemma Sail.stamp_trans (D : Deck) (S : Sail) (q : V 4) :
    transverse (S.stamp D q) = transverse q := shift_trans ..

lemma Sail.stamp_loop (r : Repeats S.g) (D : Deck) (q : V 4) (k : ℤ) :
    S.stamp D (q+loop k) = S.stamp D q + loop k := by
  rw [stamp,stamp,Sail.nav_period r D k q]; vring

namespace Sail.Bright

variable [SlabAPI] (hD : D.Good) (h : S.Bright D q)
include hD h

lemma cd_stamp : ContDiffAt ℝ ∞ (S.stamp D) q :=
  (contDiffAt_pi.mp (h.cd_nav hD) 0).tx contDiff_sp.contDiffAt

lemma dstamp : DifferentiableAt ℝ (S.stamp D) q :=
  (h.cd_stamp hD).differentiableAt (by decide)

lemma jac_stamp (v : V 4) :
    fderiv ℝ (S.stamp D) q v = shift (fderiv ℝ (S.nav D) q v 0) v :=
  (test_deriv (h.dstamp hD) v).unique (tx_deriv (test_deriv (h.dnav hD) v) (test_line q v))

lemma det_stamp : (jacmat (S.stamp D) q).det ≠ 0 := by
  refine (det_iff ..).mpr fun v hv => ?_
  rw [h.jac_stamp hD,shift] at hv
  have e := time_of_sp v (by simpa using congrArg sp hv)
  have t := congrFun hv 0
  rw [e,map_smul] at t
  have b := (mul_eq_zero.mp (show v 0 * pd 0 (S.nav D) q 0 = 0 from t)).resolve_right
    (h.pos hD).ne'
  rw [e,b,zero_smul]

end Sail.Bright

namespace Lens

def bay (L : Lens D U) := berth U L.r

abbrev Fit (L : Lens D U) (S : Sail) := Sleeve D U L.r S

def back (L : Lens D U) (S : Sail) := Function.invFunOn (S.stamp D) L.bay

variable {L : Lens D U}

namespace Fit

variable [SlabAPI] (h : L.Fit S)
include h

lemma inj : InjOn (S.stamp D) L.bay := by
  intro q hq p hp e
  have d := (clock_strict L.good (x:=sp q) (fun t ht => h.bright (shift_berth hq ht))).2
  have g : sp q = sp p := by simpa only [Sail.stamp_sp] using congrArg sp e
  have v : q 0 = p 0 := d.injOn hq.1 hp.1 (by
    rw [tx_sp,g,tx_sp]; exact congrFun e 0)
  exact (tx_sp _).symm.trans (by rw [v,g,tx_sp])

lemma left (hq : q ∈ L.bay) : L.back S (S.stamp D q) = q :=
  h.inj.leftInvOn_invFunOn hq

lemma solves (hz : z ∈ L.gate) :
    S.stamp D (L.back S z) = z ∧ L.bay ∈ 𝓝 (L.back S z) := by
  have b (t) (ht : t ∈ span U) : tx t (sp z) ∈ L.bay :=
    ⟨ht,by simpa only [Tube.transverse,sp_tx] using hz.2.le⟩
  obtain ⟨u,hu,e⟩ := intermediate_value_Ioo L.order
    (clock_strict L.good (fun t ht => h.bright (b t ht))).1
    ⟨(h.start (b _ ⟨le_rfl,L.order⟩) rfl).trans hz.1.1,
      hz.1.2.trans (h.stop (b _ ⟨L.order,le_rfl⟩) rfl)⟩
  dsimp only at e
  have g : S.stamp D (tx u (sp z)) = z := by rw [Sail.stamp,shift,sp_tx,e,tx_sp]
  rw [←g,h.left (b u (Ioo_subset_Icc_self hu))]
  refine ⟨rfl,?_⟩
  have v : ‖transverse (tx u (sp z))‖ < L.r := by
    simpa only [Tube.transverse, sp_tx] using hz.2
  filter_upwards [((continuous_apply 0).continuousAt (x:=tx u (sp z))).eventually
    (isOpen_Ioo.eventually_mem hu),transverse_cd.continuous.norm.continuousAt.eventually
    (gt_mem_nhds v)] with p a b
  exact ⟨Ioo_subset_Icc_self a,b.le⟩

lemma right (hz : z ∈ L.gate) : S.stamp D (L.back S z) = z := (h.solves hz).1

lemma hood (hz : z ∈ L.gate) : L.bay ∈ 𝓝 (L.back S z) := (h.solves hz).2

lemma berth (hz : z ∈ L.gate) : L.back S z ∈ L.bay := mem_of_mem_nhds (h.hood hz)

lemma trans (hz : z ∈ L.gate) : transverse (L.back S z) = transverse z :=
  (S.stamp_trans D _).symm.trans (congrArg _ (h.right hz))

lemma back_loop (hz : z ∈ L.gate) (k : ℤ) :
    L.back S (z+loop k) = L.back S z + loop k := by
  have g := h.left ((berth_loop _ _ _ k).mpr (h.berth hz))
  rwa [Sail.stamp_loop h.repeats,h.right hz] at g

lemma tends_back (hz : z ∈ L.gate) {ι : Type} {l : Filter ι} {s : ι → Sail}
    (f : ∀ᶠ i in l, L.Fit (s i))
    (t : TendsCAt ∞ l (fun i => (s i).stamp D) (S.stamp D) (L.back S z)) :
    TendsCAt ∞ l (fun i => L.back (s i)) (L.back S) z := by
  have b := eventually_mem_set.mpr (h.hood hz)
  rw [← h.right hz]
  exact t.inverse (by decide) (invert_deriv ((h.bright (h.berth hz)).det_stamp L.good))
    ((f.prod_mk b).mono fun _ e => e.1.left e.2) (b.mono fun _ => h.left)

lemma cd_back (hz : z ∈ L.gate) : ContDiffAt ℝ ∞ (L.back S) z :=
  (h.tends_back hz (l:=pure ()) (.of_forall fun _ => h)
    ((h.bright (h.berth hz)).cd_stamp L.good).tendsCAt).contDiffAt

end Fit

attribute [local irreducible] back

def frame (L : Lens D U) (S : Sail) := S.nav D ∘ L.back S

def chart (L : Lens D U) (S : Sail) (z : V 4) := shift (z 0) (L.frame S (L.focus z))

lemma time (L : Lens D U) (S : Sail) (z : V 4) : L.chart S z 0 = z 0 := rfl

lemma space (L : Lens D U) (S : Sail) (z : V 4) :
    sp (L.chart S z) = sp (L.frame S (L.focus z)) := sp_tx ..

lemma cd_split : ContDiff ℝ ∞ (fun p : V 4 × V 4 => shift (p.1 0) p.2) :=
  ((contDiff_apply ℝ ℝ 0).comp contDiff_fst).tx (contDiff_sp.comp contDiff_snd)

namespace Fit

variable [SlabAPI] (h : L.Fit S)
include h

lemma tends {ι : Type} {l : Filter ι} {s : ι → Sail}
    (f : ∀ᶠ i in l, L.Fit (s i))
    (t : ∀ q ∈ L.bay, TendsCAt ∞ l (fun i => (s i).nav D) (S.nav D) q) (z : V 4) :
    TendsCAt ∞ l (fun i => L.chart (s i)) (L.chart S) z := by
  have v := L.focus_mem z
  have n := t _ (h.berth v)
  have b := (h.tends_back v f ((n.prodMk contDiffAt_id.tendsCAt).post cd_split.contDiffAt)).andThen n
  exact (contDiffAt_id.tendsCAt.prodMk (L.cd_focus.contDiffAt.tendsCAt.andThen b)).post
    cd_split.contDiffAt

lemma cd : ContDiff ℝ ∞ (L.chart S) :=
  contDiff_iff_contDiffAt.mpr fun z => (h.tends (l:=pure ()) (.of_forall fun _ => h)
    (fun _ q => ((h.bright q).cd_nav L.good).tendsCAt) z).contDiffAt

lemma diff (z : V 4) : DifferentiableAt ℝ (L.chart S) z := h.cd.differentiable (by decide) z

lemma frame_time (hz : z ∈ L.gate) : L.frame S z 0 = z 0 := congrFun (h.right hz) 0

lemma frame_cd (hz : z ∈ L.gate) : ContDiffAt ℝ ∞ (L.frame S) z :=
  ((h.bright (h.berth hz)).cd_nav L.good).comp z (h.cd_back hz)

lemma frame_near (hz : z ∈ L.glass) : L.chart S =ᶠ[𝓝 z] L.frame S := by
  filter_upwards [L.focus_near hz,L.op.eventually_mem (L.inside hz)] with p e g
  rw [chart,e,id,← h.frame_time g,shift_self]

lemma eq (hz : z ∈ L.glass) : L.chart S z = S.nav D (L.back S z) :=
  (h.frame_near hz).eq_of_nhds

lemma fac_near (hz : z ∈ L.gate) :
    L.frame S ∘ S.stamp D =ᶠ[𝓝 (L.back S z)] S.nav D := by
  filter_upwards [h.hood hz] with p hp
  rw [Function.comp_apply,frame,Function.comp_apply,h.left hp]

lemma fac (hz : z ∈ L.gate) :
    fderiv ℝ (L.frame S) z ∘L fderiv ℝ (S.stamp D) (L.back S z) =
      fderiv ℝ (S.nav D) (L.back S z) := by
  rw [← (h.fac_near hz).fderiv_eq,fderiv_comp _ (by
      rw [h.right hz]
      exact (h.frame_cd hz).differentiableAt (by decide))
    ((h.bright (h.berth hz)).dstamp L.good), h.right hz]

lemma frame_det (hz : z ∈ L.gate) : (jacmat (L.frame S) z).det ≠ 0 := by
  have b := h.bright (h.berth hz)
  refine (det_iff ..).mpr fun v e => ?_
  obtain ⟨w,rfl⟩ := (invert_deriv (b.det_stamp L.good)).surjective v
  rw [← ContinuousLinearMap.comp_apply,h.fac hz] at e
  rw [(det_iff ..).mp (b.det_nav L.good) w e,map_zero]

lemma jac_time (z v : V 4) : fderiv ℝ (L.chart S) z v 0 = v 0 :=
  (deriv_elem (test_deriv (h.diff z) v) 0).unique (deriv_elem (test_line z v) 0)

lemma jac_space (hz : ‖transverse z‖ < L.r/2) {v : V 4} (hv : v 0 = 0) :
    fderiv ℝ (L.chart S) z v = fderiv ℝ (L.frame S) (L.focus z) v := by
  let k := tx (z 0-L.band (z 0)) (0:V 3)
  refine (test_deriv (h.diff z) v).unique
    (((test_deriv ((h.frame_cd (L.focus_mem z)).differentiableAt (by decide)) v).add_const k).congr_of_eventuallyEq ?_)
  have c := (test_line z v).continuousAt
  simp only [ContinuousAt,zero_smul,add_zero] at c
  filter_upwards [c.eventually (transverse_cd.continuous.norm.continuousAt.eventually
    (gt_mem_nhds hz))] with t e
  have u : (z + t • v) 0 = z 0 := by vring_mod [hv]
  have b (w : V 4) (d : ‖transverse w‖ < L.r/2) :
      L.focus w = tx (L.band (w 0)) (sp w) := by
    nth_rw 1 [← tx_sp (L.focus w)]; rw [L.focus_sp d]; rfl
  have n : L.focus z + t • v = L.focus (z+t • v) := by
    rw [b z hz,b _ e,u]; vring_mod [hv]
  rw [n, chart, shift, u]
  have a : L.frame S (L.focus (z+t • v)) 0 = L.band (z 0) := by
    rw [h.frame_time (L.focus_mem _)]
    exact congrArg L.band u
  generalize L.frame S (L.focus (z+t • v)) = y at *
  unfold k; rw [← a]; change @Eq (V 4) _ _; vring

lemma det (hz : ‖transverse z‖ < L.r/2) : (jacmat (L.chart S) z).det ≠ 0 :=
  (det_iff ..).mpr fun v e => by
    rw [h.jac_space hz (by rw [← h.jac_time z v,e]; rfl)] at e
    exact (det_iff ..).mp (h.frame_det (L.focus_mem z)) _ e

lemma period (k : ℤ) : Function.Periodic (L.chart S) (loop k) := by
  intro z
  rw [chart,time_loop,L.focus_loop,frame,Function.comp_apply,h.back_loop (L.focus_mem z),
    Sail.nav_period h.repeats D k (L.back S (L.focus z))]
  rfl

lemma frame_inj (hz : z ∈ L.gate) (hp : p ∈ L.gate) (e : L.frame S z = L.frame S p) :
    ∃ k, p = z + loop k := by
  simp only [frame,Sail.nav,Function.comp_apply] at e
  obtain ⟨k,u⟩ := (h.bright (h.berth hz)).room.1.land_unique L.good
    (h.bright (h.berth hp)).room.1 e
  rw [← Sail.aim_loop h.repeats] at u
  refine ⟨k,?_⟩
  rw [← h.right hz,← h.right hp,
    h.single (h.berth hp) ((berth_loop ..).mpr (h.berth hz)) u, Sail.stamp_loop h.repeats]

lemma chart_inj (hz : ‖transverse z‖ < L.r/2) (hp : ‖transverse p‖ < L.r/2)
    (e : L.chart S z = L.chart S p) : ∃ k, p = z + loop k := by
  have t : z 0 = p 0 := congrFun e 0
  have g : L.frame S (L.focus z) = L.frame S (L.focus p) := by
    have d := congrArg sp e; rw [space,space] at d
    refine (tx_sp _).symm.trans (Eq.trans ?_ (tx_sp _))
    rw [d,h.frame_time (L.focus_mem z),h.frame_time (L.focus_mem p)]
    congr 1; exact congrArg L.band t
  obtain ⟨k,a⟩ := h.frame_inj (L.focus_mem z) (L.focus_mem p) g
  have d := congrArg sp a; rw [sp_add,L.focus_sp hp,L.focus_sp hz] at d
  refine ⟨k,(tx_sp _).symm.trans (Eq.trans ?_ (tx_sp _))⟩
  rw [sp_add,d,time_loop,t]

lemma jac (hz : z ∈ L.glass) (v : V 4) :
    fderiv ℝ (L.chart S) z (fderiv ℝ (S.stamp D) (L.back S z) v) =
      fderiv ℝ (land D) (S.aim (L.back S z)) (fderiv ℝ S.aim (L.back S z) v) := by
  rw [(h.frame_near hz).fderiv_eq,←ContinuousLinearMap.comp_apply,h.fac (L.inside hz),
    (h.bright (h.berth (L.inside hz))).jac L.good]

lemma radius (z : V 4) : R (L.chart S z) < 0.27 := by
  rw [R,space,frame,Function.comp_apply,Sail.nav]
  exact (h.bright (h.berth (L.focus_mem z))).room.2.2

lemma bound (z : V 4) : ‖sp (L.chart S z)‖ ≤ 0.4 :=
  (norm_le_rad _).trans ((h.radius z).le.trans (by norm_num))

end Fit

lemma narrow (hz : z ∈ disc L.w) : ‖transverse z‖ < L.r/2 :=
  lt_trans hz (by rlinear (expand := [w]) [L.pos])

/-- A point of the chart with its associated sleeve label. -/
structure Dot (L : Lens D U) (S : Sail) (z q : V 4) : Prop where
  fit : L.Fit S
  glass : z ∈ L.glass
  back : L.back S z = q

lemma Fit.dot (h : L.Fit S) (hz : z ∈ L.glass) : L.Dot S z (L.back S z) := ⟨h,hz,rfl⟩

namespace Dot

variable (h : L.Dot S z q)
include h

lemma gate : z ∈ L.gate := L.inside h.glass

lemma narrow : ‖transverse z‖ < L.r/2 := by
  rlinear (expand := [w]) [h.glass.2,L.pos]

variable [SlabAPI]

lemma berth : q ∈ L.bay := h.back ▸ h.fit.berth h.gate

lemma bright : S.Bright D q := h.fit.bright h.berth

lemma here : Here (S.aim q) := h.bright.room.1

lemma stamp : S.stamp D q = z := by rw [← h.back]; exact h.fit.right h.gate

lemma trans : transverse q = transverse z := by rw [← h.stamp,Sail.stamp_trans]

lemma eq : L.chart S z = S.nav D q := by rw [h.fit.eq h.glass,h.back]

lemma site : L.chart S z = land D (S.aim q) := by rw [h.eq,Sail.nav,Function.comp_apply]

lemma in_slab : L.chart S z ∈ slab :=
  ⟨⟨by rw [h.site]; exact h.bright.room.2.1.1.le,h.glass.1.2⟩,
    (h.fit.radius z).le.trans (by norm_num)⟩

lemma top : land D (S.aim q) 0 ≤ 0.25 := by rw [← h.site]; exact h.glass.1.2

lemma phase : D.phase (L.chart S z) = label (q 0) := by
  rw [h.site,h.here.phase L.good,Sail.aim_time]

lemma side : 6 ≤ D.side (L.chart S z) := by
  rw [← not_lt,L.good.geometry.side_lt (by rlinear),Deck.gate,h.phase,label]
  have b : 3.99 ≤ 4+q 0 := by rlinear (expand := [span,launch]) [L.small,h.berth.1]
  have v : 2 / (4+q 0) ≤ 0.51 := by rw [div_le_iff₀ (by rlinear [b])]; rlinear [b]
  have c : 0 ≤ R (L.chart S z) := by rw [h.site]; exact (h.here.domain L.good).1.le
  rlinear [v,c]

lemma loop (k : ℤ) : L.Dot S (z+loop k) (q+loop k) :=
  ⟨h.fit,(L.glass_loop ..).mpr h.glass,by rw [h.fit.back_loop h.gate,h.back]⟩

lemma det : (jacmat (L.chart S) z).det ≠ 0 := h.fit.det h.narrow

lemma split (w : V 4) :
    ∃ v : V 4, sp v = sp w ∧ fderiv ℝ (L.chart S) z w =
      fderiv ℝ (land D) (S.aim q) (fderiv ℝ S.aim q v) := by
  obtain ⟨v,rfl⟩ := (invert_deriv (h.bright.det_stamp L.good)).surjective w
  exact ⟨v,by rw [h.bright.jac_stamp L.good,shift,sp_tx],
    by simpa only [h.back] using h.fit.jac h.glass v⟩

lemma pd_mul : ∃ c : ℝ, c ≠ 0 ∧ pd 0 (L.chart S) z =
    c • (fderiv ℝ (land D) (S.aim q) (pd 0 S.aim q)) := by
  obtain ⟨v,b,e⟩ := h.split (Pi.single 0 1)
  have a := time_of_sp v (by rw [b]; change @Eq (V 3) _ _; vring)
  rw [a,map_smul,map_smul] at e
  refine ⟨v 0,fun d => ?_,e⟩
  rw [d, zero_smul] at e
  have g := h.fit.jac_time z (Pi.single 0 1)
  rw [e] at g; simp at g

variable {g : Form} (e : S.g = mast D g)
include e

lemma listens : S.g (S.aim q) = listen D g (S.aim q) := by rw [e,mast_eq h.top]

lemma bil_zero (v w : V 4) :
    bil (S.g (S.aim q)) v w = 0 ↔
      bil (g (L.chart S z)) (fderiv ℝ (land D) (S.aim q) v)
        (fderiv ℝ (land D) (S.aim q) w) = 0 := by
  rw [h.listens e,listen,smul_bil,bil_pull,jacmat_mulVec,jacmat_mulVec,h.site,
    mul_eq_zero, or_iff_right (inv_ne_zero (pow_ne_zero _ (h.here.scale_pos L.good).ne'))]

lemma optical (sym : (g (L.chart S z)).IsSymm) {i : Fin 4} (hi : i ≠ 1) :
    bil (g (L.chart S z)) (pd 0 (L.chart S) z) (pd i (L.chart S) z) = 0 := by
  obtain ⟨_,_,c⟩ := h.pd_mul
  obtain ⟨v,b,a⟩ := h.split (Pi.single i 1)
  have d : v 1 = (Pi.single i (1:ℝ) : V 4) 1 := congrFun b 0
  rw [Pi.single_eq_of_ne (Ne.symm hi)] at d
  have t : (S.g (S.aim q)).IsSymm := by
    rw [h.site] at sym
    rw [h.listens e,listen]; exact (sym.pull _).smul _
  rw [c,show pd i (L.chart S) z = _ from a,bil_smul_left,
    (h.bil_zero e _ _).mp (by rw [h.bright.flying.pd]; exact h.bright.flying.optical t d),mul_zero]

lemma scrape {Ω : V 4 → ℝ}
    (g' : (g (L.chart S z)).det ≠ 0) (o : Ω (L.chart S z) = 0)
    (lamp : S.Lamp D U Ω q) :
    transverse ((jacmat (L.chart S) z)⁻¹ *ᵥ Coord.gradUp g Ω (L.chart S z)) ≠ 0 := by
  rw [h.site] at g' o ⊢
  have m := lamp.safe h.top o
  rw [h.listens e] at m
  obtain ⟨v,a,b⟩ := h.split
    ((jacmat (L.chart S) z)⁻¹ *ᵥ Coord.gradUp g Ω (land D (S.aim q)))
  rw [←jacmat_mulVec,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det),
    one_mulVec] at b
  intro d
  have k := (pack_self v).symm
  rw [show transverse v = 0 by rw [Tube.transverse,a]; exact d] at k
  have t : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := k.trans (by vring)
  rw [t,map_add,map_smul,map_smul] at b
  exact scrape_of_minor L.good h.here g' m _ _ b

end Dot

abbrev Spans (L : Lens D U) (sails : Bool → Sail) := Width D U L.r sails

/-- Meeting of two charts, with labels aligned even before quotient by longitude. -/
structure Crossing (L : Lens D U) (sails : Bool → Sail) (s s' : Bool)
    (z z' q p : V 4) : Prop where
  spans : L.Spans sails
  diff : s ≠ s'
  one : L.Dot (sails s) z q
  two : L.Dot (sails s') z' p
  same : (sails s).aim q = (sails s').aim p

variable {Sails : Bool → Sail} {s s' : Bool} {z' : V 4}

lemma Spans.fit (h : L.Spans Sails) (s : Bool) : L.Fit (Sails s) := h.sleeve s

variable [SlabAPI]

lemma Spans.cross (h : L.Spans Sails)
    (hz : z ∈ L.glass) (hz' : z' ∈ L.glass) (d : s ≠ s')
    (e : L.chart (Sails s) z = L.chart (Sails s') z') :
    ∃ k q p, L.Crossing Sails s s' z (z'+loop k) q p := by
  have x := (h.fit s).dot hz
  have y := (h.fit s').dot hz'
  rw [x.site,y.site] at e
  obtain ⟨k,g⟩ := y.here.land_unique L.good x.here e.symm
  rw [← Sail.aim_loop y.fit.repeats] at g
  exact ⟨k,_,_,h,d,x,y.loop k,g⟩

namespace Crossing

variable (h : L.Crossing Sails s s' z z' q p)
include h

omit [SlabAPI] in
lemma u : q 0 = p 0 := by simpa only [Sail.aim_time] using congrFun h.same 0

lemma land_eq : L.chart (Sails s) z = L.chart (Sails s') z' := by
  rw [h.one.site,h.two.site,h.same]

lemma early : q 0 < U/2 := by
  by_contra! e
  rcases show s = true ∧ s' = false ∨ s' = true ∧ s = false by
    have := h.diff; cases s <;> cases s' <;> simp_all
    with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (h.spans.apart h.one.berth h.two.berth h.u e).ne (congrFun h.same 2)
  · rw [h.u] at e
    exact (h.spans.apart h.two.berth h.one.berth h.u.symm e).ne (congrFun h.same.symm 2)

lemma faces : Faces (Sails s) (Sails s') q p :=
  h.spans.faces h.diff h.one.berth h.two.berth h.u (by rlinear [h.early,L.small])

lemma margin {g : Form} (e : (Sails s).g = mast D g) :
    bil (g (L.chart (Sails s) z)) (pd 0 (L.chart (Sails s)) z)
      (pd 0 (L.chart (Sails s')) z') ≠ 0 := by
  obtain ⟨c,x,a⟩ := h.one.pd_mul
  obtain ⟨d,y,b⟩ := h.two.pd_mul
  rw [a,b,← h.same,bil_smul_left,bil_smul_right]
  exact mul_ne_zero x (mul_ne_zero y (fun u => h.faces ((h.one.bil_zero e _ _).mpr u)))

lemma shift (k : ℤ) :
    L.Crossing Sails s s' (z+loop k) (z'+loop k) (q+loop k) (p+loop k) :=
  ⟨h.spans,h.diff,h.one.loop k,h.two.loop k,by
    rw [Sail.aim_loop h.one.fit.repeats, Sail.aim_loop h.two.fit.repeats,h.same]⟩

end Crossing

end Lens

/-! ### Light chart -/

namespace Lens

abbrev Tint (L : Lens D U) (T : Hy ℝ) (s : Hy Sail) (S : Sail) := Quiver D U L.r T s S

variable [SlabAPI] {L : Lens D U}

namespace Tint

variable {T : Hy ℝ} {s : Hy Sail} (h : L.Tint T s S)
include h

omit [SlabAPI] in
lemma fit : L.Fit S := h.sleeve

lemma actual : Ev (L.Fit s) := h.transfer (Near.const _)

lemma stamp (b : q ∈ L.bay) : Light T (s.stamp D) (S.stamp D) q :=
  ((h.nav b).prodMk Light.id).post cd_split.contDiffAt

lemma back (b : z ∈ L.gate) : Light T (L.back s) (L.back S) z := by
  have v := h.fit.berth b
  have g := eventually_mem_set.mpr (h.fit.hood b)
  rw [← h.fit.right b]
  refine (h.stamp v).by_left (invert_deriv ((h.fit.bright v).det_stamp L.good))
    (fun p n => ?_) (g.mono fun _ => h.fit.left)
  filter_upwards [h.actual,n.eventually g] with _ a u
  exact a.left u

lemma chart (z : V 4) : Light T (L.chart s) (L.chart S) z := by
  have b := L.focus_mem z
  exact (Light.id.prodMk ((Light.fixed L.cd_focus.contDiffAt).andThen
    ((h.back b).andThen (h.nav (h.fit.berth b))))).post cd_split.contDiffAt

end Tint
end Lens

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Ray
