module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Ray.Equator
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.March
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNearJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Low-order flow comparisons

The u-evolution permits time roughness at the pulses. We use tests
on spatial metric jets to estimate the field and state-derivative.
Here all losses are standard constants. Near reference states, no
u derivatives are needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Ray

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow VRing

open Set Filter Matrix Hamilton
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

open Ultra Ultra.March Billing
/-- Nonstandard convergence, limit on the right. -/
abbrev Slides {E : Type} [TopologicalSpace E] (x : Hy E) (a : E) := Near (𝓝 a) x
scoped infix:50 " ≈≫ " => Slides

section Limits

variable {E : Type} [NormedAddCommGroup E] {x y : Hy E} {a : E}

lemma slides_iff : x ≈≫ a ↔ ‖x - a‖ ≺ 1 := by
  simpa only [dist_eq_norm] using (near_nhds_iff (x := x) (a := a))

lemma slides_ev (h : Ev (x = a)) : x ≈≫ a :=
  (Near.const a).congr (h.mono fun he => he.symm)

lemma close (hx : x ≈≫ a) (hy : y ≈≫ a) : ‖x-y‖ ≺ 1 :=
  near_zero_iff.mp (by simpa using (hx.sub hy).norm)

lemma closer (hx : x ≈≫ a) (hy : ‖y-x‖ ≺ 1) : y ≈≫ a :=
  slides_iff.mpr (by ugrow [hy, slides_iff.mp hx, triangle y x a])

lemma whole (hx : x ≈≫ a) : ‖x‖ ≲ 1 := by
  vgrow! [slides_iff.mp hx]

lemma scalar {r : Hy ℝ} {d : ℝ} (hr : r ≈≫ d) : r ≲ 1 := by
  ugrow [whole hr]

lemma unit {r : Hy ℝ} {d : ℝ} (hr : r ≈≫ d) (hd : d ≠ 0) : r ≐ 1 := by
  ugrow [slides_iff.mp hr, hd]

lemma shadow [ProperSpace E] (h : ‖x‖ ≲ 1) : ∃ a, x ≈≫ a := by
  obtain ⟨C,-,h⟩ := h
  exact exists_near_of_norm_le (C := C) (by simpa using h)

lemma limit {r : Hy ℝ} (h : r ≲ 1) : ∃ d, r ≈≫ d :=
  shadow (by ugrow [h])

lemma seg_slides {z : Hy E} [NormedSpace ℝ E] (hx : x ≈≫ a) (hy : y ≈≫ a)
    (hz : Seg x y z) : z ≈≫ a :=
  closer hx (by ugrow [hz.close, close hy hx])

lemma shadowStop {a b t : Hy ℝ} {l r : ℝ} (ha : a ≈≫ l) (hb : b ≈≫ r)
    (ht : Stop a b t) : ∃ s ∈ uIcc l r, t ≈≫ s := by
  obtain ⟨s,hs⟩ := limit (r := t) (by ugrow [length ht, scalar ha, scalar hb])
  exact ⟨s, ⟨(ha.min hb).le hs (ht.mono fun h => h.1),
    hs.le (ha.max hb) (ht.mono fun h => h.2)⟩, hs⟩

lemma slideStop {a b t : Hy ℝ} {l : ℝ} (ha : a ≈≫ l) (hb : b ≈≫ l)
    (ht : Stop a b t) : t ≈≫ l :=
  closer ha (by ugrow [length ht, close hb ha])

variable [NormedSpace ℝ E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {f : E → F}

lemma priced {g : Hy (E → F)} (h : NearJet k g f x a) (b := Budget.base) :
    JetAt b k 1 g x :=
  ⟨h.cd, b.of_bound (scalar h.jnorm)⟩

lemma symmetric {g : Hy (E → F)} (h : NearJet k g f x a) {b : Budget} {A : Hy ℝ} :
    PairAt b k A g g x x :=
  .refl (priced h b)

lemma lip (hf : ContDiffAt ℝ 1 f a) (hx : x ≈≫ a) (hy : y ≈≫ a) :
    ‖f x - f y‖ ≲ ‖x-y‖ := by
  have p : PairAt .base 0 ‖x-y‖ f f x y :=
    .of_near (by simpa using hf) hx hy (.refl _)
  exact Budget.bound_base.mp p.val

end Limits

section Test
open SmoothBranching.Extensions

def scan (g : Form) (u : ℝ) (x : V 3) := g (tx u x)

/-- Spatial metric jet test at a state near a reference. -/
structure Test (g : Hy Form) (u : Hy ℝ) (x : Hy State) (g₀ : Form) (t : ℝ) (p : State) : Prop where
  base : Sound g₀ (t,p)
  cd : Ev (ContDiffAt ℝ ∞ g (site (u,x)))
  state : x ≈≫ p
  seen : NearJet 2 (scan g u) (scan g₀ t) x.1 p.1

def coef (g : Form) (u : ℝ) (x : State) : Mat 4 4 × V 3 :=
  (scan g u x.1,x.2)

def lin (g : Form) (u : ℝ) (x : State) : State →L[ℝ] State :=
  fderiv ℝ (fun y => vector g (u,y)) x

variable {t : ℝ} {p : State} {f : Form}

lemma vector_state (h : Sound f (t,p)) :
    (fun x => stateGrad (fderiv ℝ (fun y => pitch f (t,y)) x)) =ᶠ[𝓝 p]
      fun x => vector f (t,x) := by
  have hc : ContinuousAt (fun x => (t,x)) p := continuousAt_const.prodMk continuousAt_id
  filter_upwards [hc.eventually ((h.pitch_cd.of_le (by decide : (1:ℕ∞ω) ≤ ∞)).eventually
    (by decide))] with x hx using (field_state hx.differentiableAt_one).symm

lemma lin_apply (h : Sound f (t,p)) (w : State) :
    lin f t p w = fderiv ℝ (vector f) (t,p) (0,w) := by
  have h1 := h.vector_cd.differentiableAt (by decide)
  unfold lin
  change fderiv ℝ (vector f ∘ fun x => (t,x)) p w = _
  rw [(h1.hasFDerivAt.comp p ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).fderiv]
  rfl

lemma state_diff (h : Sound f (t,p)) : DifferentiableAt ℝ (fun x => vector f (t,x)) p :=
  (h.vector_cd.differentiableAt (by decide)).comp p
    (f := fun x => (t,x)) ((differentiableAt_const _).prodMk differentiableAt_id)

variable {g : Hy Form} {u : Hy ℝ} {x : Hy State}

namespace Test

variable (h : Test g u x f t p)
include h

lemma coef_jet : NearJet 2 (coef g u) (coef f t) x p :=
  (((NearJet.id h.state).fst).andThen h.seen).prodMk ((NearJet.id h.state).snd)

lemma sound : Ev (Sound g (u,x)) := by
  filter_upwards [h.cd, h.coef_jet.near.open isOpen_allows h.base.allows] with _ h₁ h₂ using ⟨h₁,h₂⟩

lemma pitch_jet : NearJet 2 (fun y => pitch g (u,y)) (fun y => pitch f (t,y)) x p :=
  h.coef_jet.post (g := tone) h.base.allows.cd

lemma vector_jet : NearJet 1 (fun y => vector g (u,y)) (fun y => vector f (t,y)) x p :=
  ((h.pitch_jet.fderiv_right (by decide)).clm stateGrad).congr
    (h.sound.mono fun he => vector_state he) (vector_state h.base)

lemma form : g (site (u,x)) ≈≫ f (site (t,p)) := h.seen.near

lemma pitch_lim : pitch g (u,x) ≈≫ pitch f (t,p) := h.pitch_jet.near

lemma vec : vector g (u,x) ≈≫ vector f (t,p) := h.vector_jet.near

lemma mat : lin g u x ≈≫ lin f t p := h.vector_jet.near_fderiv le_rfl

lemma diff : Ev (DifferentiableAt ℝ (fun x => vector g (u,x)) x) :=
  h.sound.mono fun he => state_diff he

lemma vector_cd : Ev (ContDiffAt ℝ 1 (vector g) (u,x)) :=
  h.sound.mono fun he => he.vector_cd.of_le (by decide)

abbrev error (g w : Form) (u : ℝ) (x : V 3) := jnorm 2 (scan g u - scan w u) x

variable {w : Hy Form}

lemma via (cw : Ev (ContDiffAt ℝ ∞ w (site (u,x)))) (he : error w g u x.1 ≺ 1) :
    Test w u x f t p :=
  ⟨h.base,cw,h.state,h.seen.trans
    (cw.mono fun hc => (hc.of_le (by decide)).comp _ (f := tx _) (contDiffAt_const.tx contDiffAt_id))
    (near_zero_iff.mpr he)⟩

lemma via_eq (he : Ev (w =ᶠ[𝓝 (site (u,x))] g)) :
    Test w u x f t p :=
  ⟨h.base,(h.cd.and he).mono fun h' => h'.1.congr_of_eventuallyEq h'.2,h.state,h.seen.congr
    (he.mono fun h' => (show ContinuousAt (tx u) x.1 from
      (show ContDiffAt ℝ 0 (tx u) x.1 from contDiffAt_const.tx contDiffAt_id).continuousAt).eventually h'.symm) .rfl⟩

variable (hw : Test w u x f t p)
include hw

lemma pitch_pair :
    PairAt .base 2 (error g w u x.1) (fun y => pitch g (u,y)) (fun y => pitch w (u,y)) x x := by
  have s : PairAt .base 2 (error g w u x.1) (scan g u) (scan w u) x.1 x.1 :=
    .mk_same (priced h.seen) (priced hw.seen)
      ⟨(h.seen.cd.and hw.seen.cd).mono fun h' => h'.1.sub h'.2, .refl _⟩
  have i := NearJet.id (n:=2) h.state
  have c : PairAt .base 2 (error g w u x.1) (coef g u) (coef w u) x x :=
    ((symmetric i.fst).comp_left s).prodMk (symmetric i.snd)
  exact c.comp_left (q := tone) (r := tone)
    (.of_near h.base.allows.cd h.coef_jet.near hw.coef_jet.near c.val)

lemma pitches : pitch g (u,x) - pitch w (u,x) ≲ error g w u x.1 := by
  ugrow [Budget.bound_base.mp (h.pitch_pair hw).val]

lemma compare : ‖vector g (u,x) - vector w (u,x)‖ ≲ error g w u x.1 :=
  Budget.bound_base.mp (((h.pitch_pair hw).fderiv.map stateGrad).congr
    (h.sound.mono fun he => (vector_state he).symm)
    (hw.sound.mono fun he => (vector_state he).symm)).val

end Test

lemma scan_in {n : ℕ} {q : V 3} {y : Hy (V 3)}
    (hu : u ≈≫ t) (hy : y ≈≫ q) :
    NearJet n (tx u) (tx t) y q :=
  ((NearJet.const hu hy).prodMk (NearJet.id hy)).post
    (g := fun z => tx z.1 z.2) (contDiffAt_fst.tx contDiffAt_snd)

lemma test_full (hb : Sound f (t,p)) (cd : Ev (ContDiffAt ℝ ∞ g (site (u,x))))
    (hu : u ≈≫ t) (hx : x ≈≫ p)
    (h : NearJet 2 g f (site (u,x)) (site (t,p))) :
    Test g u x f t p :=
  ⟨hb,cd,hx,(scan_in hu hx.fst).andThen h⟩

lemma model_jet {m J : Hy ℝ} {l j : ℝ} {q : Hy (V 4)} {r : V 4} {n : ℕ}
    (hm : m ≈≫ l) (hj : J ≈≫ j) (h : q ≈≫ r) :
    NearJet n (model m J) (model l j) q r := by
  have cd : ContDiffAt ℝ n (fun z : (ℝ × ℝ) × V 4 => model z.1.1 z.1.2 z.2) ((l,j),r) :=
    cd_model (E := (ℝ × ℝ) × V 4) (m:=fun z => z.1.1) (J:=fun z => z.1.2) (q:=Prod.snd)
      contDiffAt_fst.fst contDiffAt_fst.snd contDiffAt_snd
  simpa only using! (((NearJet.const (hm.prodMk hj) h).prodMk (NearJet.id h))).post cd

lemma test_model {m J : Hy ℝ} {l j : ℝ}
    (hm : m ≈≫ l) (hj : J ≈≫ j) (hu : u ≈≫ t) (hx : x ≈≫ p) (hp : Ready p) :
    Test (model m J) u x (model l j) t p := by
  refine test_full (model_sound _ _ _ hp)
    (.of_forall (cd_model contDiffAt_const contDiffAt_const contDiffAt_id)) hu hx ?_
  have h := (hu.prodMk hx).map_nhds (f := site) (cd_site (k:=0)).continuous.continuousAt
  exact model_jet hm hj h

end Test

section Secants

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma secant {x y : Hy E} {f : Hy (E → F)} {L : Hy (E →L[ℝ] F)}
    (h : ∀ z : Hy E, Seg x y z →
      Ev (DifferentiableAt ℝ f z) ∧ ‖fderiv ℝ f z - L‖ ≺ 1) :
    ‖(f y - f x) - L (y-x)‖ ≺₀ ‖y-x‖ := by
  obtain ⟨z,hz,e⟩ := segment_bound (G := fun z => f z - L z) (x:=x) (y:=y)
    (fun z hz => (h z hz).1.mono fun h' => h'.sub L.differentiableAt)
  have e' : ‖(f y - f x) - L (y-x)‖ ≲ ‖fderiv ℝ f z - L‖ * ‖y-x‖ := by
    refine e.congr (.of_forall (by intro; rw [map_sub, sub_sub_sub_comm])) ?_
    filter_upwards [(h z hz).1] with _ hf using congrArg (fun M => ‖M‖ * ‖y-x‖)
      (hf.hasFDerivAt.sub L.hasFDerivAt).fderiv
  ugrow [e', (h z hz).2]

variable {g : Hy Form} {u : Hy ℝ} {f : Form} {t : ℝ} {p : State} {x y : Hy State}

/-- Test throughout a state halo. -/
def Halo (g : Hy Form) (u : Hy ℝ) (f : Form) (t : ℝ) (p : State) :=
  ∀ ⦃x : Hy State⦄, x ≈≫ p → Test g u x f t p

lemma Halo.sec (h : Halo g u f t p) (hx : x ≈≫ p) (hy : y ≈≫ p) :
    ‖(vector g (u,y) - vector g (u,x)) - lin f t p (y-x)‖ ≺₀ ‖y-x‖ :=
  secant (f := fun x => vector g (u,x)) fun _ hz =>
    let h' := h (seg_slides hx hy hz)
    ⟨h'.diff, slides_iff.mp h'.mat⟩

lemma Halo.lip (h : Halo g u f t p) (hx : x ≈≫ p) (hy : y ≈≫ p) :
    ‖vector g (u,y) - vector g (u,x)‖ ≲ ‖y-x‖ := by
  vgrow! [h.sec hx hy]

end Secants

section Stable

variable {a b : Hy ℝ}

/-- Uniformization of infinitesimals. -/
lemma tiny_major (e : Hy (ℝ → ℝ)) (h : ∀ t : Hy ℝ, Stop a b t → e t ≺ 1) :
    ∃ δ : Hy ℝ, δ ≺ 1 ∧ ∀ t : Hy ℝ, Stop a b t → e t ≲ δ := by
  obtain ⟨N,hN,he⟩ := overspill (fun n => ∀ t ∈ uIcc a b, |e t| ≤ 1 / (n + 1 : ℝ))
    (fun n => ev_forall.mpr fun t => ev_imp.mpr fun ht => by
      ugrow [h t ht, show 0 < (n:ℝ)+1 by positivity])
  exact ⟨_, near_zero_iff.mp (tendsto_one_div_add_atTop_nhds_zero_nat.comp hN),
    fun t ht => .of_abs_le ((he.and ht).mono fun h' =>
      (h'.1 _ h'.2).trans (le_abs_self _))⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x v : Hy (ℝ → E)} {u : Hy ℝ}

lemma linear_tiny (r : Route a b x v) (l : b-a ≲ 1)
    (ini : ‖x a‖ ≺ 1) (L : Hy (ℝ → E →L[ℝ] E))
    (h : ∀ t : Hy ℝ, Stop a b t → ‖L t‖ ≲ 1 ∧ |b-a| * ‖v t - L t (x t)‖ ≺ 1)
    (hu : Stop a b u) : ‖x u‖ ≺ 1 := by
  obtain ⟨δ,hδ,he⟩ := tiny_major (fun t => |b-a| * ‖v t - L t (x t)‖) (fun t ht => (h t ht).2)
  have h' := r.bound_all (d := ‖x a‖ + |δ|) (by ugrow [])
    (fun t ht => by vgrow! [he t ht, l, (h t ht).1]) hu
  ugrow [ini,hδ,h']

end Stable

section Trip

def path (g : Form) (a : ℝ) (x : State) (t : ℝ) := (dynamics g).flow a x t

@[simp] lemma path_self (g : Form) (a : ℝ) (x : State) : path g a x a = x :=
  Evolution.flow_self _ _ _

def variation (g : Form) (a : ℝ) (x w : State) (t : ℝ) :=
  (dynamics g).stateDeriv a x t w

@[simp] lemma variation_self (g : Form) (a : ℝ) (x w : State) : variation g a x w a = w := by
  simp [variation, Evolution.stateDeriv_self]

lemma flight_join {g : Form} {a b c : ℝ} {x : State}
    (h : Flight g a x b) (k : Flight g b (path g a x b) c) :
    Flight g a x c := by
  have good := odeC_good (vector g)
  refine ⟨good.lives_trans h.lives k.lives, fun t ht => ?_⟩
  rcases uIcc_subset_uIcc_union_uIcc (b:=b) ht with l|r
  · exact h.along t l
  · have e := good.flow_flow h.lives (good.lives_trans h.lives (k.first r).lives)
    change Sound g (t,(odeC _).flow _ _ _)
    rw [← e]
    exact k.along t r

def Trip (g : Hy Form) (a : Hy ℝ) (x : Hy State) (b : Hy ℝ) :=
  Ev (Flight g a x b)

def Run (g : Hy Form) (a b : Hy ℝ) (f : Hy (ℝ → State)) :=
  Route a b f (fun t => vector g (t,f t))

variable {g : Hy Form} {a b c t : Hy ℝ} {x : Hy State}

namespace Trip

lemma of_walk (h : Walk (vector g) a x b)
    (k : ∀ t : Hy ℝ, Stop a b t → Ev (Sound g (t,path g a x t))) : Trip g a x b := by
  have h' : Ev (∀ t ∈ uIcc a b, Sound g (t,path g a x t)) :=
    ev_forall.mpr fun t => ev_imp.mpr (k t)
  filter_upwards [h.ev,h'] with _ h₁ h₂ using ⟨h₁,h₂⟩

variable (h : Trip g a x b)
include h

lemma ev : Ev (Flight g a x b) := h

lemma walk : Walk (vector g) a x b := h.ev.mono fun h => h.lives

lemma first (ht : Stop a b t) : Trip g a x t :=
  (h.ev.and ht).mono fun h => h.1.first h.2

lemma run : Run g a b (path g a x) := h.walk.route

lemma sound : Ev (Sound g (b,path g a x b)) :=
  h.ev.mono fun h => h.sound

lemma vary (w : Hy State) :
    Route a b (variation g a x w)
      (fun t => lin g t (path g a x t) (variation g a x w t)) :=
  (h.walk.variation w).congr_velocity fun _ ht => (h.first ht).sound.mono fun h => (lin_apply h _).symm

lemma join (k : Trip g b (path g a x b) c) : Trip g a x c :=
  (h.ev.and k.ev).mono fun h => flight_join h.1 h.2

lemma step (k : Trip g b (path g a x b) c) :
    Ev (path g b (path g a x b) c = path g a x c) :=
  (h.ev.and (h.join k).ev).mono fun h => (odeC_good _).flow_flow h.1.lives h.2.lives

end Trip

lemma short {p : State} (hx : x ≈≫ p) (hl : b-a ≺ 1)
    (h : ∀ u : Hy ℝ, Stop a b u → ∃ f t, Halo g u f t p) :
    Trip g a x b ∧ ∀ u : Hy ℝ, Stop a b u → path g a x u ≈≫ p := by
  obtain ⟨walk,hp⟩ := short_walk (W:= vector g) (x:=x) hl (fun u y hu hy => by
    obtain ⟨_,_,k⟩ := h u hu
    have z := k (closer hx hy)
    exact ⟨z.vector_cd, whole z.vec⟩)
  have e (u : Hy ℝ) (hu : Stop a b u) : path g a x u ≈≫ p :=
    closer hx (by unfold path dynamics; ugrow [hp u hu,hl])
  refine ⟨.of_walk walk fun u hu => ?_, e⟩
  obtain ⟨_,_,k⟩ := h u hu
  exact (k (e u hu)).sound

variable {z v : Hy (ℝ → State)}

lemma track (r : Route a b z v) (l : b-a ≲ 1) (hx : ‖x - z a‖ ≺ 1)
    (h : ∀ u : Hy ℝ, Stop a b u →
      ∃ f t p, Halo g u f t p ∧ z u ≈≫ p ∧ v u ≈≫ vector f (t,p)) :
    Trip g a x b ∧ ∀ u : Hy ℝ, Stop a b u → ‖path g a x u - z u‖ ≺ 1 := by
  obtain ⟨δ,hδ,e⟩ := tiny_major (a:=a) (b:=b) (fun u => ‖vector g (u,z u) - v u‖)
    (fun u hu => by
      obtain ⟨_,_,_,k,hz,hv⟩ := h u hu
      exact close (k hz).vec hv)
  obtain ⟨walk,k⟩ := r.follow_deriv (W:=vector g) (x:=x) (R:=1) (d:= ‖x-z a‖ + |δ|)
    (by ugrow [hx,hδ]) (by ugrow []) (fun u hu => by ugrow [e u hu,l])
    (fun u y hu hy => by
      obtain ⟨_,_,_,k,hz,-⟩ := h u hu
      have t := k (closer hz hy)
      refine ⟨t.vector_cd, ?_⟩
      change |b-a| * ‖lin g u y‖ ≲ 1
      ugrow [whole t.mat, l])
  have hy (u : Hy ℝ) (hu : Stop a b u) : ‖path g a x u - z u‖ ≺ 1 := by
    unfold path dynamics; ugrow [k u hu, hx, hδ]
  refine ⟨.of_walk walk fun u hu => ?_, hy⟩
  obtain ⟨_,_,_,k',hz,-⟩ := h u hu
  exact (k' (closer hz (hy u hu))).sound

lemma Trip.track_more (k : Trip g a x b) (r : Route b c z v)
    (l : c-b ≲ 1) (hx : ‖path g a x b - z b‖ ≺ 1)
    (h : ∀ u : Hy ℝ, Stop b c u →
      ∃ f t p, Halo g u f t p ∧ z u ≈≫ p ∧ v u ≈≫ vector f (t,p)) :
    Trip g a x c ∧ ∀ u : Hy ℝ, Stop b c u → ‖path g a x u - z u‖ ≺ 1 := by
  obtain ⟨j,e⟩ := track r l hx h
  refine ⟨k.join j, fun u hu => ?_⟩
  have eq : Ev (‖path g b (path g a x b) u - z u‖ = ‖path g a x u - z u‖) :=
    (k.step (j.first hu)).mono fun h => by rw [h]
  ugrow [e u hu,eq]

variable {w : Hy State}

lemma Trip.jac_track (k : Trip g a x c) (hb : Stop a c b) (l : c-b ≲ 1)
    (r : Route b c z v) (ini : ‖variation g a x w b - z b‖ ≺ 1)
    (h : ∀ u : Hy ℝ, Stop b c u → ‖lin g u (path g a x u)‖ ≲ 1 ∧
      |c-b| * ‖lin g u (path g a x u) (z u) - v u‖ ≺ 1)
    (ht : Stop b c t) :
    ‖variation g a x w t - z t‖ ≺ 1 := by
  refine linear_tiny (((k.vary w).part hb stop_right).sub r) l ini
    (fun u => lin g u (path g a x u)) (fun u hu => ⟨(h u hu).1, ?_⟩) ht
  simpa only [map_sub, sub_sub_sub_cancel_left] using (h u hu).2

attribute [local irreducible] path variation lin

lemma Trip.jac_short (k : Trip g a x b) (l : b-a ≺ 1)
    {w₀ : State} (hw : w ≈≫ w₀)
    (h : ∀ u : Hy ℝ, Stop a b u → ‖lin g u (path g a x u)‖ ≲ 1)
    (ht : Stop a b t) :
    variation g a x w t ≈≫ w₀ := by
  apply closer hw
  refine k.jac_track (w:=w) (t:=t) (z:=fun _ => w) stop_left (by ugrow [l]) (route_const w) ?_ (fun u hu => ?_) ht
  · simp only [variation_self, sub_self, norm_zero]; ugrow []
  · refine ⟨h u hu, ?_⟩
    simp only [sub_zero]
    vgrow [l,h u hu,whole hw]

end Trip

attribute [local irreducible] path variation lin Ref.jac Ref.ray

lemma splitStop {a b u : Hy ℝ} (c : Hy ℝ) (hu : Stop a b u) :
    Stop a c u ∨ Stop c b u :=
  ev_or.mp (hu.mono fun h => uIcc_subset_uIcc_union_uIcc (b:=c) h)

section Ground

/-- Low order test through the pulsed limit: early short window +
late flat model. -/
structure Ground (g : Hy Form) (a : Hy ℝ) (x : Hy State) (c : Hy ℝ) (σ z : ℝ) : Prop where
  sign : σ^2 = 1
  start : a ≈≫ 0
  cut : c ≈≫ 0
  between : Stop a uEnd c
  init : x ≈≫ ring z σ
  early {u : Hy ℝ} : Stop a c u → ∃ m ∈ Icc (0 : ℝ) 1, Halo g u (model m 0) 0 (ring z σ)
  late {u : Hy ℝ} {t : ℝ} :
    Stop c uEnd u → u ≈≫ t → Halo g u (model 0 0) t (Ref.ray σ z t)

variable {σ z : ℝ} {a c u : Hy ℝ} {t : ℝ}

lemma ray_lim (hs : σ^2 = 1) (z : ℝ) (hu : u ≈≫ t) :
    Ref.ray σ z u ≈≫ Ref.ray σ z t :=
  hu.map_nhds (Ref.deriv hs z t t).continuousAt

lemma jac_lim (hs : σ^2 = 1) (w : State) (hu : u ≈≫ t) :
    Ref.jac σ w u ≈≫ Ref.jac σ w t :=
  hu.map_nhds (Ref.djac hs 0 t w t).continuousAt

lemma test_ref (hs : σ^2 = 1) (z : ℝ) (hu : u ≈≫ t) :
    Test (model 0 0) u (Ref.ray σ z u) (model 0 0) t (Ref.ray σ z t) :=
  test_model (Near.const 0) (Near.const 0) hu (ray_lim hs z hu) (Ref.ready ..)

lemma route_ray (hs : σ^2 = 1) (z : ℝ) :
    Route a c (Ref.ray σ z) (fun u => vector (model 0 0) (u,Ref.ray σ z u)) :=
  fun _ _ => .of_forall (Ref.deriv hs z _ _)

lemma route_jac (hs : σ^2 = 1) (z : ℝ) (w : State) :
    Route a c (Ref.jac σ w)
      (fun u => lin (model 0 0) u (Ref.ray σ z u) (Ref.jac σ w u)) := by
  intro u _
  refine .of_forall ?_
  intro
  simp only
  rw [lin_apply (model_sound _ _ _ (Ref.ready ..))]
  exact Ref.djac hs ..

namespace Ground

variable {g : Hy Form} {x : Hy State} (h : Ground g a x c σ z)
include h

lemma length : uEnd - c ≲ 1 := by ugrow [scalar h.cut]

lemma tiny : c - a ≺ 1 := by ugrow [close h.cut h.start]

lemma zero (hu : Stop a c u) : u ≈≫ 0 := slideStop h.start h.cut hu

lemma first :
    Trip g a x c ∧ ∀ u : Hy ℝ, Stop a c u → path g a x u ≈≫ ring z σ :=
  short h.init h.tiny (fun u hu => by
    obtain ⟨_,_,k⟩ := h.early hu
    exact ⟨_,_,k⟩)

lemma ring_lim (hu : Stop a c u) :
    path g a x u ≈≫ ring z σ := h.first.2 u hu

lemma second :
    Trip g a x uEnd ∧ ∀ u : Hy ℝ, Stop c uEnd u →
      ‖path g a x u - Ref.ray σ z u‖ ≺ 1 := by
  refine h.first.1.track_more (route_ray h.sign z) h.length ?_ (fun u hu => ?_)
  · exact close (h.ring_lim stop_right) (by rw [← Ref.ini]; exact ray_lim h.sign z h.cut)
  · obtain ⟨t,-,ht⟩ := shadowStop h.cut (Near.const uEnd) hu
    exact ⟨_,_,_,h.late hu ht,ray_lim h.sign z ht,(test_ref h.sign z ht).vec⟩

lemma trip : Trip g a x uEnd := h.second.1

lemma near (hu : Stop a uEnd u) (ht : u ≈≫ t) :
    path g a x u ≈≫ Ref.ray σ z t := by
  rcases splitStop c hu with l|r
  · rw [ht.unique (h.zero l), Ref.ini]
    exact h.ring_lim l
  · exact closer (ray_lim h.sign z ht) (h.second.2 _ r)

lemma check (hu : Stop a uEnd u) (ht : u ≈≫ t) :
    ∃ m ∈ Icc (0 : ℝ) 1, (t = 0 ∨ m = 0) ∧
      Test g u (path g a x u) (model m 0) t (Ref.ray σ z t) := by
  rcases splitStop c hu with l|r
  · rw [ht.unique (h.zero l), Ref.ini]
    obtain ⟨_,m,k⟩ := h.early l
    exact ⟨_,m,.inl rfl,k (h.ring_lim l)⟩
  · exact ⟨_,left_mem_Icc.mpr zero_le_one,.inr rfl,h.late r ht (h.near hu ht)⟩

variable {w : Hy State} {v : State}

lemma jac_early (hu : Stop a c u) (hw : w ≈≫ v) :
    variation g a x w u ≈≫ v :=
  h.first.1.jac_short h.tiny hw (fun _ hl => by
    obtain ⟨_,_,k⟩ := h.early hl
    exact whole (k (h.ring_lim hl)).mat) hu

lemma jac (hu : Stop a uEnd u) (ht : u ≈≫ t) (hw : w ≈≫ v) (hv : v.2 0 = 0) :
    variation g a x w u ≈≫ Ref.jac σ v t := by
  rcases splitStop c hu with l|r
  · rw [ht.unique (h.zero l), Ref.jac_ini hv]
    exact h.jac_early l hw
  refine closer (jac_lim h.sign v ht) (h.trip.jac_track (w:=w)
    h.between h.length (route_jac h.sign z v) ?_ (fun u hu => ?_) r)
  · exact close (h.jac_early stop_right hw)
      (by simpa only [Ref.jac_ini hv] using jac_lim h.sign v h.cut)
  · obtain ⟨s,-,hs⟩ := shadowStop h.cut (Near.const uEnd) hu
    have hl := (h.late hu hs (h.near (stop_of_right h.between hu) hs)).mat
    have hj := jac_lim h.sign v hs
    refine ⟨whole hl,?_⟩
    ugrow [h.length, close (hl.clm_apply hj) ((test_ref h.sign z hs).mat.clm_apply hj)]

end Ground

end Ground

/-! ## Projection onto the equator -/

def inject : Pair →L[ℝ] State :=
  LinearMap.toContinuousLinearMap
    { toFun := axial 0 0
      map_add' := by intros; vring
      map_smul' := by intro a x; rw [RingHom.id_apply]; vring }

def phasePoint (t : ℝ) : Pair := (Ref.v t, Ref.P t)

lemma phase_zero : phasePoint 0 = (1/3,P₀) := by
  simpa [Ref.ray, vp_axial, ring, phasePoint] using congrArg vp (Ref.ini 1 0)

lemma ready_phase (z σ t : ℝ) : Ready (axial z σ (phasePoint t)) := ready_axial z σ (Ref.Ppos t)

/-- Radial linearization matrix along reference state, with model mass m. -/
def radial (m t : ℝ) : Pair →L[ℝ] Pair :=
  vp.comp ((lin (model m 0) t (axial 0 1 (phasePoint t))).comp inject)

lemma radial_eq (m t : ℝ) (w : Pair) :
    radial m t w = vp (slope m 1 (phasePoint t) (axial 0 0 w)) := by
  unfold radial
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    lin_apply (model_sound _ _ _ (ready_phase ..)),
    deriv_axis _ (by norm_num : (1:ℝ)^2 = 1) (by exact Ref.Ppos t)]
  rfl

def κ : ℝ := P₀⁻¹^3
lemma κ_pos : 0 < κ := pow_pos (inv_pos.mpr P₀_pos) _

lemma radial_fst (m : ℝ) (w : Pair) :
    (radial m 0 w).1 = κ * w.2 + (1-m)/3*w.1 := by
  rw [radial_eq, vp_apply, phase_zero]
  vring

def impulse (t : ℝ) := vp (Ref.jac 1 (axial 0 0 (0,1)) t)

lemma impulse_ini : impulse 0 = (0,1) := by rw [impulse, Ref.jac_ini (by rfl), vp_axial]

lemma impulse_pos {t : ℝ} (ht : t ∈ Ioc 0 uEnd) : 0 < (impulse t).1 := Ref.kick_radial 1 ht

lemma impulse_deriv (t : ℝ) : HasDerivAt impulse (radial 0 t (impulse t)) t := by
  have e : (1:ℝ)^2 = 1 := by norm_num
  refine (vp.hasFDerivAt.comp_hasDerivAt _ (Ref.djac e 0 t (axial 0 0 (0,1)) t)).congr_deriv ?_
  rw [Ref.ray, deriv_axis _ e (by exact Ref.Ppos t), radial_eq]
  have h (w : State) (hw : w.2 0 = 0) : vp (slope 0 1 (phasePoint t) w) =
      vp (slope 0 1 (phasePoint t) (axial 0 0 (vp w))) := by
    simp [vp_apply, slope, axial, hw]
  exact h _ (by unfold Ref.jac; rfl)

section Axis

lemma axial_lim {q : Hy Pair} {p : Pair} {w : Hy ℝ} {z : ℝ}
    (hw : w ≈≫ z) (σ : ℝ) (hq : q ≈≫ p) :
    axial w σ q ≈≫ axial z σ p := by
  apply Near.map_nhds (f := fun x => axial x.1 σ x.2) (hw.prodMk hq)
  exact ((cd_vec3 contDiffAt_fst contDiffAt_snd.fst contDiffAt_const).prodMk
    (cd_vec3 contDiffAt_const contDiffAt_snd.snd contDiffAt_const)
    (n:=0)).continuousAt

variable {u : Hy ℝ} {t m : ℝ}

lemma impulse_lim (hu : u ≈≫ t) : impulse u ≈≫ impulse t :=
  hu.map_nhds (impulse_deriv t).continuousAt

lemma phase_lim (hu : u ≈≫ t) : phasePoint u ≈≫ phasePoint t :=
  (hu.map_nhds (Ref.dv t).continuousAt).prodMk (hu.map_nhds (Ref.dP t).continuousAt)

lemma radial_lim (m : ℝ) (hu : u ≈≫ t) : radial m u ≈≫ radial m t :=
  (test_model (Near.const m) (Near.const 0) hu
    (axial_lim (Near.const 0) 1 (phase_lim hu)) (ready_phase ..)).mat.map_nhds
      (f := fun L => vp.comp (L.comp inject))
      (continuousAt_const.clm_comp (continuousAt_id.clm_comp continuousAt_const))

attribute [local irreducible] radial phasePoint vector

/-- Near the equatorial reference, ignoring longitude. -/
def Tracks (x : Hy State) (σ t : ℝ) := ∃ z, x ≈≫ axial z σ (phasePoint t)

variable {x : Hy State} {σ : ℝ}

lemma Tracks.vp_lim (h : Tracks x σ t) : vp x ≈≫ phasePoint t := by
  obtain ⟨z,h⟩ := h
  exact (Near.const vp).clm_apply h

def away (σ : ℝ) (x : State) := off x - (σ,0,0)

def trim (σ : ℝ) (x : State) : State := axial (x.1 0) σ (vp x)

private def lift : (ℝ × ℝ × ℝ) →L[ℝ] State :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (vec3 0 0 w.2.1, vec3 w.1 0 w.2.2)
      map_add' := by intros; vring
      map_smul' := by intro a x; rw [RingHom.id_apply]; vring }

lemma trim_bound : ‖x - trim σ x‖ ≲ ‖away σ x‖ := by
  have e : Ev (x - trim σ x = lift (away σ x)) := .of_forall (by
    intro
    change x - trim σ x = (vec3 0 0 (away σ x).2.1, vec3 (away σ x).1 0 (away σ x).2.2)
    unfold away trim; rw [vp_apply, off_apply]; vring)
  vgrow [e]

/-- Comparison to an axisymmetric field f at time u, near both reference states. -/
structure Frame (g : Hy Form) (u : Hy ℝ) (f : Hy Form) (t m : ℝ) (E : Hy ℝ) : Prop where
  halo (σ z : ℝ) : Halo f u (model m 0) t (axial z σ (phasePoint t))
  error {x : Hy State} {σ : ℝ} : Tracks x σ t → ‖vector g (u,x) - vector f (u,x)‖ ≲ E
  sym {q : Hy Pair} : q ≈≫ phasePoint t →
    Ev (∀ᶠ y in 𝓝 (axis u 0 q.1), SymAxis f y)

def center (f : Form) (u σ : ℝ) (x : State) :=
  vector f (u,axial 0 σ (vp x))

def drive (f : Form) (u : ℝ) (x : State) := 2 * kick f u 0 (vp x).1

lemma Tracks.pos (hx : Tracks x σ t) : Ev (0 < (vp x).2) :=
  hx.vp_lim.snd.ev_pos (by unfold phasePoint; exact Ref.Ppos t)

namespace Frame

variable {g f : Hy Form} {E : Hy ℝ} (h : Frame g u f t m E)
include h

lemma project (hx : Tracks x σ t) :
    ‖vector g (u,x) - center f u σ x‖ ≲ ‖away σ x‖ + |E| := by
  have hp := hx.vp_lim
  have herr := h.error hx
  obtain ⟨z,hx⟩ := hx
  have ht : trim σ x ≈≫ axial z σ (phasePoint t) :=
    axial_lim (hx.fst.apply 0) σ hp
  have e : Ev (vector f (u,trim σ x) = center f u σ x) :=
    (h.sym hp).mono fun hs => rotate_vector hs _ _
  have b : ‖vector f (u,x) - center f u σ x‖ ≲ ‖away σ x‖ :=
    (((h.halo σ z).lip ht hx).trans trim_bound).congr (e.mono fun h => by rw [h]) (.of_forall rfl)
  ugrow [herr,b,triangle (vector g (u,x)) (vector f (u,x)) (center f u σ x)]

lemma off_bound (hx : Tracks x σ t) :
    ‖off (vector g (u,x))‖ ≲ ‖away σ x‖ + |E| := by
  have e : Ev (off (vector g (u,x)) = off (vector g (u,x) - center f u σ x)) := by
    filter_upwards [h.sym hx.vp_lim,hx.pos] with _ hs hp
    rw [map_sub, center, off_vector hs hp, sub_zero]
  vgrow [e,h.project hx]

variable {y : Hy State}

lemma sec {p q : Hy Pair} (hp : p ≈≫ phasePoint t) (hq : q ≈≫ phasePoint t) :
    ‖vp (vector f (u,axial 0 1 q) - vector f (u,axial 0 1 p)) -
      radial m t (q-p)‖ ≺₀ ‖q-p‖ := by
  have hn := (h.halo 1 0).sec
    (axial_lim (Near.const 0) 1 hp) (axial_lim (Near.const 0) 1 hq)
  have e (p q : Pair) : axial 0 1 q - axial 0 1 p = inject (q-p) := by
    change _ = axial 0 0 _
    vring
  simp only [e] at hn
  unfold radial
  simp only [ContinuousLinearMap.comp_apply, ← map_sub]
  vgrow [hn]

end Frame

end Axis

section Split

attribute [local irreducible] radial phasePoint vector

def gap (x y : State) := vp y - vp x

def driftGap (g : Form) (u : ℝ) (x y : State) := gap (vector g (u,x)) (vector g (u,y))

def noise (x y : State) := ‖away 1 x‖ + ‖away (-1) y‖

lemma noise_nn (x y : State) : 0 ≤ noise x y := by unfold noise; positivity

/-- Law for the separation of the two rays: response to the initial state plus
a kick F in momentum. The rate defect has an allowed error R. -/
def Law (d v : Hy Pair) (F R : Hy ℝ) (m t : ℝ) :=
  ∃ e : Hy ℝ, e ≺₀ ‖d‖ ∧ ‖v - radial m t d - (0,F)‖ ≲ |e| + |R|

variable {u : Hy ℝ} {t m : ℝ} {x y : Hy State}
  {g f : Hy Form} {E R : Hy ℝ}

lemma Frame.law (h : Frame g u f t m E)
    (hx : Tracks x 1 t) (hy : Tracks y (-1) t)
    (herr : E ≲ R) (hn : noise x y ≲ R) :
    Law (gap x y) (driftGap g u x y) (drive f u y) R m t := by
  have sec : ‖vp (center f u 1 y - center f u 1 x) - radial m t (gap x y)‖ ≺₀ ‖gap x y‖ :=
    h.sec hx.vp_lim hy.vp_lim
  have e : Ev (driftGap g u x y - radial m t (gap x y) - (0,drive f u y) =
      (vp (center f u 1 y - center f u 1 x) - radial m t (gap x y)) +
      (vp (vector g (u,y) - center f u (-1) y) - vp (vector g (u,x) - center f u 1 x))) := by
    filter_upwards [h.sym hy.vp_lim,hy.pos] with _ hs hp
    simp only [map_sub, center, driftGap, gap, drive, sign_vector hs hp]
    abel
  refine ⟨_,sec,?_⟩
  unfold noise at hn
  vgrow [e,herr,hn,h.project hx,h.project hy]

lemma Law.bound {d v : Hy Pair} {F : Hy ℝ} (h : Law d v F R m t) :
    ‖v‖ ≲ ‖d‖ + |F| + |R| := by
  obtain ⟨_,he,hv⟩ := h
  vgrow! [he,hv]

end Split

section Route

variable {g : Hy Form} {a b s u : Hy ℝ} {x y : Hy (ℝ → State)}

namespace Run

lemma route (h : Run g a b x) : Route a b x (fun u => vector g (u,x u)) := h

lemma part (h : Run g a b x) (hs : Stop a b s) (hu : Stop a b u) :
    Run g s u x := h.route.part hs hu

lemma solution (h : Run g a b x) {init : Hy State} (ha : Ev (x a = init))
    (k : ∀ u : Hy ℝ, Stop a b u → Ev (Sound g (u,x u))) :
    Trip g a init b ∧ Ev (path g a init b = x b) := by
  have hs : Ev (∀ t ∈ uIcc a b, Sound g (t,x t)) :=
    ev_forall.mpr fun t => ev_imp.mpr (k t)
  unfold Trip
  rw [← ev_and]
  filter_upwards [ha, hs, h.route.ev] with _ ha hs hd
  obtain ⟨tr,e⟩ := of_solution ha hs hd
  exact ⟨tr,by unfold path; exact congrArg Prod.snd e⟩

lemma split (hx : Run g a b x) (hy : Run g a b y) :
    Route a b (fun u => gap (x u) (y u)) (fun u => driftGap g u (x u) (y u)) :=
  (hy.route.clm vp).sub (hx.route.clm vp)

variable {E R : Hy ℝ} {σ : ℝ}

lemma away_bound (hx : Run g a b x) (l : b-a ≲ 1)
    (ha : ‖away σ (x a)‖ ≲ R) (e : (b-a)*E ≲ R)
    (h : ∀ u : Hy ℝ, Stop a b u →
      ∃ t m, Tracks (x u) σ t ∧ ∃ f : Hy Form, Frame g u f t m E)
    (hu : Stop a b u) : ‖away σ (x u)‖ ≲ R := by
  have r : Route a b (fun u => away σ (x u)) (fun u => off (vector g (u,x u))) :=
    (hx.route.clm off).sub_const (σ,0,0)
  refine r.bound_all ha (fun t ht => ?_) hu
  obtain ⟨_,_,hs,_,k⟩ := h t ht
  ugrow [k.off_bound hs,l,e]

lemma noise_bound (hx : Run g a b x) (hy : Run g a b y) (l : b-a ≲ 1)
    (ha : noise (x a) (y a) ≲ R) (e : (b-a)*E ≲ R)
    (h : ∀ u : Hy ℝ, Stop a b u →
      ∃ t m, Tracks (x u) 1 t ∧ Tracks (y u) (-1) t ∧ ∃ f : Hy Form, Frame g u f t m E)
    (hu : Stop a b u) : noise (x u) (y u) ≲ R := by
  unfold noise at ha ⊢
  refine .add (hx.away_bound l (by ugrow [ha]) e (fun t ht => ?_) hu)
    (hy.away_bound l (by ugrow [ha]) e (fun t ht => ?_) hu)
  all_goals obtain ⟨_,_,sx,sy,k⟩ := h t ht
  · exact ⟨_,_,sx,k⟩
  · exact ⟨_,_,sy,k⟩

end Run

end Route

section Reading

/-- Metric spatial-jet test against a model, in the halo of all equatorial
sites at radius given by reference time t. -/
structure Reading (g : Hy Form) (u : Hy ℝ) (t : ℝ) (m J E : Hy ℝ) : Prop where
  time : u ≈≫ t
  mass : Ev (m ∈ Icc 0 1)
  shift : J ≈≫ 0
  tiny : E ≺ 1
  read {x : Hy (V 3)} {z : ℝ} (h : x ≈≫ vec3 z (Ref.v t) 0) :
    Ev (ContDiffAt ℝ ∞ g (tx u x)) ∧ Test.error g (model m J) u x ≲ E

namespace Reading
open Ultra.Extensions

variable {g : Hy Form} {u m J E : Hy ℝ} {t l : ℝ} (h : Reading g u t m J E)
include h

lemma limit : ∃ l ∈ Icc (0 : ℝ) 1, m ≈≫ l := isCompact_Icc.exists_near h.mass

lemma halo (hl : m ≈≫ l) (σ z : ℝ) :
    Halo g u (model l 0) t (axial z σ (phasePoint t)) := by
  intro x hx
  obtain ⟨cd,e⟩ := h.read (z:=z) hx.fst
  exact (test_model hl h.shift h.time hx (ready_phase ..)).via cd (by ugrow [e,h.tiny])

lemma frame (hl : m ≈≫ l) : Frame g u (model m J) t l E where
  halo _ _ _ hx := test_model hl h.shift h.time hx (ready_phase ..)
  error _ := by
    rename_i x σ hx
    obtain ⟨z,hx⟩ := hx
    exact ((h.halo hl σ z hx).compare
      (test_model hl h.shift h.time hx (ready_phase ..))).trans (h.read (z:=z) hx.fst).2
  sym _ := .of_forall (near_model ..)

end Reading

lemma drive_zero (m u : ℝ) (x : State) : drive (model m 0) u x = 0 := by
  simp [drive, model_kick]

end Reading

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Ray
