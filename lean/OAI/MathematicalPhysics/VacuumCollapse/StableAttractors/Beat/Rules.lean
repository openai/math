module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Transfer
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcMetaSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcTighten
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcArchBack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDComplex
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Germ

/-!
# Beat algebra rules for applications

* Fixed fields (`Tells` ordinary real smooth; `Hears` distributions):
  canonical images, slow and reflecting identity even at principal order.
  We recover them from constant cubes and from corner values.
* Pullback `air` into a product neighborhood (for the analysis in phase space).
* Localized extension of elements of given order.
* Inverting 1 − v·d with lower-order v on slow strong fields.
* `Pitch`: phase, frequency and carrier.
* `Seeds`: leading value when there is a fixed complex leading amplitude.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open scoped Sat.Tactic

open Filter Topology Weak
open scoped Room Accelerate

variable {E ι : Type} [Fintype ι] [Room E ι]
  {K : Scale} {S T : Set E} {l : Step K} {α : Jet (A K S)}
  {x : E} {a b : A K S} {m n : ℝ}

attribute [local instance low] Axes.finiteDimensional

/-! ## Fixed fields -/

def Tells (f : E → ℝ) (a : A K S) : Prop := Shows (fun x => f x) a

def Hears (u : 𝒲 (E → ℝ)) (a : A K S) : Prop := WShows (fun x => u x) a

@[no_expose] def tell (K : Scale) (S : Set E) (f : E → ℝ) : A K S :=
  embed K S ⟨fun x => f x, 0⟩

@[no_expose] def hear (K : Scale) (S : Set E) (u : 𝒲 (E → ℝ)) : A K S :=
  embed K S ⟨0, fun x => u x⟩

section

variable {f g : E → ℝ} {u v : 𝒲 (E → ℝ)}

namespace Tells

theorem shows (h : Tells f a) : Shows (fun x => f x) a := h

theorem unique (h : Tells f a) (k : Tells f b) : a = b := h.shows.unique k.shows

theorem res (h : Tells f a) (hi : T ⊆ S) : Tells f (res hi a) :=
  h.shows.res hi

theorem zero : Tells (fun _ => 0) (0 : A K S) := by
  simp only [Tells, Complex.ofReal_zero]
  exact .zero

theorem add (h : Tells f a) (k : Tells g b) :
    Tells (fun x => f x + g x) (a+b) := by
  simp only [Tells, Complex.ofReal_add]
  exact h.shows.add k.shows

theorem neg (h : Tells f a) : Tells (fun x => -f x) (-a) := by
  simp only [Tells, Complex.ofReal_neg]; exact h.shows.neg

theorem sub (h : Tells f a) (k : Tells g b) :
    Tells (fun x => f x - g x) (a-b) := by
  simp only [Tells, Complex.ofReal_sub]; exact h.shows.sub k.shows

theorem d (h : Tells f a) (i) : Tells (pd i f) (d i a) := by
  simpa only [Tells, pd_ofReal] using h.shows.d i

theorem sum {ι : Type*} [Fintype ι] {f : ι → E → ℝ} {a : ι → A K S}
    (h : ∀ i, Tells (f i) (a i)) :
    Tells (fun x => ∑ i, f i x) (∑ i, a i) := by
  simp only [Tells, Complex.ofReal_sum]
  exact Shows.sum (fun i => (h i).shows)

end Tells

namespace Hears

theorem shows (h : Hears u a) : WShows (fun x => u x) a := h

theorem unique (h : Hears u a) (k : Hears u b) : a = b := h.shows.unique k.shows

theorem res (h : Hears u a) (hi : T ⊆ S) : Hears u (res hi a) :=
  h.shows.res hi

theorem zero : Hears (fun _ => 0) (0 : A K S) := by
  simp only [Hears, Complex.ofReal_zero]
  exact .zero

theorem add (h : Hears u a) (k : Hears v b) :
    Hears (fun x => u x + v x) (a+b) := by
  simp only [Hears, Complex.ofReal_add]
  exact h.shows.add k.shows

theorem neg (h : Hears u a) : Hears (fun x => -u x) (-a) := by
  simp only [Hears, Complex.ofReal_neg]; exact h.shows.neg

theorem sub (h : Hears u a) (k : Hears v b) :
    Hears (fun x => u x - v x) (a-b) := by
  simp only [Hears, Complex.ofReal_sub]; exact h.shows.sub k.shows

theorem d (h : Hears u a) (i) : Hears (pd i u) (d i a) := by
  simpa only [Hears, pd_ofReal] using h.shows.d i

theorem sum {ι : Type*} [Fintype ι] {u : 𝒲 (ι → E → ℝ)} {a : ι → A K S}
    (h : ∀ i, Hears (u i) (a i)) :
    Hears (fun x => ∑ i, u i x) (∑ i, a i) := by
  simp only [Hears, Complex.ofReal_sum]
  exact WShows.sum (fun i => (h i).shows)

end Hears

theorem Tells.one : Tells (fun _ => 1) (1 : A K S) := by
  simp only [Tells, Complex.ofReal_one]; exact .one

theorem Tells.mul (h : Tells f a) (k : Tells g b) :
    Tells (fun x => f x * g x) (a*b) := by
  simp only [Tells, Complex.ofReal_mul]; exact h.shows.mul k.shows

theorem Hears.mul_left (k : Hears u b) (h : Tells f a) :
    Hears (fun x => f x * u x) (a*b) := by
  simp only [Hears, Complex.ofReal_mul]; exact k.shows.mul_left h.shows

theorem Hears.mul_right (k : Hears u b) (h : Tells f a) :
    Hears (fun x => u x * f x) (b*a) := by
  simpa only [mul_comm a b, mul_comm (f _)] using k.mul_left h

theorem Tells.rat (q) :
    Tells (fun _ => algebraMap ℚ ℝ q) (algebraMap ℚ (A K S) q) := by
  have e : ((algebraMap ℚ ℝ q : ℝ) : ℂ) = algebraMap ℚ ℂ q := by simp
  simp only [Tells, e]
  exact Stage.Rel.rat q

theorem along_forall {p : E → Prop} :
    (∀ᶠ U in along S, ∀ x ∈ U, p x) ↔ ∀ᶠ x in 𝓝ˢ S, p x := by
  rw [along_iff, eventually_nhdsSet_iff_forall]
  refine forall₂_congr fun x _ => ⟨fun h => ?_, fun h =>
    (patches_subset h).mono fun _ hi _ hx => hi hx⟩
  obtain ⟨U, ho, hx, h⟩ := get_patch h
  exact eventually_of_mem (ho.mem_nhds hx) h

theorem Tells.congr (h : Tells f a) (he : f =ᶠ[𝓝ˢ S] g) : Tells g a :=
  h.shows.congr ((along_forall.mpr he).mono fun _ h =>
    Ev.all (fun hx => congrArg Complex.ofReal (h _ hx)))

theorem Hears.congr (h : Hears u a) (he : WEqOn u v S) : Hears v a := by
  apply h.shows.congr
  have hh := along_forall.mpr (eventually_nhdsSet_iff_forall.mpr fun x hx => (he x hx).near)
  exact hh.mono fun _ h => Ev.all (fun x hx => (h x hx).clm Complex.ofRealCLM)

theorem tells (K : Scale) (hf : ∀ᶠ x in 𝓝ˢ S, CAt ⊤ f x) : Tells f (tell K S f) :=
  Shows.mk (along_iff.mpr fun _ hx => (Bound.near K (hf.filter_mono (nhds_le_nhdsSet hx))).mono
    fun _ h => ((h.clm Complex.ofRealCLM).cap zero_le_one).poly)

theorem hears (K : Scale) (hu : WOn u S) : Hears u (hear K S u) :=
  WShows.mk (along_iff.mpr fun x hx => (WBound.near K ((hu x hx).clm Complex.ofRealCLM)).mono
    fun _ h => h.1)

theorem Shows.reg {p : E → ℂ} (h : Shows p a) : ∀ᶠ x in 𝓝ˢ S, CAt ⊤ p x :=
  along_forall.mp (h.poly.mono fun _ h => eventually_const.mp h.smooth)

theorem Shows.slow {p : E → ℂ} (h : Shows p a) : Slow a :=
  h.low.mpr (along_iff.mpr fun _ hx => Bound.near K (eventually_nhdsSet_iff_forall.mp h.reg _ hx))

theorem Tells.reg (h : Tells f a) : ∀ᶠ x in 𝓝ˢ S, CAt ⊤ f x :=
  h.shows.reg.mono fun _ h => h.clm Complex.reCLM

theorem Hears.reg (h : Hears u a) : WOn u S := by
  intro x hx
  obtain ⟨U, ho, hx, h⟩ := get_patch (along_iff.mp h.shows.poly x hx)
  exact ((eventually_const.mp h.valid).wAt (ho.mem_nhds hx)).clm Complex.reCLM

theorem Tells.fixed (h : Tells f a) : pr a = a := h.shows.fixed

theorem Hears.null (h : Hears u a) : pr a = 0 := h.shows.null

theorem Tells.slow (h : Tells f a) : Slow a :=
  h.shows.slow

theorem Hears.slow (h : Hears u a) : Slow a :=
  h.shows.low.mpr (along_iff.mpr fun x hx =>
    (WBound.near K ((h.reg x hx).clm Complex.ofRealCLM)).mono fun _ h => h.2)

theorem Tells.detect (h : Tells f a) (hl : Low lo a) : f =ᶠ[𝓝ˢ S] 0 :=
  along_forall.mp ((h.shows.low.mp hl).mono fun _ h _ hx =>
    by_contra fun hn => lo_neg.not_ge
      ((K.const_mag (Complex.ofReal_ne_zero.mpr hn)).lo.le (h.val (Ev.all hx))))

theorem Hears.detect (h : Hears u a) (hl : Low lo a) : WEqOn u 0 S := by
  intro x hx
  obtain ⟨U, ho, hx, h⟩ := get_patch (along_iff.mp (h.shows.low.mp hl) x hx)
  exact (h.detect le_rfl lo_neg (ho.mem_nhds hx)).clm Complex.reCLM

theorem Tells.eq (h : Tells f a) (g' : Tells g b) : a = b ↔ f =ᶠ[𝓝ˢ S] g := by
  refine ⟨fun e => ?_, fun e => (h.congr e).unique g'⟩
  exact ((h.sub g').detect (by rw [e, sub_self]; exact .zero)).mono fun _ => sub_eq_zero.mp

theorem Hears.eq (h : Hears u a) (g : Hears v b) : a = b ↔ WEqOn u v S := by
  refine ⟨fun e x hx => ?_, fun e => (h.congr e).unique g⟩
  have hd : WEq (u-v) 0 x := (h.sub g).detect (by rw [e, sub_self]; exact .zero) x hx
  simpa only [sub_add_cancel, zero_add] using hd.add (g.reg x hx).refl

theorem Tells.inv (h : Tells f a) (hn : ∀ x ∈ S, f x ≠ 0) :
    ∃ b, Tells (fun x => (f x)⁻¹) b ∧ a*b = 1 := by
  have hn' := eventually_nhdsSet_iff_forall.mpr fun x hx =>
    (eventually_nhdsSet_iff_forall.mp h.reg x hx).self_of_nhds.continuousAt.eventually_ne (hn x hx)
  have g := tells K ((h.reg.and hn').mono fun _ h => h.1.inv h.2)
  exact ⟨_, g, ((h.mul g).eq .one).mpr (hn'.mono fun _ => mul_inv_cancel₀)⟩

theorem Tells.tx (h : Tells f a) (l : Step K) : Tx l (fun _ _ => f) (jin a) :=
  .constant h

theorem Hears.rx (h : Hears u a) (l : Step K) : Rx l (fun _ _ => u) (jin a) :=
  .constant h

end

variable {f : ℋ (Cube (E → ℝ))} {u : ℋ (𝒲 (Cube (E → ℝ)))}

theorem Tx.tells (hf : Tx l f α) {g : E → ℝ}
    (he : Wide S (fun x => f none none x = g x)) : Tells g (jb α) :=
  (hf.corner none none).congr (Eventually.mono he fun _ h => h.mono fun h x hx =>
    congrArg Complex.ofReal (h x hx))

theorem Rx.hears (hu : Rx l u α) {v : 𝒲 (E → ℝ)}
    (he : Wide S (WEq (u none none) v)) : Hears v (jb α) :=
  (hu.corner none none).congr (Eventually.mono he fun _ h => h.mono fun h x hx =>
    (h x hx).clm Complex.ofRealCLM)

section

/-! ## Pullback to phase space -/

variable {F κ : Type} [Fintype κ] [Room F κ]
  {P Q : Set (E × F)} {r : Raw E}

/-- `Raw.air`: pullback by `Prod.fst`. -/
def Raw.air : Raw E →+* Raw (E × F) where
  toFun r := ⟨fun z => r.f z.1, fun z => r.w z.1⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

abbrev Above (P : Set (E × F)) (S : Set E) := Set.MapsTo Prod.fst P S

theorem along_above {p : Set E → Prop} {q : Set (E × F) → Prop} (h : Above P S)
    (hp : ∀ᶠ U in along S, p U)
    (hi : ∀ {U}, p U → ∀ {V : Set F}, IsCompact V → ∀ {W}, W ⊆ U ×ˢ V → q W) :
    ∀ᶠ W in along P, q W := by
  refine along_iff.mpr fun z hz => ?_
  obtain ⟨U, ho, hz, hU⟩ := get_patch (along_iff.mp hp _ (h hz))
  obtain ⟨V, hV, hc⟩ := exists_compact_mem_nhds z.2
  exact (patches_subset (prod_mem_nhds (ho.mem_nhds hz) hc)).mono fun _ hw => hi hU hV hw

theorem patch_below {p : Set E → Prop} {q : Set (E × F) → Prop} {z : E × F}
    (hq : ∀ᶠ W in patches z, q W)
    (hi : ∀ {U}, IsOpen U → ∀ {V : Set F}, V ∈ 𝓝 z.2 →
      ∀ {W}, q W → U ×ˢ V ⊆ W → p U) : ∀ᶠ U in patches z.1, p U := by
  obtain ⟨W, ho, hz, hW⟩ := get_patch hq
  obtain ⟨U, hU, V, hV, h⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds hz)
  filter_upwards [patches_open z.1, patches_subset hU] with U ho hs
  exact hi ho hV hW ((Set.prod_mono hs le_rfl).trans h)

theorem Good.air (hr : Good K S r) (h : Above P S) : Good K P (Raw.air r) :=
  along_above h hr fun ⟨⟨_, hf⟩, _, hw⟩ _ hc _ hs =>
    ⟨(hf.lift.mono hs).poly, ((hw.lift hc).mono hs).poly⟩

theorem Dust.air (hr : Dust K S r) (h : Above P S) : Dust K P (Raw.air r) :=
  along_above h hr fun ⟨hf, hw⟩ _ hc _ hs =>
    ⟨fun m => (hf m).lift.mono hs, fun m => ((hw m).lift hc).mono hs⟩

theorem Raw.Low.air (hr : Raw.Low K S m r) (h : Above P S) : Raw.Low K P m (Raw.air r) :=
  along_above h hr fun ⟨hf, hw⟩ _ hc _ hs => ⟨hf.lift.mono hs, (hw.lift hc).mono hs⟩

private theorem respects_air (h : Above P S) : (stage K S).Respects (stage K P) Raw.air where
  ok _ g := stage_ok.mpr ((stage_ok.mp g).air h)
  small _ g := stage_small.mpr ((stage_small.mp g).air h)

@[no_expose] def air (h : Above P S) : A K S →+* A K P :=
  (respects_air h).map

theorem Stage.Rel.air (hr : Rep r a) (h : Above P S) : Rep (Raw.air r) (air h a) :=
  hr.map (respects_air h)

theorem Low.air (ha : Low m a) (h : Above P S) : Low m (air h a) :=
  (a.rel.air h).low.mpr (Raw.Low.air ha h)

theorem Low.of_air {h : Above P S} (ha : Low m (Beat.air h a))
    (hs : Set.SurjOn Prod.fst P S) : Low m a := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := hs hx
  refine patch_below (along_iff.mp ((a.rel.air h).low.mp ha) z hz) ?_
  exact fun ho _ hv _ hw hi => ⟨Bound.of_lift (hw.1.mono hi) ⟨_, mem_of_mem_nhds hv⟩,
    WBound.of_lift (hw.2.mono hi) ho hv le_rfl⟩

theorem zero_of_air {h : Above P S} (ha : air h a = 0)
    (hs : Set.SurjOn Prod.fst P S) : a = 0 := by
  rw [a.rel.eq_zero, stage_small]
  intro x hx
  obtain ⟨z, hz, rfl⟩ := hs hx
  refine patch_below (along_iff.mp (stage_small.mp ((a.rel.air h).eq_zero.mp ha)) z hz) ?_
  exact fun ho _ hv _ hw hi => ⟨fun m => Bound.of_lift ((hw.1 m).mono hi) ⟨_, mem_of_mem_nhds hv⟩,
    fun m => WBound.of_lift ((hw.2 m).mono hi) ho hv zero_le_one⟩

theorem inj_air (h : Above P S) (hs : Set.SurjOn Prod.fst P S) :
    Function.Injective (air (K := K) h) :=
  fun _ _ e => sub_eq_zero.mp (zero_of_air ((map_sub _ _ _).trans (sub_eq_zero.mpr e)) hs)

theorem Shows.air {f : ℋ (E → ℂ)} (hf : Shows f a) (h : Above P S) :
    Shows (fun z => f z.1) (air h a) := hf.rep.air h

theorem WShows.air {u : ℋ (𝒲 (E → ℂ))} (hu : WShows u a) (h : Above P S) :
    WShows (fun z => u z.1) (air h a) := hu.rep.air h

theorem Tells.air {f : E → ℝ} (hf : Tells f a) (h : Above P S) :
    Tells (fun z => f z.1) (air h a) := hf.shows.air h

theorem Hears.air {u : 𝒲 (E → ℝ)} (hu : Hears u a) (h : Above P S) :
    Hears (fun z => u z.1) (air h a) := hu.shows.air h

theorem Extract.air {p : Cube (Raw E)} (hp : Extract l p α) (h : Above P S) :
    Extract l (fun i j => Raw.air (p i j)) (jmap (air h) α) :=
  hp.map _ _ ((shows_eye.air h).unique shows_eye) (fun _ _ => rfl) (fun _ _ g => g.air h)

theorem Tx.air (hf : Tx l f α) (h : Above P S) :
    Tx l (fun i j z => f i j z.1) (jmap (air h) α) := hf.raw.air h

theorem Rx.air (hu : Rx l u α) (h : Above P S) :
    Rx l (fun i j z => u i j z.1) (jmap (air h) α) := hu.raw.air h

theorem air_d (h : Above P S) (i : ι) (a : A K S) :
    air h (d i a) = d (Sum.inl i) (air h a) :=
  ((a.rel.d i).air h).eqOn ((a.rel.air h).d _)
    ((a.rel.air h).diff.mono fun _ h => h.mono fun h =>
      ⟨fun _ hz => (pd_inl i (h _ hz).1).symm, fun hz => (pd_inl i (h _ hz).2).symm⟩)

theorem air_ground (h : Above P S) (i : κ) (a : A K S) :
    d (Sum.inr i) (air h a) = 0 :=
  ((a.rel.air h).d _).eqOn .zero
    ((a.rel.air h).diff.mono fun _ h => h.mono fun h =>
      ⟨fun z hz => (pd_inr i (h _ hz).1).trans (pd_const i (a.rep.f z.1)),
       fun {_} {z} hz => (pd_inr i (h _ hz).2).trans (pd_const i (a.rep.w z.1))⟩)

theorem air_res (h : T ⊆ S) (g : Above P T) (a : A K S) :
    air g (res h a) = air (g.mono_right h) a :=
  ((a.rel.res h).air g).unique (a.rel.air _)

theorem res_air (h : Q ⊆ P) (g : Above P S) (a : A K S) :
    res h (air g a) = air (g.mono_left h) a :=
  ((a.rel.air g).res h).unique (a.rel.air _)

theorem air_pr (h : Above P S) (a : A K S) : air h (pr a) = pr (air h a) :=
  (a.rel.project.air h).unique (a.rel.air h).project

@[simp] theorem air_powK (h : Above P S) (m) : air h (powK m : A K S) = powK m :=
  ((shows_powK m).air h).unique (shows_powK m)

end

/-! ## Extension off a compact set -/

theorem low_here : Low m a ↔ ∀ x (hx : x ∈ S), Low m (here hx a) := by
  refine ⟨fun ha _ _ => ha.res _, fun h x hx => ?_⟩
  have g := (a.rel.res _).low.mp (h x hx)
  exact along_point (S := {x}) rfl g

/-- Supported in P as a section along S. -/
def Localized (P : Set E) (a : A K S) : Prop :=
  ∀ x (hx : x ∈ S), x ∉ P → here hx a = 0

variable {P U : Set E}

theorem Localized.project (ha : Localized P a) : Localized P (pr a) :=
  fun _ hx hi => (res_pr _ _).trans ((congrArg pr (ha _ hx hi)).trans (map_zero _))

theorem Localized.tangent (ha : Localized P a) : Localized P (wk a) :=
  fun _ _ hi => by rw [wk_def, map_sub, ha _ _ hi, ha.project _ _ hi, sub_self]

theorem res_wk (h : T ⊆ S) (a : A K S) : res h (wk a) = wk (res h a) := by
  rw [wk_def, map_sub, res_pr, wk_def]

/-- Extend by cutoff, preserving specified order. -/
theorem Low.extend (hl : Low m a) (hc : IsCompact S) (hi : S ⊆ T) (hP : P ∈ 𝓝ˢ S) :
    ∃ b, Beat.res hi b = a ∧ Localized P b ∧ Low m b := by
  let V := {x | Good K {x} a.rep ∧ Raw.Low K {x} m a.rep}
  have hV : V ∈ 𝓝ˢ S := by
    simp only [V, Good, Raw.Low, along_singleton]
    exact mem_nhdsSet_iff_forall.mpr fun x hx =>
      (patches_near (along_iff.mp a.rel.good x hx)).and (patches_near (along_iff.mp hl x hx))
  obtain ⟨φ, ht, he⟩ := exists_test_one hc
    (show S ⊆ interior (V ∩ P) from subset_interior_iff_mem_nhdsSet.mpr (inter_mem hV hP))
  have htell (U) := tells K (S := U) (f := φ) (Eventually.of_forall fun _ => ht.smooth.contDiffAt)
  let r := Raw.mk (fun x => φ x) 0 * a.rep
  have hs : Rep r a := by
    have g : tell K S φ = 1 := ((htell S).eq .one).mpr (eventually_nhdsSet_iff_forall.mpr he)
    simpa only [g, one_mul] using (htell S).shows.rep.mul a.rel

  have localize x : ∃ b : A K {x}, Rep r b ∧ (x ∉ P → b = 0) ∧ Low m b := by
    by_cases hx : x ∈ V ∩ P
    · exact ⟨_, (htell _).shows.rep.mul hx.1.1.rep, fun hn => (hn hx.2).elim,
        (hx.1.1.rep.low.mpr hx.1.2).mul_left (htell _).slow⟩
    · refine ⟨0, rep_zero_iff.mpr (Dust.zeroOn ?_), fun _ => rfl, .zero⟩
      have hz := notMem_tsupport_iff_eventuallyEq.mp (mt (@ht.supp x) hx)
      rw [along_singleton]
      refine (patches_subset hz).mono fun _ hi => Ev.all ?_
      have h (y) (hy : y ∈ _) : φ y = 0 := hi hy
      intro
      exact ⟨fun y hy => by simp [r, h y hy], fun {_} {y} hy => by simp [r, h y hy]⟩
  choose b hb z lb using localize
  have hg : Good K T r := fun x _ => along_point (S := {x}) rfl (hb x).good
  have e x (hx : x ∈ T) : here hx (embed K T r) = b x := (hg.rep.res _).unique (hb x)
  exact ⟨_, (hg.rep.res hi).unique hs, fun x hx hn => (e x hx).trans (z x hn),
    low_here.mpr fun x hx => (e x hx).symm ▸ lb x⟩

theorem Low.extend_pr {a : A K {x}} (hl : Low m a) (ha : pr a = a)
    (hx : x ∈ S) (hP : P ∈ 𝓝 x) :
    ∃ b, here hx b = a ∧ Localized P b ∧ pr b = b ∧ Low m b :=
  let ⟨b, e, h, g⟩ := hl.extend isCompact_singleton (Set.singleton_subset_iff.mpr hx)
    (P := P) (by rwa [nhdsSet_singleton])
  ⟨pr b, by rw [here, res_pr, e, ha], h.project, pr_pr b, g.project⟩

theorem Low.extend_wk {a : A K {x}} (hl : Low m a) (ha : pr a = 0)
    (hx : x ∈ S) (hP : P ∈ 𝓝 x) :
    ∃ b, here hx b = a ∧ Localized P b ∧ pr b = 0 ∧ Low m b :=
  let ⟨b, e, h, g⟩ := hl.extend isCompact_singleton (Set.singleton_subset_iff.mpr hx)
    (P := P) (by rwa [nhdsSet_singleton])
  ⟨wk b, by rw [here, res_wk, e, wk_of ha], h.tangent, pr_wk b, g.tangent⟩

/-! ## Geometric sum for a lower-order vector field

Local estimates at all orders don't suffice to deduce negligibility
in `A`: near each point we need all orders simultaneously on some
fixed patch. Saturate on a countable basis. Keep support as well:
wherever the source is negligible, the sum is negligible too,
by iterating the equation there on a fixed patch.
-/

private theorem sat_bound : Sat (Bound K U n m (V := ℂ)) := by
  have h : Sat fun p : ℋ (E → ℂ) => Ev (COn ⊤ p U) ∧ ∀ x : ℋ E, Ev (x ∈ U) →
      K.g.Sym ⊤ p x (fun _ => K.val ^ n) (K.val ^ m) := by sati
  exact h.iff fun _ => ⟨fun ⟨h, g⟩ => ⟨h, g⟩, fun h => ⟨h.1, h.2⟩⟩

section

open TopologicalSpace

private def adv (v : ι → E → ℂ) (p : E → ℂ) : E → ℂ :=
  fun x => ∑ i, v i x * pd i p x

variable {w : ℋ (ι → E → ℂ)} {p : ℋ (E → ℂ)}

private theorem adv_bound (hw : ∀ i, Bound K U 0 (-1) (w i)) (hp : Bound K U 0 m p) :
    Bound K U 0 (-1+m) (adv w p) :=
  Bound.sum _ fun i _ => (hw i).mul ((hp.pd i).inc (add_zero _).le)

private theorem adv_shows {v : ι → A K S} (hw : ∀ i, Shows (w i) (v i)) (hp : Shows p a) :
    Shows (adv w p) (∑ i, v i * d i a) :=
  Shows.sum fun i => (hw i).mul (hp.d i)

attribute [local sat_rule] sat_bound

private theorem adv_sum (K : Scale) (w : ℋ (ι → E → ℂ)) (p : ℋ (E → ℂ)) :
    ∃ q : ℋ (E → ℂ), ∀ U ∈ countableBasis E,
      (∀ i, Bound K U 0 (-1) (w i)) → Bound K U 0 0 p →
      Bound K U 0 0 q ∧ Tiny K U (p + adv w q - q) ∧ (Tiny K U p → Tiny K U q) := by
  let P (a : ℝ) (q : ℋ (E → ℂ)) :=
    ∀ U : countableBasis E,
      (∀ i, Bound K U.1 0 (-1) (w i)) → Bound K U.1 0 0 p →
      Bound K U.1 0 0 q ∧ Bound K U.1 0 a (p + adv w q - q)
  have : Countable (countableBasis E) := (countable_countableBasis E).to_subtype
  suffices ∃ q, ∀ a, P a q by
    obtain ⟨q, hq⟩ := this
    refine ⟨q, fun U hu hw hp => ?_⟩
    have g (a) := hq a ⟨_, hu⟩ hw hp
    refine ⟨(g 0).1, fun a => (g a).2.cap zero_le_one, fun h a => ?_⟩
    -- Support: q = p + adv(q) - error. If p is tiny, improve the bound on q.
    refine Bound.cap (arch_back (fun b => Bound K U 0 b q) zero_lt_one 0
      (fun _ hb => (g 0).1.inc hb) (fun b _ ih => ?_)) zero_le_one
    simpa using ((h.bound.add ((adv_bound hw ih).inc (by linarith only))).sub (g b).2)
  refine Sat.tighten P zero_lt_one (by unfold P; sati) (fun h le U hw hp =>
    (h U hw hp).imp_right fun z => z.inc le) ?_ ?_ (b := -1)
  · exact ⟨p, fun U hw hp => ⟨hp, by simpa using adv_bound hw hp⟩⟩
  · intro a q _ ih
    refine ⟨p + adv w q, fun U hw hp => ?_⟩
    obtain ⟨hq, he⟩ := ih U hw hp
    have h := hp.add ((adv_bound hw hq).inc (by linarith only))
    refine ⟨h, ((adv_bound hw he).inc (by linarith only)).congr
      ((isBasis_countableBasis E).isOpen U.2) ?_⟩
    evt [hq.smooth, h.smooth] with hq h
    intro x hx
    rw [add_sub_add_left_eq_sub]
    simp only [Pi.sub_apply, adv, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_sub]
    exact congrArg _ (pd_sub i ((h x hx).diff le_top) ((hq x hx).diff le_top))

private theorem basis_patch {p : Set E → Prop} (h : ∀ᶠ U in patches x, p U) :
    ∃ U ∈ countableBasis E, U ∈ 𝓝 x ∧ p U := by
  obtain ⟨V, hv, hp⟩ := patches_iff.mp h
  have b := isBasis_countableBasis E
  obtain ⟨U, hu, hx, i⟩ := b.mem_nhds_iff.mp hv
  exact ⟨U, hu, (b.isOpen hu).mem_nhds hx, hp _ i (b.isOpen hu)⟩

variable {v : ι → A K S}

private theorem shows_proj (ha : pr a = a) : Shows a.rep.f a := by
  have h := a.rel.shows; rwa [ha] at h

/-- Solve (1 − v·d)b = a for slow strong data, by summing asymptotically. -/
theorem adv_exists (ha : pr a = a) (ga : Slow a)
    (hv : ∀ i, pr (v i) = v i) (gv : ∀ i, Low (-1) (v i)) :
    ∃ b, pr b = b ∧ Slow b ∧ b = a + ∑ i, v i * d i b ∧
      ∀ x (hx : x ∈ S), here hx a = 0 → here hx b = 0 := by
  let p : ℋ (E → ℂ) := a.rep.f
  let w : ℋ (ι → E → ℂ) := fun i => (v i).rep.f
  have sa := shows_proj ha
  have sv i := shows_proj (hv i)
  have g := (sa.low.mp ga).and (eventually_all.mpr fun i => (sv i).low.mp (gv i))
  obtain ⟨q, h⟩ := adv_sum K w p
  have near : ∀ᶠ U in along S, Bound K U 0 0 q ∧ Tiny K U (p + adv w q - q) := by
    intro x hx
    obtain ⟨U, b, o, u, v⟩ := basis_patch (along_iff.mp g x hx)
    obtain ⟨d, e, _⟩ := h U b v u
    exact (patches_subset o).mono fun _ i => ⟨d.mono i, e.mono i⟩
  have t := Shows.mk (near.mono fun _ u => (u.1.cap zero_le_one).poly)
  obtain ⟨hn, eq⟩ := eventually_and.mp near
  refine ⟨_, t.fixed, t.low.mpr hn,
    (((sa.add (adv_shows sv t)).eq t).mpr eq).symm, fun x hx z => ?_⟩
  have hz := Shows.zero_iff.mp (z ▸ sa.res (Set.singleton_subset_iff.mpr hx))
  rw [along_singleton] at hz
  obtain ⟨U, b, o, hp, u, v⟩ := basis_patch (hz.and (along_iff.mp g x hx))
  apply (t.res _).unique
  rw [Shows.zero_iff, along_singleton]
  exact (patches_subset o).mono fun _ i => ((h U b v u).2.2 hp).mono i

end

/-! ## Carriers -/

section

/-- Frequency and carriers in the algebra for phase φ. -/
structure Pitch (φ : E → ℝ) (k : ι → A K S) (e g : A K S) : Prop where
  reg : ∀ᶠ x in 𝓝ˢ S, CAt ⊤ φ x
  freq (i : ι) : Tells (pd i φ) (k i)
  plus : Shows (fun x => chirp K.val (φ x)) e
  minus : Shows (fun x => chirp K.val (-φ x)) g

variable {φ ψ : E → ℝ} {k l' : ι → A K S} {e g e' g' : A K S}

namespace Pitch

theorem get (K : Scale) (hf : ∀ᶠ x in 𝓝ˢ S, CAt ⊤ φ x) :
    ∃ (k : ι → A K S), ∃ e g, Pitch φ k e g :=
  ⟨_, _, _, hf, fun i => (tells K hf).d i,
    Shows.mk (along_iff.mpr fun _ hx =>
      (Bound.near K (hf.filter_mono (nhds_le_nhdsSet hx))).mono fun _ h =>
        (h.chirp K.val_mag.bd zero_le_one).poly),
    Shows.mk (along_iff.mpr fun _ hx =>
      (Bound.near K (hf.filter_mono (nhds_le_nhdsSet hx))).mono fun _ h =>
        (h.neg.chirp K.val_mag.bd zero_le_one).poly)⟩

theorem closed (p : Pitch φ k e g) (i j) : d i (k j) = d j (k i) :=
  (((p.freq j).d i).eq ((p.freq i).d j)).mpr
    (p.reg.mono fun _ r => pd_comm _ _ (r.lower le_top))

theorem res (h : Pitch φ k e g) (hi : T ⊆ S) :
    Pitch φ (fun i => res hi (k i)) (res hi e) (res hi g) :=
  ⟨h.reg.filter_mono (nhdsSet_mono hi), fun i => (h.freq i).res hi, h.plus.res hi, h.minus.res hi⟩

theorem cancel (h : Pitch φ k e g) : g*e = 1 :=
  (h.minus.mul h.plus).eqOn Shows.one
    (Eventually.of_forall fun _ => Ev.all fun _ => by
      simp only [← chirp_add, neg_add_cancel, chirp_zero])

theorem add (h : Pitch φ k e g) (h' : Pitch ψ l' e' g') :
    Pitch (φ+ψ) (k+l') (e*e') (g*g') := by
  refine ⟨(h.reg.and h'.reg).mono (fun _ h => h.1.add h.2), fun i => ?_, ?_, ?_⟩
  · exact ((h.freq i).add (h'.freq i)).congr ((h.reg.and h'.reg).mono fun _ h =>
      (pd_add i (h.1.diff le_top) (h.2.diff le_top)).symm)
  · simpa only [Pi.add_apply, chirp_add] using h.plus.mul h'.plus
  · simpa only [Pi.add_apply, neg_add, chirp_add] using h.minus.mul h'.minus

theorem neg (h : Pitch φ k e g) : Pitch (-φ) (-k) g e :=
  ⟨h.reg.mono (fun _ h => h.neg), fun i =>
    (h.freq i).neg.congr (Eventually.of_forall fun _ => (pd_neg i).symm),
    h.minus, by simpa only [Pi.neg_apply, neg_neg] using h.plus⟩

theorem d_plus (h : Pitch φ k e g) (i) : d i e = powK 1 * k i * e :=
  (h.plus.d i).eqOn (((shows_powK 1).mul (h.freq i).shows).mul h.plus)
    ((along_forall.mpr h.reg).mono fun _ h => Ev.all (fun hx => by
      rw [ik_one]; exact pd_chirp ((h _ hx).diff le_top) _ _))

theorem d_minus (h : Pitch φ k e g) (i) : d i g = -(powK 1 * k i * g) := by
  simpa only [Pi.neg_apply, mul_neg, neg_mul] using h.neg.d_plus i

theorem unique (h : Pitch φ k e g) (h' : Pitch ψ l' e' g') (he : φ =ᶠ[𝓝ˢ S] ψ) :
    k = l' ∧ e = e' ∧ g = g' := by
  refine ⟨funext fun i => ((h.freq i).eq (h'.freq i)).mpr ?_, h.plus.eqOn h'.plus ?_,
    h.minus.eqOn h'.minus ?_⟩
  · rw [EventuallyEq, eventually_nhdsSet_iff_forall] at he ⊢
    exact fun x hx => (eventually_eventually_nhds.mpr (he x hx)).mono fun _ => pd_congr i
  · exact (along_forall.mpr he).mono fun _ h => Ev.all (fun hx => congrArg _ (h _ hx))
  · exact (along_forall.mpr he).mono fun _ h =>
      Ev.all (fun hx => congrArg _ (congrArg Neg.neg (h _ hx)))

end Pitch
end

/-! ## Leading value

We will also use a fixed complex amplitude as leading term,
for which we want to track ordinary pointwise value.
-/

section

variable {p : E → ℂ}

/-- Seeds records existence of a fixed leading term with pointwise value c at x. -/
def Seeds (x : E) (c : ℂ) (a : A K S) : Prop :=
  ∃ p : E → ℂ, ∃ b, Shows p b ∧ Low lo (a-b) ∧ p x = c

theorem Shows.seeds (h : Shows p a) (x) : Seeds x (p x) a :=
  ⟨_, _, h, by rw [sub_self]; exact .zero, rfl⟩

theorem Tells.seeds {f : E → ℝ} (h : Tells f a) (x) : Seeds x (f x) a :=
  h.shows.seeds x

namespace Seeds

variable {c d : ℂ}

theorem slow (h : Seeds x c a) : Slow a := by
  obtain ⟨_, _, h, g, _⟩ := h
  simpa using (g.inc lo_neg.le).add h.slow

theorem add (h : Seeds x c a) (g : Seeds x d b) : Seeds x (c+d) (a+b) := by
  obtain ⟨_, _, h, l, rfl⟩ := h
  obtain ⟨_, _, g, m, rfl⟩ := g
  exact ⟨_, _, h.add g, by rw [add_sub_add_comm]; exact l.add m, rfl⟩

theorem mul (h : Seeds x c a) (g : Seeds x d b) : Seeds x (c*d) (a*b) := by
  have s := g.slow
  obtain ⟨_, _, h, l, rfl⟩ := h
  obtain ⟨_, _, g, m, rfl⟩ := g
  refine ⟨_, _, h.mul g, ?_, rfl⟩
  simpa only [sub_mul, mul_sub, sub_add_sub_cancel] using (l.mul_right s).add (m.mul_left h.slow)

theorem air {F κ : Type} [Fintype κ] [Room F κ]
    {z : E × F} {P : Set (E × F)}
    (h : Seeds z.1 c a) (hi : Above P S) : Seeds z c (air hi a) := by
  obtain ⟨_, _, h, l, rfl⟩ := h
  exact ⟨_, _, h.air hi, by rw [← map_sub]; exact l.air hi, rfl⟩

end Seeds
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
