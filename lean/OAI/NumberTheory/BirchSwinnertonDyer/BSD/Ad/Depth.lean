module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Remit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Surface

/-! # Meromorphic depth

`Depth x n f` ignores the actual point value at x.
Use with `Sharp` (order exactly n) and `Mer` (any finite lower bound).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Laurent

variable {X Y : Type} [TopologicalSpace X] [Surface X]
  [TopologicalSpace Y] [Surface Y]
variable {x : X} {m n : ℤ} {f g : X → ℂ}

/-- Meromorphic at x with a finite lower bound on order. -/
def Mer (x : X) (f : X → ℂ) : Prop := ∃ n, Depth x n f

/-- Exact order n. -/
structure Sharp (x : X) (n : ℤ) (f : X → ℂ) : Prop where
  depth : Depth x n f
  fails : ¬ Depth x (n+1) f

lemma ét_add_left (a z : ℂ) : ÉtAt (a + ·) z := by
  rw [étAt_complex]
  exact ⟨analyticAt_const.add analyticAt_id, by simp⟩

lemma Patch.ét_shift (p : Chart X) {w : ℂ} (hw : w ∈ p.source) :
    ÉtAt (fun z => p (w + z)) 0 :=
  (p.étAt hw).comp_of_eq (ét_add_left w 0) (add_zero _)

lemma ÉtAt.tendstoNE {p : X → Y} (hp : ÉtAt p x) :
    Tendsto p (𝓝[≠] x) (𝓝[≠] p x) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨hp.continuousAt.continuousWithinAt, ?_⟩
  obtain ⟨p,hx,rfl⟩ := hp
  filter_upwards [mem_nhdsWithin_of_mem_nhds (p.source_mem_nhds hx),
    self_mem_nhdsWithin] with y hy (hy' : y ≠ x)
  exact fun he => hy' (p.injOn hy hx he)

lemma Patch.tendstoNE (p : Patch X Y) (hx : x ∈ p.source) :
    Tendsto p (𝓝[≠] x) (𝓝[≠] p x) := (p.étAt hx).tendstoNE

lemma Depth.congr (hf : Depth x n f) (h : f =ᶠ[𝓝[≠] x] g) : Depth x n g := by
  rintro c w hw rfl
  refine (hf c w hw rfl).congr (h.comp_tendsto ?_)
  simpa using (c.ét_shift hw).tendstoNE

lemma Depth.comp {p : Y → X} {y : Y} (hf : Depth (p y) n f) (hp : ÉtAt p y) :
    Depth y n (f ∘ p) := by
  obtain ⟨p,hy,rfl⟩ := hp
  rintro c w hw rfl
  exact hf (c.trans p) w ⟨hw, hy⟩ rfl

lemma ÉtAt.depth_comp {p : Y → X} {y : Y} (hp : ÉtAt p y) :
    Depth y n (f ∘ p) ↔ Depth (p y) n f := by
  refine ⟨fun hf => ?_, (·.comp hp)⟩
  obtain ⟨p,hy,rfl⟩ := hp
  rw [← p.left_inv hy] at hf
  have hs := p.map_source hy
  refine (hf.comp (p.symm.étAt hs)).congr ?_
  filter_upwards [(p.right_eventually hs).filter_mono nhdsWithin_le_nhds] with z hz using congrArg f hz

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Laurent.Starts.step {p : ℂ → ℂ} (hp : Starts n p) :
    Starts (n+1) p ↔ coeff n p = 0 := by
  refine ⟨fun h => h.coeff_eq_zero (by omega), fun h => hp.upgrade ?_⟩
  intro k hk
  obtain ⟨_,_⟩ := Finset.mem_Ico.mp hk
  rwa [show k = n by omega]

lemma factor_zero {p : ℂ → ℂ} (hp : AnalyticAt ℂ p 0) (h0 : p 0 = 0) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v 0 ∧ v 0 = deriv p 0 ∧ ∀ z, p z = z * v z := by
  have h : Starts 1 p := (starts_holo hp).step.mpr ((coeff_zero hp).trans h0)
  obtain ⟨v,hv,he⟩ := h.global
  refine ⟨v,hv,?_,fun z => ?_⟩
  · rw [← coeff_one hp, coeff_congr 1 (g := fun z => z ^ (1:ℤ) * v z)
      (eventually_mem_nhdsWithin.mono he), coeff_shift, sub_self, coeff_zero hv]
  · by_cases hz : z = 0
    · simp [hz,h0]
    simpa using he z hz

lemma lead_change {s p : ℂ → ℂ} (hs : Starts n s) (hp : ÉtAt p 0) (h0 : p 0 = 0) :
    Starts n (s ∘ p) ∧ coeff n (s ∘ p) = deriv p 0 ^ n * coeff n s := by
  obtain ⟨ha,hd⟩ := étAt_complex.mp hp
  obtain ⟨v,hv,hv0,hp'⟩ := factor_zero ha h0
  obtain ⟨u,hu,he⟩ := hs
  let w z := v z ^ n * u (p z)
  have hw : AnalyticAt ℂ w 0 := (hv.zpow (hv0.symm ▸ hd)).mul ((h0.symm ▸ hu).comp ha)
  have e : s ∘ p =ᶠ[𝓝[≠] 0] fun z => z ^ n * w z := by
    have ht : Tendsto p (𝓝[≠] 0) (𝓝[≠] 0) := by simpa [h0] using hp.tendstoNE
    filter_upwards [ht.eventually he] with z hz
    exact hz.trans (by simp [w,hp',mul_zpow,mul_assoc])
  refine ⟨⟨w,hw,e⟩, ?_⟩
  rw [coeff_congr _ e, coeff_shift, sub_self, coeff_zero hw,
      coeff_congr _ he, coeff_shift, sub_self, coeff_zero hu]
  simp [w,hv0,h0]

lemma depth_complex {s : ℂ → ℂ} : Depth 0 n s ↔ Starts n s := by
  constructor
  · intro h
    simpa using h (.refl _) 0 trivial rfl
  intro h c w hw h0
  exact (lead_change h (c.ét_shift hw) (by simpa)).1

lemma ÉtAt.starts {c : ℂ → X} (hc : ÉtAt c 0) :
    Depth (c 0) n f ↔ Starts n (f ∘ c) :=
  hc.depth_comp.symm.trans depth_complex

lemma depth_chart (c : Chart X) (hc : 0 ∈ c.source) :
    Depth (c 0) n f ↔ Starts n (f ∘ c) := (c.étAt hc).starts

lemma depth_shift (c : Chart X) {w : ℂ} (hw : w ∈ c.source) :
    Depth (c w) n f ↔ Starts n (fun z => f (c (w+z))) := by
  simpa using! (c.ét_shift hw).starts (f:=f) (n:=n)

lemma HolAt.depth (hf : HolAt f x) : Depth x 0 f := by
  obtain ⟨c,hc,rfl⟩ := exists_chart_zero x
  rw [depth_chart c hc]
  exact starts_holo ((holAt_chart c hc).mp hf)

lemma Depth.mer (hf : Depth x n f) : Mer x f := ⟨n,hf⟩

lemma HolAt.mer (hf : HolAt f x) : Mer x f := hf.depth.mer

lemma Depth.weaken (hf : Depth x n f) (hm : m ≤ n) : Depth x m f :=
  fun c w hw h => (hf c w hw h).weaken hm

lemma depth_zero : Depth x n (0 : X → ℂ) := fun _ _ _ _ => starts_zero _

lemma depth_const (a : ℂ) : Depth x 0 (fun _ => a) := holAt_const.depth

lemma Depth.neg (hf : Depth x n f) : Depth x n (-f) :=
  fun c w hw h => (hf c w hw h).neg

lemma Depth.smul (a : ℂ) (hf : Depth x n f) : Depth x n (a • f) :=
  fun c w hw h => (hf c w hw h).smul a

lemma Depth.add (hf : Depth x n f) (hg : Depth x n g) : Depth x n (f + g) :=
  fun c w hw h => (hf c w hw h).add (hg c w hw h)

lemma Depth.fun_add (hf : Depth x n f) (hg : Depth x n g) : Depth x n (fun y => f y + g y) := hf.add hg

lemma Depth.sub (hf : Depth x n f) (hg : Depth x n g) : Depth x n (f - g) :=
  fun c w hw h => (hf c w hw h).sub (hg c w hw h)

lemma Depth.fun_sub (hf : Depth x n f) (hg : Depth x n g) : Depth x n (fun y => f y - g y) := hf.sub hg

lemma Depth.mul (hf : Depth x n f) (hg : Depth x m g) : Depth x (n+m) (f * g) :=
  fun c w hw h => (hf c w hw h).mul (hg c w hw h)

lemma Depth.fun_mul (hf : Depth x n f) (hg : Depth x m g) : Depth x (n+m) (fun y => f y * g y) := hf.mul hg

lemma Depth.mul_reg (hf : Depth x n f) (hg : Depth x 0 g) : Depth x n (f * g) := by simpa using hf.mul hg

lemma Depth.reg_mul (hf : Depth x 0 f) (hg : Depth x n g) : Depth x n (f * g) := by simpa using hf.mul hg

lemma depth_sum {ι : Type*} {v : ι → X → ℂ} {s : Finset ι} (h : ∀ i ∈ s, Depth x n (v i)) :
    Depth x n (∑ i ∈ s, v i) :=
  Finset.sum_induction v _ (fun _ _ => Depth.add) depth_zero h

lemma depth_fun_sum {ι : Type*} {v : ι → X → ℂ} {s : Finset ι} (h : ∀ i ∈ s, Depth x n (v i)) :
    Depth x n (fun y => ∑ i ∈ s, v i y) := by
  simpa only [← Finset.sum_apply] using depth_sum h

lemma Depth.sub_trans {k : X → ℂ} (h : Depth x n (f-g)) (h' : Depth x n (g-k)) :
    Depth x n (f-k) := by simpa using h.add h'

lemma Depth.sub_symm (h : Depth x n (f-g)) : Depth x n (g-f) := by simpa using h.neg

lemma Depth.of_sub (h : Depth x n (f-g)) (hg : Depth x n g) : Depth x n f := by simpa using h.add hg

lemma Depth.pow (hf : Depth x n f) (k : ℕ) : Depth x (k*n) (f^k) := by
  induction k with
  | zero => simpa using! (depth_const (x:=x) 1)
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact ih.mul hf

lemma mer_complex {s : ℂ → ℂ} : Mer 0 s ↔ MeromorphicAt s 0 := by
  simp [Mer, depth_complex, meromorphicAt_iff]

lemma ÉtAt.mer_comp {p : Y → X} {y : Y} (hp : ÉtAt p y) :
    Mer y (f ∘ p) ↔ Mer (p y) f :=
  exists_congr fun _ => hp.depth_comp

lemma mer_chart (c : Chart X) (hc : 0 ∈ c.source) :
    Mer (c 0) f ↔ MeromorphicAt (f ∘ c) 0 :=
  (c.étAt hc).mer_comp.symm.trans mer_complex

lemma Mer.congr (hf : Mer x f) (h : f =ᶠ[𝓝[≠] x] g) : Mer x g :=
  hf.elim fun _ hn => (hn.congr h).mer

lemma mer_const (a : ℂ) : Mer x (fun _ => a) := (depth_const a).mer

lemma Mer.add (hf : Mer x f) (hg : Mer x g) : Mer x (f+g) := by
  obtain ⟨n,hn⟩ := hf
  obtain ⟨m,hm⟩ := hg
  exact ((hn.weaken (min_le_left ..)).add (hm.weaken (min_le_right ..))).mer

lemma Mer.neg (hf : Mer x f) : Mer x (-f) := hf.elim fun _ hn => hn.neg.mer

lemma Mer.sub (hf : Mer x f) (hg : Mer x g) : Mer x (f-g) := by rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma Mer.mul (hf : Mer x f) (hg : Mer x g) : Mer x (f*g) :=
  hf.elim fun _ hn => hg.elim fun _ hm => (hn.mul hm).mer

lemma Mer.pow (hf : Mer x f) (k : ℕ) : Mer x (f^k) := hf.elim fun _ hn => (hn.pow k).mer

lemma Mer.inv (hf : Mer x f) : Mer x f⁻¹ := by
  obtain ⟨c,hc,rfl⟩ := exists_chart_zero x
  rw [mer_chart c hc] at hf ⊢
  exact hf.inv

lemma Mer.div (hf : Mer x f) (hg : Mer x g) : Mer x (f/g) := by rw [div_eq_mul_inv]; exact hf.mul hg.inv

lemma Mer.zpow (hf : Mer x f) (k : ℤ) : Mer x (f^k) := by
  cases k with
  | ofNat n => simpa using hf.pow n
  | negSucc n => simpa using (hf.pow (n+1)).inv

lemma Patch.eventuallyNE (p : Patch X Y) (hx : x ∈ p.source) {P : Y → Prop} :
    (∀ᶠ y in 𝓝[≠] (p x), P y) ↔ ∀ᶠ z in 𝓝[≠] x, P (p z) := by
  refine ⟨(p.tendstoNE hx).eventually, fun h => ?_⟩
  have hs := p.map_source hx
  rw [← p.left_inv hx] at h
  filter_upwards [(p.symm.tendstoNE hs).eventually h,
      mem_nhdsWithin_of_mem_nhds (p.target_mem_nhds hs)]
    with y hy hy' using (p.right_inv hy' ▸ hy)

lemma Mer.eventually_hol (hf : Mer x f) : ∀ᶠ y in 𝓝[≠] x, HolAt f y := by
  obtain ⟨c,hc,rfl⟩ := exists_chart_zero x
  rw [mer_chart c hc] at hf
  rw [c.eventuallyNE hc]
  filter_upwards [hf.eventually_analyticAt, mem_nhdsWithin_of_mem_nhds (c.source_mem_nhds hc)]
    with z hz hz' using (holAt_chart c hz').mpr hz

lemma nhdsNE_nonempty_rs (x : X) : (𝓝[≠] x).NeBot := by
  obtain ⟨c,hc,rfl⟩ := exists_chart_zero x
  exact (c.tendstoNE hc).neBot

lemma depth_reg :
    Depth x 0 f ↔ ∃ g, HolAt g x ∧ f =ᶠ[𝓝[≠] x] g := by
  refine ⟨fun h => ?_, by rintro ⟨g,hg,e⟩; exact hg.depth.congr e.symm⟩
  obtain ⟨c,hc,rfl⟩ := exists_chart_zero x
  obtain ⟨v,hv,e⟩ := starts_zero_iff.mp ((depth_chart c hc).mp h)
  refine ⟨v ∘ c.symm, (holAt_complex.mpr hv).comp_of_eq
    (c.symm.holAt (c.map_source hc)) (c.left_inv hc), ?_⟩
  rw [EventuallyEq, c.eventuallyNE hc]
  filter_upwards [e, mem_nhdsWithin_of_mem_nhds (c.source_mem_nhds hc)]
    with z hz hz' using hz.trans (congrArg v (c.left_inv hz').symm)

/-- Arbitrary centered chart. -/
def germChart (x : X) : Chart X := (exists_chart_zero x).choose

lemma germChart_src (x : X) : 0 ∈ (germChart x).source := (exists_chart_zero x).choose_spec.1

@[simp] lemma germChart_zero (x : X) : germChart x 0 = x := (exists_chart_zero x).choose_spec.2

/-- Rectify at removable points (and assign some linear value elsewhere). -/
def fill : (X → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun f x := coeff 0 (f ∘ germChart x)
  map_add' f g := funext fun x => (coeff 0).map_add (f ∘ germChart x) (g ∘ germChart x)
  map_smul' a f := funext fun x => (coeff 0).map_smul a (f ∘ germChart x)

lemma fill_congr (h : f =ᶠ[𝓝[≠] x] g) : fill f x = fill g x :=
  coeff_congr 0 (h.comp_tendsto (by simpa using (germChart x).tendstoNE (germChart_src x)))

lemma HolAt.fill_eq (hf : HolAt f x) : fill f x = f x := by
  have ha : AnalyticAt ℂ (f ∘ germChart x) 0 := (holAt_chart _ (germChart_src x)).mp (by simpa)
  exact (coeff_zero ha).trans (congrArg f (germChart_zero x))

lemma Mer.fill_eq (hf : Mer x f) : fill f =ᶠ[𝓝[≠] x] f :=
  hf.eventually_hol.mono fun _ h => h.fill_eq

lemma Depth.fill_hol (hf : Depth x 0 f) : HolAt (fill f) x := by
  obtain ⟨g,hg,e⟩ := depth_reg.mp hf
  refine hg.congr ?_
  exact eventuallyEq_nhds_of_eventuallyEq_nhdsNE (hf.mer.fill_eq.trans e).symm
    (((fill_congr e).trans hg.fill_eq).symm)

lemma HolAt.depth_one_iff (hf : HolAt f x) : Depth x 1 f ↔ f x = 0 := by
  obtain ⟨c,hc,rfl⟩ := exists_chart_zero x
  have ha := (holAt_chart c hc).mp hf
  rw [depth_chart c hc, show (1:ℤ) = 0 + 1 from rfl, (starts_holo ha).step, coeff_zero ha]
  rfl

lemma Depth.depth_one_iff (hf : Depth x 0 f) : Depth x 1 f ↔ fill f x = 0 := by
  rw [← hf.fill_hol.depth_one_iff]
  exact ⟨fun h => h.congr hf.mer.fill_eq.symm, fun h => h.congr hf.mer.fill_eq⟩

lemma Depth.sub_fill (hf : Depth x 0 f) : Depth x 1 (fun y => f y - fill f x) := by
  refine (hf.sub (depth_const _)).depth_one_iff.mpr ?_
  rw [map_sub, Pi.sub_apply, holAt_const.fill_eq, sub_self]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
