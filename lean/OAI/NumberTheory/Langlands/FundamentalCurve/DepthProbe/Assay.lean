module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Marks
public import Mathlib.Data.EReal.Operations
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Under
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Bulge
public import Mathlib.Topology.Instances.EReal.Lemmas

/-! # Depth probe criterion; positive factorization via assays of ordinary ideals -/

@[expose] public section
noncomputable section

/-! ### Probe -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open TopologicalSpace Filter Topology

variable {X R : Type} [CommRing R]

/-- Probe depths on a chart. -/
structure DepthProbe (X R : Type) where
  ν : X → R → EReal

namespace DepthProbe

variable (D : DepthProbe X R)

structure Law : Prop where
  nonneg (x f) : 0 ≤ D.ν x f
  zero (x) : D.ν x 0 = ⊤
  add (x f g) : min (D.ν x f) (D.ν x g) ≤ D.ν x (f+g)
  mul (x f g) : D.ν x f + D.ν x g ≤ D.ν x (f*g)

/-- Two disjoint board columns. -/
structure Copies (l r : R →+* R) : Prop where
  preserved (x f) : D.ν x (l f) = D.ν x f
  exact_add (x f g) : D.ν x (l f * r g) = D.ν x f + D.ν x g

/-- Columns can be reparametrized. -/
def Splices (l r : R →+* R) : Prop :=
  ∀ s, (s=l ∨ s=r) → ∃ p : R →+* R, (∀ f, p (l f) = l (s f)) ∧ ∀ f, p (r f) = r f

/-- Infimal depth of an ideal. -/
def low (x : X) (I : Ideal R) : EReal := ⨅ f ∈ I, D.ν x f

theorem le_low {x I b} : b ≤ D.low x I ↔ ∀ f ∈ I, b ≤ D.ν x f := by simp [low]

theorem low_le (x) {I : Ideal R} {f} (hf : f ∈ I) : D.low x I ≤ D.ν x f :=
  D.le_low.mp le_rfl f hf

theorem antitone (x) : Antitone (D.low x) :=
  fun _ _ h => D.le_low.mpr fun _ hf => D.low_le _ (h hf)

variable {D} {l r : R →+* R} {I J : Ideal R}

namespace Law

variable (h : D.Law)
include h

theorem low_nonneg (x I) : 0 ≤ D.low x I :=
  D.le_low.mpr fun _ _ => h.nonneg _ _

theorem le_low_mul (x I J) : D.low x I + D.low x J ≤ D.low x (I * J) := by
  rw [le_low]
  intro f hf
  refine Submodule.mul_induction_on
    (C := fun f => D.low x I + D.low x J ≤ D.ν x f) hf (fun _ hg _ hk =>
      (add_le_add (D.low_le x hg) (D.low_le x hk)).trans (h.mul ..))
      (fun _ _ hg hk => (le_min hg hk).trans (h.add ..))

theorem le_low_add {x a b} (hb : 0 ≤ b)
    (e : ∀ f ∈ I, a ≤ D.ν x f + b) : a ≤ D.low x I + b := by
  have aux (c) (hc : 0 ≤ c) : a - b ≤ c ↔ a ≤ c + b :=
    EReal.sub_le_iff_le_add (.inl (EReal.bot_lt_zero.trans_le hb).ne') (.inr (EReal.bot_lt_zero.trans_le hc).ne')
  exact (aux _ (h.low_nonneg ..)).mp (D.le_low.mpr fun _ hf =>
    (aux _ (h.nonneg ..)).mpr (e _ hf))

theorem low_mul (p : D.Copies l r)
    (i : ∀ f ∈ I, l f ∈ I) (j : ∀ g ∈ J, r g ∈ J) (x) :
    D.low x (I * J) = D.low x I + D.low x J := by
  refine le_antisymm (h.le_low_add (h.low_nonneg ..) fun f hf => ?_) (h.le_low_mul ..)
  rw [add_comm]
  refine h.le_low_add (h.nonneg ..) fun g hg => ?_
  rw [add_comm, ← p.exact_add]
  exact D.low_le x (Ideal.mul_mem_mul (i _ hf) (j _ hg))

end Law

variable [TopologicalSpace X] (D)

/-- Depth has margin above the prescribed order, locally. -/
def Pass (a : Pattern X) (f : R) : Prop :=
  ∀ x ∈ a.carrier, ∃ t : ℝ, a x < t ∧ ∀ᶠ y in 𝓝 x, t ≤ D.ν y f

omit [CommRing R] in
theorem pass_of_envelope {a b : Pattern X} {f} (p : a.Envelope b)
    (e : ∀ x, b x ≤ D.ν x f) : D.Pass a f := by
  intro x hx
  obtain ⟨t,ht,tb⟩ := exists_between (p.margin x hx)
  exact ⟨_, ht, (p.cutoff.continuous.continuousAt.eventually (lt_mem_nhds tb)).mono
    fun y hy => (EReal.coe_le_coe hy.le).trans (e y)⟩

variable {D} {a : Pattern X} {f : R}

omit [CommRing R] in
theorem Pass.lt (p : D.Pass a f) {x} (hx : x ∈ a.carrier) : a x < D.ν x f := by
  obtain ⟨_, ht, e⟩ := p x hx
  exact (EReal.coe_lt_coe ht).trans_le e.self_of_nhds

theorem Pass.le (p : D.Pass a f) (h : D.Law) (x) : a x ≤ D.ν x f := by
  by_cases hx : x ∈ a.carrier
  · exact (p.lt hx).le
  · rw [Pattern.of_notMem hx,EReal.coe_zero]
    exact h.nonneg ..

omit [CommRing R] in
theorem Pass.of_multiple {s : Compacts X} {g} {n : ℕ}
    (p : D.Pass (.baseOn s) f) (hn : 0 < n) (e : ∀ x, D.ν x f ≤ n • D.ν x g) :
    D.Pass (.baseOn s) g := by
  intro x hx
  obtain ⟨t, ht, h⟩ := p _ hx
  obtain ⟨v, hv, k⟩ := exists_between (div_pos (show 0 < t from ht) (Nat.cast_pos.mpr hn))
  have l : n • (v : EReal) < t := by
    rw [← EReal.coe_nsmul, nsmul_eq_mul, mul_comm]
    exact EReal.coe_lt_coe ((lt_div_iff₀ (Nat.cast_pos.mpr hn)).mp k)
  exact ⟨v,hv,h.mono fun y hy => le_of_not_gt fun ne =>
    l.not_ge (hy.trans ((e y).trans (nsmul_le_nsmul_right ne.le _)))⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.DepthProbe

/-! ### Columns -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open TopologicalSpace Filter Topology

variable {X R : Type} [CommRing R]

namespace DepthProbe

variable {D : DepthProbe X R} {l r : R →+* R} {I J : Ideal R}

private theorem amplify (p : D.Copies l r) (sp : Splices l r)
    {s : Set R} (hs : s ⊆ Set.range r) {f} (hf : l f ∈ Ideal.span s) (n : ℕ) :
    ∃ g, l g ∈ Ideal.span s ^ (n+1) ∧ ∀ x, D.ν x g = (n+1) • D.ν x f := by
  have dup (z) (hz : z=l ∨ z=r) {g : R} {m : ℕ} (h : l g ∈ Ideal.span s ^ m) :
      l (z g) ∈ Ideal.span s ^ m := by
    obtain ⟨w,a,b⟩ := sp z hz
    have i : (Ideal.span s).map w ≤ Ideal.span s := by
      refine Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr fun t ht => ?_)
      obtain ⟨_,rfl⟩ := hs ht
      exact Ideal.mem_comap.mpr ((b _).symm ▸ Ideal.subset_span ht)
    rw [← a]
    have j := pow_le_pow_left' i m
    rw [← Ideal.map_pow] at j
    exact j (Ideal.mem_map_of_mem _ h)

  induction n with
  | zero => simpa using (show ∃ g, l g ∈ Ideal.span s ∧ ∀ x, D.ν x g = D.ν x f from ⟨_,hf,fun _ => rfl⟩)
  | succ n ih =>
    obtain ⟨g,hg,e⟩ := ih
    refine ⟨l g * r f, ?_, fun x => ?_⟩
    · have h' := dup r (.inr rfl) (m:=1) (g:=f) (by simpa using hf)
      rw [map_mul, pow_add]
      exact Ideal.mul_mem_mul (dup l (.inl rfl) hg) h'
    · rw [p.exact_add, e, add_smul (n+1), one_smul]


/-- Stack column trick: a row-invariant ordinary ideal contained in
the radical of a designation ideal has positive depth locally on that designation. -/
theorem pass_of_radical [TopologicalSpace X]
    (p : D.Copies l r) (sp : Splices l r)
    {s : Compacts X} (j : ∀ f ∈ J, D.Pass (.baseOn s) f)
    (il : I.map l = I) (ir : I.map r = I) (ij : I ≤ J.radical)
    {f : R} (hf : f ∈ I) : D.Pass (.baseOn s) f := by
  have hi : l f ∈ I.map r := by
    rw [ir, ← il]
    exact Ideal.mem_map_of_mem _ hf
  obtain ⟨t,ht,hi⟩ := Submodule.mem_span_finite_of_mem_span hi
  have e : Ideal.span (t : Set R) ≤ I.map r := Ideal.span_mono ht
  rw [ir] at e
  obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (e.trans ij) ⟨t,rfl⟩
  obtain ⟨g,hg,q⟩ := amplify p sp (ht.trans (Set.image_subset_range ..)) hi n
  have a := j _ (hn (Ideal.pow_le_pow_right (Nat.le_succ _) hg))
  exact a.of_multiple (Nat.succ_pos n) (fun x => by rw [p.preserved,q])

end OAI.NumberTheory.Langlands.FundamentalCurve.DepthProbe

/-! ### Pass -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.DepthProbe

open Filter Topology

variable {X R : Type} [TopologicalSpace X]
  [LocallyCompactSpace X] [T2Space X] {D : DepthProbe X R}
  {a : Pattern X} {f : R}

theorem Pass.envelope (p : D.Pass a f) : ∃ U, a.Envelope U ∧ D.Pass U f := by
  let P x t := ∃ v : ℝ, t < v ∧ ∀ᶠ y in 𝓝 x, v ≤ D.ν y f
  refine a.exists_envelope_under P ?_ ?_
  · rintro _ _ _ _ e ⟨_,h,k⟩
    exact ⟨_, e.trans_lt h,k⟩
  · intro x hx
    obtain ⟨_,h,k⟩ := p x hx
    obtain ⟨_,i,j⟩ := exists_between h
    exact ⟨_,i, (eventually_eventually_nhds.mpr k).mono fun _ e => ⟨_,j,e⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.DepthProbe

/-! ### Assay -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.DepthProbe

open TopologicalSpace Filter Topology

variable {X R : Type} [TopologicalSpace X] [CommRing R]

structure Reads (D : DepthProbe X R) (ord : Pattern X → Ideal R) : Prop extends D.Law where
  mem {a f} : f ∈ ord a ↔ D.Pass a f
  tight (a x) : D.low x (ord a) = a x
  outside {a : Pattern X} {x} : x ∉ a.carrier → ∃ f ∈ ord a, D.ν x f ≤ 0

/-- Continuity input for classification. -/
def Factors (D : DepthProbe X R) (ord : Pattern X → Ideal R) : Prop :=
  ∀ ⦃a : Pattern X⦄, Continuous a →
  ∀ ⦃I J⦄, I * J = ord a →
  ∀ ⦃p q : X → ℝ⦄, (∀ x, D.low x I = p x) → (∀ x, D.low x J = q x) →
  (∀ x, p x + q x = a x) → UpperSemicontinuous q

structure Assay (D : DepthProbe X R) (ord : Pattern X → Ideal R)
    (l r : R →+* R) : Prop extends D.Reads ord, D.Copies l r where
  splices : Splices l r
  factors : D.Factors ord

variable {D : DepthProbe X R} {ord : Pattern X → Ideal R} {l r : R →+* R}

theorem factors_of_usc (u : ∀ f, UpperSemicontinuous (fun x => D.ν x f)) : D.Factors ord := by
  intro a _ I J _ p q _ h _ x t hx
  obtain ⟨f,hf,fx⟩ : ∃ f ∈ J, D.ν x f < t := by
    by_contra! n
    exact (EReal.coe_lt_coe hx).not_ge ((D.le_low.mpr n).trans (h x).le)
  exact (u f x _ fx).mono fun y fy =>
    EReal.coe_lt_coe_iff.mp ((h y).ge.trans_lt ((D.low_le _ hf).trans_lt fy))

variable {s : Compacts X} {a b : Pattern X} {I J : Ideal R}

namespace Reads
variable (h : D.Reads ord)
include h

theorem reflects (le : ord b ≤ ord a) : a ≤ b := by
  refine ⟨fun x hx => ?_, fun x => ?_⟩
  · by_contra nb
    obtain ⟨_, hf, hn⟩ := h.outside nb
    have hp : 0 ≤ (a x : EReal) := EReal.coe_nonneg.mpr (a.nonneg x)
    exact (h.mem.mp (le hf)).lt hx |>.not_ge (hn.trans hp)
  · rw [← EReal.coe_le_coe_iff, ← h.tight, ← h.tight]
    exact D.antitone x le

theorem le_ord_of_le_low (ha : a.Profile s) (e : ∀ x, a x ≤ D.low x I) :
    ord (.baseOn s) * I ≤ ord a := by
  refine Ideal.mul_le.mpr fun f hf g hg => h.mem.mpr fun x hx => ?_
  obtain ⟨t,ht,fx⟩ := (h.mem.mp hf) x (ha.carrier.subset hx)
  obtain ⟨u,hu,ux⟩ := exists_between (show a x < t + a x from lt_add_of_pos_left _ ht)
  refine ⟨_,hu,?_⟩
  have ct := continuous_const (y:=t) |>.add ha.continuous
  filter_upwards [fx, ct.continuousAt.eventually (lt_mem_nhds ux)] with y fy vy
  refine (EReal.coe_le_coe vy.le).trans ?_
  rw [Pi.add_apply,EReal.coe_add]
  exact (add_le_add fy ((e y).trans (D.low_le y hg))).trans (h.mul ..)

end Reads

namespace Assay

variable (h : D.Assay ord l r)
include h

theorem maximal (i : I.map l = I) (j : I.map r = I)
    (le : I ≤ (ord (.baseOn s)).radical) : I ≤ ord (.baseOn s) :=
  fun _ hf => h.mem.mpr (pass_of_radical h.toCopies h.splices
    (fun _ hg => h.mem.mp hg) i j le hf)

private theorem finite_low (e : ∀ x, D.low x I + D.low x J = a x) :
    ∃ p : X → ℝ, (∀ x, D.low x I = p x) ∧ (∀ x, 0 ≤ p x) ∧ (∀ x, p x ≤ a x) := by
  let p x := (D.low x I).toReal
  have le (x) : D.low x I ≤ a x :=
    (le_add_of_nonneg_right (h.low_nonneg x J)).trans (e x).le
  have ep (x) : D.low x I = p x :=
    (EReal.coe_toReal ((le x).trans_lt (EReal.coe_lt_top _)).ne
      (EReal.bot_lt_zero.trans_le (h.low_nonneg ..)).ne').symm
  exact ⟨p,ep,fun x => EReal.coe_nonneg.mp ((h.low_nonneg x I).trans (ep x).le),
    fun x => EReal.coe_le_coe_iff.mp ((ep x).ge.trans (le x))⟩

private theorem factor (ha : a.Profile s)
    (clip : ord (.baseOn s) * I = I) (eq : I * J = ord a)
    (e : ∀ x, D.low x I + D.low x J = a x) :
    ∃ b : Pattern X, b.Profile s ∧ (∀ x, D.low x I = b x) ∧ I ≤ ord b := by
  obtain ⟨p,ep,hp,le⟩ := h.finite_low e
  obtain ⟨q,eq',_,_⟩ := h.finite_low (fun x => (add_comm ..).trans (e x))
  have sum (x) : p x + q x = a x := by
    apply EReal.coe_eq_coe_iff.mp
    rw [EReal.coe_add, ← ep, ← eq', e]
  have up := h.factors ha.continuous ((mul_comm ..).trans eq) eq' ep
    (fun x => (add_comm ..).trans (sum x))
  have uq := h.factors ha.continuous eq ep eq' sum
  have cp : Continuous p := by
    refine continuous_iff_lower_upperSemicontinuous.mpr ⟨fun x t tx => ?_, up⟩
    obtain ⟨u,hu,ux⟩ := exists_between ((add_lt_add_left tx (q x)).trans_eq (sum x))
    filter_upwards [uq x _ (lt_sub_iff_add_lt'.mpr hu),
      ha.continuous.continuousAt.eventually (lt_mem_nhds ux)] with y vy uy
    exact lt_of_add_lt_add_right ((lt_sub_iff_add_lt'.mp vy).trans (uy.trans_eq (sum y).symm))
  let b : Pattern X := ⟨a.carrier, p, a.isCompact, hp, up, fun x hx =>
    a.support_subset (((hp x).lt_of_ne' hx).trans_le (le x)).ne'⟩
  have hb : b.Profile s := ⟨ha.foot,cp⟩
  exact ⟨b,hb,ep,clip.ge.trans (h.le_ord_of_le_low hb (fun x => (ep x).ge))⟩

theorem factorization (ha : a.Profile s)
    (i : ∀ f ∈ I, l f ∈ I) (j : ∀ g ∈ J, r g ∈ J)
    (ci : ord (.baseOn s) * I = I) (cj : ord (.baseOn s) * J = J)
    (eq : I * J = ord a) :
    ∃ b c : Pattern X, b.Profile s ∧ c.Profile s ∧ b+c=a ∧ I ≤ ord b ∧ J ≤ ord c := by
  have e (x) : D.low x I + D.low x J = a x := by
    rw [← h.low_mul h.toCopies i j,eq,h.tight]
  obtain ⟨_, hb, eb, ib⟩ := h.factor ha ci eq e
  obtain ⟨_, hc, ec, jc⟩ := h.factor ha cj ((mul_comm ..).trans eq)
    (fun x => (add_comm ..).trans (e x))
  refine ⟨_,_,hb,hc,Pattern.ext' ((hb.add hc).carrier.trans ha.carrier.symm)
    (fun x => EReal.coe_eq_coe_iff.mp ?_), ib,jc⟩
  rw [Pattern.add_apply,EReal.coe_add,← eb,← ec,e]

end Assay
end OAI.NumberTheory.Langlands.FundamentalCurve.DepthProbe

/-! ### ProbeLimit -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.DepthProbe

open Filter Topology

variable {R : Type} [CommRing R] {X Y A : Type}

variable {D : DepthProbe X R} {P : X → A → DepthProbe Y R} {L : Filter A}
  {pt : A → Y} {d : A → X → ℝ}

structure Limit (D : DepthProbe X R) (P : X → A → DepthProbe Y R)
    (L : Filter A) (pt : A → Y) (d : A → X → ℝ) : Prop where
  pos (a x) : 0 < d a x
  tends (x f) : Tendsto (fun a => (P x a).ν (pt a) f / d a x) L (𝓝 (D.ν x f))
  base (x a) : (P x a).Law

namespace Limit

variable (h : D.Limit P L pt d)
include h

theorem pos' (a x) : 0 < (d a x : EReal) := EReal.coe_pos.mpr (h.pos ..)

variable [L.NeBot]

theorem nonneg (x f) : 0 ≤ D.ν x f :=
  ge_of_tendsto (h.tends ..) (.of_forall fun _ =>
    EReal.div_nonneg ((h.base ..).nonneg ..) (h.pos' ..).le)

theorem sum (x f g) :
    Tendsto (fun a => ((P x a).ν (pt a) f + (P x a).ν (pt a) g) / d a x)
      L (𝓝 (D.ν x f + D.ν x g)) := by
  have nb (v) := (EReal.bot_lt_zero.trans_le (h.nonneg x v)).ne'
  simp only [EReal.add_div_of_nonneg_right (h.pos' _ _).le]
  exact (EReal.continuousAt_add (.inr (nb _)) (.inl (nb _))).tendsto.comp
    ((h.tends ..).prodMk_nhds (h.tends ..))

theorem law : D.Law where
  nonneg := h.nonneg
  zero x := by
    refine top_unique (ge_of_tendsto (h.tends ..) (.of_forall fun a => ?_))
    rw [(h.base ..).zero, EReal.top_div_of_pos_ne_top (h.pos' ..) (EReal.coe_ne_top _)]
  add x f g := by
    refine le_of_tendsto_of_tendsto' ((h.tends ..).min (h.tends ..)) (h.tends ..) fun a => ?_
    have m := EReal.monotone_div_right_of_nonneg (h.pos' a x).le
    exact m.map_min.ge.trans (m ((h.base ..).add ..))
  mul _ _ _ :=
    le_of_tendsto_of_tendsto' (h.sum ..) (h.tends ..) fun _ =>
      EReal.div_le_div_right_of_nonneg (h.pos' ..).le ((h.base ..).mul ..)

theorem copies {l r} (e : ∀ x a, (P x a).Copies l r) : D.Copies l r where
  preserved x f := by
    refine tendsto_nhds_unique (h.tends ..) ((h.tends ..).congr (fun a => ?_))
    rw [(e ..).preserved]
  exact_add x f g := by
    refine tendsto_nhds_unique (h.tends ..) ((h.sum ..).congr (fun a => ?_))
    rw [(e ..).exact_add]

end OAI.NumberTheory.Langlands.FundamentalCurve.DepthProbe.Limit
