module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Seen
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SaveAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LambdaProjection

/-!
# Reading depth on a signal

Stylus: a reading, e.g. a branch of order m or a digit coordinate,
on an abelian group. In the view, applied to a signal, this gets a
notion of depth (measured from home). Signals of a given depth form
a subgroup.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter
open scoped Topology

set_option autoImplicit false

open scoped ENNReal RealInnerProductSpace

structure Stylus (p : Nat.Primes) (A : Type) [AddCommGroup A] where
  read {X : Type} [Finite X] : (X → A) → Reading p X
  valid [ProfileAPI] {X : Type} [Finite X] (y : X → A) : (read y).Valid
  pull {X Y : Type} [Finite X] [Finite Y] (y : X → A) (f : Y → X) :
    (read y).pull f = read (y ∘ f)
  zero {X : Type} [Finite X] (d) : (read (0 : X → A)).ball d = ⊤
  sub {X : Type} [Finite X] (x y : X → A) (d) :
    (read x).ball d ⊓ (read y).ball d ≤ (read (x-y)).ball d

namespace Stylus

variable {p : Nat.Primes} {X : Type} [Finite X] {A : Type} [AddCommGroup A]
variable {T : Type*} [AddCommGroup T] [Module (AinfC (p : ℕ)) T]

open Reading

lemma zero_rule (B : Submodule (AinfC (p : ℕ)) T)
    (z : X → T) (h : ∀ i, z i = 0) : B.comap (combine p z) = ⊤ := by
  apply top_unique
  intro x _
  simp [Submodule.mem_comap, combine_apply,h]


lemma sub_rule (B : Submodule (AinfC (p : ℕ)) T)
    (x y z : X → T) (h : ∀ i, z i = x i - y i) :
    B.comap (combine p x) ⊓ B.comap (combine p y) ≤ B.comap (combine p z) := by
  let := Fintype.ofFinite X
  rintro f ⟨hf,hg⟩
  have := B.sub_mem (Submodule.mem_comap.mp hf) (Submodule.mem_comap.mp hg)
  simpa only [Submodule.mem_comap, combine_apply, h, smul_sub, finsum_eq_sum_of_fintype,
    Finset.sum_sub_distrib] using this

open NumberField

def digit (p : Nat.Primes) (k : ℕ) (g : A →+ ℤ) : Stylus p A where
  read y := Reading.digit k (fun i => g (y i))
  valid _ := valid_digit ..
  pull _ _ := pull_digit ..
  zero _ := zero_rule _ _ (by simp)
  sub _ _ _ := sub_rule _ _ _ _ (by simp)

def branch {K : Type} [Field K] [NumberField K]
    (p : Nat.Primes) (σ : K →+* Cp p) (m : ℕ) : Stylus p (𝓞 K) where
  read := Reading.arith σ m
  valid _ := valid_branch ..
  pull _ _ := pull_branch ..
  zero _ := zero_rule _ _ (by simp)
  sub _ _ _ := sub_rule _ _ _ _ (by simp)

end Stylus


lemma atZero {N : Type*} (a : Apt N) (v : Plane) : a.atTime 0 v = a.site v := by
  rw [Apt.atTime,zero_add]
  rfl

lemma elevated {N : Type} (a : Apt N) (v : Plane) (d) :
    higher d (a.site v) = a.atTime d v := by
  rw [Apt.atTime,add_comm]
  rfl

variable [VerticalSystem] {V : Venue} {L M : Type} [Finite L] [Finite M]
  [Nonempty L] [Nonempty M]

namespace View
variable (w : View V) (s : Raster V L) {A : Type} [AddCommGroup A]
variable {X : Type} [Finite X]

abbrev spectrum := w.window.spectrum (w.screen s)

def depth (r : Stylus w.p A) (y : L → A) (q : Plane) :=
  (w.spectrum s).profile V.ap 0 (Set.rangeFactorization y) (r.read Subtype.val) q

structure Deep (r : Stylus w.p A) (q : Plane) (d : ℝ) (y : L → A) : Prop where
  home : w.Home s (info y)
  bound : ENNReal.ofReal d ≤ w.depth s r y q


omit [Nonempty L] in
lemma Sees.range {Y : Type} {w : View V} {s : Raster V L} {y : L → Y} {v}
    (h : w.Sees s v (info y)) :
    w.Sees s v (info (Set.rangeFactorization y)) := h.mono (fun _ _ e => Subtype.ext e)

variable [SaveAPI] (r : Stylus w.p A)

lemma depth_comp {x : L → X} (hx : w.Home s (info x)) (y : X → A) (q) :
    w.depth s r (y ∘ x) q = (w.spectrum s).profile V.ap 0 x (r.read y) q := by
  let z := Set.rangeFactorization x
  have hz := hx.range.held
  let f (i : Set.range x) : Set.range (y ∘ x) :=
    ⟨y i, by obtain ⟨_,l,rfl⟩ := i; exact ⟨l,rfl⟩⟩
  change (w.spectrum s).profile V.ap 0 (f ∘ z) _ q =
    (w.spectrum s).profile V.ap 0 (Subtype.val ∘ z) _ q
  rw [(w.spectrum s).profile_comp hz _ f (r.valid _),
      (w.spectrum s).profile_comp hz _ Subtype.val (r.valid _), r.pull,r.pull]
  rfl

lemma deep_comp {x : L → X} (hx : w.Home s (info x)) (y : X → A) (q d) :
    w.Deep s r q d (y ∘ x) ↔
    (w.spectrum s).capacity V.ap 0 x q ((r.read y).ball d) = 0 := by
  rw [← (w.spectrum s).le_profile (r.valid y), ← depth_comp _ _ _ hx]
  exact ⟨Deep.bound,fun h => ⟨hx.comp y,h⟩⟩


lemma deep_zero (q d) : w.Deep s r q d 0 := by
  have hu : w.Home s (info (fun _ => ())) := info_const () ▸ w.sees_bot ..
  apply (deep_comp _ _ _ hu (0 : Unit → A) q d).mpr
  simp [r.zero]

variable {w s r} {q : Plane} {d : ℝ} {y z : L → A}

namespace Deep

omit [SaveAPI] in
lemma weak (h : w.Deep s r q d y) {c} (hc : c ≤ d⁺) : w.Deep s r q c y :=
  ⟨h.home, (depth_ofReal_le.mpr hc).trans h.bound⟩

lemma sub (h : w.Deep s r q d y) (k : w.Deep s r q d z) : w.Deep s r q d (y-z) := by
  let x i := (y i,z i)
  have hx : w.Home s (info x) := by
    rw [info_prod]
    exact h.home.sup k.home
  let a : Set.range x → A := fun t => t.val.1
  let b : Set.range x → A := fun t => t.val.2
  apply (deep_comp _ _ _ hx.range (a-b) q d).mpr
  apply nonpos_iff_eq_zero.mp
  refine (Capacity.anti _ (r.sub a b d)).trans_eq ?_
  exact (Capacity.inf_eq_zero ..).mpr
    ⟨(deep_comp _ _ _ hx.range a q d).mp h, (deep_comp _ _ _ hx.range b q d).mp k⟩

lemma neg (h : w.Deep s r q d y) : w.Deep s r q d (-y) := by
  simpa using (w.deep_zero ..).sub h

lemma add (h : w.Deep s r q d y) (k : w.Deep s r q d z) : w.Deep s r q d (y+z) := by
  simpa using h.sub k.neg


lemma sum {ι : Type*} (t : Finset ι) {f : ι → L → A} (h : ∀ j ∈ t, w.Deep s r q d (f j)) :
    w.Deep s r q d (∑ j ∈ t, f j) :=
  Finset.sum_induction _ _ (fun _ _ => add) (w.deep_zero ..) h

lemma finsum {ι : Type*} [Finite ι] {f : ι → L → A} (h : ∀ j, w.Deep s r q d (f j)) :
    w.Deep s r q d (∑ᶠ j, f j) := by
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype]; exact sum _ (fun _ _ => h _)

lemma along (h : w.Deep s r q d y) (hq : q ≠ 0) {u : Raster V M}
    (f : M → L) (k : w.Free u (s.pull f)) :
    w.Deep u r q d (y ∘ f) := by
  have hw := h.home.range
  have ht : w.Home u (info (Set.rangeFactorization y ∘ f)) := hw.along f k
  refine ⟨h.home.along f k, ?_⟩
  change _ ≤ w.depth u r (Subtype.val ∘ (Set.rangeFactorization y ∘ f)) q
  rw [depth_comp _ _ _ ht]
  have pk : w.window.Free (w.screen u) (w.window.pull f (w.screen s)) := by
    have ep : w.screen (s.pull f) = w.window.pull f (w.screen s) := rfl
    rw [← ep]; exact (w.free_iff ..).mp k
  exact h.bound.trans (w.window.profile_le hw.held f pk _ (r.valid _) hq)

lemma more (h : w.Deep s r q d y) (hq : q ≠ 0) {t} (k : w.Free t s) :
    w.Deep t r q d y :=
  ⟨h.home.more k, h.bound.trans
    (w.window.profile_mono h.home.range.held ((w.free_iff ..).mp k) _ (r.valid _) hq)⟩


end Deep

omit [SaveAPI] in
lemma deep_nonpos (hy : w.Home s (info y)) (hd : d ≤ 0) : w.Deep s r q d y :=
  ⟨hy,by simp [ENNReal.ofReal_of_nonpos hd]⟩

lemma deep_site (hy : w.Home s (info y)) {v} (kv : w.Sees s (V.ap.site v) (info y)) :
    w.Deep s r q ⟪v,q⟫ y :=
  ⟨hy,(w.spectrum s).profile_site hy.range.held (by rw [atZero]; exact kv.range.held) (r.valid _) q⟩

lemma Face.deep {v} (hy : w.Face s V.ap v (info y)) (hq : 0 < ⟪v,q⟫) :
    w.Deep s r q d y := by
  apply (deep_site hy.home (hy (d⁺ / ⟪v,q⟫)
    (div_nonneg (posPart_nonneg _) hq.le))).weak
  rw [real_inner_smul_left,div_mul_cancel₀ _ hq.ne']
  exact (le_posPart _).trans (le_posPart _)

lemma deep_const (c : A) (hq : q ≠ 0) : w.Deep s r q d (fun _ => c) := by
  apply Face.deep _ (real_inner_self_pos.mpr hq)
  rw [info_const]; exact w.face_bot _ _ _

lemma depth_glue {f : Plane → ℝ} (hf : IsDepth f)
    (h : ∀ᵐ q ∂Λ Plane, ENNReal.ofReal (f q) ≤ w.depth s r y q) :
    ∀ q, q ≠ 0 → ENNReal.ofReal (f q) ≤ w.depth s r y q :=
  (w.spectrum s).profile_glue (r.valid _) hf h


lemma Face.move {x : Code L} {a : Apt V.N} {v}
    (h : w.Face s a v x) (t : ℝ)
    (k : w.Home (s.vert fun _ => t) x) :
    w.Face (s.vert fun _ => t) a v x := by
  let u := s.vert fun _ => t
  have old : w.Sees u (0,t) x := by
    simpa [higher] using h.home.vert t
  intro b hb
  suffices hx : w.window.Held (w.screen u) (a.atTime 0 (b • v)) x.read by
    rw [atZero, ←sees_iff, Code.info_read] at hx
    exact hx
  apply ((w.spectrum u).bits_iff k.read.held _ _).mpr
  intro y q
  by_cases hq : ⟪v,q⟫ ≤ 0
  · rw [real_inner_smul_left, ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hb hq)]
    exact bot_le
  have pos := not_le.mp hq
  rw [(w.spectrum u).profile_transport k.read.held old.read.held _ (Reading.valid_digit ..)]
  generalize ⟪b • v,q⟫ - (t-0)*q.im = c
  let r := c⁺ / ⟪v,q⟫
  have prev := ((h r (div_nonneg (posPart_nonneg _) pos.le)).vert t).read.held
  rw [elevated] at prev
  have hi := (w.spectrum u).profile_site old.read.held prev (Reading.valid_digit 1 y) q
  rw [real_inner_smul_left, show r * _ = _ from div_mul_cancel₀ c⁺ pos.ne',
    depth_ofReal_posPart] at hi
  exact hi


end View

open MeasureTheory

omit [VerticalSystem] in
lemma avoid {v : Plane} (hv : v ≠ 0) (c : ℝ) : ∀ᵐ q ∂Λ Plane, ⟪v,q⟫ ≠ c := by
  have := congrArg (fun μ : Measure ℝ => μ {c}) (map_Λ_inner hv)
  dsimp at this
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)] at this
  simpa [ae_iff, Set.preimage] using this

omit [VerticalSystem] in
lemma facet (C : Cone) (b : Pole) :
    ∀ᵐ q ∂Λ Plane, q ∉ C.wedge b → ∃ i, 0 < ⟪(C.edge i).vec b,q⟫ := by
  filter_upwards [eventually_all.mpr (fun i => avoid ((C.edge i).vec_ne b) 0)] with q h hq
  rw [Cone.wedge_iff] at hq
  push Not at hq
  obtain ⟨i,hi⟩ := hq
  exact ⟨i,hi.lt_of_ne (Ne.symm (h _))⟩

lemma View.Typed.off [SaveAPI] {A : Type} [AddCommGroup A] {y : L → A}
    {w : View V} {s : Raster V L} {C b} (h : w.Typed s b C (info y)) :
    ∀ᵐ q ∂Λ Plane, q ∉ C.wedge b → ∀ r d, w.Deep s r q d y := by
  filter_upwards [facet C b] with q hq ho r d
  obtain ⟨i,hi⟩ := hq ho
  exact (h i).deep hi



end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
