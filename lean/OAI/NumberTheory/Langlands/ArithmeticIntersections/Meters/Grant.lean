module

public import OAI.NumberTheory.Langlands.PrimeFact
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Tone

/-!
# Sale certificates for paths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Filter Measurements Epoch Drawer
open scoped SG Topology

abbrev ChainShelf := (n : ℕ) → Shelf (Drawer n.factorial)

/-- Sufficient form for a Gaussian pair. `same` is useful for testing cost
against arbitrary sensors. -/
inductive White {p : ℕ} [Fact p.Prime] {N : Type} (r : Epoch p N)
    {D : Type} [Finite D] :
    (S : Shelf D) → r.Clip S.flat → r.Clip S.flat → Prop
  | same {S x} (h : r.Tame norming x) : White r S x x
  | belt (B : Belt D) (A : Lab finiteKit) (x y : D → r.Clip (fun _ => A))
      (hx : ∀ d, r.Tame (fun _ => 1) (x d))
      (hy : ∀ d, r.Tame (fun _ => 1) (y d))
      (h : ∀ d, ∃ v, r.Curve (fun _ => 1) (x d) (y d) v ∧
        r.Curve (fun _ => 1) (y d) (x d) v) :
      White r _ (belt B A x) (belt B A y)
  | pair {S T x y x' y'} (h : White r S x y) (k : White r T x' y') :
      White r (S ⋄₉ T) (bothClip x x') (bothClip y y')


structure Listener where
  p : Nat.Primes
  N : Type
  [nontrivial : Nontrivial N]
  r : Epoch p N
  e : ℕ → Hopper p

attribute [instance] Listener.nontrivial

def Grant (S : ChainShelf) :=
  (n : ℕ) → (l : Listener) → ℝ → ℝ → l.r.Clip (S n).flat

namespace Grant

variable {S T : ChainShelf}

def dil (x : Grant S) (a : ℝ) : Grant S :=
  fun n l m t => x n l m (t*a)

def pair (x : Grant S) (y : Grant T) : Grant (fun n => S n ⋄₉ T n) :=
  fun n l m t => bothClip (x n l m t) (y n l m t)

variable (E : Finset Nat.Primes)

/-- At sufficiently hot base `m ≥ t*k`. State tame; walks have the given
speed in t; fixed t exhibits slope one against changes of m. -/
structure Runs (x : Grant S) (n : ℕ) (l : Listener) (k v : ℝ) : Prop where
  zero (m) : x n l m 0 = l.r.base m (S n)
  tame {m t} : 0 ≤ t → t*k ≤ m → l.r.Tame norming (x n l m t)
  white {m t} : 0 ≤ t → t*k ≤ m →
    White l.r (S n) (l.r.base m (S n)) (x n l m t)
  travel {m t u} : 0 ≤ t → 0 ≤ u → t*k ≤ m → u*k ≤ m →
    l.r.Curve norming (x n l m t) (x n l m u) (v*(t-u)^2)
  hot {m m' t} : 0 ≤ t → t*k ≤ m → t*k ≤ m' →
    l.r.Curve norming (x n l m t) (x n l m' t)
      (inertia (S n)*(m-m')^2)

def Sailed (F : Filter ℕ) (x : Grant S) (v : ℝ) : Prop :=
  ∃ k : ℝ, 0 ≤ k ∧ ∃ w : ℕ → ℝ, Tendsto w F (𝓝 v) ∧
    ∀ᶠ n in F, ∀ l : Listener, l.p ∈ E → Runs x n l k (w n)

/-- Certificates, uniformly through `m` large. `ε` global small. -/
def Paid [VerticalSystem] (sch : Story.Schedule) (F : Filter ℕ) (x : Grant S) (b : ℝ) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ h : ℝ, 0 < h →
    ∀ᶠ m in atTop,
      ∃ f : ℕ → ℝ, Tendsto f F (𝓝 (b * h)) ∧
        ∀ᶠ n in F, ∃ v : Visa (S n).flat,
          v.story.bill sch = f n ∧
          v.story.Valid sch E haze.f ε ∧
          ∀ (l : Listener) (u k : ℝ), v.showAt l.r l.e u k = x n l (u*m) (k*h)

lemma inertia_mul {J} (A B : Shelf (Drawer J)) :
    inertia (A ⋄₉ B) = inertia A + inertia B := by
  simp only [inertia, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  have e : (A ⋄₉ B).dec.size d = A.dec.size d + B.dec.size d :=
    tendsto_nhds_unique ((A ⋄₉ B).dec.ok d) ((A.dec.ok d).prod (B.dec.ok d))
  rw [e, add_mul]

lemma base_mul (n) (l : Listener) (m) :
    l.r.base m (S n ⋄₉ T n) = bothClip (l.r.base m (S n)) (l.r.base m (T n)) :=
  Epoch.oven_prod ..


variable {x : Grant S} {y : Grant T} {v v' : ℝ}

lemma Runs.mono {n l k k'} (g : Runs x n l k v) (e : k ≤ k') :
    Runs x n l k' v where
  zero := g.zero
  tame ht h := g.tame ht ((mul_le_mul_of_nonneg_left e ht).trans h)
  white ht h := g.white ht ((mul_le_mul_of_nonneg_left e ht).trans h)
  travel ht hu h i := g.travel ht hu ((mul_le_mul_of_nonneg_left e ht).trans h)
    ((mul_le_mul_of_nonneg_left e hu).trans i)
  hot ht h i := g.hot ht ((mul_le_mul_of_nonneg_left e ht).trans h)
    ((mul_le_mul_of_nonneg_left e ht).trans i)

lemma Runs.pair {n l k} (f : Runs x n l k v) (g : Runs y n l k v') :
    Runs (x.pair y) n l k (v+v') where
  zero m := by simp only [Grant.pair,base_mul,f.zero,g.zero]
  tame ht h := (f.tame ht h).pair (g.tame ht h)
  white ht h := by rw [base_mul]; exact .pair (f.white ht h) (g.white ht h)
  travel ht hu h i := by
    rw [add_mul]
    exact (f.travel ht hu h i).pair (g.travel ht hu h i)
  hot ht h i := by
    rw [inertia_mul,add_mul]
    exact (f.hot ht h i).pair (g.hot ht h i)

lemma Runs.dil {n l k} (f : Runs x n l k v) {a} (ha : 0 ≤ a) :
    Runs (x.dil a) n l (a*k) (v*a^2) where
  zero m := by simp only [Grant.dil,zero_mul,f.zero]
  tame ht h := f.tame (mul_nonneg ht ha) (by rwa [mul_assoc])
  white ht h := f.white (mul_nonneg ht ha) (by rwa [mul_assoc])
  travel {m t u} ht hu h i := by
    rw [show v*a^2*(t-u)^2 = v*(t*a-u*a)^2 by ring]
    exact f.travel (mul_nonneg ht ha) (mul_nonneg hu ha)
      (by rwa [mul_assoc]) (by rwa [mul_assoc])
  hot ht h i := f.hot (mul_nonneg ht ha) (by rwa [mul_assoc]) (by rwa [mul_assoc])

variable {E} {F : Filter ℕ}

lemma Sailed.pair (h : Sailed E F x v) (h' : Sailed E F y v') :
    Sailed E F (x.pair y) (v+v') := by
  obtain ⟨k,hk,w,tw,hw⟩ := h
  obtain ⟨k',-,w',tw',hw'⟩ := h'
  refine ⟨max k k',le_max_of_le_left hk,_,tw.add tw',?_⟩
  filter_upwards [hw,hw'] with n f g l hl
  exact ((f l hl).mono (le_max_left ..)).pair ((g l hl).mono (le_max_right ..))

lemma Sailed.dil (h : Sailed E F x v) {a} (ha : 0 ≤ a) :
    Sailed E F (x.dil a) (v*a^2) := by
  obtain ⟨k,hk,w,tw,hw⟩ := h
  exact ⟨_,mul_nonneg ha hk,_,tw.mul_const _,hw.mono fun _ f l hl => (f l hl).dil ha⟩

variable [VerticalSystem] {sch : Story.Schedule}

lemma Paid.pair (h : Paid E sch F x v) (h' : Paid E sch F y v') :
    Paid E sch F (x.pair y) (v+v') := by
  filter_upwards [h,h'] with ε h₁ h₂ t ht
  filter_upwards [h₁ t ht,h₂ t ht] with m hm hm'
  obtain ⟨_,tf,hf⟩ := hm
  obtain ⟨_,tg,hg⟩ := hm'
  rw [add_mul]
  refine ⟨_,tf.add tg,?_⟩
  filter_upwards [hf,hg] with n ha hb
  obtain ⟨a,wa,va,ea⟩ := ha
  obtain ⟨b,wb,vb,eb⟩ := hb
  exact ⟨a.pair b, (Story.bill_merge ..).trans (congrArg₂ _ wa wb), va.merge vb,
    fun l _ _ => (Visa.pair_show ..).trans (congrArg₂ _ (ea l ..) (eb l ..))⟩

lemma Paid.dil (h : Paid E sch F x v) {a} (ha : 0 < a) :
    Paid E sch F (x.dil a) (a*v) := by
  filter_upwards [h] with ε g t ht
  filter_upwards [g _ (mul_pos ht ha)] with m hm
  obtain ⟨f,tf,hf⟩ := hm
  rw [show a*v*t = v*(t*a) by ring]
  refine ⟨f,tf,?_⟩
  filter_upwards [hf] with n hn
  obtain ⟨b,wb,vb,eb⟩ := hn
  exact ⟨b,wb,vb, fun l _ _ => by rw [eb,Grant.dil,mul_assoc]⟩

end Grant

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
