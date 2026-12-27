module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Loom.Orbital
public import Mathlib.RingTheory.Finiteness.Prod

/-! Abstract finiteness and acyclicity lemmas by two-chart Laurent calculation. -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Function

namespace BSD.Common.Loom

variable {R A B C : Type*} [CommRing R]
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module R A] [Module R B] [Module R C]
  {t : Module.End R A} {u : Module.End R B}
  {ι : Type*}

/-- Finite-type on the A side, localizing to C. -/
structure Shore (t : Module.End R A) (p : Module.End R C) (f : A →ₗ[R] C) : Prop where
  orbital : Orbital t
  step : ∀ x, f (t x) = p (f x)
  zero : ∀ x, f x = 0 → ∀ᶠ n : ℕ in atTop, (t^n) x = 0
  clear : ∀ z, ∀ᶠ n : ℕ in atTop, (p^n) z ∈ LinearMap.range f

variable {p q : Module.End R C} {f : A →ₗ[R] C} {g : B →ₗ[R] C}

lemma step_pow {f : A →ₗ[R] C} (h : ∀ x, f (t x) = p (f x)) (n : ℕ) (x : A) :
    f ((t^n) x) = (p^n) (f x) := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ', h, ih]

namespace Shore

lemma mem_step (a : Shore t p f) {z : C} (h : z ∈ LinearMap.range f) : p z ∈ LinearMap.range f := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨_,a.step x⟩

lemma mem_pow (a : Shore t p f) {z : C} (h : z ∈ LinearMap.range f) (n : ℕ) :
    (p^n) z ∈ LinearMap.range f := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨_,step_pow a.step n x⟩

section

def level (_a : Shore t p f) (L : Ladder t) (d : ℕ) : Submodule R C where
  carrier := {z | ∀ᶠ n : ℕ in atTop, (p^n) z ∈ (L.F (d+n)).map f}
  zero_mem' := Eventually.of_forall fun _ => by rw [map_zero]; exact Submodule.zero_mem _
  add_mem' h k := h.mp (k.mono fun _ ky hx => by rw [map_add]; exact add_mem hx ky)
  smul_mem' r _ h := h.mono fun _ hx => by rw [map_smul]; exact Submodule.smul_mem _ _ hx

lemma mem_level (a : Shore t p f) {L : Ladder t} {d m : ℕ} {z : C}
    (h : (p^m) z ∈ (L.F (d+m)).map f) : z ∈ a.level L d := by
  refine eventually_atTop.mpr ⟨m,fun n hn => ?_⟩
  induction n,hn using Nat.le_induction with
  | base => exact h
  | succ n hn ih =>
    rw [pow_succ', Module.End.mul_apply, ← add_assoc]
    obtain ⟨x,hx,e⟩ := ih
    rw [← e]
    exact ⟨_,L.step hx,a.step x⟩

lemma some_level (a : Shore t p f) (L : Ladder t) (z : C) :
    ∃ d, z ∈ a.level L d := by
  obtain ⟨m,x,e⟩ := (a.clear z).exists
  obtain ⟨d,hx⟩ := L.exhaustive x
  exact ⟨d,a.mem_level (m := m) ⟨_,L.mono (Nat.le_add_right ..) hx,e⟩⟩

lemma mono_level (a : Shore t p f) (L : Ladder t) : Monotone (a.level L) := by
  intro d e le z h
  obtain ⟨n,hn⟩ := Eventually.exists h
  exact a.mem_level (m := n) (Submodule.map_mono (L.mono (by omega)) hn)

lemma bound_other (a : Shore t p f) (b : Shore u q g)
    (pq : ∀ z, p (q z) = z) (L : Ladder t) :
    ∃ d, ∀ y, g y ∈ a.level L d := by
  obtain ⟨S,hS,e⟩ := b.orbital
  obtain ⟨d,h⟩ := compact_exists (S.map g) (hS.map _) _ (a.mono_level L) (fun z _ => a.some_level L z)
  refine ⟨d, e ((a.level L d).comap g) (Submodule.map_le_iff_le_comap.mp h) ?_⟩
  intro y hy
  rw [Submodule.mem_comap,b.step]
  obtain ⟨n,hn⟩ := Eventually.exists (show g y ∈ a.level L d from hy)
  refine a.mem_level (m := n+1) ?_
  rw [pow_succ, Module.End.mul_apply, pq]
  exact Submodule.map_mono (L.mono (by omega)) hn

lemma bounded [IsNoetherianRing R] (a : Shore t p f) (b : Shore u q g)
    (pq : ∀ z, p (q z) = z) :
    ∃ S : Submodule R A, S.FG ∧ ∀ x y, f x = g y → x ∈ S := by
  obtain ⟨L⟩ := a.orbital.ladder
  obtain ⟨i,hi⟩ := a.bound_other b pq L
  obtain ⟨j,hj⟩ := L.saturation
  let d := i + j
  refine ⟨L.F d,L.finite d,fun x y e => ?_⟩

  suffices ∃ n : ℕ, (t^n) x ∈ L.F (d+n) by
    obtain ⟨n,hn⟩ := this
    induction n with
    | zero => simpa using hn
    | succ n ih =>
      apply ih
      rw [pow_succ', Module.End.mul_apply] at hn
      exact hj _ (by omega) _ hn
  obtain ⟨n,z,hz,ez⟩ := Eventually.exists (a.mono_level L (show i ≤ d by omega) (hi y))
  obtain ⟨m,hm⟩ := (a.zero ((t^n) x - z) (by rw [map_sub, step_pow a.step,e,ez,sub_self])).exists
  rw [map_sub, sub_eq_zero] at hm
  refine ⟨n+m,?_⟩
  rw [add_comm n, pow_add,Module.End.mul_apply,hm,add_comm m,← add_assoc]
  clear hm
  induction m with
  | zero => simpa
  | succ m ih => rw [pow_succ', Module.End.mul_apply]; exact L.step ih

end
end Shore

def diff (f : A →ₗ[R] C) (g : B →ₗ[R] C) : A × B →ₗ[R] C :=
  f.coprod (-g)

@[simp] lemma diff_apply (x : A × B) : diff f g x = f x.1 - g x.2 := by
  simp [diff,sub_eq_add_neg]

lemma range_diff : LinearMap.range (diff f g) = LinearMap.range f ⊔ LinearMap.range g := by
  simp [diff,LinearMap.range_coprod]

lemma Shore.finite_kernel [IsNoetherianRing R] (a : Shore t p f) (b : Shore u q g)
    (pq : ∀ z, p (q z) = z) (qp : ∀ z, q (p z) = z) :
    Module.Finite R (LinearMap.ker (diff f g)) := by
  obtain ⟨S,hS,i⟩ := a.bounded b pq
  obtain ⟨T,hT,j⟩ := b.bounded a qp
  have le : LinearMap.ker (diff f g) ≤ S.prod T := by
    intro x h
    rw [LinearMap.mem_ker, diff_apply, sub_eq_zero] at h
    exact ⟨i _ _ h,j _ _ h.symm⟩
  have := Module.Finite.iff_fg.mpr (hS.prod hT)
  exact Module.Finite.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le)

/-- The right-hand image with allowance for n poles. -/
def drift (p : Module.End R C) (g : B →ₗ[R] C) (n : ℕ) : Submodule R C :=
  LinearMap.range ((p^n).comp g)

lemma retract_pow (h : ∀ z, p (q z) = z) (n : ℕ) (z : C) :
    (p^n) ((q^n) z) = z := by

  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ p, pow_succ' q, Module.End.mul_apply, Module.End.mul_apply,h,ih]

namespace Shore

lemma mem_drift (b : Shore u q g) (pq : ∀ z, p (q z) = z) (z : C) :
    ∀ᶠ n in atTop, z ∈ drift p g n := by
  filter_upwards [b.clear z] with n hn
  obtain ⟨y,hy⟩ := hn
  exact ⟨y,by rw [LinearMap.comp_apply,hy,retract_pow pq]⟩

lemma drift_back (b : Shore u q g)
    (pq : ∀ z, p (q z) = z) (qp : ∀ z, q (p z) = z)
    (n : ℕ) {z : C} (hz : z ∈ drift p g n) : q z ∈ drift p g n := by
  obtain ⟨y,rfl⟩ := hz
  refine ⟨u y,?_⟩
  rw [LinearMap.comp_apply, b.step, LinearMap.comp_apply]
  cases n with
  | zero => simp
  | succ n =>
    rw [show (p^(n+1)) (q (g y)) = (p^n) (g y) by rw [pow_succ,Module.End.mul_apply,pq]]
    rw [pow_succ', Module.End.mul_apply,qp]

/-- Eventual surjectivity of the Čech differential. -/
lemma acyclic (a : Shore t p f) (b : Shore u q g)
    (pq : ∀ z, p (q z) = z) (qp : ∀ z, q (p z) = z) :
    ∀ᶠ n : ℕ in atTop, Surjective (diff f ((p^n).comp g)) := by
  obtain ⟨S,hS,e⟩ := a.orbital

  filter_upwards [compact_eventually (S.map (q.comp f)) (hS.map _) _ (fun x _ => b.mem_drift pq x)]
    with n hn
  let P := LinearMap.range f ⊔ drift p g n
  have hL (x : A) : q (f x) ∈ P :=
    e (P.comap (q.comp f))
      (Submodule.map_le_iff_le_comap.mp (hn.trans le_sup_right))
      (fun y _ => by
        change q (f (t y)) ∈ P
        rw [a.step,qp]
        exact Submodule.mem_sup_left ⟨y,rfl⟩)
      x
  have h {z : C} (hz : z ∈ P) : q z ∈ P := by
    obtain ⟨_,⟨x,rfl⟩,w,hw,rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add]
    exact add_mem (hL x) (Submodule.mem_sup_right (b.drift_back pq qp n hw))
  rw [← LinearMap.range_eq_top, range_diff]
  refine top_unique fun z _ => ?_
  obtain ⟨m,hm⟩ := (a.clear z).exists
  replace hm : (p^m) z ∈ P := Submodule.mem_sup_left hm
  change z ∈ P
  induction m with
  | zero => simpa using hm
  | succ m ih =>
    apply ih
    simpa only [pow_succ',Module.End.mul_apply,qp] using h hm

lemma drift_finite (b : Shore u q g) (pq : ∀ z, p (q z) = z) (n : ℕ) :
    ∃ S : Submodule R C, S.FG ∧ drift p g n ≤ LinearMap.range g ⊔ S := by
  obtain ⟨H,hH,e⟩ := b.orbital
  induction n with
  | zero => exact ⟨⊥, Submodule.fg_bot, by rintro _ ⟨x,rfl⟩; simp⟩
  | succ n ih =>
    obtain ⟨S,hS,le⟩ := ih
    let v := (p^(n+1)).comp g
    refine ⟨S ⊔ H.map v,hS.sup (hH.map _), ?_⟩
    rw [← sup_assoc]
    let P := (LinearMap.range g ⊔ S ⊔ H.map v).comap v
    rintro _ ⟨y,rfl⟩
    refine e P (Submodule.map_le_iff_le_comap.mp le_sup_right) ?_ y
    intro x _
    rw [show P = _ from rfl, Submodule.mem_comap, LinearMap.comp_apply, pow_succ,
      Module.End.mul_apply,b.step,pq]
    exact Submodule.mem_sup_left (le ⟨x,rfl⟩)

lemma overflow (a : Shore t p f) (b : Shore u q g)
    (pq : ∀ z, p (q z) = z) (qp : ∀ z, q (p z) = z) :
    ∃ S : Submodule R C, S.FG ∧ LinearMap.range (diff f g) ⊔ S = ⊤ := by
  obtain ⟨n,e⟩ := (a.acyclic b pq qp).exists
  obtain ⟨S,hS,le⟩ := b.drift_finite pq n

  refine ⟨S,hS,?_⟩
  rw [← LinearMap.range_eq_top,range_diff] at e
  rw [range_diff, sup_assoc]
  exact top_unique (e ▸ sup_le_sup_left le _)

end Shore

variable [Fintype ι]

def ties (r : ι → R) (A : Type*) [AddCommGroup A] [Module R A] :
    Submodule R (ι → A) where
  carrier := {x | ∑ i, r i • x i = 0}
  zero_mem' := by simp
  add_mem' hx hy := by
    simp only [_root_.Set.mem_ofPred_eq, Pi.add_apply, smul_add,Finset.sum_add_distrib] at *
    rw [hx,hy,zero_add]
  smul_mem' c x h := by
    change ∑ i, r i • c • x i = 0
    simp_rw [smul_comm _ c, ← Finset.smul_sum]
    rw [show ∑ i, r i • x i = 0 from h,smul_zero]

variable (r : ι → R)

def coords (f : A →ₗ[R] B) : (ι → A) →ₗ[R] (ι → B) :=
  LinearMap.pi fun i => f.comp (LinearMap.proj i)

def knot (f : A →ₗ[R] B) : ties r A →ₗ[R] ties r B :=
  (coords f).restrict fun x h => by
    change ∑ i, r i • f (x i) = 0
    simp_rw [← f.map_smul, ← map_sum]
    rw [show ∑ i, r i • x i = 0 from h,map_zero]

@[simp] lemma knot_apply (f : A →ₗ[R] B) (x : ties r A) (i : ι) :
    (knot r f x).val i = f (x.val i) := rfl

@[simp] lemma knot_pow (n : ℕ) (x : ties r A) (i : ι) :
    ((knot r t ^ n) x).val i = (t^n) (x.val i) := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ',ih]

lemma Orbital.coords (h : Orbital t) : Orbital (coords (ι := ι) t) := by
  classical
  refine h.family (fun i => LinearMap.single _ (fun _ : ι => A) i) ?_ ?_
  · intro i x
    ext j
    change (Pi.single i (t x) : ι → A) j = t ((Pi.single i x : ι → A) j)
    by_cases e : j=i <;> simp [e]
  · intro P h x
    rw [← Finset.univ_sum_single x]
    exact Submodule.sum_mem _ fun i _ => h i _

lemma knot_clear (a : Shore t p f) (z : ties r C) :
    ∀ᶠ n : ℕ in atTop, (knot r p ^ n) z ∈ LinearMap.range (knot r f) := by
  obtain ⟨n,h⟩ := (eventually_all.mpr (fun i => a.clear (z.val i))).exists
  choose x hx using h
  have e : f (∑ i, r i • x i) = 0 := by
    simp_rw [map_sum,map_smul,hx,← map_smul,← map_sum,
      show ∑ i, r i • z.val i = 0 from z.2,map_zero]
  obtain ⟨m,hm⟩ := eventually_atTop.mp (a.zero _ e)
  refine eventually_atTop.mpr ⟨n+m,fun k le => ?_⟩
  obtain ⟨d,rfl⟩ : ∃ d, k=d+n := ⟨k-n,by omega⟩
  refine ⟨⟨fun i => (t^d) (x i), ?_⟩, ?_⟩
  · simpa [ties] using hm d (by omega)
  · ext i
    rw [knot_apply,knot_pow,pow_add, Module.End.mul_apply, ← hx]
    exact step_pow a.step d _

variable [IsNoetherianRing R]

lemma relation (a : Shore t p f) : Shore (knot r t) (knot r p) (knot r f) where
  orbital := by
    unfold knot
    apply a.orbital.coords.sub
  step x := by ext i; simp [a.step]
  zero x e := by
    have e' (i : ι) : f (x.val i) = 0 := congrArg (fun y => y.val i) e
    filter_upwards [eventually_all.mpr (fun i => a.zero _ (e' i))] with n hn
    ext i
    rw [knot_pow]
    exact hn i
  clear := knot_clear r a

lemma Shore.lifts (a : Shore t p f) (b : Shore u q g)
    (pq : ∀ z, p (q z) = z) (qp : ∀ z, q (p z) = z) :
    ∀ᶠ n : ℕ in atTop, Lifts r (diff f ((p^n).comp g)) := by
  filter_upwards [(relation r a).acyclic (relation r b)
    (fun z => by ext; simp [pq]) (fun z => by ext; simp [qp])] with n he
  intro z hz
  obtain ⟨⟨x,y⟩,e⟩ := he ⟨z,hz⟩
  refine ⟨fun i => (x.val i,y.val i), ?_, ?_⟩
  · intro i
    simpa using congrArg (fun z => z.val i) e
  · ext
    · simp [Prod.fst_sum]; exact x.2
    · simp [Prod.snd_sum]; exact y.2

omit [IsNoetherianRing R] in
/-- In a commutative square with horizontal arrows isomorphisms, if left vertical
is surjective and lifts with a relation then so does right vertical. -/
lemma move_lifts {D : Type*} [AddCommGroup D] [Module R D]
    (f : A →ₗ[R] B) (g : C →ₗ[R] D)
    (e : A ≃ₗ[R] C) (d : B ≃ₗ[R] D) (h : ∀ x, g (e x) = d (f x))
    (hs : Surjective f) (hl : Lifts r f) : Surjective g ∧ Lifts r g := by
  constructor
  · intro y
    obtain ⟨y,rfl⟩ := d.surjective y
    obtain ⟨x,rfl⟩ := hs y
    exact ⟨e x,h x⟩
  · intro z hz
    obtain ⟨y,hy,ey⟩ := hl (fun i => d.symm (z i))
      (by simp_rw [← map_smul,← map_sum,hz,map_zero])
    exact ⟨fun i => e (y i), fun i => by rw [h,hy,d.apply_symm_apply],
      by simp_rw [← map_smul,← map_sum,ey,map_zero]⟩

end BSD.Common.Loom

end OAI.NumberTheory.BirchSwinnertonDyer
