module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Fold.Flight
public import OAI.NumberTheory.Langlands.WireSys.Fan

/-!
# Fuze triangles from wind comparisons

* weave — within locked generic
* flight — from locked generic to regular

Angles motion tuple ignored at low axis. These are on the passive rank
side *before* any year operators.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall
open FundamentalCurve Filter Topology WireSys

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {A : Type} [Finite A] {I J K : Type} {U : UFrame I} {V : UFrame J} {W : UFrame K}

def extend {G : Type} [One G] (h : A → G) (i : Option A) : G := i.elim 1 h

def wspec (L : T.Lock) (h : A → T.Z) := (L.act (extend h)).spec

def Fold.fspec (τ : Fold T (Option A)) (L : T.Lock) (h : A → T.Z) :=
  τ.fly L (extend h)

abbrev weave (L : T.Lock) (h : J → A → T.Z) :
    Fuze (fun _ : I => L.prod (Option A)) (fun _ : J => L.prod (Option A)) :=
  fun _ j => wspec L (h j)

abbrev Fold.flight (τ : Fold T (Option A)) (L : T.Lock) (h : J → A → T.Z) :
    Fuze (fun _ : I => L.prod (Option A)) (fun _ : J => T.unary) :=
  fun _ j => τ.fspec L (h j)

variable (τ : Fold T (Option A)) (L : T.Lock)

theorem weave_real (b : U.Branch V) (h : J → A → T.Z) :
    (weave L h).Real b :=
  Fuze.real_emb _ _

omit [Finite A] in
lemma extend_mul {G : Type} [Monoid G] (h k : A → G) :
    extend (h * k) = extend h * extend k := by
  funext a
  cases a
  · exact (mul_one _).symm
  · rfl

omit [Finite A] in
lemma extend_one {G : Type} [One G] : extend (1 : A → G) = 1 := by
  funext a
  cases a <;> rfl

omit [Finite A] in
lemma extend_near {G : Type} [Group G] [TopologicalSpace G]
    {h k : I → A → G} {l : Filter I}
    (near : Tendsto (fun i => h i * (k i)⁻¹) l (𝓝 1)) :
    Tendsto (fun i => extend (h i) * (extend (k i))⁻¹) l (𝓝 1) := by
  apply tendsto_pi_nhds.mpr
  rintro (_|a)
  · simp [extend, tendsto_const_nhds]
  · exact tendsto_pi_nhds.mp near a

lemma Fold.fspec_mul (h k : A → T.Z)
    {R} (x : (L.prod (Option A)).pred R) :
    (τ.fspec L (h*k)).sp x = (τ.fspec L k).sp ((wspec L h).sp x) := by
  unfold fspec
  rw [extend_mul]
  exact τ.fly_mul ..

lemma wspec_mul (h k : A → T.Z)
    {R} (x : (L.prod (Option A)).pred R) :
    (wspec L (h*k)).sp x = (wspec L k).sp ((wspec L h).sp x) := by
  unfold wspec
  rw [extend_mul]
  apply (L.prodSub (Option A)).incl.injective
  exact T.act_mul (extend h) (extend k) x.val

lemma wspec_one {R} (x : (L.prod (Option A)).pred R) :
    (wspec L 1).sp x = x := by
  unfold wspec
  rw [extend_one]
  apply (L.prodSub (Option A)).incl.injective
  change (T.act 1) x.val = x.val
  rw [T.act_one]
  rfl

variable [T.ProductLaws]

lemma wspec_near {h k : I → A → T.Z} {l : Filter I}
    (near : Tendsto (fun i => h i * (k i)⁻¹) l (𝓝 1))
    {R} (x : (L.prod (Option A)).pred R) :
    Tendsto (fun i => dist ((wspec L (h i)).sp x) ((wspec L (k i)).sp x)) l (𝓝 0) :=
  Fold.near_lock L (extend_near near) x

lemma Fold.fspec_near {h k : I → A → T.Z} {l : Filter I}
    (near : Tendsto (fun i => h i * (k i)⁻¹) l (𝓝 1))
    {R} (x : (L.prod (Option A)).pred R) :
    Tendsto (fun i => dist ((τ.fspec L (h i)).sp x) ((τ.fspec L (k i)).sp x)) l (𝓝 0) :=
  τ.near_fly L (extend_near near) x

variable {b : U.Branch V} {c : V.Branch W}
    {p : J → A → T.Z} {h k : K → A → T.Z}

theorem weave_triangle
    (near : ∀ᶠ i in U.f, Tendsto (fun m => (p (c.base m) * h m) * (k m)⁻¹)
      ((b.trans c).over i).f (𝓝 1)) :
    Fuze.Triangle b c (weave L p) (weave L h) (weave L k) := by
  filter_upwards [near] with i hi R x
  refine (wspec_near L hi x).congr fun m => ?_
  rw [wspec_mul, dist_comm]

theorem Fold.flight_triangle
    (near : ∀ᶠ i in U.f, Tendsto (fun m => (p (c.base m) * h m) * (k m)⁻¹)
      ((b.trans c).over i).f (𝓝 1)) :
    Fuze.Triangle b c (weave L p) (τ.flight L h) (τ.flight L k) := by
  filter_upwards [near] with i hi R x
  refine (τ.fspec_near L hi x).congr fun m => ?_
  rw [fspec_mul, dist_comm]

variable [T.SecantLaws] [RankQuotients.{0}]

theorem Fold.clear_fspec {h : I → A → T.Z}
    (esc : T.Escapes (extend ∘ h) U.f) :
    Crystal U (τ.fspec L ∘ h) :=
  τ.clear_fly L esc

theorem Fold.clear_fspec_of_near {h h' : I → A → T.Z}
    (near : Tendsto (fun i => h i * (h' i)⁻¹) U.f (𝓝 1))
    (esc : T.Escapes (extend ∘ h') U.f) :
    Crystal U (τ.fspec L ∘ h) :=
  (crystal_near (q := τ.fspec L ∘ h') fun _ x => τ.fspec_near L near x).mpr
    (τ.clear_fspec L esc)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall
