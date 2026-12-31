module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.UltraAdd
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Return.Coset

/-!
# Split reflection along entropy transfer

For constant-scale constant-source transfer, the additive transfer functor
on finite-length Stone modules admits the underlying-group functor as a
natural direct summand (given a generator on the transferred regular set).
This will allow a second ultralimit to make late phase marks, with descent
on every short slot at once.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open scoped ENNReal
open Filter

namespace Return

variable {E : Point} {I : Type} {u : Ultrafilter I} {κ : I → Cardinal.{0}}
  (T : Point.Transfer (fun _ => E) u (fun _ => 1) κ)
variable {X : Type} [AddCommGroup X] [Module E.R X] {Y : Type} [AddCommGroup Y] [Module E.R Y]

/-- Transfer of a constant module. -/
abbrev Obj (X : Type) [AddCommGroup X] [Module E.R X] :=
  T.Obj (fun _ => X)

/-- Transferred map. -/
abbrev map (f : X →ₗ[E.R] Y) : Obj T X →ₗ[T.target.R] Obj T Y := T.lin (fun _ => f)

theorem map_rep (f : X →ₗ[E.R] Y) (v : Obj T X) :
    ∀ᶠ ω in T.env, T.rep (map T f v) ω = f (T.rep v ω) := T.rep_lin _ _

theorem map_comp {Z : Type} [AddCommGroup Z] [Module E.R Z]
    (g : Y →ₗ[E.R] Z) (f : X →ₗ[E.R] Y) (v : Obj T X) :
    map T (g.comp f) v = map T g (map T f v) := by
  apply T.ext
  filter_upwards [map_rep T (g.comp f) v, map_rep T g (map T f v), map_rep T f v]
    with ω h k l
  rw [h, k, l]; rfl

theorem map_sub' (f g : X →ₗ[E.R] Y) (v : Obj T X) :
    map T (f - g) v = map T f v - map T g v := by
  apply T.ext
  filter_upwards [map_rep T (f - g) v, map_rep T f v, map_rep T g v,
    T.rep_sub (map T f v) (map T g v)] with ω h k l m
  rw [h, m, k, l]; rfl

@[simp] theorem map_zero' (v : Obj T X) :
    map T (0 : X →ₗ[E.R] Y) v = 0 := by
  simpa using map_sub' T (0 : X →ₗ[E.R] Y) 0 v

theorem map_id (v : Obj T X) : map T LinearMap.id v = v :=
  T.ext (map_rep T LinearMap.id v)

variable (μ : T.Obj (fun _ => E.M))

private theorem act_eqv (x : X) : ∀ᶠ _i in (u : Filter I), E.Equivar (· • x : E.M → X) :=
  .of_forall fun _ a b => mul_smul a b x

/-- Diagonal entry by `μ`. -/
def enter (x : X) : Obj T X := T.map (fun _ m => m • x) μ

theorem rep_enter (x : X) :
    ∀ᶠ ω in T.env, T.rep (enter T μ x) ω = T.rep μ ω • x :=
  T.rep_map (act_eqv x) μ

theorem enter_sub (x y : X) :
    enter T μ (x - y) = enter T μ x - enter T μ y := by
  apply T.ext
  filter_upwards [rep_enter T μ (x - y), rep_enter T μ x, rep_enter T μ y,
    T.rep_sub (enter T μ x) (enter T μ y)] with ω h k l m
  rw [h, m, k, l, smul_sub]

@[simp] theorem enter_zero : enter T μ (0 : X) = 0 := by
  simpa using enter_sub T μ (0 : X) 0

theorem map_enter (f : X →ₗ[E.R] Y) (x : X) :
    map T f (enter T μ x) = enter T μ (f x) := by
  apply T.ext
  filter_upwards [map_rep T f (enter T μ x), rep_enter T μ x, rep_enter T μ (f x)]
    with ω h k l
  rw [h, k, l]
  exact E.equivar_linearMap f _ x

def Generator : Prop := ∀ ν, ∃ m : T.target.M, m • μ = ν

theorem generator_exists (h : ∀ᶠ i in u, Cardinal.mk E.M ≤ κ i) : ∃ μ, Generator T μ := by
  rcases (T.stone (fun _ => E.M) h).compact with h|⟨μ, hμ⟩
  · simp at h
  refine ⟨μ, fun ν => ?_⟩
  change ν ∈ MulAction.orbit _ μ
  rw [hμ]
  trivial

theorem enter_reflect (g : Generator T μ) (hX : E.Stone X) (x : X)
    (hx : enter T μ x = 0) : x = 0 := by
  have hk : T.set (fun _ => MulAction.orbit E.M x) ⊆ T.set (fun _ => {0}) := by
    rw [T.set_singleton_of T.rep_zero]
    rw [show T.set (fun _ => MulAction.orbit E.M x) = Set.range _ from T.set_range (act_eqv x)]
    rintro _ ⟨ν, rfl⟩
    obtain ⟨m, rfl⟩ := g ν
    rw [T.equivar_map (act_eqv x)]
    change m • enter T μ x = 0
    rw [hx, smul_zero]
  have ht := (T.set_subset_iff_tendsto (.of_forall fun _ => Point.stable_orbit x)
    (.of_forall fun _ => (E.compact_zero).stable)).mp hk
  simp only [one_mul] at ht
  exact hX.reflect E.compact_zero (tendsto_nhds_unique tendsto_const_nhds ht)
    ⟨1, one_smul _ x⟩

/-- A relation on every module. -/
abbrev Graph :=
  ∀ (X : Type) [AddCommGroup X] [Module E.R X], Obj T X → X → Prop

/-- Natural partial inverse data. `functional` is only required on Stone modules,
where equality can be tested by zero cost. -/
structure Good (R : Graph T) : Prop where
  enter {X : Type} [AddCommGroup X] [Module E.R X] (x : X) : R X (Return.enter T μ x) x
  sub {X : Type} [AddCommGroup X] [Module E.R X] {v w : Obj T X} {x y : X} :
    R X v x → R X w y → R X (v - w) (x - y)
  map {X : Type} [AddCommGroup X] [Module E.R X] {Y : Type} [AddCommGroup Y] [Module E.R Y]
      (f : X →ₗ[E.R] Y) {v : Obj T X} {x : X} :
    R X v x → R Y (Return.map T f v) (f x)
  functional {X : Type} [AddCommGroup X] [Module E.R X] {x : X} : E.Stone X → R X 0 x → x = 0

theorem exists_maximal (g : Generator T μ) : ∃ R, Maximal (Good T μ) R := by
  let R₀ : Graph T := fun _ _ _ v x => enter T μ x = v
  have gd : Good T μ R₀ :=
    ⟨fun _ => rfl, by
      rintro _ _ _ _ _ _ _ rfl rfl; exact enter_sub .., by
      rintro _ _ _ _ _ _ _ _ _ rfl; exact (map_enter ..).symm,
      fun h => enter_reflect T μ g h _⟩
  refine (zorn_le_nonempty₀ {R | Good T μ R} ?_ R₀ gd).imp fun _ h => h.2
  intro c hc hd R hR
  let U : Graph T := fun X _ _ v x => ∃ S ∈ c, S X v x
  refine ⟨U, ⟨fun x => ⟨R, hR, Good.enter (hc hR) x⟩, ?_, ?_, ?_⟩,
    fun S hS _ _ _ _ _ h => ⟨S, hS, h⟩⟩
  · rintro X _ _ v w x y ⟨S, hS, h⟩ ⟨S', hS', h'⟩
    rcases hd.total hS hS' with l|l
    · exact ⟨S', hS', Good.sub (hc hS') (l X _ _ _ _ h) h'⟩
    · exact ⟨S, hS, Good.sub (hc hS) h (l X _ _ _ _ h')⟩
  · rintro X _ _ Y _ _ f v x ⟨S, hS, h⟩
    exact ⟨S, hS, Good.map (hc hS) f h⟩
  · rintro X _ _ x hX ⟨S, hS, h⟩
    exact Good.functional (hc hS) hX h

variable {T μ} {R : Graph T}

theorem Good.zero (h : Good T μ R) : R X 0 0 := by
  simpa using h.enter (0 : X)

theorem Good.neg (h : Good T μ R) {v : Obj T X} {x} (hx : R X v x) : R X (-v) (-x) := by
  simpa using h.sub h.zero hx

theorem Good.add (h : Good T μ R) {v w : Obj T X} {x y}
    (hx : R X v x) (hy : R X w y) : R X (v + w) (x + y) := by
  simpa using h.sub hx (h.neg hy)

theorem Good.unique (h : Good T μ R) (hX : E.Stone X) {v : Obj T X} {x y}
    (hx : R X v x) (hy : R X v y) : x = y :=
  sub_eq_zero.mp (h.functional hX (by simpa using h.sub hx hy))

private theorem of_match (maxi : Maximal (Good T μ) R) {v : Obj T X} {x}
    (hmatch : ∀ {Y : Type} [AddCommGroup Y] [Module E.R Y], E.Stone Y →
      ∀ f : X →ₗ[E.R] Y, ∀ y, R Y (map T f v) y → f x = y) :
    R X v x := by
  have h := maxi.1
  let S : Graph T := fun Y _ _ w y => ∃ f : X →ₗ[E.R] Y, R Y (map T f v - w) (f x - y)
  have le : R ≤ S := by
    intro Y _ _ w y hw
    exact ⟨0, by simpa using h.neg hw⟩
  have good : Good T μ S := by
    refine ⟨fun x => le _ _ _ _ _ (h.enter x), ?_, ?_, ?_⟩
    · rintro Y _ _ w w' y y' ⟨f, hf⟩ ⟨g, hg⟩
      refine ⟨f - g, ?_⟩
      rw [map_sub', LinearMap.sub_apply, sub_sub_sub_comm, sub_sub_sub_comm (f x)]
      exact h.sub hf hg
    · rintro Y _ _ Z _ _ f w y ⟨g, hg⟩
      refine ⟨f.comp g, ?_⟩
      rw [map_comp, LinearMap.comp_apply, ← map_sub, ← map_sub]
      exact h.map f hg
    · rintro Y _ _ y hY ⟨f, hf⟩
      rw [sub_zero] at hf
      have := (hmatch hY f _ hf).symm
      simpa using this
  exact maxi.2 good le X _ _ _ _ ⟨LinearMap.id, by simpa [map_id] using (h.zero (X := X))⟩

private theorem lift_map (h : Good T μ R) (hX : E.Stone X) (hY : E.Stone Y)
    (f : X →ₗ[E.R] Y) (v : Obj T X) {y}
    (hy : R Y (map T f v) y) : ∃ x, f x = y := by
  have hmap := h.map f.range.mkQ hy
  rw [← map_comp, show f.range.mkQ.comp f = 0 by ext; simp, map_zero'] at hmap
  have eq := h.functional (hY.module_quotient (hX.linear_range f)) hmap
  exact (Submodule.Quotient.mk_eq_zero _).mp eq

private theorem pair {Z : Type} [AddCommGroup Z] [Module E.R Z] (h : Good T μ R)
    (v : Obj T X) (f : X →ₗ[E.R] Y) (g : X →ₗ[E.R] Z) {y z}
    (hy : R Y (map T f v) y) (hz : R Z (map T g v) z) :
    R (Y × Z) (map T (f.prod g) v) (y,z) := by
  have hp := h.add (h.map (LinearMap.inl _ _ Z) hy) (h.map (LinearMap.inr _ Y _) hz)
  rw [← map_comp, ← map_comp] at hp
  have hsum := map_sub' T (f.prod g) ((LinearMap.inr _ Y _).comp g) v
  rw [show f.prod g - (LinearMap.inr _ Y _).comp g =
    (LinearMap.inl _ _ Z).comp f by ext <;> simp] at hsum
  rw [← eq_sub_iff_add_eq.mp hsum]
  simpa using hp

theorem maximal_total (maxi : Maximal (Good T μ) R)
    (hX : E.Stone X) (v : Obj T X)
    (hsep : E.length X ≠ ⊤ ∨
      ∃ L : ℕ → Submodule E.R X, (⨅ n, L n) = ⊥ ∧ ∀ n,
        ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module E.R Y), E.Stone Y ∧
          ∃ f : X →ₗ[E.R] Y, (L n) = f.ker ∧ ∃ y, R Y (map T f v) y) :
    ∃ x, R X v x := by
  have h := maxi.1
  -- All equations recalled in-universe by a base solution and a kernel.
  let J := {p : (Submodule E.R X × X) //
    ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module E.R Y), E.Stone Y ∧
      ∃ f : X →ₗ[E.R] Y, p.1 = f.ker ∧ R Y (map T f v) (f p.2)}
  let K (j : J) := j.val.1
  let u (j : J) := j.val.2
  have c (j) : E.Compact (K j : Set X) := by
    obtain ⟨_, _, _, hy, _, eq, _⟩ := j.property
    rw [show K j = _ from eq]
    exact hX.ker hy _
  have d (i j : J) : ∃ k, K k ≤ K i ⊓ K j ∧ ∀ x, x - u k ∈ K k →
      x - u i ∈ K i ∧ x - u j ∈ K j := by
    obtain ⟨Y, _, _, hy, f, hf, hfy⟩ := i.property
    obtain ⟨Z, _, _, hz, g, hg, hgz⟩ := j.property
    have hp := pair h v f g hfy hgz
    obtain ⟨x, hx⟩ := lift_map h hX (hy.prod hz) (f.prod g) v hp
    rw [← hx] at hp
    refine ⟨⟨⟨(f.prod g).ker, x⟩, _, _, _, hy.prod hz, _, rfl, hp⟩, ?_⟩
    rw [show K i = _ from hf, show K j = _ from hg]
    refine ⟨(LinearMap.ker_prod ..).le, fun z hzx => ?_⟩
    change (f.prod g) (z - x) = 0 at hzx
    rw [map_sub, sub_eq_zero, hx] at hzx
    simp only [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact ⟨congrArg Prod.fst hzx, congrArg Prod.snd hzx⟩
  have dc : Directed (· ≥ ·) (fun j => {x | x - u j ∈ K j}) :=
    fun i j => (d i j).imp fun _ hd =>
      ⟨fun _ hx => (hd.2 _ hx).1, fun _ hx => (hd.2 _ hx).2⟩
  obtain ⟨x, hx⟩ : ∃ x, ∀ j, x - u j ∈ K j := by
    rcases hsep with hf|⟨L,z,g⟩
    · exact cosets hX hf K c u (fun i j => (d i j).imp fun _ hd => le_inf_iff.mp hd.1) dc
    have s (n) : ∃ j, K j = L n := by
      obtain ⟨Y,_,_,hy,f,e,y,r⟩ := g n
      obtain ⟨x,rfl⟩ := lift_map h hX hy f v r
      exact ⟨⟨(L n,x),Y,_,_,hy,f,e,r⟩,rfl⟩
    choose j e using s
    apply cosets' hX K c u dc j
    exact le_antisymm (le_iInf fun n => iInf_le K (j n)) (by simp_rw [e,z]; exact bot_le)
  refine ⟨x, of_match maxi ?_⟩
  intro Y _ _ hy f y r
  obtain ⟨z, rfl⟩ := lift_map h hX hy f v r
  rw [← sub_eq_zero, ← map_sub]
  exact hx ⟨(f.ker, z), _, _, _, hy, f, rfl, r⟩

variable (T)

/-- Data for the split reflection lemma. -/
structure Split where
  μ : T.Obj (fun _ => E.M)
  rel : Graph T
  maximal : Maximal (Good T μ) rel

theorem split_exists (h : ∀ᶠ i in u, Cardinal.mk E.M ≤ κ i) : Nonempty (Split T) := by
  obtain ⟨μ, g⟩ := generator_exists T h
  obtain ⟨rel, hr⟩ := exists_maximal T μ g
  exact ⟨μ, rel, hr⟩

namespace Split

variable {T} (s : Split T)

/-- Diagonal entry hom. -/
def up : X →+ Obj T X where
  toFun := enter T s.μ
  map_zero' := enter_zero ..
  map_add' x y := (sub_eq_iff_eq_add.mp <|
    (enter_sub T s.μ (x+y) y).symm.trans (by rw [add_sub_cancel_right]))

theorem map_up (f : X →ₗ[E.R] Y) (x : X) : map T f (s.up x) = s.up (f x) := map_enter ..


/-- Total and functional. -/
structure Reflects (X : Type) [AddCommGroup X] [Module E.R X] : Prop where
  stone : E.Stone X
  total (v : Obj T X) : ∃ x, s.rel X v x

theorem finite (hX : E.Stone X) (hf : E.length X ≠ ⊤) : s.Reflects X :=
  ⟨hX,fun v => maximal_total s.maximal hX v (.inl hf)⟩

theorem countable (hX : E.Stone X)
    {Y : ℕ → Type} [∀ n, AddCommGroup (Y n)] [∀ n, Module E.R (Y n)]
    (f : ∀ n, X →ₗ[E.R] Y n) (r : ∀ n, s.Reflects (Y n))
    (sep : ∀ x, (∀ n, f n x = 0) → x = 0) : s.Reflects X := by
  refine ⟨hX,fun v => maximal_total s.maximal hX v (.inr ⟨fun n => (f n).ker,?_,?_⟩)⟩
  · exact le_bot_iff.mp (fun x hx => sep x ((Submodule.mem_iInf _).mp hx))
  · exact fun n => ⟨Y n,_,_,(r n).stone, f n,rfl,(r n).total _⟩

variable (hX : s.Reflects X) (hY : s.Reflects Y)

def back : Obj T X →+ X where
  toFun v := (hX.total v).choose
  map_zero' := s.maximal.1.functional hX.stone (hX.total 0).choose_spec
  map_add' v w := s.maximal.1.unique hX.stone (hX.total _).choose_spec
    (s.maximal.1.add (hX.total v).choose_spec (hX.total w).choose_spec)

theorem rel_back (v : Obj T X) : s.rel X v (s.back hX v) :=
  (hX.total v).choose_spec

theorem back_map (f : X →ₗ[E.R] Y) (v : Obj T X) :
    s.back hY (map T f v) = f (s.back hX v) :=
  s.maximal.1.unique hY.stone (s.rel_back ..) (s.maximal.1.map f (s.rel_back ..))

@[simp] theorem back_up (x : X) : s.back hX (s.up x) = x :=
  s.maximal.1.unique hX.stone (s.rel_back ..) (s.maximal.1.enter x)

end Split
end Return
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
