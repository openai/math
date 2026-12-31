module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ProLattice.Linear
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Pi

/-! # A duet of lattices -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ProLattice

variable {E : Point}
variable {X : Type} [AddCommGroup X] [Module E.R X]
variable {Y : Type} [AddCommGroup Y] [Module E.R Y]

variable (A : ProLattice E X) (B : ProLattice E Y) (T : TanShift E)


variable (f g : X →ₗ[E.R] Y)

abbrev couple : ACloud T.target (Bool → A.Fiber T) :=
  ACloud.pi fun _ => A.cloud T

def duet : (Bool → A.Fiber T) →ₗ[T.target.R] B.Fiber T :=
  A.map B T f ∘ₗ LinearMap.proj false + A.map B T g ∘ₗ LinearMap.proj true

abbrev grid : Submodule T.target.R (Bool → A.Fiber T) :=
  Submodule.pi univ fun _ => LinearMap.range (A.lat T)

lemma mem_grid {x : Bool → A.Fiber T} :
    x ∈ A.grid T ↔ ∀ i, ∃ a, A.lat T a = x i :=
  ⟨fun h i => h i (mem_univ i),fun h i _ => h i⟩

lemma duet_lat (lf : A.Lip B f) (lg : A.Lip B g)
    (x : Bool → A.Fiber T) {a b} (ha : A.lat T a = x false) (hb : A.lat T b = x true) :
    A.duet B T f g x = B.lat T (T.extend f a + T.extend g b) := by
  rw [map_add,← lf.map_lat,← lg.map_lat, ha, hb]
  rfl


lemma duet_maps (lf : A.Lip B f) (lg : A.Lip B g) (x : Bool → A.Fiber T)
    (hx : x ∈ A.grid T) : A.duet B T f g x ∈ LinearMap.range (B.lat T) := by
  rw [mem_grid] at hx
  obtain ⟨_,a⟩ := hx false
  obtain ⟨_,b⟩ := hx true
  exact ⟨_,(A.duet_lat B T f g lf lg x a b).symm⟩

/-- Ground criteria. The second needn't even see bounded cost vectors. -/
structure Chord : Prop where
  span (k : ℕ) (y : Y) : ∃ a b c, y = f a + g b + (2^k : ℕ) • c
  independent (r : ℝ) (hr : 1 ≤ r) (a b : X) :
    a ∈ A.ball r → b ∈ A.ball r → f a + g b = 0 → a = 0 ∧ b = 0

private lemma Chord.copied (h : A.Chord f g) (y : T.copy Y) :
    ∃ a b c, y = T.extend f a + T.extend g b + weight T Y c := by
  let U := X × X × Y
  let u : U →ₗ[E.R] X := LinearMap.fst ..
  let v : U →ₗ[E.R] X := LinearMap.fst .. ∘ₗ LinearMap.snd ..
  let w : U →ₗ[E.R] Y := LinearMap.snd .. ∘ₗ LinearMap.snd ..
  let F (i : ℕ) : U →ₗ[E.R] Y := f ∘ₗ u + g ∘ₗ v + scale i • w
  have s (i) : Function.Surjective (F i) := by
    intro z
    obtain ⟨a,b,c,e⟩ := h.span i z
    exact ⟨(a,b,c),e.symm⟩

  have t : Function.Surjective (T.lin F) :=
    T.surjective_map (Point.Transfer.linearStable _) (Eventually.of_forall s)
  obtain ⟨z,rfl⟩ := t y
  refine ⟨T.extend u z,T.extend v z,T.extend w z,?_⟩
  let p := f ∘ₗ u
  let q := g ∘ₗ v
  rw [← T.extend_comp_apply,← T.extend_comp_apply]
  apply T.ext
  filter_upwards [T.rep_lin F z,T.rep_extend p z,T.rep_extend q z,T.rep_extend w z,
    rep_weight T (T.extend w z),
    T.rep_add (T.extend p z) (T.extend q z),
    T.rep_add (T.extend p z + T.extend q z) (weight T Y (T.extend w z))]
    with _ a b c d e g h
  rw [a,h,g,e,d,b,c]
  rfl


lemma duet_onto (lf : A.Lip B f) (lg : A.Lip B g) (h : A.Chord f g)
    (y : B.Fiber T) :
    ∃ x, y - A.duet B T f g x ∈ LinearMap.range (B.lat T) := by
  obtain ⟨y,rfl⟩ := B.proj_surjective T y
  obtain ⟨a,b,c,rfl⟩ := Chord.copied A T f g h y
  refine ⟨(fun i => cond i (A.proj T b) (A.proj T a)), c,?_⟩
  rw [map_add,map_add,← lf.map_proj,← lg.map_proj, add_comm]
  exact (add_sub_cancel_right ..).symm

private lemma independent_grid (h : A.Chord f g) {r : ℝ}
    (a b : T.copy X) (ha : A.lat T a ∈ A.disk T r)
    (hb : A.lat T b ∈ A.disk T r)
    (e : T.extend f a + T.extend g b = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨s,hs,hrs⟩ : ∃ s, 1 ≤ s ∧ r ≤ s := ⟨max 1 r,le_max_left ..,le_max_right ..⟩
  have ma := A.lat_backward T hs (A.disk_mono T hrs ha)
  have mb := A.lat_backward T hs (A.disk_mono T hrs hb)
  have both : ∀ᶠ ω in T.env, T.rep a ω = 0 ∧ T.rep b ω = 0 := by
    filter_upwards [T.mem_cset.mp ma,T.mem_cset.mp mb,T.rep_extend f a,T.rep_extend g b,
      T.rep_add (T.extend f a) (T.extend g b),T.rep_zero (X := fun _ => Y)]
      with ω p q u v w z

    apply h.independent _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ A.C_one) hs) _ _ p q
    rw [← u,← v,← w,e,z]
  constructor <;> apply T.ext
  · exact (both.and (T.rep_zero (X := fun _ => X))).mono fun _ h => h.1.1.trans h.2.symm
  · exact (both.and (T.rep_zero (X := fun _ => X))).mono fun _ h => h.1.2.trans h.2.symm

lemma duet_inj (lf : A.Lip B f) (lg : A.Lip B g) (h : A.Chord f g)
    (r) (x : Bool → A.Fiber T) (hx : x ∈ (A.couple T).ball r)
    (m : x ∈ A.grid T) (e : A.duet B T f g x = 0) : x = 0 := by
  rw [mem_grid] at m
  obtain ⟨a,ha⟩ := m false
  obtain ⟨b,hb⟩ := m true
  rw [duet_lat _ _ _ _ _ lf lg x ha hb] at e
  obtain ⟨rfl,rfl⟩ := independent_grid A T f g h (r := r) a b
    (ha.symm ▸ hx false) (hb.symm ▸ hx true)
    (B.lat_injective T (e.trans (map_zero _).symm))
  funext i
  cases i
  · exact ha.symm.trans (map_zero _)
  · exact hb.symm.trans (map_zero _)

end ProLattice
end OAI.NumberTheory.Langlands.BlochKato.TP
