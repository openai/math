module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Tower.Stone
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Rank of lattices

For compact modules, residually of finite length, qₚ(X) = length(X/p).
Monotone for injections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Rank

variable {E : Point} {p : ℕ} {X Y Z : Type}
    [AddCommGroup X] [Module E.R X] [AddCommGroup Y] [Module E.R Y]
    [AddCommGroup Z] [Module E.R Z]

open Function
open scoped ENNReal

section
variable (E p X)

abbrev mul : X →ₗ[E.R] X := DistribSMul.toLinearMap E.R X p

abbrev ideal : Submodule E.R X := LinearMap.range (mul E p X)

abbrev Quotient := X ⧸ ideal E p X

abbrev mk : X →ₗ[E.R] Quotient E p X := (ideal E p X).mkQ

lemma surj : Surjective (mk E p X) := Submodule.mkQ_surjective _

lemma eq_zero_iff (x : X) :
    mk E p X x = 0 ↔ ∃ y, p • y = x :=
  Submodule.Quotient.mk_eq_zero _

def q : ℝ≥0∞ := E.length (Quotient E p X)

structure Lat : Prop where
  stone : E.Stone X
  separated : ∃ (S : Tower E.R) (_ : S.Stone)
    (_ : ∀ n, E.length (S.X n) ≠ ⊤) (f : X →ₗ[E.R] S.lim), Injective f
  free : Injective (mul E p X)
  fin : q E p X ≠ ⊤

end

section
variable (p)

def map (f : X →ₗ[E.R] Y) : Quotient E p X →ₗ[E.R] Quotient E p Y :=
  (ideal E p X).mapQ _ f (by rintro _ ⟨x, rfl⟩; exact ⟨f x, (map_nsmul f p x).symm⟩)

@[simp] lemma map_mk (f : X →ₗ[E.R] Y) (x : X) :
    map p f (mk E p X x) = mk E p Y (f x) := rfl

lemma map_surjective (f : X →ₗ[E.R] Y) (hf : Surjective f) : Surjective (map p f) := by
  rintro y
  obtain ⟨y,rfl⟩ := surj E p Y y
  obtain ⟨x,rfl⟩ := hf y
  exact ⟨mk E p X x, rfl⟩

lemma q_surjective (f : X →ₗ[E.R] Y) (hf : Surjective f) : q E p Y ≤ q E p X :=
  E.length_le_of_surjective _ (map_surjective p f hf)

lemma q_of_finite (hx : E.length X ≠ ⊤) :
    q E p X = E.length (LinearMap.ker (mul E p X)) := by
  have h : E.length (ideal E p X) ≠ ⊤ := ne_top_of_le_ne_top hx (E.length_submodule_le _)
  apply (WithTop.add_left_inj h).mp
  exact (add_comm _ (q E p X)).trans <| (E.length_quotient_add_length _).trans
    (E.length_range_add_length_ker _).symm

lemma q_le_of_finite (f : X →ₗ[E.R] Y) (hf : Injective f) (hy : E.length Y ≠ ⊤) :
    q E p X ≤ q E p Y := by
  rw [q_of_finite p (ne_top_of_le_ne_top hy (E.length_le_of_injective _ hf)), q_of_finite p hy]
  refine E.length_le_of_injective (f.restrict ?_) fun _ _ e =>
    Subtype.ext (hf (congrArg Subtype.val e))
  intro x hx
  change p • x = 0 at hx
  change p • f x = 0
  rw [← map_nsmul, hx, map_zero]

end

section
variable (p)

lemma ker_map (f : X →ₗ[E.R] Y) (hf : Surjective f) :
    ((map p f).ker : Set (Quotient E p X)) = mk E p X '' (f.ker : Set X) := by
  ext x
  constructor
  · obtain ⟨x,rfl⟩ := surj E p X x
    intro hx
    obtain ⟨y,h⟩ := (eq_zero_iff E p Y (f x)).mp hx
    obtain ⟨y,rfl⟩ := hf y
    refine ⟨x - p • y, ?_, ?_⟩
    · change f _ = 0
      rw [map_sub, map_nsmul, h, sub_self]
    rw [map_sub, (eq_zero_iff ..).mpr ⟨_,rfl⟩, sub_zero]
  · rintro ⟨x,hx,rfl⟩
    change f x = 0 at hx
    change mk E p Y (f x) = 0
    rw [hx, map_zero]

lemma quotient_stone (sx : E.Stone X) : E.Stone (Quotient E p X) :=
  sx.module_quotient (sx.linear_range _)

lemma q_range (f : X →ₗ[E.R] Y) : q E p f.range =
    E.h Set.univ (mk E p X '' (f.ker : Set X)) := by
  have hf := f.surjective_rangeRestrict
  have h := ker_map p _ hf
  rw [LinearMap.ker_rangeRestrict] at h
  rw [← h, ← E.length_range, LinearMap.range_eq_top.mpr (map_surjective p _ hf), E.length_top]
  rfl

lemma q_iSup {T : Tower E.R} (sx : E.Stone X) (st : T.Stone)
    (f : X →ₗ[E.R] T.lim) (hf : Injective f) :
    q E p X = ⨆ n, q E p ((T.π n).comp f).range := by
  let K n : Set X := ((T.π n).comp f).ker
  have hm : Antitone K := by
    intro m n le x hx
    change T.π n (f x) = 0 at hx
    change T.π m (f x) = 0
    rw [← T.down_π le, hx, map_zero]
  have hc n : E.Compact (K n) := sx.ker (st n) _
  have hi : ⋂ n, K n = {0} := by
    ext x
    rw [Set.mem_singleton_iff, Set.mem_iInter]
    exact ⟨fun h => hf (T.ext fun n => by rw [map_zero, map_zero]; exact h n),
      by rintro rfl n; exact map_zero _⟩
  have sq := quotient_stone p sx
  have eq := E.equivar_linearMap (mk E p X)
  have dm : Antitone (fun n => mk E p X '' K n) :=
    fun _ _ le => Set.image_mono (hm le)
  simp_rw [q_range p]
  rw [← sq.h_iInter dm.directed_ge (fun n => (hc n).image eq),
    ← sx.image_iInter sq eq hm.directed_ge hc, hi, Set.image_singleton, map_zero]
  rfl

end

lemma Lat.q_mono (sx : E.Stone X) (hy : Lat E p Y)
    (f : X →ₗ[E.R] Y) (hf : Injective f) :
    q E p X ≤ q E p Y := by
  obtain ⟨T,st,fin,g,hg⟩ := hy.separated
  rw [q_iSup p sx st (g.comp f) (hg.comp hf), q_iSup p hy.stone st g hg]
  apply iSup_mono
  intro n
  exact q_le_of_finite p (Submodule.inclusion (by rintro _ ⟨x,rfl⟩; exact ⟨f x,rfl⟩))
    (Submodule.inclusion_injective _) (ne_top_of_le_ne_top (fin n) (E.length_submodule_le _))

lemma Lat.sub (hy : Lat E p Y) {A : Submodule E.R Y}
    (ha : E.Compact (A : Set Y)) : Lat E p A := by
  have sa := hy.stone.submodule ha
  refine ⟨sa, ?_, fun _ _ h => Subtype.ext (hy.free (congrArg Subtype.val h)),
    ne_top_of_le_ne_top hy.fin (hy.q_mono sa _ A.subtype_injective)⟩
  obtain ⟨T,s,n,g,hg⟩ := hy.separated
  exact ⟨T,s,n,g.comp A.subtype,hg.comp A.subtype_injective⟩

lemma Lat.ker (hx : Lat E p X) (hy : Lat E p Y) (f : X →ₗ[E.R] Y) :
    Lat E p f.ker :=
  hx.sub (hx.stone.ker hy.stone f)

lemma Lat.range (hx : Lat E p X) (hy : Lat E p Y) (f : X →ₗ[E.R] Y) :
    Lat E p f.range :=
  hy.sub (hx.stone.linear_range f)

lemma q_ker_range (hy : Lat E p Y) (f : X →ₗ[E.R] Y) :
    q E p X = q E p f.ker + q E p f.range := by
  apply E.length_exact (map p f.ker.subtype) (map p f.rangeRestrict)
    _ _ (map_surjective p _ f.surjective_rangeRestrict)
  · refine (injective_iff_map_eq_zero _).mpr ?_
    intro x hx
    obtain ⟨x,rfl⟩ := surj E p _ x
    obtain ⟨y,h⟩ := (eq_zero_iff E p X x).mp hx
    have hm : y ∈ f.ker := by
      apply hy.free
      rw [map_zero]
      exact (map_nsmul f p y).symm.trans (by rw [h]; exact x.property)
    exact (eq_zero_iff ..).mpr ⟨⟨y,hm⟩, Subtype.ext h⟩
  · ext x
    change _ ↔ x ∈ ((map p f.rangeRestrict).ker : Set _)
    rw [ker_map p _ f.surjective_rangeRestrict, LinearMap.ker_rangeRestrict]
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨x,rfl⟩ := surj E p _ x
      exact ⟨x,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨mk E p f.ker ⟨x,hx⟩, rfl⟩

section
variable (E p X)

def rank : ℝ := (q E p X).toReal / Real.log p

def Has (r : ℝ) : Prop :=
  ∃ (U : Ob E.R) (i : U →ₗ[E.R] X),
    Lat E p U ∧ Localizes p i ∧ rank E p U = r

end

lemma Lat.has {i : X →ₗ[E.R] Y} (h : Lat E p X) (hi : Localizes p i) :
    Has E p Y (rank E p X) :=
  ⟨.of _ _,i,h,hi,rfl⟩

lemma log_pos (p : ℕ) [Fact p.Prime] : 0 < Real.log p :=
  Real.log_pos (by exact_mod_cast (Fact.out (p := p.Prime)).one_lt)

lemma rank_nonneg (E : Point) (p : ℕ) [Fact p.Prime] (X : Type) [AddCommGroup X] [Module E.R X] :
    0 ≤ rank E p X :=
  div_nonneg ENNReal.toReal_nonneg (log_pos p).le

namespace Has

variable {r s : ℝ}

lemma nonneg [Fact p.Prime] (hx : Has E p X r) : 0 ≤ r := by
  obtain ⟨U,i,_,_,rfl⟩ := hx
  exact rank_nonneg _ _ _

lemma equiv (hx : Has E p X r) (e : X ≃ₗ[E.R] Y) : Has E p Y r := by
  obtain ⟨U,i,h,g,rfl⟩ := hx
  exact h.has (g.comp e)

lemma lift (hx : E.Stone X) (hy : Lat E p Y)
    {j : Y →ₗ[E.R] Z} (hj : Localizes p j) (f : X →ₗ[E.R] Z) :
    ∃ (k : ℕ) (g : X →ₗ[E.R] Y), ∀ x, j (g x) = p ^ k • f x := by
  obtain ⟨x,h⟩ := hx.compact.resolve_left Set.univ_nonempty.ne_empty
  obtain ⟨k,y,hk⟩ := hj.surj (f x)
  let e := LinearEquiv.ofInjective j (hj.injective hy.free)
  have hmem (x' : X) : (p ^ k • f) x' ∈ j.range := by
    obtain ⟨a,rfl⟩ : x' ∈ MulAction.orbit E.M x := by rw [h]; trivial
    rw [E.equivar_linearMap, LinearMap.smul_apply, hk]
    exact ⟨_, E.equivar_linearMap j _ _⟩
  exact ⟨k, e.symm.toLinearMap.comp (LinearMap.codRestrict _ _ hmem),
    fun x => congrArg Subtype.val (e.apply_symm_apply ⟨_,hmem x⟩)⟩

lemma mono [Fact p.Prime] (hx : Has E p X r) (hy : Has E p Y s)
    (f : X →ₗ[E.R] Y) (hf : Injective f) : r ≤ s := by
  obtain ⟨U,i,u,hi,rfl⟩ := hx
  obtain ⟨V,j,v,hj,rfl⟩ := hy
  obtain ⟨k,g,h⟩ := lift u.stone v hj (f.comp i)
  refine div_le_div_of_nonneg_right (ENNReal.toReal_mono v.fin (v.q_mono u.stone g ?_)) (log_pos p).le
  intro a b e
  exact hi.injective u.free (hf (hj.inverts.cancel k ((h a).symm.trans (e ▸ h b))))

lemma unique [Fact p.Prime] (hx : Has E p X r) (hy : Has E p X s) : r = s :=
  le_antisymm (hx.mono hy .id injective_id) (hy.mono hx .id injective_id)

lemma eq [Fact p.Prime] (hx : Has E p X r) (hy : Has E p Y s)
    (e : X ≃ₗ[E.R] Y) : r = s :=
  (hx.equiv e).unique hy

private lemma loc_sub {i : X →ₗ[E.R] Y} (hi : Localizes p i)
    {A : Submodule E.R X} {B : Submodule E.R Y} (h : ∀ x ∈ A, i x ∈ B)
    (hs : ∀ y ∈ B, ∃ (n : ℕ), ∃ x ∈ A, p ^ n • y = i x)
    (hu : ∀ y ∈ B, ∃ z ∈ B, p • z = y) :
    Localizes p (i.restrict h) where
  inverts := by
    constructor
    · intro x y e
      exact Subtype.ext (hi.inverts.injective (congrArg Subtype.val e))
    · intro y
      obtain ⟨z,hz,e⟩ := hu y y.property
      exact ⟨⟨z,hz⟩, Subtype.ext e⟩
  surj y := by
    obtain ⟨n,x,hx,e⟩ := hs y y.property
    exact ⟨n,⟨x,hx⟩,Subtype.ext e⟩
  ker x hx := by
    obtain ⟨n,h⟩ := hi.ker x (congrArg Subtype.val hx)
    exact ⟨n,Subtype.ext h⟩

lemma rank_nullity (hx : Has E p X r) (hy : Has E p Y s)
    (f : X →ₗ[E.R] Y) :
    ∃ a b : ℝ, Has E p f.ker a ∧ Has E p f.range b ∧ r = a+b := by
  obtain ⟨U,i,u,hi,rfl⟩ := hx
  obtain ⟨V,j,v,hj,rfl⟩ := hy
  obtain ⟨k,g,h⟩ := lift u.stone v hj (f.comp i)
  simp only [LinearMap.comp_apply] at h
  have hk (x : U) : x ∈ g.ker ↔ i x ∈ f.ker := by
    change g x = 0 ↔ f (i x) = 0
    rw [← (hj.injective v.free).eq_iff, map_zero, h]
    exact ⟨hj.inverts.cancel_zero k, fun e => by rw [e, smul_zero]⟩
  have hr : ∀ y ∈ g.range, j y ∈ f.range := by
    rintro _ ⟨x,rfl⟩
    rw [h, ← map_nsmul]
    exact ⟨_,rfl⟩
  have m := u.ker v g
  have n := u.range v g
  refine ⟨_,_, m.has (loc_sub hi (fun x => (hk x).mp) ?_ ?_),
    n.has (loc_sub hj hr ?_ ?_), ?_⟩
  · intro x hx
    obtain ⟨a,b,e⟩ := hi.surj x
    exact ⟨a,b, (hk b).mpr (by rw [← e]; exact nsmul_mem hx _), e⟩
  · intro x hx
    obtain ⟨y,rfl⟩ := hi.inverts.surjective x
    exact ⟨y,hj.inverts.injective (by dsimp; rw [smul_zero, ← map_nsmul]; exact hx),rfl⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨a,b,e⟩ := hi.surj x
    refine ⟨k+a, g b, ⟨_,rfl⟩, ?_⟩
    rw [pow_add, mul_smul, ← map_nsmul f (p^a), e, h]
  · rintro _ ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := hi.inverts.surjective x
    exact ⟨f y, ⟨_,rfl⟩, (map_nsmul f p y).symm⟩
  · simp only [rank]
    rw [q_ker_range v g, ENNReal.toReal_add m.fin n.fin, add_div]

end Has
end OAI.NumberTheory.Langlands.BlochKato.TP.Rank
