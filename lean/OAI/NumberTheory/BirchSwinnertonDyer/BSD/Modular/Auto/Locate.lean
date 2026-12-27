module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Project
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Symbol
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Manin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.HeckeAPI

/-!
# Localization projector on symbols

We apply the simultaneous projection of `Project` to the Hecke family.
In particular on PMod symbols we package the projector as a linear map
`Raw.loc t`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.Modular.Auto

variable {p q : Nat.Primes} {t : Packet p} {K : Level}

section

variable {V : Type*} [AddCommGroup V] [DistribMulAction G V] {x y : V}

namespace Projects

lemma fixed (hp : Projects t hecke x y) (hx : Fixed K x) : Fixed K y :=
  hp.preserve (P := Fixed K) (fun ha hb => ha.sub hb)
    (K.full.mono fun _ h _ ha => ha.hecke h) hx

lemma translate (hp : Projects t hecke x y) (hx : Smooth x) (g : G) :
    Projects t hecke (g • x) (g • y) := by
  obtain ⟨K,hx⟩ := hx
  refine hp.map_on (g • ·) (P := Fixed K) (fun ha hb => ha.sub hb)
    (fun _ _ => smul_sub ..) ?_ hx
  filter_upwards [K.full, g.integral] with q h hg a ha
  exact ⟨ha.hecke h, ((ha.fixedAt h).hecke_translate hg).symm⟩

lemma central (hp : Projects t hecke x y) (hx : Central x) : Central y :=
  hp.preserve (P := Central) (fun ha hb => ha.sub hb)
    (Eventually.of_forall fun q _ => (localOp_hecke q).central) hx

lemma fixedAt (hp : Projects t hecke x y) {D} (hx : FixedAt q D x) :
    FixedAt q D y :=
  hp.preserve (P := FixedAt q D) (fun ha hb => ha.sub hb)
    ((eventually_cofinite_ne q).mono fun r h _ => (localOp_hecke r).fixedAt_ne h.symm) hx

lemma newAt (hp : Projects t hecke x y) (hx : NewAt q x) : NewAt q y :=
  hp.preserve (P := NewAt q) (fun ha hb => ha.sub hb)
    ((eventually_cofinite_ne q).mono fun r h _ => (localOp_hecke r).newAt_ne h.symm) hx

lemma apply_hecke (hp : Projects t hecke x y) (q) :
    Projects t hecke (hecke q x) (hecke q y) :=
  hp.map (hecke q) (Eventually.of_forall fun r a =>
    DFunLike.congr_fun (hecke_commute (V := V) q r).eq a)

end Projects

/-- General criterion for projection to exist and be localized. -/
lemma exists_projection (t : Packet p) {P : V → Prop}
    (hfin : Set.Finite {z | P z}) (hs : ∀ {a b}, P a → P b → P (a-b))
    (h : ∀ᶠ q in cofinite, ∀ a, P a → P (hecke q a)) (hx : P x) :
    ∃ y, Projects t hecke x y ∧ Localized t y := by
  obtain ⟨y, hp⟩ := exists_projects_of_finite t hfin hs h hx
  exact ⟨y,hp,hp.located hfin hs h hx hecke_commute⟩

lemma exists_projection_fixed (t : Packet p) (hx : Fixed K x)
    (hfin : Set.Finite {z : V | Fixed K z}) :
    ∃ y, Projects t hecke x y ∧ Localized t y :=
  exists_projection t hfin (fun ha hb => ha.sub hb)
    (K.full.mono fun _ h _ ha => ha.hecke h) hx

lemma exists_projection_killed (t : Packet p) (hx : Fixed K x)
    {n : ℕ} (hk : n • x = 0)
    (hfin : Set.Finite {z : V | Fixed K z ∧ n • z = 0}) :
    ∃ y, Projects t hecke x y ∧ Localized t y :=
  exists_projection t hfin
    (fun ha hb => ⟨ha.1.sub hb.1, by rw [smul_sub, ha.2, hb.2, sub_self]⟩)
    (K.full.mono fun _ h _ ha => ⟨ha.1.hecke h, by rw [← map_nsmul, ha.2, map_zero]⟩)
    ⟨hx,hk⟩

end

/-! ## Symbols -/

namespace Raw

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

lemma map_hecke (f : A →+ B) (q : Nat.Primes) (x : Raw A) :
    map f (hecke q x) = hecke q (map f x) :=
  (HereMap.of_translate (map_translate f) q).map_hecke x

lemma map_projected (f : A →+ B) {x y : Raw A} (hp : Projects t hecke x y) :
    Projects t hecke (map f x) (map f y) :=
  hp.map _ (Eventually.of_forall (map_hecke f))

lemma map_localized (f : A →+ B) {x : Raw A} (hx : Localized t x) :
    Localized t (map f x) :=
  hx.map (Eventually.of_forall (HereMap.of_translate (map_translate f)))

lemma map_localized_iff {f : A →+ B} (hf : Function.Injective f) (x : Raw A) :
    Localized t (map f x) ↔ Localized t x :=
  located_map_iff _ (map_injective hf) (Eventually.of_forall (map_hecke f))

lemma finite_projection [Finite A] (t : Packet p) (x : Raw A) :
    ∃ y, Projects t hecke x y ∧ Localized t y := by
  obtain ⟨_, hx⟩ := x.smooth
  exact exists_projection_fixed t hx (finite_fixed _)

variable {x : Raw (PMod p)}

private lemma projection (t : Packet p) (x : Raw (PMod p)) :
    ∃ y, Projects t hecke x y ∧ Localized t y := by
  obtain ⟨_, hx⟩ := x.smooth
  obtain ⟨_, hk⟩ := x.primary
  exact exists_projection_killed t hx hk (finite_fixed_killed ..)

private lemma projection_linear (t : Packet p) :
    ∃ f : Raw (PMod p) →ₗ[ℤ_[p]] Raw (PMod p), ∀ x, Projects t hecke x (f x) :=
  exists_linear_projects (fun x => (projection t x).imp (fun _ => And.left))
    (Eventually.of_forall fun q => hecke_smul q)

/-- Projector to localized symbols. -/
def loc (t : Packet p) : Raw (PMod p) →ₗ[ℤ_[p]] Raw (PMod p) :=
  (projection_linear t).choose

lemma projects_loc (t : Packet p) (x : Raw (PMod p)) :
    Projects t hecke x (loc t x) :=
  (projection_linear t).choose_spec x

@[simp] lemma localized_loc (t : Packet p) (x : Raw (PMod p)) :
    Localized t (loc t x) := by
  obtain ⟨y,h,hy⟩ := projection t x
  rwa [(projects_loc t x).unique h]

lemma loc_of_localized (hx : Localized t x) : loc t x = x :=
  (projects_loc t x).unique hx.projects

@[simp] lemma loc_idem (t : Packet p) (x : Raw (PMod p)) :
    loc t (loc t x) = loc t x :=
  loc_of_localized (localized_loc t x)

lemma loc_translate (t : Packet p) (g : G) (x : Raw (PMod p)) :
    loc t (g • x) = g • loc t x :=
  (projects_loc ..).unique ((projects_loc ..).translate x.smooth g)

lemma loc_hecke (t : Packet p) (q : Nat.Primes) (x : Raw (PMod p)) :
    loc t (hecke q x) = hecke q (loc t x) :=
  (projects_loc ..).unique ((projects_loc ..).apply_hecke q)

lemma fixed_loc (t : Packet p) (hx : Fixed K x) : Fixed K (loc t x) :=
  (projects_loc ..).fixed hx

lemma central_loc (t : Packet p) (hx : Central x) : Central (loc t x) :=
  (projects_loc ..).central hx

@[simp] lemma loc_raw (y : H t) : loc t y.raw = y.raw :=
  loc_of_localized y.localized_raw

lemma exists_H (t : Packet p) (hx : Central x) :
    ∃ y : H t, y.raw = loc t x :=
  ⟨H.mk _ (central_loc t hx) (localized_loc ..), rfl⟩

lemma exists_H_fixed (t : Packet p) (hx : Fixed K x) (hc : K.Centered) :
    ∃ y : H t, y.raw = loc t x ∧ Fixed K y := by
  obtain ⟨y,hy⟩ := exists_H t (central hx hc)
  exact ⟨y,hy,H.fixed_raw.mp (by rw [hy]; exact fixed_loc t hx)⟩

lemma rel_loc_pair (t : Packet p) {R : Raw (PMod p) → Raw (PMod p) → Prop}
    (hs : ∀ {a b c d}, R a c → R b d → R (a-b) (c-d))
    (h : ∀ᶠ q in cofinite, ∀ a b, R a b → R (hecke q a) (hecke q b))
    {x y} (hx : R x y) :
    R (loc t x) (loc t y) :=
  (projects_loc ..).rel (projects_loc ..) hs h hx

/-- Transfer with any finite number of symbols and an auxiliary localized value. -/
lemma rel_loc {I : Type*} [Finite I] {R : (I → Raw (PMod p)) → A → Prop}
    {T : Nat.Primes → AddMonoid.End A}
    (hs : ∀ {a b c d}, R a c → R b d → R (a-b) (c-d))
    (h : ∀ᶠ q in cofinite, ∀ a b, R a b →
      R (fun i => hecke q (a i)) (T q b))
    {x z} (hx : R x z) (hz : Located t T z) :
    R (fun i => loc t (x i)) z :=
  (Projects.pi (fun i => projects_loc t (x i))).rel hz.projects hs h hx

end Raw

lemma located_zmod (t : Packet p) {n : ℕ} (hd : (p : ℕ) ∣ (p : ℕ)^n)
    (a : Nat.Primes → ZMod ((p : ℕ)^n))
    (h : ∀ᶠ q in cofinite, ZMod.castHom hd (ZMod p) (a q) = (t q : ZMod p))
    (z : ZMod ((p : ℕ)^n)) :
    Located t (fun q => AddMonoidHom.mulLeft (a q)) z := by
  refine located_scalar t a ?_ z
  filter_upwards [h] with q hq
  let d := a q - (t q : ZMod ((p : ℕ)^n))
  have h0 : ZMod.castHom hd (ZMod p) d = 0 := by
    simp only [d, map_sub, hq, map_intCast, sub_self]
  have hv : (p : ℕ) ∣ d.val :=
    (ZMod.natCast_eq_zero_iff _ _).mp (by
      rw [← map_natCast (ZMod.castHom hd (ZMod p)), ZMod.natCast_zmod_val]; exact h0)
  refine ⟨n, ?_⟩
  change d ^ n = 0
  have e := (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow_of_dvd hv n)
  simpa using e

lemma Raw.rel_loc_zmod (t : Packet p) {n : ℕ} (hd : (p : ℕ) ∣ (p : ℕ)^n)
    (c : Nat.Primes → ZMod ((p : ℕ)^n))
    (hc : ∀ᶠ q in cofinite, ZMod.castHom hd (ZMod p) (c q) = (t q : ZMod p))
    {I : Type*} [Finite I] {R : (I → Raw (PMod p)) → ZMod ((p : ℕ)^n) → Prop}
    (hs : ∀ {a b x y}, R a x → R b y → R (a-b) (x-y))
    (h : ∀ᶠ q in cofinite, ∀ a b, R a b →
      R (fun i => hecke q (a i)) (c q * b))
    {x z} (hx : R x z) :
    R (fun i => loc t (x i)) z :=
  Raw.rel_loc hs h hx (located_zmod t hd c hc z)

end BSD.Modular.Auto

end OAI.NumberTheory.BirchSwinnertonDyer
