module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Core
public import Mathlib.Algebra.Module.LinearMap.Rat
public import Mathlib.Algebra.Module.Torsion.Field

/-!
# Saturation

Any finite selection of tiles sits in a saturated skirt (one generator
per tile, labelled canonically) by taking its closure under differential.
Thus skirts form a directed system for presentations by integral cycles.
We prove two key facts: all classes can be sampled (up to scaling), and
all relations can be witnessed after refinement.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P6.PathMark.Character

open BSD.Plate Paint Function

variable {C C' : Type 1} [Category.{0} C] [Category.{0} C']

open Rim Dia
attribute [local instance_reducible] Tile.push

/-- Finite closure under a well-founded finite-branching relation. -/
lemma closure_finite {X : Type*} (f : X → ℕ) (R : X → Set X)
    (fin : ∀ x, (R x).Finite) (lt : ∀ x y, y ∈ R x → f y < f x)
    {P : X → Prop} (step : ∀ x y, y ∈ R x → P x → P y)
    {s : Set X} (hs : s.Finite) (good : ∀ x ∈ s, P x) :
    ∃ t, s ⊆ t ∧ t.Finite ∧ (∀ x ∈ t, P x) ∧ ∀ x ∈ t, R x ⊆ t := by
  obtain ⟨n,h⟩ := (hs.image f).bddAbove
  replace h : ∀ x ∈ s, f x < n+1 := fun x hx => Nat.lt_succ_of_le (h ⟨x,hx,rfl⟩)
  generalize n+1 = m at h
  induction m generalizing s with
  | zero =>
    exact ⟨s, le_rfl,hs,good,fun x hx => (Nat.not_lt_zero _ (h x hx)).elim⟩
  | succ m ih =>
    obtain ⟨t,i,j,g,b⟩ := ih (hs.biUnion (fun x _ => fin x))
      (fun y hy => by obtain ⟨x,hx,hxy⟩ := Set.mem_iUnion₂.mp hy; exact step x y hxy (good _ hx))
      (fun y hy => by
        obtain ⟨x,hx,hxy⟩ := Set.mem_iUnion₂.mp hy
        exact (lt x y hxy).trans_le (Nat.lt_succ_iff.mp (h _ hx)))
    refine ⟨s ∪ t, Set.subset_union_left, hs.union j,
      fun x hx => hx.elim (good x) (g x), ?_⟩
    rintro x (hx | hx) y hxy
    · exact .inr (i (Set.mem_iUnion₂.mpr ⟨x,hx,hxy⟩))
    exact .inr (b x hx hxy)


namespace Tag

variable {I : Type} {P : I → C} {t : Tag P} {A : C}

structure Stock (t : Tag P) : Prop where
  bare : Injective t.bare
  inj {A : C} : Injective (t.zip (A := A))
  fill {A : C} (r : Tile (Rim A)) : core r ∈ Set.range t.bare → r ∈ Set.range t.zip

@[instance_reducible] def royal (f : I → Tile C) : Tag (fun i => base (f i)) :=
  fun i => crown (f i)

lemma royal_stock {f : I → Tile C} (hf : Injective f) : (royal f).Stock where
  bare := hf
  inj {A : C} := by
    rintro ⟨i,u⟩ ⟨j,v⟩ e
    have h : (⟨f i,u⟩ : Σ t, A ⟶ base t) = ⟨f j,v⟩ :=
      (heap_turn _ _).symm.trans ((congrArg heap e).trans (heap_turn _ _))
    cases hf (congrArg Sigma.fst h)
    cases h
    rfl
  fill {A} r h := by
    rw [← turn_crown r]
    change core r ∈ Set.range f at h
    generalize first r = a
    generalize core r = t at *
    obtain ⟨i,rfl⟩ := h
    exact ⟨⟨i,a⟩,rfl⟩

/-- Closed under all lifted differentials from tiles in a set. -/
def Closed (s : Set (Tile C)) : Prop :=
  ∀ x ∈ s, (rake (crown x)).All (fun y => core y ∈ s)

lemma closed_closure {s : Set (Tile C)} (hs : s.Finite)
    {P : ℕ → Prop} (h : ∀ x ∈ s, P x.n) (step : ∀ m n, m < n → P n → P m) :
    ∃ u, s ⊆ u ∧ u.Finite ∧ Closed u ∧ (∀ x ∈ u, P x.n) := by
  let R : Tile C → Set (Tile C) := fun x => core '' (rake (crown x)).support
  have lt : ∀ x y, y ∈ R x → y.n < x.n := by
    rintro x _ ⟨y,hy,rfl⟩
    have e : (y.n : ℤ) = x.n - 1 := (rake_deg _).of_mem hy
    change y.n < x.n
    omega
  obtain ⟨u,i,j,g,w⟩ := closure_finite Tile.n R
    (fun _ => (Word.finite_support _).image _) lt (P := fun x => P x.n)
    (fun _ _ e => step _ _ (lt _ _ e)) hs h
  exact ⟨u,i,j, fun x hx => Word.all_iff.mpr (fun y hy => w x hx ⟨y,hy,rfl⟩),g⟩

lemma royal_fits {f : I → Tile C} (hf : Injective f) (h : Closed (Set.range f)) :
    ∃ δ, (royal f).Fits δ ∧ δ.Deg (fun i => (f i).n) (fun i => (f i).n) 1 := by
  have row (i) :
      ∃ w : Word (Σ j, base (f i) ⟶ base (f j)),
        w.All (fun a => ((f i).n : ℤ) = (f a.1).n + 1) ∧
        w.map (royal f).zip = rake (crown (f i)) := by
    refine ((rake_deg _).and (h (f i) ⟨_,rfl⟩)).lift ?_
    rintro r ⟨hr,k⟩
    obtain ⟨a,rfl⟩ := (royal_stock hf).fill r k
    exact ⟨a,(eq_sub_iff_add_eq.mp hr).symm,rfl⟩
  exact ⟨fun i => (row i).choose, fun i => (row i).choose_spec.2,
    fun i => (row i).choose_spec.1⟩

end Tag

namespace Skirt

abbrev Stock (s : Skirt C) := s.tag.Stock

lemma exists_of_closed {u : Set (Tile C)} (fin : u.Finite) (h : Tag.Closed u) :
    ∃ s : Skirt C, s.Stock ∧ Set.range s.tile = u := by
  let := fin.fintype
  let e := (Fintype.equivFin u).symm
  let f := Subtype.val ∘ e
  have hf : Injective f := Subtype.val_injective.comp e.injective
  have hu : Set.range f = u := by
    ext x
    exact ⟨by rintro ⟨j,rfl⟩; exact (e j).property,
      fun hx => ⟨e.symm ⟨x,hx⟩, by simp [f]⟩⟩
  have stock := Tag.royal_stock hf
  obtain ⟨δ,p,q⟩ := Tag.royal_fits hf (by rwa [hu])
  let s : Skirt C := {
    D := .quick (.many _ _) _ δ q (p.square (fun e => stock.inj e))
    tag := Tag.royal f
    degree _ := rfl
    fits := p }
  exact ⟨s, stock, hu⟩

lemma exists_cover {u : Set (Tile C)} (fin : u.Finite) :
    ∃ s : Skirt C, s.Stock ∧ u ⊆ Set.range s.tile := by
  obtain ⟨v,i,j,k,-⟩ := Tag.closed_closure fin (P := fun _ => True)
    (by simp) (by simp)
  obtain ⟨s,g,h⟩ := exists_of_closed j k
  exact ⟨s,g,h.symm ▸ i⟩

variable {s t : Skirt C} {d : ℤ}

lemma threads (ht : t.Stock) (e : Set.range s.tile ⊆ Set.range t.tile) :
    ∃ u : s.D ⟶ᵈ t.D, Threads u := by
  have lift (i) := ht.fill (s.tag i) (e ⟨i,rfl⟩)
  choose a p using lift
  let m : DMat s.D.X t.D.X := fun i => Word.single (a i)
  have g : m.Deg s.D.deg t.D.deg 0 := by
    intro i
    refine Word.All.single ?_
    rw [← s.degree, ← t.degree, ← p, add_zero]
    rfl
  have h : s.tag.Touch t.tag m := fun i => congrArg Word.single (p i)
  exact ⟨.quick₀ m g (h.closed s.fits t.fits (fun e => ht.inj e)), h⟩

lemma both (s t : Skirt C) :
    ∃ r : Skirt C, (∃ u : s.D ⟶ᵈ r.D, Threads u) ∧ (∃ v : t.D ⟶ᵈ r.D, Threads v) := by
  obtain ⟨r,g,h⟩ := exists_cover ((Set.finite_range s.tile).union (Set.finite_range t.tile))
  exact ⟨r,threads g (fun _ e => h (.inl e)), threads g (fun _ e => h (.inr e))⟩

lemma dust_inj (hs : s.Stock) : Injective s.dust :=
  fun _ _ h => Word.map_injective hs.bare (rice_inj h)

private lemma multiple {x : Row C} (hx : At d x) :
    ∃ (n : ℤ), n ≠ 0 ∧ ∃ w : Word (Tile C),
      rice w = (n : ℚ) • x ∧ w.All (fun t => (t.n : ℤ) = d) := by
  obtain ⟨n,hn,w,h⟩ := exists_rice x
  rw [← Int.cast_smul_eq_zsmul ℚ] at h
  exact ⟨n,hn,w,h, at_rice.mp (by rw [h]; exact hx.smul _)⟩

lemma logs {w : Word (Tile C)} (h : w.All (fun t => (t.n : ℤ) = d))
    (e : w.support ⊆ Set.range s.tile) :
    ∃ z : Word s.D.I, z.All (fun i => s.D.deg i = d) ∧ s.dust z = rice w := by
  obtain ⟨z,g,k⟩ := (h.and w.all_support).lift
    (Q := fun i => s.D.deg i = d) (f := s.tile) (by
      rintro t ⟨ht,hj⟩
      obtain ⟨i,rfl⟩ := e hj
      exact ⟨i,(s.tile_degree i).symm.trans ht,rfl⟩)
  exact ⟨z,g,congrArg rice k⟩

theorem represents (y : V C d) :
    ∃ (s : Skirt C) (z : s.D.Ink d) (n : ℤ), n ≠ 0 ∧
      s.sample d z = (n : ℚ) • y ∧ (∀ i, s.D.deg i ≤ d) := by
  obtain ⟨x,rfl⟩ := rep y
  obtain ⟨n,hn,w,e,k⟩ := multiple (at_cy x)
  obtain ⟨u,i,j,g,h⟩ := Tag.closed_closure w.finite_support
    (P := fun r => (r : ℤ) ≤ d) (fun t ht => (k.of_mem ht).le) (by intros; omega)
  obtain ⟨s,f,rfl⟩ := exists_of_closed j g
  obtain ⟨z,deg,zx⟩ := logs k i
  have cyc : s.D.eraseWord z = 0 := by
    apply dust_inj f
    rw [← s.bd_dust,zx,e,map_smul,bd_cy,smul_zero]
    exact (map_zero rice).symm
  let a := s.D.ink d z deg cyc
  have eq : s.skein d a = (n : ℚ) • x := Subtype.ext (zx.trans e)
  refine ⟨s,a,hook d * n, mul_ne_zero (left_ne_zero_of_mul (by rw [hook_self]; simp)) hn, ?_,
    fun i => by rw [← s.tile_degree]; exact h _ ⟨i,rfl⟩⟩
  rw [sample_apply,eq,map_smul,Int.cast_mul,mul_smul]

lemma Threads.skein {u : s.D ⟶ᵈ t.D} (h : Threads u) (z : s.D.Ink d) :
    t.skein d (z.push u) = s.skein d z := by
  have he : (z.push u).word.map t.tile = z.word.map s.tile := by
    rw [Intro.push_word,Word.map_bind]
    simp_rw [Word.map_map, tile, Tag.Touch.bare h]
    rfl
  exact Subtype.ext (congrArg rice he)

theorem fade {z : s.D.Ink d} (hz : s.sample d z = 0) :
    ∃ (t : Skirt C) (u : s.D ⟶ᵈ t.D) (n : ℤ), Threads u ∧ n ≠ 0 ∧ Ink.Fades (n • z.push u) := by
  rw [sample_apply, smul_eq_zero] at hz
  have : (hook d : ℚ) ≠ 0 := by
    exact_mod_cast left_ne_zero_of_mul (by rw [hook_self]; simp)
  obtain ⟨x,g,b⟩ := (mark_zero _).mp (hz.resolve_left this)
  obtain ⟨n,hn,w,e,k⟩ := multiple g
  obtain ⟨t,ht,h⟩ := exists_cover ((Set.finite_range s.tile).union w.finite_support)
  obtain ⟨u,p⟩ := threads ht (s := s) (fun _ e => h (.inl e))
  obtain ⟨a,deg,ax⟩ := logs (s := t) k (fun _ e => h (.inr e))
  refine ⟨t,u,n,p,hn,a,deg,dust_inj ht ?_⟩
  change _ = (t.skein d (n • z.push u)).val
  rw [← t.bd_dust,ax,e,map_smul,b,map_zsmul,p.skein, ← Int.cast_smul_eq_zsmul ℚ]
  rfl

lemma samples_ext {W : Type*} [AddCommGroup W] [Module ℚ W]
    {f g : V C d →ₗ[ℚ] W} (h : ∀ (s : Skirt C) z, f (s.sample d z) = g (s.sample d z)) :
    f = g := by
  apply LinearMap.ext
  intro y
  obtain ⟨s,z,n,hn,k,_⟩ := represents y
  specialize h s z
  rw [k, map_smul,map_smul] at h
  exact smul_right_injective _ (show (n : ℚ) ≠ 0 by exact_mod_cast hn) h

/-- To define a linear map out of vertical homology: define additive
values on the ink of every skirt, killing boundaries and compatible with
threads. -/
theorem sample_lift {W : Type*} [AddCommGroup W] [Module ℚ W]
    (f : ∀ s : Skirt C, s.D.Ink d →+ W)
    (vanish : ∀ (s : Skirt C) (z : s.D.Ink d), z.Fades → f s z = 0)
    (compat : ∀ {s t : Skirt C} (u : s.D ⟶ᵈ t.D), Threads u → ∀ z, f t (z.push u) = f s z) :
    ∃ g : V C d →ₗ[ℚ] W, ∀ (s : Skirt C) z, g (s.sample d z) = f s z := by
  let R : V C d → W → Prop := fun x y => ∃ (s : Skirt C) (z : s.D.Ink d) (n : ℤ),
    n ≠ 0 ∧ s.sample d z = (n : ℚ) • x ∧ f s z = (n : ℚ) • y
  have base s z : R (sample s d z) (f s z) :=
    ⟨s,z,1,one_ne_zero,by simp,by simp⟩
  have full x : ∃ y, R x y := by
    obtain ⟨s,z,n,hn,k,_⟩ := represents x
    exact ⟨(n : ℚ)⁻¹ • f s z,s,z,n,hn,k,(smul_inv_smul₀ (by exact_mod_cast hn) _).symm⟩
  have ker : ∀ y, R 0 y → y = 0 := by
    rintro y ⟨s,z,n,hn,p,q⟩
    obtain ⟨t,u,m,h,hm,b⟩ := fade (p.trans (smul_zero _))
    have e := vanish t _ b
    rw [map_zsmul,compat u h,q, ← Int.cast_smul_eq_zsmul ℚ] at e
    simpa [smul_eq_zero,hm,hn] using e
  have sub {x y x' y'} : R x y → R x' y' → R (x-x') (y-y') := by
    rintro ⟨s,z,n,hn,p,q⟩ ⟨t,w,m,hm,p',q'⟩
    obtain ⟨r,⟨u,h⟩,v,i⟩ := both s t
    refine ⟨r,m • z.push u - n • w.push v,m*n,mul_ne_zero hm hn,?_,?_⟩
    · rw [map_sub,map_zsmul,map_zsmul,h.sample,i.sample,p,p']
      simp_rw [← Int.cast_smul_eq_zsmul ℚ]
      rw [smul_sub,smul_smul,smul_smul,mul_comm (n:ℚ),Int.cast_mul]
    · rw [map_sub,map_zsmul,map_zsmul,compat u h,compat v i,q,q']
      simp_rw [← Int.cast_smul_eq_zsmul ℚ]
      rw [smul_sub,smul_smul,smul_smul,mul_comm (n:ℚ),Int.cast_mul]
  have uniq {x y y'} (h : R x y) (k : R x y') : y = y' :=
    sub_eq_zero.mp (ker _ (by simpa using sub h k))
  choose g p using full
  have plus x z : g (x+z) = g x + g z := by
    apply sub_eq_iff_eq_add.mp
    exact uniq (by simpa using sub (p (x+z)) (p z)) (p x)
  exact ⟨(AddMonoidHom.mk' g plus).toRatLinearMap, fun s z => uniq (p _) (base _ _)⟩

end Skirt
end BSD.P6.PathMark.Character

end OAI.NumberTheory.BirchSwinnertonDyer
