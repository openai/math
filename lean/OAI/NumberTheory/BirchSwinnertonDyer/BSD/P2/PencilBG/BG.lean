module

public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Geo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CurveAPI

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PencilBG
open Common LineBundle Module Filter
open scoped PowerSeries

variable {X : Curve (AlgebraicClosure ℚ)} {L : LineBundle X.toSch} {x y : L.Section}
variable {G : Type}
local notation "𝕂" => AlgebraicClosure ℚ


/-- Elementary construction of the BG splitting basis.
'step x' is multiplication by the first section; V is its image. -/
structure Pair (x y : L.Section) : Prop where
  pos : 0 < L.degree
  gen (p : X.pts 𝕂) : x.app p ≠ 0 ∨ y.app p ≠ 0

theorem Pair.swap (h : Pair x y) : Pair y x := ⟨h.pos, fun p => (h.gen p).symm⟩

theorem Pair.x_sub (h : Pair x y) (a : 𝕂) : x - a • y ≠ 0 := by
  obtain ⟨p,hp⟩ := y.exists_zero h.pos
  intro h0
  apply (h.gen p).resolve_right (not_not_intro hp)
  rw [sub_eq_zero.mp h0]
  simp [hp]

theorem Pair.x_ne (h : Pair x y) : x ≠ 0 := by simpa using h.x_sub 0
theorem Pair.y_ne (h : Pair x y) : y ≠ 0 := h.swap.x_ne

def step (x : L.Section) (n : ℕ) : (L^n).Section →ₗ[𝕂] (L^(n+1)).Section :=
  Section.mulLinear.flip x

theorem step_inj (hx : x ≠ 0) (n : ℕ) : Function.Injective (step x n) :=
  (injective_iff_map_eq_zero _).mpr fun s hs => ((s.mul_eq_zero x).mp hs).resolve_right hx

def V (x : L.Section) : ∀ n : ℕ, Submodule 𝕂 (L^n).Section
  | 0 => ⊥
  | n+1 => (step x n).range

theorem mem_V (h : 0 < L.degree) {n : ℕ} {s : (L^n).Section} :
    s ∈ V x n ↔ ∀ p, x.order p ≤ s.order p := by
  cases n with
  | zero =>
    rw [V, Submodule.mem_bot]
    refine ⟨by rintro rfl; simp, fun hs => ?_⟩
    by_contra hne
    obtain ⟨p,hp⟩ := x.exists_zero h
    have hh := (Section.one_le_order_iff.mpr hp).trans (hs p)
    rw [s.order_eq_zeros hne] at hh
    have hd := s.degree_eq_zeroCount hne
    rw [degree_pow, Nat.cast_zero, zero_mul, eq_comm, Int.ofNat_eq_zero] at hd
    have hpos : s.zeros p ≠ 0 := fun he => by simp [he] at hh
    exact hpos ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hd _ <|
      Finsupp.mem_support_iff.mpr hpos)
  | succ n =>
    constructor
    · rintro ⟨t,rfl⟩ p
      change _ ≤ (t.mul x).order _
      rw [Section.order_mul]
      exact le_add_self
    · intro hs
      let e := Iso.comm (L^n) L
      obtain ⟨t,ht⟩ := Section.divides (s := x) (e.sections s) fun p => by
        rw [Iso.order_sections]
        exact hs p
      refine ⟨t,e.sections.injective ?_⟩
      rw [ht]
      rfl

abbrev W (x : L.Section) (n : ℕ) := (L^n).Section ⧸ V x n
def diff (x : L.Section) (n : ℕ) := finrank 𝕂 (W x n)

theorem diff_zero (x : L.Section) : diff x 0 = 1 := by
  have e : finrank 𝕂 (L^(0:ℕ)).Section = 1 := LineBundle.finrank_one
  have h := (V x 0).finrank_quotient_add_finrank
  simpa [diff, W, V, e] using h

theorem diff_succ (hx : x ≠ 0) (n : ℕ) :
    diff x (n+1) + finrank 𝕂 (L^n).Section = finrank 𝕂 (L^(n+1)).Section := by
  rw [← LinearMap.finrank_range_of_inj (step_inj hx n)]
  exact (V x (n+1)).finrank_quotient_add_finrank

def stepQ (x y : L.Section) (n : ℕ) : (L^n).Section →ₗ[𝕂] W x (n+1) :=
  (V x _).mkQ ∘ₗ step y n

theorem stepQ_rank (h : Pair x y) (n : ℕ) :
    finrank 𝕂 (stepQ x y n).range = diff x n := by
  have ker : (stepQ x y n).ker = V x n := by
    ext s
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk (step y n s) = _ ↔ _
    rw [Submodule.Quotient.mk_eq_zero, mem_V h.pos, mem_V h.pos]
    apply forall_congr'
    intro p
    change _ ≤ (s.mul y).order _ ↔ _
    rw [Section.order_mul]
    rcases h.gen p with hx|hy
    · rw [Section.order_eq_zero.mpr hx]
      simp
    · rw [Section.order_eq_zero.mpr hy, add_zero]
  have hh := (stepQ x y n).finrank_range_add_finrank_ker
  rw [ker] at hh
  exact Nat.add_right_cancel (hh.trans (V x n).finrank_quotient_add_finrank.symm)

theorem diff_mono (h : Pair x y) : Monotone (diff x) :=
  monotone_nat_of_le_succ fun n => by
    rw [← stepQ_rank h n]
    exact Submodule.finrank_le _

theorem diff_large (h : Pair x y) :
    ∀ᶠ n in atTop, diff x n = L.degree.toNat := by
  have hd : 1 ≤ L.degree := h.pos
  have aux (n : ℕ) (hn : n ≥ 2 * X.genus) :
      (finrank 𝕂 (L^n).Section : ℤ) = n * L.degree + 1 - X.genus := by
    rw [finrank_large, degree_pow]
    rw [degree_pow]
    nlinarith
  filter_upwards [eventually_ge_atTop (2 * X.genus + 1)] with n hn
  obtain _|n := n
  · omega
  have e := congrArg (Nat.cast (R := ℤ)) (diff_succ h.x_ne n)
  rw [Nat.cast_add, aux n (by omega), aux _ (by omega),
    Nat.cast_add, Nat.cast_one, add_mul, one_mul] at e
  omega

/-- Choose starting degrees with prescribed numbers of generators. -/
structure Profile (G : Type) [Fintype G] (x : L.Section) where
  start : G → ℕ
  card (n : ℕ) : Nat.card {g // start g ≤ n} = diff x n

variable [Fintype G]

theorem profile_exists (h : Pair x y) (hc : (Fintype.card G : ℤ) = L.degree) :
    Nonempty (Profile G x) := by
  let e := Fintype.equivFinOfCardEq (show Fintype.card G = L.degree.toNat by omega)
  have hex (g : G) : ∃ n, (e g).val < diff x n := by
    obtain ⟨n,hn⟩ := (diff_large h).exists
    exact ⟨n,hn.symm ▸ (e g).isLt⟩
  let s g := Nat.find (hex g)
  refine ⟨⟨s,fun n => ?_⟩⟩
  have hn : diff x n ≤ L.degree.toNat := by
    obtain ⟨m,he,hm⟩ := ((diff_large h).and (eventually_ge_atTop n)).exists
    exact (diff_mono h hm).trans he.le
  have hs g : s g ≤ n ↔ (e g).val < diff x n :=
    ⟨fun hle => (Nat.find_spec (hex g)).trans_le (diff_mono h hle), Nat.find_min' (hex g)⟩
  let f : {g // s g ≤ n} ≃ Fin (diff x n) :=
    { toFun g := ⟨e g.1, (hs _).mp g.2⟩
      invFun i := ⟨e.symm (i.castLE hn), (hs _).mpr (by rw [Equiv.apply_symm_apply]; exact i.2)⟩
      left_inv g := Subtype.ext (e.symm_apply_apply _)
      right_inv i := Fin.ext (by
        have he := congrArg Fin.val (e.apply_symm_apply (i.castLE hn))
        exact he) }
  rw [Nat.card_congr f, Nat.card_fin]

variable (P : Profile G x)

namespace Profile

theorem exists_unit : ∃ u, ∀ g, P.start g = 0 ↔ g = u := by
  have h := P.card 0
  rw [diff_zero, Nat.card_eq_fintype_card, Fintype.card_eq_one_iff] at h
  obtain ⟨u,hu⟩ := h
  exact ⟨u, fun g => ⟨fun hg => congrArg Subtype.val (hu ⟨g,hg.le⟩),
    by rintro rfl; exact Nat.eq_zero_of_le_zero u.2⟩⟩

def unit := P.exists_unit.choose
theorem zero (g) : P.start g = 0 ↔ g = P.unit := P.exists_unit.choose_spec g

theorem count (n : ℕ) : (∑ g, if P.start g ≤ n then 1 else 0) = diff x n := by
  rw [← P.card n, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

theorem count_succ (n : ℕ) :
    Fintype.card {g // P.start g = n+1} + diff x n = diff x (n+1) := by
  rw [Fintype.card_subtype, Finset.card_filter, ← P.count, ← P.count,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs <;> omega


/-- Weighted monomials. -/
abbrev H (n : ℕ) := {m : PencilMon G // P.start m.gen + m.x + m.y = n}

def equiv (n : ℕ) : P.H n ≃ Σ g : G, Fin (n + 1 - P.start g) where
  toFun
    | ⟨⟨g,i,j⟩,h⟩ => ⟨g, i, by change P.start g + i + j = n at h; omega⟩
  invFun
    | ⟨g,i,h⟩ => ⟨⟨g,i,n-(P.start g+i)⟩, by dsimp; omega⟩
  left_inv := by
    rintro ⟨⟨g,i,j⟩, h⟩
    subst n
    apply Subtype.ext
    simp
  right_inv := by rintro ⟨g,i,h⟩; rfl

instance (n : ℕ) : Fintype (P.H n) := Fintype.ofEquiv _ (P.equiv n).symm

theorem card_H (hx : x ≠ 0) (n : ℕ) :
    Fintype.card (P.H n) = finrank 𝕂 (L^n).Section := by
  rw [Fintype.card_congr (P.equiv n), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  induction n with
  | zero =>
    have e : finrank 𝕂 (L^(0:ℕ)).Section = diff x 0 := by
      rw [diff_zero]; exact LineBundle.finrank_one
    rw [e, ← P.count]
    refine Finset.sum_congr rfl fun g _ => ?_
    split <;> omega
  | succ n ih =>
    rw [← diff_succ hx, ← ih, ← P.count, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    split <;> omega

/-- Generator with x or y exponent shifted. -/
def bump (b : Bool) {n : ℕ} (m : P.H n) : P.H (n+1) :=
  if b then ⟨⟨m.val.gen,m.val.x,m.val.y+1⟩, by dsimp; rw [← add_assoc,m.2]⟩
  else ⟨⟨m.val.gen,m.val.x+1,m.val.y⟩, by dsimp; have := m.2; omega⟩

def init {n : ℕ} (g) (h : P.start g = n) : P.H n := ⟨⟨g,0,0⟩,h⟩

abbrev Family := ∀ g, (L^P.start g).Section

variable (s : P.Family)

def mono (y : L.Section) (n : ℕ) (m : P.H n) : (L^n).Section :=
  ((s m.val.gen).gmul (x.pow m.val.x)).gmul' (y.pow m.val.y) m.2

@[simp] theorem read_mono {S : Type} [CommRing S] {f : 𝕂 →+* S}
    (u : L.Total f) (n : ℕ) (m : P.H n) :
    u.read (P.mono s y n m) =
      u.read (s m.val.gen) * u.coord x ^ m.val.x * u.coord y ^ m.val.y := by
  simp [mono]

theorem mono_init {n : ℕ} (g) (h : P.start g = n) :
    P.mono s y n (P.init g h) = (s g).regrade h := by
  exact Section.ext_read (by intros; simp [init])

theorem step_mono (b : Bool) (n : ℕ) (m : P.H n) :
    step (if b then y else x) n (P.mono s y n m) = P.mono s y _ (P.bump b m) := by
  apply Section.ext_read
  intro S _ _ f u
  rw [show u.read (n := n+1) (step _ n _) = _ from
    Total.read_mul u (P.mono s y n m) (if b then y else x)]
  cases b <;> simp [bump] <;> ring

/-- A split family. -/
structure Split (s : P.Family) (y : L.Section) : Prop where
  unit : (s P.unit).regrade ((P.zero _).mpr rfl) = .one
  span (n : ℕ) : ⊤ ≤ Submodule.span 𝕂 (Set.range (P.mono s y n))

private theorem span0
    (hu : (s P.unit).regrade ((P.zero _).mpr rfl) = .one) (y : L.Section) :
    ⊤ ≤ Submodule.span 𝕂 (Set.range (P.mono s y 0)) := by
  let t : (L^(0:ℕ)).Section := .one
  have ht : t ≠ 0 := by
    let p : X.pts 𝕂 := Classical.ofNonempty
    have e : t.order p = 0 := Section.order_one _
    exact fun h => by simp [h] at e
  apply le_trans (b := Submodule.span 𝕂 {t})
  · apply (Submodule.eq_top_of_finrank_eq ?_).ge
    rw [finrank_span_singleton ht]; exact LineBundle.finrank_one.symm
  · exact Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨_,(P.mono_init ..).trans hu⟩)

private theorem pick {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module 𝕂 A] [Module 𝕂 B] [FiniteDimensional 𝕂 B]
    (f : A →ₗ[𝕂] B) (hf : Function.Surjective f)
    {S : Set A} (hs : Submodule.span 𝕂 S = ⊤) {I : Type} [Fintype I]
    (hc : Fintype.card I = finrank 𝕂 B) :
    ∃ a : I → A, (∀ i, a i ∈ S) ∧
      ∀ M : Submodule 𝕂 A, f.ker ≤ M → (∀ i, a i ∈ M) → ⊤ ≤ M := by
  have hs' : ⊤ ≤ Submodule.span 𝕂 (f '' S) := by
    rw [← Submodule.map_span, hs, Submodule.map_top, LinearMap.range_eq_top.mpr hf]
  let b := Basis.ofSpan hs'
  let e := (Fintype.equivFinOfCardEq hc).trans ((finBasis 𝕂 B).indexEquiv b)
  choose a ha he using fun i => Basis.ofSpan_subset hs' (Set.mem_range_self (e i))
  refine ⟨a,ha,fun M hfM hm => ?_⟩
  have hb : ⊤ ≤ M.map f := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    obtain ⟨i,rfl⟩ := e.surjective j
    exact ⟨_,hm i,he i⟩
  have hm' := Submodule.comap_map_eq f M
  rw [top_unique hb, Submodule.comap_top, sup_eq_left.mpr hfM] at hm'
  exact hm'.le

private theorem pick_step (h : Pair x y)
    (n : ℕ) {S : Set (L^(n+1)).Section} (hs : Submodule.span 𝕂 S = ⊤) :
    ∃ a : {g // P.start g = n+1} → (L^(n+1)).Section, (∀ i, a i ∈ S) ∧
      ∀ M : Submodule 𝕂 (L^(n+1)).Section,
        (∀ b : Bool, (step (if b then y else x) n).range ≤ M) →
        (∀ i, a i ∈ M) → ⊤ ≤ M := by
  let N := (stepQ x y n).range
  let f := N.mkQ ∘ₗ (V x (n+1)).mkQ
  have hf : Function.Surjective f := N.mkQ_surjective.comp (V x _).mkQ_surjective
  have hc : Fintype.card {g // P.start g = n+1} = finrank 𝕂 (W x (n+1) ⧸ N) :=
    Nat.add_right_cancel ((P.count_succ n).trans (by
      rw [← stepQ_rank h n]
      exact N.finrank_quotient_add_finrank.symm))
  obtain ⟨a,ha,hma⟩ := pick f hf hs hc
  refine ⟨a,ha,fun M hb => hma M ?_⟩
  intro t ht
  obtain ⟨v,hv⟩ := (Submodule.Quotient.mk_eq_zero N).mp ht
  have htv : t - step y n v ∈ V x _ := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
    exact hv.symm
  exact M.sub_mem_iff_left (hb true ⟨v,rfl⟩) |>.mp (hb false htv)

theorem split_exists (h : Pair x y) {S : ∀ n : ℕ, Set (L^n).Section}
    (hs : ∀ n, Submodule.span 𝕂 (S n) = ⊤) (hu : Section.one ∈ S 0) :
    ∃ s, P.Split s y ∧ ∀ g, s g ∈ S _ := by
  choose a ha hma using fun n => P.pick_step h n (hs _)
  let t : ∀ n : ℕ, {g // P.start g = n} → (L^n).Section
    | 0, _ => .one
    | n+1,g => a n g
  let s : P.Family := fun g => t _ ⟨g,rfl⟩
  have e {n : ℕ} (g) (hg : P.start g = n) : (s g).regrade hg = t n ⟨g,hg⟩ := by
    subst n; rfl
  have ht (n) (g) : t n g ∈ S _ := by cases n with
    | zero => exact hu
    | succ n => exact ha ..
  have unit := e _ ((P.zero _).mpr rfl)
  refine ⟨s,⟨unit,fun n => ?_⟩, fun g => ht _ _⟩
  induction n with
  | zero => exact P.span0 s unit y
  | succ n ih =>
    apply hma
    · intro b
      rw [← Submodule.map_top, ← top_unique ih, Submodule.map_span]
      refine Submodule.span_mono ?_
      rintro _ ⟨_,⟨m,rfl⟩,rfl⟩
      exact ⟨_,(P.step_mono ..).symm⟩
    · rintro ⟨g,hg⟩
      exact Submodule.subset_span ⟨_,(P.mono_init ..).trans (e _ hg)⟩

structure BasisData (y : L.Section) where
  s : P.Family
  unit : (s P.unit).regrade ((P.zero _).mpr rfl) = .one
  b (n : ℕ) : Basis (P.H n) 𝕂 (L^n).Section
  eq (n : ℕ) (m : P.H n) : b n m = P.mono s y n m

namespace BasisData
variable {P} (B : P.BasisData y)

theorem read_unit {S : Type} [CommRing S] {f : 𝕂 →+* S}
    (u : L.Total f) : u.read (B.s P.unit) = 1 := by
  have e := congrArg (u.read (n := 0)) B.unit
  simpa using e

def coeff (g h : G) : P.H (P.start g + P.start h) →₀ 𝕂 :=
  (B.b _).repr ((B.s g).gmul (B.s h))

def Integral : Prop := ∀ g h m, IsIntegral ℤ (B.coeff g h m)

theorem integral_of (hi : ∀ g h, g ≠ P.unit → h ≠ P.unit → ∀ m, IsIntegral ℤ (B.coeff g h m)) :
    B.Integral := by
  classical
  intro g h
  by_cases hu : g ≠ P.unit ∧ h ≠ P.unit
  · exact hi g h hu.1 hu.2
  have hz := (P.zero _).mpr (Eq.refl P.unit)
  have he : ∃ m, (B.s g).gmul (B.s h) = B.b _ m := by
    rcases not_and_or.mp hu with hg|hh
    · obtain rfl := not_not.mp hg
      refine ⟨P.init h (by omega), ?_⟩
      exact Section.ext_read (by intros; simp [B.eq, mono_init, B.read_unit])
    · obtain rfl := not_not.mp hh
      refine ⟨P.init g (by omega), ?_⟩
      exact Section.ext_read (by intros; simp [B.eq, mono_init, B.read_unit])
  obtain ⟨m,he⟩ := he
  intro m'
  rw [coeff, he, Basis.repr_self, Finsupp.single_apply]
  split
  · exact isIntegral_one
  · exact isIntegral_zero

def scale (a : G → 𝕂ˣ) (hu : a P.unit = 1) : P.BasisData y where
  s g := (a g : 𝕂) • B.s g
  unit := by simp [hu, B.unit]
  b n := (B.b n).unitsSMul (fun m => a m.val.gen)
  eq n m := by
    rw [Basis.unitsSMul_apply, B.eq]
    change (a m.val.gen : 𝕂) • P.mono B.s y n m = _
    exact Section.ext_read (by intros; simp; ring)

theorem scale_coeff (a : G → 𝕂ˣ) (hu : a P.unit = 1) (g h : G) (m) :
    (B.scale a hu).coeff g h m =
      (a m.val.gen : 𝕂)⁻¹ * ((a g : 𝕂) * a h * B.coeff g h m) := by
  have e : ((B.scale a hu).s g).gmul ((B.scale a hu).s h) =
      ((a g : 𝕂) * a h) • ((B.s g).gmul (B.s h)) :=
    Section.ext_read (by intros; simp [scale]; ring)
  rw [coeff, e, scale, Basis.repr_unitsSMul, map_smul, Finsupp.smul_apply]
  change (((a _)⁻¹ : 𝕂ˣ) : 𝕂) * _ = _
  rw [Units.val_inv_eq_inv_val]
  rfl

theorem make_integral :
    ∃ B' : P.BasisData y, B'.Integral ∧ ∀ g, ∃ m : ℤ, B'.s g = m • B.s g := by
  classical
  let c : (Σ g h, P.H (P.start g + P.start h)) → 𝕂 :=
    fun ⟨g,h,m⟩ => B.coeff g h m
  let : Algebra.IsAlgebraic ℤ 𝕂 :=
    ⟨fun z => (IsFractionRing.isAlgebraic_iff ℤ ℚ 𝕂).mpr (Algebra.IsAlgebraic.isAlgebraic _)⟩
  obtain ⟨d,hd,hc⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (Finset.univ.image c)
  have hd' : (d : 𝕂) ≠ 0 := by exact_mod_cast hd
  let u := Units.mk0 (d : 𝕂) hd'
  let a g := if g = P.unit then (1 : 𝕂ˣ) else u
  have hu : a P.unit = 1 := _root_.ite_eq_left rfl
  refine ⟨B.scale a hu, integral_of _ ?_, ?_⟩
  · intro g h hg hh m
    rw [scale_coeff, show a g = u from _root_.ite_eq_right hg, show a h = u from _root_.ite_eq_right hh,
      mul_assoc, ← mul_assoc]
    have hh' := hc (B.coeff g h m)
      (Finset.mem_image.mpr ⟨⟨g,h,m⟩, Finset.mem_univ _, rfl⟩)
    rw [zsmul_eq_mul] at hh'
    apply IsIntegral.mul _ hh'
    dsimp only [a]
    split
    · simpa [u, eq_intCast] using isIntegral_algebraMap (A := 𝕂) (x := d)
    · rw [inv_mul_cancel₀ u.ne_zero]
      exact isIntegral_one
  · intro g
    change ∃ m : ℤ, (a g : 𝕂) • B.s g = _
    dsimp only [a]
    split
    · exact ⟨1, by simp⟩
    · exact ⟨d, Int.cast_smul_eq_zsmul ..⟩

end BasisData

theorem basis_exists (h : Pair x y) {S : ∀ n : ℕ, Set (L^n).Section}
    (hs : ∀ n, Submodule.span 𝕂 (S n) = ⊤) (hu : Section.one ∈ S 0)
    (hz : ∀ n, ∀ t ∈ S n, ∀ m : ℤ, m • t ∈ S n) :
    ∃ B : P.BasisData y, B.Integral ∧ ∀ g, B.s g ∈ S _ := by
  obtain ⟨s,sp,hS⟩ := P.split_exists h hs hu
  let B : P.BasisData y :=
    ⟨s,sp.unit, fun n =>
      basisOfTopLeSpanOfCardEqFinrank _ (sp.span n) (P.card_H h.x_ne n),
      fun n m => congrFun (coe_basisOfTopLeSpanOfCardEqFinrank ..) m⟩
  obtain ⟨B',hi,he⟩ := B.make_integral
  refine ⟨B',hi,fun g => ?_⟩
  obtain ⟨m,hm⟩ := he g
  rw [hm]
  exact hz _ _ (hS g) m

end Profile
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PencilBG
