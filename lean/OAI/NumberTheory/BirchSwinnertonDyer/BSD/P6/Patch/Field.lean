module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Invariant
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer

/-! Field dimensions and local tests. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
open Matrix
open scoped Classical

variable {R K : Type} [CommRing R] [Field K] {I J U V : Type} [Fintype J]
  {M : Type} [AddCommGroup M]

theorem minorIdeal_smul [Module R M] {D : Matrix I J R}
    {x : J → M} (hx : act D x = 0) {r : R} (h : r ∈ minorIdeal D) :
    r • x = 0 := by
  have m : minorIdeal D ≤ (LinearMap.toSpanSingleton R _ x).ker := by
    rw [minorIdeal_le]
    intro f
    let B := D.submatrix f id
    have k : act B x = 0 := funext fun j => congrFun hx (f j)
    change B.det • x = 0
    calc
      _ = act (B.adjugate * B) x := by rw [adjugate_mul, smul_act, one_act]
      _ = 0 := by rw [mul_act,k,act_zero]
  exact m h

theorem minorIdeal_top (D : Matrix I J R) :
    minorIdeal D = ⊤ ↔ ∀ {M : Type} [AddCommGroup M] [Module R M] (x : J → M),
      act D x = 0 → x = 0 := by
  constructor
  · intro h M _ _ x hx
    simpa using minorIdeal_smul hx (show 1 ∈ minorIdeal D by simp [h])
  · intro h
    rw [← top_le_iff, ← minorIdeal_one (J:=J)]
    apply minorIdeal_span
    intro j
    apply (mem_rowMod_iff D _).mpr
    intro M _ _ x hx
    rw [h x hx,bill_zero]

theorem minorIdeal_field (D : Matrix I J K) :
    minorIdeal D = ⊤ ↔ ∀ x : J → K, act D x = 0 → x = 0 := by
  rw [minorIdeal_top]
  refine ⟨fun h x => h x, ?_⟩
  intro h M _ _ x hx
  exact funext fun j => (Module.forall_dual_apply_eq_zero_iff K _).mp fun f =>
    congrFun (h (f ∘ x) (by rw [← map_act,hx]; exact funext fun _ => map_zero f)) j

theorem local_map_top (φ : R →+* K) [IsLocalHom φ] (v : Ideal R) :
    v.map φ = ⊤ ↔ v = ⊤ := by
  refine ⟨fun h => ?_, fun h => by rw [h, Ideal.map_top]⟩
  have : ¬ v ≤ RingHom.ker φ := by
    rw [← Ideal.map_eq_bot_iff_le_ker,h]; exact top_ne_bot
  obtain ⟨r,g,n⟩ := Set.not_subset.mp this
  exact Ideal.eq_top_of_isUnit_mem _ g (isUnit_of_map_unit φ r (isUnit_iff_ne_zero.mpr n))

theorem minorIdeal_local (D : Matrix I J R) (φ : R →+* K) [IsLocalHom φ] :
    minorIdeal D = ⊤ ↔ ∀ x : J → K, act (D.map φ) x = 0 → x = 0 := by
  rw [← minorIdeal_field, minorIdeal_map, local_map_top]

theorem detects_minorIdeal (D : Matrix I J R) (F : Matrix U J R) :
    Detects D F ↔ minorIdeal (fromRows F D) = ⊤ := by
  rw [minorIdeal_top]
  constructor
  · intro h M _ _ x hx
    exact h _ (funext fun i => congrFun hx (.inr i)) (funext fun u => congrFun hx (.inl u))
  · intro h M _ _ x p q
    exact h _ (funext (Sum.rec (congrFun q) (congrFun p)))

theorem detects_local (D : Matrix I J R) (F : Matrix U J R)
    (φ : R →+* K) [IsLocalHom φ] :
    Detects D F ↔ ∀ x : J → K, act (D.map φ) x = 0 → act (F.map φ) x = 0 → x = 0 := by
  rw [detects_minorIdeal, minorIdeal_local _ φ]
  constructor
  · intro h x p q
    exact h _ (funext (Sum.rec (congrFun q) (congrFun p)))
  · intro h x hx
    exact h _ (funext fun i => congrFun hx (.inr i)) (funext fun u => congrFun hx (.inl u))

open Module (finrank)

theorem rank_actL (D : Matrix I J K) :
    D.rank + finrank K (LinearMap.ker (actL K D)) = Fintype.card J :=
  (actL K D).finrank_range_add_finrank_ker.trans (Module.finrank_pi K)

theorem minorIdeal_zero_kernel (D : Matrix I J K) :
    minorIdeal D = ⊤ ↔ finrank K (LinearMap.ker (actL K D)) = 0 := by
  rw [minorIdeal_field, Submodule.finrank_eq_zero, ← le_bot_iff]
  exact ⟨fun h x => h x, fun h _ hx => h hx⟩

theorem minorIdeal_rank (D : Matrix I J K) :
    minorIdeal D = ⊤ ↔ D.rank = Fintype.card J := by
  rw [minorIdeal_zero_kernel]
  have := rank_actL D
  omega

namespace Screen

variable (S : Screen R U)

theorem Accepts.smul_fitt [Module R M] {S : Screen R U} {z : U → M} (h : S.Accepts z)
    {r : R} (hr : r ∈ S.fitt) : r • z = 0 := by
  obtain ⟨x,h,rfl⟩ := h
  rw [← act_smul, minorIdeal_smul h hr, act_zero]

theorem Accepts.eq_zero [Module R M] {S : Screen R U} {z : U → M} (h : S.Accepts z)
    (t : S.fitt = ⊤) : z = 0 := by
  simpa using h.smul_fitt (show 1 ∈ S.fitt by simp [t])

theorem fitt_top :
    S.fitt = ⊤ ↔ ∀ {M : Type} [AddCommGroup M] [Module R M] (z : U → M),
      S.Accepts z → z = 0 := by
  refine ⟨?_, ?_⟩
  · intro h M _ _ z hz; exact hz.eq_zero h
  rw [fitt, minorIdeal_top]
  intro h M _ _ x hx
  exact S.detect x hx (h _ (S.accepts_read hx))

theorem sharp_local (f : V → U) (φ : R →+* K) [IsLocalHom φ] :
    S.Sharp f ↔ ∀ z : U → K, (S.map φ).Accepts z → z ∘ f = 0 → z = 0 := by
  refine ⟨fun h z => h.map φ z, fun h => ?_⟩
  rw [sharp_iff, detects_local _ _ φ]
  intro x hx g
  exact (S.map φ).detect x hx (h _ ((S.map φ).accepts_read hx) g)

section
variable (T : Screen K U) {d : ℕ}

instance [Module K M] [FiniteDimensional K M] : FiniteDimensional K (T.space M) :=
  (T.spaceEquiv M).finiteDimensional

/-- Dimension of solutions over a field. -/
def dim : ℕ :=
  finrank K (T.space K)

theorem dim_eq : T.dim = finrank K (LinearMap.ker (actL K T.D)) :=
  (T.spaceEquiv K).finrank_eq.symm

theorem rank_add_dim : T.D.rank + T.dim = Fintype.card T.Col := by
  rw [T.dim_eq, rank_actL]

theorem dim_zero : T.dim = 0 ↔ ∀ z : U → K, T.Accepts z → z = 0 := by
  rw [dim, Submodule.finrank_eq_zero, ← le_bot_iff]
  exact ⟨fun h _ p => h p, fun h z => h z⟩

theorem dim_pos : 0 < T.dim ↔ ∃ z : U → K, T.Accepts z ∧ z ≠ 0 := by
  simp [Nat.pos_iff_ne_zero, T.dim_zero]

theorem fitt_dim : T.fitt = ⊤ ↔ T.dim = 0 := by
  rw [T.dim_eq, fitt, minorIdeal_zero_kernel]

theorem le_dim (s : T.Size d) : d ≤ T.dim := by
  have := T.rank_add_dim
  have := T.D.rank_le_card_height
  unfold Size at s
  omega

theorem volume_dim (s : T.Size d) : T.volume = ⊤ ↔ T.dim = d := by
  rw [volume, minorIdeal_rank, rank_transpose]
  have := T.rank_add_dim
  unfold Size at s
  omega

theorem dim_transpose (s : T.Size d) (G : Matrix V T.Row K) (h : Detects T.Dᵀ G) :
    T.dim = d + (T.transpose G h).dim := by
  have p : T.Dᵀ.rank + (T.transpose G h).dim = Fintype.card T.Row :=
    (T.transpose G h).rank_add_dim
  rw [rank_transpose] at p
  have := T.rank_add_dim
  unfold Size at s
  omega

end

variable (φ : R →+* K)

theorem dim_map_transpose {d : ℕ} (s : S.Size d)
    (G : Matrix V S.Row R) (h : Detects S.Dᵀ G) :
    (S.map φ).dim = d + ((S.transpose G h).map φ).dim :=
  (S.map φ).dim_transpose s (G.map φ) (h.map φ)

theorem fitt_local [IsLocalHom φ] :
    S.fitt = ⊤ ↔ (S.map φ).dim = 0 := by
  rw [← fitt_dim, fitt_map, local_map_top]

theorem volume_local [IsLocalHom φ] {d : ℕ} (s : S.Size d) :
    S.volume = ⊤ ↔ (S.map φ).dim = d := by
  rw [← volume_dim _ (s.map φ), volume_map, local_map_top]

end Screen

/-! ## Rank specialization -/

variable {L : Type} [Field L] {φ : R →+* K} {ψ : R →+* L}

theorem ideal_map_top (h : RingHom.ker φ ≤ RingHom.ker ψ) (v : Ideal R)
    (p : v.map ψ = ⊤) : v.map φ = ⊤ := by
  refine (Ideal.eq_bot_or_top _).resolve_left fun e => top_ne_bot (p.symm.trans ?_)
  rw [Ideal.map_eq_bot_iff_le_ker] at e ⊢
  exact e.trans h

theorem rank_full_map (D : Matrix I J R) (h : RingHom.ker φ ≤ RingHom.ker ψ)
    (p : (D.map ψ).rank = Fintype.card J) :
    (D.map φ).rank = Fintype.card J := by
  rw [← minorIdeal_rank, minorIdeal_map] at p ⊢
  exact ideal_map_top h _ p

theorem rank_map_le (D : Matrix I J R) (h : RingHom.ker φ ≤ RingHom.ker ψ) :
    (D.map ψ).rank ≤ (D.map φ).rank := by
  obtain ⟨A,a,g,s,i⟩ := exists_linearIndependent' L (D.map ψ).col
  let := Fintype.ofInjective a g
  rw [(D.map ψ).rank_eq_finrank_span_cols, ← s, finrank_span_eq_card i]
  calc
    _ = (((D.map φ).submatrix id a)).rank := by
      refine (rank_full_map (D.submatrix id a) h ?_).symm
      rw [rank_eq_finrank_span_cols]
      exact finrank_span_eq_card i
    _ ≤ _ := rank_submatrix_le _ _ _

theorem finrank_ker_map_le (D : Matrix I J R) (h : RingHom.ker φ ≤ RingHom.ker ψ) :
    finrank K (LinearMap.ker (actL K (D.map φ))) ≤
    finrank L (LinearMap.ker (actL L (D.map ψ))) := by
  have := rank_actL (D.map φ)
  have := rank_actL (D.map ψ)
  have := rank_map_le D h
  omega

theorem Screen.dim_map_le (S : Screen R U) (h : RingHom.ker φ ≤ RingHom.ker ψ) :
    (S.map φ).dim ≤ (S.map ψ).dim := by
  rw [dim_eq, dim_eq]
  exact finrank_ker_map_le S.D h

@[simp] theorem Screen.dim_map (S : Screen K U) (f : K →+* L) :
    (S.map f).dim = S.dim := by
  have : RingHom.ker f = RingHom.ker (RingHom.id K) := by
    ext x; simp
  change (S.map f).dim = (S.map (RingHom.id K)).dim
  exact le_antisymm (S.dim_map_le this.le) (S.dim_map_le this.ge)

/-! ## Clearing denominators -/

section Clearing

variable [Algebra R K] [IsFractionRing R K]
local notation "iota" => algebraMap R K

theorem clear_act (D : Matrix I J R) {x : J → K} (h : act (D.map iota) x = 0) :
    ∃ (b : R) (y : J → R), iota b ≠ 0 ∧ act D y = 0 ∧ iota ∘ y = iota b • x := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) x
  choose y hy using hb
  have e : iota ∘ y = iota b • x := funext fun j => (hy j).trans (Algebra.smul_def _ _)
  refine ⟨_, y, (IsLocalization.map_units K b).ne_zero, funext fun i => ?_, e⟩
  apply IsFractionRing.injective R K
  rw [act_eq, (iota).map_mulVec, e, ← act_eq, act_smul, h]
  simp

theorem Screen.clear_accepts (S : Screen R U) {z : U → K} (h : (S.map iota).Accepts z) :
    ∃ (b : R) (w : U → R), iota b ≠ 0 ∧ S.Accepts w ∧ iota ∘ w = iota b • z := by
  obtain ⟨x,h,rfl⟩ := h
  obtain ⟨b,y,p,q,e⟩ := clear_act S.D (x := x) h
  refine ⟨b,_,p,S.accepts_read q,?_⟩
  rw [map_read, ← act_smul, ← e]
  exact funext fun u => (iota).map_mulVec S.read y u

end Clearing

theorem minorIdeal_domain [IsDomain R] (D : Matrix I J R) :
    minorIdeal D ≠ ⊥ ↔ ∀ x : J → R, act D x = 0 → x = 0 := by
  constructor
  · intro h x hx
    obtain ⟨r,p,q⟩ := Set.not_subset.mp (show ¬ minorIdeal D ≤ ⊥ from mt le_bot_iff.mp h)
    exact funext fun j => (mul_eq_zero.mp (congrFun (minorIdeal_smul hx p) j)).resolve_left q
  intro h
  let ι := algebraMap R (FractionRing R)
  have : minorIdeal (D.map ι) = ⊤ := by
    apply (minorIdeal_field _).mpr
    intro x hx
    obtain ⟨b,y,p,q,e⟩ := clear_act D hx
    rw [h y q] at e
    exact funext fun j =>
      (mul_eq_zero.mp ((congrFun e.symm j).trans (map_zero _))).resolve_left p
  intro z
  rw [minorIdeal_map,z,Ideal.map_bot] at this
  exact bot_ne_top this

theorem linearIndependent_iff_wedge [IsDomain R] (z : J → U → R) :
    LinearIndependent R z ↔ ∃ u, wedge z u ≠ 0 := by
  let D := (of z)ᵀ
  have p (x : J → R) : act D x = ∑ j, x j • z j := by
    ext; simp [D,act,bill,mul_comm]
  trans minorIdeal D ≠ ⊥
  · simp_rw [minorIdeal_domain, Fintype.linearIndependent_iff, p]
    exact ⟨fun h x e => funext (h x e), fun h x e => congrFun (h x e)⟩
  rw [Ne, ← le_bot_iff, minorIdeal_le, not_forall]
  rfl

namespace Screen

theorem Credit.linearIndependent_iff [IsDomain R] {S : Screen R U} {z : J → U → R} {a : R}
    (h : S.Credit z a) (s : S.Size (Fintype.card J)) :
    LinearIndependent R z ↔ S.volume ≠ ⊥ ∧ a ≠ 0 := by
  rw [linearIndependent_iff_wedge, S.volume_ne s]
  unfold Credit at h
  simp_rw [h, mul_ne_zero_iff]
  exact ⟨fun ⟨u,p,q⟩ => ⟨⟨u,q⟩,p⟩, fun ⟨⟨u,q⟩,p⟩ => ⟨u,p,q⟩⟩

theorem Credit.linearIndependent {S : Screen K U} {z : J → U → K} {a : K}
    (h : S.Credit z a) (s : S.Size (Fintype.card J)) :
    LinearIndependent K z ↔ S.dim = Fintype.card J ∧ a ≠ 0 := by
  rw [h.linearIndependent_iff s, ← S.volume_dim s]
  rcases Ideal.eq_bot_or_top S.volume with g | g <;> simp [g]

theorem volume_dim_map (S : Screen R U) {φ : R →+* K} (inj : Function.Injective φ)
    {d : ℕ} (s : S.Size d) :
    S.volume ≠ ⊥ ↔ (S.map φ).dim = d := by
  rw [← volume_dim _ (s.map φ), Ne, ← Ideal.map_eq_bot_iff_of_injective inj,
    ← volume_map]
  rcases Ideal.eq_bot_or_top (S.map φ).volume with g | g <;> simp [g]

end Screen
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
