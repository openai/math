module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Maps
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Deligne splitting

We prove a complex mixed Hodge structure has the functorial
Deligne splitting, in the form of operators `op a` with arbitrary
multipliers on its pieces. The argument:

* The sum condition for opposedness suffices for spanning by pieces.
* Rather than proving linear independence directly, use a dual pair:
  a compatible pairing of two such structures. Then pieces pair
  orthogonally, and operators with the specified multipliers follow
  by nondegeneracy.
* For a mixed Hodge structure, this applies with its algebraic dual.
  Opposedness for dual follows by annihilator lattice formulas.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function
open scoped TensorProduct

namespace BSD.Plate.Hodge

variable {V X Y Z : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]
variable {H : Hodge V} {K : Hodge X} {L : Hodge Y}
/-! ## Spanning -/

theorem mem_side {n p k q x} (a : Allowed n p k q) (w : x ∈ H.W k) (g : x ∈ H.G q) :
    x ∈ H.side n p :=
  Submodule.subset_span ⟨_,_,a,w,g⟩

theorem side_le {n p} {S : Submodule ℂ V}
    (h : ∀ k q, Allowed n p k q → H.W k ⊓ H.G q ≤ S) : H.side n p ≤ S := by
  apply Submodule.span_le.mpr
  rintro x ⟨k,q,a,f,g⟩
  exact h k q a ⟨f,g⟩

theorem Half.peel (M : H.Half) (n p : ℤ) :
    H.W (n-1) ≤ (H.W (n-1) ⊓ H.F p) ⊔ H.side n p := by
  suffices ∀ i < n, H.W i ≤ (H.W (n-1) ⊓ H.F p) ⊔ H.side n p from this _ (by omega)
  obtain ⟨b,hb⟩ := M.w_bot
  intro i
  induction i using Int.inductionOn' (b := b) with
  | zero =>
    exact fun _ ↦ le_trans (le_of_eq hb) bot_le
  | pred i hi =>
    exact fun _ ↦ (M.w_mono (by omega : i-1 ≤ b)).trans ((le_of_eq hb).trans bot_le)
  | succ i _ ih =>
    intro hi
    refine (M.opp (i+1) p).trans (sup_le (sup_le ?_ ?_) (by simpa using ih (by omega)))
    · exact (inf_le_inf_right _ (M.w_mono (by omega : i+1 ≤ n-1))).trans le_sup_left
    · refine le_trans ?_ le_sup_right
      rintro x ⟨f,g⟩
      exact Submodule.subset_span ⟨_,_,by unfold Allowed; omega,f,g⟩

theorem Half.split_step (M : H.Half) (n p : ℤ) :
    H.W n ⊓ H.F p ≤ (H.W n ⊓ H.F (p+1)) ⊔ (H.W (n-1) ⊓ H.F p) ⊔ H.I n p := by
  rintro x ⟨wx,fx⟩
  obtain ⟨_,hu,_,hz,rfl⟩ := Submodule.mem_sup.mp (M.opp n (p+1) wx)
  obtain ⟨y,hy,z,⟨wz,gz⟩,rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (M.peel n p hz)
  rw [add_add_add_comm y z u] at wx fx ⊢
  refine Submodule.mem_sup.mpr ⟨_,Submodule.mem_sup.mpr ⟨_,hy,_,hu,rfl⟩,_,⟨?_,?_,?_⟩,rfl⟩
  · simpa using (H.W n).sub_mem wx ((H.W n).add_mem hy.1
      (M.w_mono (by omega : n-1 ≤ n) hu.1))
  · simpa using (H.F p).sub_mem fx ((H.F p).add_mem
      (M.f_anti (by omega : p ≤ p+1) hy.2) hu.2)
  · exact (H.side n p).add_mem
      (Submodule.subset_span ⟨_,_,by unfold Allowed; omega,wz,gz⟩) hv

theorem Half.span (M : H.Half) (n p : ℤ) :
    H.W n ⊓ H.F p ≤ Submodule.span ℂ {x | ∃ m q, m ≤ n ∧ p ≤ q ∧ x ∈ H.I m q} := by
  set S : Submodule ℂ V := Submodule.span ℂ _
  obtain ⟨b,hb⟩ := M.w_bot
  obtain ⟨t,ht⟩ := M.f_bot
  suffices ∀ m ≤ n, ∀ q ≥ p, H.W m ⊓ H.F q ≤ S from this _ le_rfl _ le_rfl
  intro m
  induction m using Int.inductionOn' (b := b) with
  | zero => simp [hb]
  | pred i hi =>
    intro _ _ _
    exact inf_le_left.trans ((M.w_mono (by omega : i-1 ≤ b)).trans ((le_of_eq hb).trans bot_le))
  | succ m _ ih =>
    intro hm q
    induction q using Int.inductionOn' (b := t) with
    | zero => simp [ht]
    | succ i hi =>
      intro _
      exact inf_le_right.trans
        ((M.f_anti (by omega : t ≤ i+1)).trans ((le_of_eq ht).trans bot_le))
    | pred i _ ih' =>
      intro hi
      refine (M.split_step _ _).trans (sup_le (sup_le ?_ ?_) ?_)
      · simpa using ih' (by omega)
      · simpa using ih (by omega) _ hi
      · intro x hx
        exact Submodule.subset_span ⟨_,_,hm,hi,hx⟩

/-- Induction using addition on a generating set closed under scalars. -/
theorem span_induction_add {s : Set V} (zero : (0 : V) ∈ s)
    (smul : ∀ x ∈ s, ∀ c : ℂ, c • x ∈ s) {P : V → Prop}
    (term : ∀ x ∈ s, P x) (add : ∀ x y, P x → P y → P (x+y))
    {x} (hx : x ∈ Submodule.span ℂ s) : P x := by
  suffices ∀ a : ℂ, P (a • x) by simpa using this 1
  refine Submodule.span_induction (p := fun x _ ↦ ∀ a : ℂ, P (a • x))
    (fun x h a ↦ term _ (smul x h a)) (fun a ↦ term _ (smul _ zero a)) ?_ ?_ hx
  · intro x y _ _ hx hy a; rw [smul_add]; exact add _ _ (hx a) (hy a)
  · intro a x _ hx b; rw [← mul_smul]; exact hx _

theorem side_induction {n p} {P : V → Prop}
    (term : ∀ k q, Allowed n p k q → ∀ x ∈ H.W k, x ∈ H.G q → P x)
    (add : ∀ x y, P x → P y → P (x+y))
    {x} (hx : x ∈ H.side n p) : P x := by
  refine span_induction_add ?_ ?_ ?_ add hx
  · exact ⟨n, n-p, by unfold Allowed; omega, by simp⟩
  · rintro _ ⟨k,q,a,w,g⟩ c
    exact ⟨k,q,a,(H.W k).smul_mem _ w,(H.G q).smul_mem _ g⟩
  · rintro _ ⟨k,q,a,w,g⟩
    exact term _ _ a _ w g

theorem Half.induction_wf (h : H.Half) {n p} {P : V → Prop}
    (term : ∀ m q, m ≤ n → p ≤ q → ∀ x ∈ H.I m q, P x)
    (add : ∀ x y, P x → P y → P (x+y)) :
    ∀ x ∈ H.W n ⊓ H.F p, P x := by
  intro _ hx
  refine span_induction_add ?_ ?_ ?_ add (h.span n p hx)
  · exact ⟨n,p,le_rfl,le_rfl,by simp⟩
  · rintro _ ⟨m,q,mn,pq,i⟩ c
    exact ⟨m,q,mn,pq,(H.I _ _).smul_mem _ i⟩
  · rintro _ ⟨m,q,mn,pq,i⟩
    exact term m q mn pq _ i

theorem Half.induction_w (h : H.Half) {n} {P : V → Prop}
    (term : ∀ m q, m ≤ n → ∀ x ∈ H.I m q, P x)
    (add : ∀ x y, P x → P y → P (x+y)) :
    ∀ x ∈ H.W n, P x := by
  obtain ⟨p,hp⟩ := h.f_top
  simpa only [hp, inf_top_eq] using h.induction_wf (n := n) (p := p)
    (fun m q mn _ ↦ term m q mn) add

theorem Half.induction_f (h : H.Half) {p} {P : V → Prop}
    (term : ∀ m q, p ≤ q → ∀ x ∈ H.I m q, P x)
    (add : ∀ x y, P x → P y → P (x+y)) :
    ∀ x ∈ H.F p, P x := by
  obtain ⟨n,hn⟩ := h.w_top
  simpa only [hn, top_inf_eq] using h.induction_wf (n := n) (p := p)
    (fun m q _ ↦ term m q) add

theorem Half.induction (h : H.Half) {P : V → Prop}
    (term : ∀ n p, ∀ x ∈ H.I n p, P x)
    (add : ∀ x y, P x → P y → P (x+y)) :
    ∀ x, P x := by
  obtain ⟨n,hn⟩ := h.w_top
  simpa [hn] using h.induction_w (n := n) (fun m q _ ↦ term m q) add

theorem Regular.side_mod (h : H.Regular) (n p : ℤ) :
    H.side n p ≤ H.W (n-1) ⊔ (H.W n ⊓ H.G (n-p)) := by
  apply side_le
  intro k q a
  rcases a.1.lt_or_eq with hl|rfl
  · exact inf_le_left.trans ((h.w_mono (by omega : k ≤ n-1)).trans le_sup_left)
  · exact (inf_le_inf_left _ (h.g_anti a.2.1)).trans le_sup_right

/-! ## Pieces and dual pairs -/

theorem Into.pure {u} (h : H.Into K u) (add : ∀ x y, u (x+y) = u x + u y)
    {n p x} (hx : x ∈ H.I n p) : u x ∈ K.I n p := by
  refine ⟨h.w _ hx.1, h.f _ hx.2.1, ?_⟩
  refine side_induction (P := fun x ↦ u x ∈ K.side n p) ?_ ?_ hx.2.2
  · intro _ _ a _ w g
    exact mem_side a (h.w _ w) (h.g _ g)
  · intro _ _ hu hv
    rw [add]
    exact (K.side n p).add_mem hu hv

theorem Filtered.pure {u} (h : H.Filtered K u)
    {n p x} (hx : x ∈ H.I n p) : u x ∈ K.I n p :=
  h.into.pure (map_add u) hx

theorem side_bilin {n p m q} {u : V →ₗ[ℂ] X →ₗ[ℂ] Y} {S : Submodule ℂ Y}
    (h : ∀ k l k' l', Allowed n p k l → Allowed m q k' l' →
      ∀ x ∈ H.W k, x ∈ H.G l → ∀ y ∈ K.W k', y ∈ K.G l' → u x y ∈ S)
    {x y} (hx : x ∈ H.side n p) (hy : y ∈ K.side m q) :
    u x y ∈ S := by
  suffices H.side n p ≤ S.comap (u.flip y) from this hx
  apply side_le
  rintro k l a x ⟨f,g⟩
  suffices K.side m q ≤ S.comap (u x) from this hy
  apply side_le
  rintro k' l' a' y ⟨f',g'⟩
  exact h _ _ _ _ a a' x f g y f' g'

theorem Product.pure {u} (h : Product H K L u)
    {n p m q x y} (hx : x ∈ H.I n p) (hy : y ∈ K.I m q) :
    u x y ∈ L.I (n+m) (p+q) := by
  refine ⟨h.w _ _ _ hx.1 _ hy.1, h.f _ _ _ hx.2.1 _ hy.2.1,
    side_bilin ?_ hx.2.2 hy.2.2⟩
  intro k l k' l' a a' x f g y f' g'
  exact Submodule.subset_span ⟨_,_, by unfold Allowed at *; omega,
    h.w _ _ _ f _ f', h.g _ _ _ g _ g'⟩

structure Pairs (H : Hodge V) (K : Hodge X) (B : V →ₗ[ℂ] X →ₗ[ℂ] ℂ) : Prop where
  left : H.Half
  right : K.Half
  sep : ∀ x x', (∀ y, B x y = B x' y) → x = x'
  w : ∀ i j, i+j < 0 → ∀ x ∈ H.W i, ∀ y ∈ K.W j, B x y = 0
  f : ∀ i j, 0 < i+j → ∀ x ∈ H.F i, ∀ y ∈ K.F j, B x y = 0
  g : ∀ i j, 0 < i+j → ∀ x ∈ H.G i, ∀ y ∈ K.G j, B x y = 0

variable {B : V →ₗ[ℂ] X →ₗ[ℂ] ℂ}

theorem Pairs.ortho (h : Pairs H K B) {n p m q x y}
    (hx : x ∈ H.I n p) (hy : y ∈ K.I m q) (hne : B x y ≠ 0) :
    n = -m ∧ p = -q := by
  by_cases hp : 0 < p + q
  · exact (hne (h.f _ _ hp _ hx.2.1 _ hy.2.1)).elim
  by_contra hbad
  refine hne (Submodule.mem_bot ℂ |>.mp (side_bilin ?_ hx.2.2 hy.2.2))
  intro k l k' l' a a' x f g y f' g'
  apply (Submodule.mem_bot ℂ).mpr
  by_cases hlt : k+k' < 0
  · exact h.w _ _ hlt _ f _ f'
  · exact h.g _ _ (by unfold Allowed at *; omega) _ g _ g'

/-- A compatible dual pair suffices to verify disjointness. -/
theorem Pairs.good (h : H.Pairs K B) : H.Good := by
  refine ⟨h.left, ?_⟩
  rintro n p x ⟨⟨xf,xg⟩,xw⟩
  have kill : ∀ y ∈ K.W (-n), B x y = 0 := by
    intro y hy
    obtain ⟨_,hu,_,hv,rfl⟩ := Submodule.mem_sup.mp (h.right.opp (-n) (1-p) hy)
    obtain ⟨_,⟨fw,ff⟩,_,⟨gw,gg⟩,rfl⟩ := Submodule.mem_sup.mp hu
    rw [map_add, map_add, h.w _ _ (by omega : n+(-n-1) < 0) _ xw _ hv, add_zero]
    have zero_add_zero' {a b : ℂ} (ha : a = 0) (hb : b = 0) : a + b = 0 := by rw [ha,hb,add_zero]
    apply zero_add_zero'
    · obtain ⟨_,wu,_,fu,rfl⟩ := Submodule.mem_sup.mp xf
      rw [map_add, LinearMap.add_apply]
      exact zero_add_zero' (h.w _ _ (by omega) _ wu _ fw) (h.f _ _ (by omega) _ fu _ ff)
    · obtain ⟨_,wu,_,gu,rfl⟩ := Submodule.mem_sup.mp xg
      rw [map_add, LinearMap.add_apply]
      exact zero_add_zero' (h.w _ _ (by omega) _ wu _ gw) (h.g _ _ (by omega) _ gu _ gg)
  have low : ∀ u ∈ H.W n, ∃ z ∈ H.W (n-1),
      ∀ m q, m ≠ -n → ∀ y ∈ K.I m q, B u y = B z y := by
    refine h.left.induction_w ?_ ?_
    · intro k _ kn u hu
      rcases kn.lt_or_eq with lt|eq
      · exact ⟨u, h.left.w_mono (by omega : k ≤ n-1) hu.1, fun _ _ _ _ _ ↦ rfl⟩
      · refine ⟨0, by simp, ?_⟩
        intro m q ne y hy
        rw [map_zero, LinearMap.zero_apply]
        by_contra he
        have := (h.ortho hu hy he).1
        omega
    · rintro u v ⟨_,hu,eu⟩ ⟨_,hv,ev⟩
      refine ⟨_,(H.W _).add_mem hu hv, ?_⟩
      intro m q ne y hy
      simp [eu m q ne y hy, ev m q ne y hy]
  obtain ⟨z,wz,ez⟩ := low x xw
  suffices x = z by rw [this]; exact wz
  apply h.sep
  refine h.right.induction ?_ ?_
  · intro m q y hy
    by_cases e : m = -n
    · subst m
      exact (kill y hy.1).trans (h.w _ _ (by omega) _ wz _ hy.1).symm
    · exact ez m q e y hy
  · intro _ _ h1 h2
    rw [map_add,map_add,h1,h2]

theorem Pairs.split (h : H.Pairs K B) (a : ℤ → ℤ → ℂ) :
    ∃ D : Module.End ℂ V, ∀ n p, ∀ x ∈ H.I n p, D x = a n p • x := by
  let R (x z : V) := ∀ m q, ∀ y ∈ K.I m q, B z y = a (-m) (-q) * B x y
  have pure n p x (hx : x ∈ H.I n p) : R x (a n p • x) := by
    intro m q y hy
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
    by_cases e : B x y = 0
    · rw [e,mul_zero,mul_zero]
    simp [(h.ortho hx hy e).1,(h.ortho hx hy e).2]
  have add x z y w (hx : R x z) (hy : R y w) : R (x+y) (z+w) := by
    intro m q v hv
    simp [hx m q v hv, hy m q v hv, mul_add]
  have ex : ∀ x, ∃ z, R x z := by
    refine h.left.induction (fun n p x hx ↦ ⟨_,pure n p x hx⟩) ?_
    rintro x y ⟨_,hx⟩ ⟨_,hy⟩
    exact ⟨_,add _ _ _ _ hx hy⟩
  choose d hd using ex
  have uniq x z (hz : R x z) : d x = z := by
    apply h.sep
    refine h.right.induction (fun m q y hy ↦
      (hd x m q y hy).trans (hz m q y hy).symm) ?_
    intro y y' hy hy'; rw [map_add,map_add,hy,hy']
  refine ⟨⟨⟨d, fun x y ↦ uniq _ _ (add _ _ _ _ (hd x) (hd y))⟩,?_⟩,
    fun _ _ _ hx ↦ uniq _ _ (pure _ _ _ hx)⟩
  intro c x
  apply uniq (c • x) (c • d x)
  intro m q y hy
  simp [hd x m q y hy,mul_left_comm]

/-! ## Duality -/

theorem Regular.dual (h : H.Regular) : H.dual.Regular where
  w_mono _ _ e := Subspace.dualAnnihilator_le_dualAnnihilator_iff.mpr (h.w_mono (by omega))
  f_anti _ _ e := Subspace.dualAnnihilator_le_dualAnnihilator_iff.mpr (h.f_anti (by omega))
  g_anti _ _ e := Subspace.dualAnnihilator_le_dualAnnihilator_iff.mpr (h.g_anti (by omega))

theorem Bounded.dual (h : H.Bounded) : H.dual.Bounded where
  toRegular := h.toRegular.dual
  w_bot := h.w_top.elim fun n hn ↦ ⟨-1-n, by simp [Hodge.dual, hn]⟩
  w_top := h.w_bot.elim fun n hn ↦ ⟨-1-n, by simp [Hodge.dual, hn]⟩
  f_bot := h.f_top.elim fun n hn ↦ ⟨1-n, by simp [Hodge.dual, hn]⟩
  f_top := h.f_bot.elim fun n hn ↦ ⟨1-n, by simp [Hodge.dual, hn]⟩
  g_bot := h.g_top.elim fun n hn ↦ ⟨1-n, by simp [Hodge.dual, hn]⟩
  g_top := h.g_bot.elim fun n hn ↦ ⟨1-n, by simp [Hodge.dual, hn]⟩

theorem Sep.dual (h : H.Sep) : H.dual.Opp := by
  intro n p
  have e := Subspace.dualAnnihilator_le_dualAnnihilator_iff.mpr (h (-n) (1-p))
  simpa only [Subspace.dualAnnihilator_inf_eq, Submodule.dualAnnihilator_sup_eq, Hodge.dual,
    show -n - 1 = -1-n by omega,
    show -n+1-(1-p) = 1-(n+1-p) by omega,
    show -1-(n-1) = -n by omega] using e
theorem Opp.dual (h : H.Opp) : H.dual.Sep := by
  intro n p
  have e := Subspace.dualAnnihilator_le_dualAnnihilator_iff.mpr (h (-n) (1-p))
  simpa only [Subspace.dualAnnihilator_inf_eq, Submodule.dualAnnihilator_sup_eq, Hodge.dual,
    show -n - 1 = -1-n by omega,
    show -n+1-(1-p) = 1-(n+1-p) by omega,
    show -1-(n-1) = -n by omega] using e

theorem Good.dual (h : H.Good) : H.dual.Good :=
  ⟨⟨h.toBounded.dual, h.sep.dual⟩, h.opp.dual⟩

theorem Half.pairs_dual (h : H.Half) (d : H.dual.Opp) :
    H.Pairs H.dual (Module.Dual.eval ℂ V) where
  left := h
  right := ⟨h.toBounded.dual, d⟩
  sep _ _ e := (Module.Free.chooseBasis ℂ V).eval_injective (LinearMap.ext e)
  w i j ij x hx y hy :=
    (Submodule.mem_dualAnnihilator _).mp hy x (h.w_mono (by omega : i ≤ -1-j) hx)
  f i j ij x hx y hy :=
    (Submodule.mem_dualAnnihilator _).mp hy x (h.f_anti (by omega : 1-j ≤ i) hx)
  g i j ij x hx y hy :=
    (Submodule.mem_dualAnnihilator _).mp hy x (h.g_anti (by omega : 1-j ≤ i) hx)

theorem Good.pairs_dual (h : H.Good) :
    H.Pairs H.dual (Module.Dual.eval ℂ V) :=
  h.toHalf.pairs_dual h.sep.dual

theorem good_iff : H.Good ↔ H.Half ∧ H.dual.Opp :=
  ⟨fun h ↦ ⟨h.toHalf,h.sep.dual⟩, fun h ↦ (h.1.pairs_dual h.2).good⟩

/-- The Deligne operator has the specified action on pieces. -/
theorem Good.on_piece (h : H.Good) (a : ℤ → ℤ → ℂ)
    {n p x} (hx : x ∈ H.I n p) : H.op a x = a n p • x :=
  Classical.epsilon_spec (h.pairs_dual.split a) _ _ x hx

end BSD.Plate.Hodge

end OAI.NumberTheory.BirchSwinnertonDyer
