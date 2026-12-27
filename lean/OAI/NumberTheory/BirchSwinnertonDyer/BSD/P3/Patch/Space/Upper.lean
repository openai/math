module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.Strict

/-!
# Reading unary layers from upper triangular lattices

One axis is enough here, as the general splices factor into unary splices.
With right basis change the completed cleared lattice image has an upper triangular
description on certain tests. Read the range of a coordinate on actual (non-completed)
modified spaces, when higher coordinates are set to zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat Function
open scoped BSD.SharedCat.Cut

namespace BSD.P3.Patch

universe u v w z
open Space
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {I : Type}


variable {X : Space.{u} C T} {Y : Space.{v} C T} {Z : Space.{w} C T}
variable {N : Net I T} {a b : Cut T} {P : Period}


namespace Space

variable {s : Type} [Fintype s] [LinearOrder s]
variable {η : Map Y (X.arr s)}

/-- Triangular coordinate criterion. -/
def Rows (δ : s → T) (d : T) (η : Map Y (X.arr s)) : Prop :=
  ∀ t, ∃ q : Cut T, δ t + q.val = d ∧ Injective (X.shift q) ∧
    ∀ x, (∃ y, proj t (η y) = x ∧ ∀ u, t < u → proj u (η y) = 0) ↔
      x ∈ Set.range (X.shift q)


omit [Fintype s] in
theorem Rows.of_surjective (h : Surjective η) : Rows 0 0 η := by
  intro t
  refine ⟨0,by simp, by rw [shift_zero]; exact fun x y => id,fun x => ?_⟩
  constructor
  · exact fun _ => ⟨x, by simp⟩
  · obtain ⟨y,hy⟩ := h (single _ t x)
    exact fun _ => ⟨y,by simp [hy],fun u hu => by simp [hy,hu.ne']⟩


theorem reflects_range_shift {n : ℕ} (h : b ≤ n • a) {x}
    (hx : X.toComp a x ∈ Set.range ((X.compAt a).shift b)) :
    x ∈ Set.range (X.shift b) := by
  obtain ⟨y,hy⟩ := hx
  obtain ⟨z,hz⟩ := X.surjective_π _ (X.ev a n y)
  obtain ⟨w,hw⟩ := range_shift_mono h ((range_shift (x-X.shift b z) _).mpr (by
    rw [map_sub,Map.map_shift,hz,← Map.map_shift,hy,ev_toComp,sub_self]))
  exact ⟨w+z,by rw [map_add,hw,sub_add_cancel]⟩



/-- Last nonzero coordinate. -/
theorem block_upper {U : Matrix s s (Map X Y)} (hu : ∀ i j, i < j → U j i = 0)
    (hi : ∀ i, Injective (U i i)) (t) (y)
    (hy : ∀ u, t < u → proj u (block U y) = 0) :
    proj t (block U y) = U t t (proj t y) := by
  induction t using WellFoundedGT.induction with
  | _ t ih =>
    rw [proj_block]
    refine Finset.sum_eq_single t (fun u _ hut => ?_) (by simp)
    rcases lt_or_gt_of_ne hut with h|h
    · rw [hu u t h,Map.zero_apply]
    · have hz : proj u y = 0 := hi u (by
        rw [map_zero,← ih u h (fun v hv => hy v (h.trans hv)),hy u h])
      rw [hz,map_zero]


omit [Fintype s] in
theorem approx_row (m : ℕ) (y : (X.compAt a).arr s)
    (t x) (hx : proj t y = X.toComp a x)
    (hy : ∀ u, t < u → proj u y = 0) :
    ∃ z : X.arr s, proj t z = x ∧ (∀ u, t < u → proj u z = 0) ∧
      (X.toComp a).arr s z - y ∈ Set.range (((X.compAt a).arr s).shift (m • a)) := by
  have each (u : s) : ∃ z, (u=t → z=x) ∧ (t < u → z = 0) ∧
      X.π [m • a] z = X.ev a m (proj u y) := by
    rcases lt_trichotomy u t with h | rfl | h
    · simpa [h.ne,h.not_gt] using X.surjective_π _ (X.ev a m (proj u y))
    · exact ⟨x,by simp,by simp,by simp [hx]⟩
    · exact ⟨0,by simp [h.ne'],by simp,by simp [hy u h]⟩
  choose z zt z0 hz using each
  exact ⟨piMk _ z,zt t rfl,z0,(((X.isSlot_ev a m).arr s).ker_singleton _).mp
    (pi_ext fun u => by simp [hz])⟩


/-- Diagonal requirements for a completed triangular description. -/
structure Upper (a : Cut T) (δ : s → T) (d : T)
    (U : Matrix s s (Map X X)) : Prop where
  tri : ∀ i j, i < j → U j i = 0
  diag : ∀ i, ∃ q : Cut T, δ i + q.val = d ∧ (∃ n : ℕ, q ≤ n • a) ∧
    (U i i).HasDuration q

variable {δ : s → T} {d : T}

omit [Fintype s] in
theorem Upper.inj {U : Matrix s s (Map X X)} (hu : Upper a δ d U)
    (hi : Injective (X.shift a)) (t) : Injective (U t t) := by
  obtain ⟨q,-,⟨n,h⟩,hd⟩ := hu.diag t
  intro x y hxy
  apply injective_shift_mono h (injective_shift_nsmul hi n)
  rw [← sub_eq_zero,← map_sub, ← hd.kernel,map_sub,hxy,sub_self]

theorem Upper.rows {U : Matrix s s (Map (X.compAt a) (X.compAt a))}
    (hu : Upper a δ d U) (hi : Injective (X.shift a))
    (hr : ∀ x, x ∈ Set.range η ↔ (X.toComp a).arr s x ∈ Set.range (block U))
    {m : ℕ}
    (hc : Set.range (((X.compAt a).arr s).shift (m • a)) ⊆ Set.range (block U)) :
    Rows δ d η := by
  intro t
  obtain ⟨q,hδ,⟨n,hq⟩,hd⟩ := hu.diag t
  refine ⟨q,hδ,injective_shift_mono hq (injective_shift_nsmul hi n), fun x => ?_⟩
  constructor
  · rintro ⟨y,rfl,h⟩
    obtain ⟨z,hz⟩ := (hr _).mp ⟨y,rfl⟩
    apply reflects_range_shift hq
    rw [← hd.image, ← Map.proj_arr, ← hz,
      block_upper hu.tri (hu.inj (injective_shift_compAt hi)) t z (by
        intro u htu; rw [hz,Map.proj_arr,h u htu,map_zero])]
    exact ⟨_,rfl⟩
  · intro hx
    obtain ⟨w,hw⟩ : X.toComp a x ∈ Set.range (U t t) := by
      rw [hd.image]; exact Map.map_range_shift _ hx
    obtain ⟨z,zx,z0,hz⟩ := approx_row m (block U (single _ t w)) t x
      (by simp [hw]) (fun u htu => by simp [hu.tri t u htu])
    obtain ⟨v,hv⟩ := hc hz
    obtain ⟨y,rfl⟩ := (hr z).mpr ⟨v+single _ t w,by rw [map_add,hv,sub_add_cancel]⟩
    exact ⟨y,zx,z0⟩


omit [LinearOrder s] in
theorem Desk.range_cleared_link {k : ℕ} (D : Desk X a P) {A : Matrix s s P.L}
    (h : P.Clears A k) :
    Set.range (D.cleared h) = Set.range (action D.act h.integral) := by
  apply Set.ext; intro x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := Map.surjective_arr (D.bijective_link k).2 s y
    rw [← (D.respects_link k).cleared, D.link_cleared h h.map_integral]
    exact ⟨_,rfl⟩
  · rintro ⟨z,rfl⟩
    rw [← D.link_cleared h h.map_integral, (D.respects_link k).cleared]
    exact ⟨_,rfl⟩

variable [DecidableEq s]

omit [LinearOrder s] in
theorem Desk.range_cleared_base {k : ℕ} (D : Desk X a P) {A : Matrix s s P.L}
    (h : P.Clears A k) {R : Type*} [Ring R] {ρ : R →+* Map X X} {φ : P.A →+* R}
    (hρ : ρ.comp φ = D.act) (b : (Matrix s s R)ˣ) :
    Set.range (D.cleared h) = Set.range (action ρ (h.integral.map φ * b.val)) := by
  rw [D.range_cleared_link,action_mul,action_map,hρ]
  apply Set.ext; intro x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := (bijective_action ρ b).2 y
    exact ⟨z,rfl⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,rfl⟩


variable [Finite I]
variable {i : I} {u : Win N X} {B : Grid I N.P s} {k : I → ℕ}

/-- Flag criterion for a unary splice at a test. -/
theorem IsPatch.rows (p : IsPatch u B k η) (hi : B.Unary i) (hk : ∀ j, j ≠ i → k j = 0)
    {R : Type*} [Ring R]
    {ρ : R →+* Map (X.compAt (N.c i)) (X.compAt (N.c i))} {φ : N.P.A →+* R}
    (hρ : ρ.comp φ = (u.desk i).act) (b : (Matrix s s R)ˣ)
    (hu : Upper (N.c i) δ d ((((p.clears i).integral.map φ) * b.val).map ρ)) :
    Rows δ d η := by
  have he : Set.range ((u.desk i).cleared (p.clears i)) =
      Set.range (block ((((p.clears i).integral.map φ) * b.val).map ρ)) :=
    (u.desk i).range_cleared_base (p.clears i) hρ b
  obtain ⟨m,hm⟩ := N.P.clear_matrix ((B i)⁻¹).val
  apply hu.rows (m := k i+m) (u.box.one i)
  · intro x
    rw [← he,p.range_unary hi hk]
    rfl
  · rw [← he]
    rintro _ ⟨x,rfl⟩
    exact ⟨_, (u.desk i).cleared_inv _ hm x⟩

end Space
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
