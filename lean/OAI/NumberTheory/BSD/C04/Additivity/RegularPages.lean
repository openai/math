module
public import OAI.NumberTheory.BSD.C04.Additivity.Regular
public import OAI.NumberTheory.BSD.C04.Cells.Loss

/-!
# Regularized costs on pages

Image-kernel, splitting and Koszul-type inequalities for Lipschitz
minorants. A lower bound at a prime via local loss.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Pages

open ShaFiniteness ShaFiniteness.Stage.Obj HeckeWeil.Ent HeckeWeil.AR C04

variable {s : HeckeWeil.Ent.Scale} {ι : Type} {ν : ι → ℝ}
variable (P : Pages s ν) {A B D : Reg s} (n : ℕ)

def reg (X : P.G.Cut A) : ℝ := regCost P.cost n X

theorem basic (A : Reg s) : BasicCost (P.cost (A := A)) :=
  ⟨P.cost_nonneg, P.cost_bot A⟩

theorem reg_nonneg (X : P.G.Cut A) : 0 ≤ P.reg n X := (P.basic A).reg_nonneg n X

theorem reg_bot (A : Reg s) : P.reg n (⊥ : P.G.Cut A) = 0 := (P.basic A).reg_bot n

theorem reg_top (A : Reg s) : P.reg n (⊤ : P.G.Cut A) = 0 :=
  (P.basic A).reg_zero n (P.cost_top A)

theorem reg_submod (X Y : P.G.Cut A) :
    P.reg n (X ⊓ Y) + P.reg n (X ⊔ Y) ≤ P.reg n X + P.reg n Y :=
  (P.basic A).reg_submod P.cost_submod ..

theorem len_action (f : Value A B) (X : P.G.Cut B) (Y : P.G.Cut A) :
    len (X ⊓ (P.G.map f).comap Y) + len (Y ⊔ (P.G.map f).map X) = len X + len Y := by
  rw [add_comm, sup_comm, ← sub_eq_sub_iff_add_eq_add, ← gap_eq_sup, ← gap_eq, Hom.gap_map]

theorem reg_action (f : Value A B) (X : P.G.Cut B) (Y : P.G.Cut A) :
    P.reg n (X ⊓ (P.G.map f).comap Y) + P.reg n (Y ⊔ (P.G.map f).map X) ≤
    P.reg n X + P.reg n Y :=
  (P.basic B).exchange (P.basic A)
    (s := fun X Y => X ⊓ (P.G.map f).comap Y) (t := fun X Y => Y ⊔ (P.G.map f).map X)
    (fun _ _ h => inf_le_inf h.1 ((P.G.map f).comap_mono h.2))
    (fun _ _ h => sup_le_sup h.2 ((P.G.map f).map_mono h.1))
    (P.len_action f) (P.cost_action f) n X Y

theorem reg_ker_map_le (f : Value A B) (X : P.G.Cut B) :
    P.reg n (X ⊓ (P.G.map f).ker) + P.reg n ((P.G.map f).map X) ≤ P.reg n X := by
  simpa only [Hom.ker, bot_sup_eq, reg_bot, add_zero] using P.reg_action n f X ⊥

theorem reg_map_le (f : Value A B) (X : P.G.Cut B) :
    P.reg n ((P.G.map f).map X) ≤ P.reg n X :=
  (le_add_of_nonneg_left (P.reg_nonneg ..)).trans (P.reg_ker_map_le ..)

theorem reg_map_eq {f : Value A B} (hf : Function.Injective (P.G.map f))
    (X : P.G.Cut B) :
    P.reg n ((P.G.map f).map X) = P.reg n X := by
  have h := P.reg_action n f ⊤ ((P.G.map f).map X)
  rw [top_inf_eq, Hom.comap_map_of_injective hf, reg_top, zero_add] at h
  exact le_antisymm (P.reg_map_le ..) ((le_add_of_nonneg_right (P.reg_nonneg ..)).trans h)

theorem reg_prod_le (X : P.G.Cut A) (Y : P.G.Cut B) :
    P.reg n (P.G.prod X Y) ≤ P.reg n X + P.reg n Y :=
  (le_add_of_nonneg_left (P.reg_nonneg ..)).trans ((P.reg_submod ..).trans
    (add_le_add (P.reg_map_le ..) (P.reg_map_le ..)))

theorem reg_delta (f : Value A B) {X X' : P.G.Cut B} {Y Y' : P.G.Cut A}
    (h : X ≤ X') (e : (P.G.map f).map X = Y) (e' : (P.G.map f).map X' = Y')
    (l : len Y = len X) (l' : len Y' = len X') :
    P.reg n X - P.reg n Y ≤ P.reg n X' - P.reg n Y' := by
  have s : Y ⊔ (P.G.map f).map X' = Y' := by
    rw [← e, sup_eq_right.mpr ((P.G.map f).map_mono h), e']
  have t : X = X' ⊓ (P.G.map f).comap Y := by
    refine eq_of_len_eq (le_inf h (((P.G.map f).gc ..).mp e.le)) ?_
    have a := P.len_action f X' Y
    rw [s,l',l,add_comm] at a
    exact (add_left_cancel a).symm
  rw [le_sub_iff_add_le, sub_add_eq_add_sub, sub_le_iff_le_add, t, ← s]
  apply reg_action

theorem reg_split (f g : Value A B) (S : P.G.Cut B) (X Y : P.G.Cut A)
    (he : (P.G.map f).map S = X ⊔ Y) (hx : (P.G.map g).map S ≤ X)
    (hy : (P.G.map f - P.G.map g).map S ≤ Y) :
    P.reg n X + P.reg n Y + P.reg n (S ⊓ (P.G.map f).ker) ≤
      P.reg n S + P.reg n (X ⊓ Y) := by
  have e : S ⊓ (P.G.map g).comap (X ⊓ Y) = S ⊓ (P.G.map f).comap Y := by
    ext x
    simp only [Cut.mem_inf, Hom.mem_comap]
    refine and_congr_right (fun h => ?_)
    rw [and_iff_right (hx (Hom.mem_map.mpr ⟨x,h,rfl⟩))]
    have a := hy (Hom.mem_map.mpr ⟨x,h,rfl⟩)
    rw [Hom.sub_apply] at a
    exact ⟨fun m => by simpa only [sub_add_cancel] using Y.add_mem a m,
      fun m => by simpa only [sub_sub_cancel] using Y.sub_mem m a⟩
  have t : (X ⊓ Y) ⊔ (P.G.map g).map S = X := by
    apply eq_of_len_eq (sup_le inf_le_left hx)
    have a := P.len_action f S Y
    have b := P.len_action g S (X ⊓ Y)
    rw [he, sup_eq_right.mpr le_sup_right] at a
    rw [e] at b
    linarith only [a,b,len_val X Y]
  have h := P.reg_action n g S (X ⊓ Y)
  rw [e,t] at h
  have k := P.reg_ker_map_le n f (S ⊓ (P.G.map f).comap Y)
  have le : (P.G.map f).ker ≤ (P.G.map f).comap Y := (P.G.map f).comap_mono bot_le
  rw [inf_assoc, inf_of_le_right le, Hom.map_inf_comap, he,
      inf_of_le_right (show Y ≤ X ⊔ Y from le_sup_right)] at k
  rw [add_comm, add_comm (P.reg n X), ← add_assoc]
  exact (add_le_add k le_rfl).trans h

theorem reg_modular (g : Value A A) (X Y : P.G.Cut A)
    (hx : (P.G.map g).map (X ⊔ Y) ≤ X)
    (hy : ((P.G.ob A).id - P.G.map g).map (X ⊔ Y) ≤ Y) :
    P.reg n (X ⊓ Y) + P.reg n (X ⊔ Y) = P.reg n X + P.reg n Y := by
  refine le_antisymm (P.reg_submod ..) ?_
  rw [add_comm (P.reg n (X ⊓ Y))]
  rw [← P.G.map_id] at hy
  exact (le_add_of_nonneg_right (P.reg_nonneg ..)).trans
    (P.reg_split n _ _ _ _ _ (by simp [Book.map_id]) hx hy)

theorem reg_koszul
    {f₁ f₂ g₁ g₂ : Value A B} {u₁ u₂ : Value B D}
    (q₁ : Quasi f₁) (q₂ : Quasi f₂) (r₁ : Quasi g₁) (r₂ : Quasi g₂)
    (s₁ : Quasi u₁) (s₂ : Quasi u₂)
    (comm : (P.G.map f₁).comp (P.G.map u₂) = (P.G.map f₂).comp (P.G.map u₁))
    (dis : (P.G.map u₁).ker ⊓ (P.G.map u₂).ker = ⊥)
    (X Y : P.G.Cut A) (U : P.G.Cut B) (V : P.G.Cut D)
    (h₁ : (P.G.map u₁).map V = U) (h₂ : (P.G.map u₂).map V = U)
    (e₁ : (P.G.map f₁).map U = X ⊔ Y) (e₂ : (P.G.map f₂).map U = X ⊔ Y)
    (l₁ : len U = len (X ⊔ Y)) (l₂ : len V = len U)
    (x₁ : (P.G.map g₁).map U ≤ X) (x₂ : (P.G.map g₂).map U ≤ X)
    (y₁ : (P.G.map f₁ - P.G.map g₁).map U ≤ Y)
    (y₂ : (P.G.map f₂ - P.G.map g₂).map U ≤ Y) :
    P.reg n X + P.reg n Y + P.reg n V ≤ 2 * P.reg n U + P.reg n (X ⊓ Y) := by
  have he : (P.G.map (f₁.pair f₂)).map (P.G.prod U U) = X ⊔ Y := by
    rw [P.G.pair_map_prod q₁ q₂, e₁, e₂, sup_idem]
  have hx : (P.G.map (g₁.pair g₂)).map (P.G.prod U U) ≤ X := by
    rw [P.G.pair_map_prod r₁ r₂]
    exact sup_le x₁ x₂
  have hy : (P.G.map (f₁.pair f₂) - P.G.map (g₁.pair g₂)).map (P.G.prod U U) ≤ Y := by
    rw [← P.G.map_sub (q₁.pair q₂) (r₁.pair r₂)]
    change (P.G.map ((f₁ - g₁).pair (f₂ - g₂))).map _ ≤ _
    rw [P.G.pair_map_prod (q₁.sub r₁) (q₂.sub r₂), P.G.map_sub q₁ r₁, P.G.map_sub q₂ r₂]
    exact sup_le y₁ y₂
  let col := u₂.row (-u₁)
  have c₁ z : P.G.map (Value.inl B B) (P.G.map col z) = P.G.map u₂ z := by
    simp [col, P.G.map_row_apply s₂ s₁.neg]
  have c₂ z : P.G.map (Value.inr B B) (P.G.map col z) = - P.G.map u₁ z := by
    simp [col, P.G.map_row_apply s₂ s₁.neg]
  have inj : Function.Injective (P.G.map col) := by
    refine Hom.ker_eq_bot.mp (le_bot_iff.mp ?_)
    intro z hz
    rw [Hom.mem_ker] at hz
    rw [← dis, Cut.mem_inf, Hom.mem_ker, Hom.mem_ker, ← neg_eq_zero, ← c₂, ← c₁, hz]
    simp
  have eq : (P.G.map col).map V = P.G.prod U U ⊓ (P.G.map (f₁.pair f₂)).ker := by
    apply eq_of_len_eq
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := Hom.mem_map.mp hy
      rw [Cut.mem_inf, P.G.mem_prod, Hom.mem_ker, P.G.map_pair_apply q₁ q₂, c₁,c₂,
        map_neg, ← Hom.comp_apply, ← Hom.comp_apply, comm, add_neg_cancel]
      exact ⟨⟨h₂.le (Hom.mem_map.mpr ⟨z,hz,rfl⟩),
        U.neg_mem (h₁.le (Hom.mem_map.mpr ⟨z,hz,rfl⟩))⟩, rfl⟩
    · rw [Hom.len_map_of_injective inj, l₂]
      have a := congrArg len he
      rwa [Hom.len_map, gap_eq, Book.len_prod, ← l₁, sub_eq_iff_eq_add, add_right_inj] at a
  rw [← P.reg_map_eq n inj, eq, two_mul]
  exact (P.reg_split n _ _ _ _ _ he hx hy).trans (add_le_add (P.reg_prod_le ..) le_rfl)

theorem loss_sub_le (v d) (f : Value A B) (X X' : P.G.Cut B) (Y : P.G.Cut A) :
    P.loss v d f X Y - P.loss v d f X' Y ≤ max d 0 * dist X X' := by
  simp only [loss_eval, Hom.gap_map]
  rw [dist_eq_d1, d1, mul_add, sub_sub_sub_comm, ← mul_sub, sub_eq_add_neg, neg_sub]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (gap_triangle ..)) (le_max_right ..))
    ((sub_le_iff_le_add.mpr (gap_triangle _ (P.spec v d X) _)).trans (P.gap_spec_le ..))

theorem le_reg_prime {K : NF} (P : Pages s K.wt) (n : ℕ)
    (f : Value A B) (X : P.G.Cut B)
    (p : Nat.Primes) {d b : ℝ} (hd : d ≤ n)
    (h : ∀ v : K.Pl, v.1 = p → b ≤ P.loss v d f X ⊥) :
    b ≤ P.reg n X := by
  refine (P.basic B).le_reg fun X' c hc => ?_
  rw [← sub_le_iff_le_add, ← WithTop.coe_le_coe]
  refine le_trans (le_add_of_nonneg_left (P.cost_nonneg _))
    ((P.cost_map_loss_prime f X' p d _ ?_).trans hc)
  intro v hv
  rw [sub_le_comm]
  exact (sub_le_sub (h v hv) le_rfl).trans ((P.loss_sub_le ..).trans
    (mul_le_mul_of_nonneg_right (max_le hd (Nat.cast_nonneg _)) dist_nonneg))

end OAI.NumberTheory.BSD.C02.Pages
