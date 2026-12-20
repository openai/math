module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Studio

/-!
# Cut action of wires

Images/preimages preserve the expected finite operations, and are metric
contractions. See also Cat Builder `SeedBasic`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet

open OAI.NumberTheory.HeckeWeil.AR

variable {S : Studio} (P : Carpet S) {A B C : S.Obj}

lemma rk_nonneg (A) : 0 ≤ P.rk A := len_nonneg _
lemma len_le_rk (x : P.Cut A) : len x ≤ P.rk A := len_le_total _

@[simp] lemma rk_zero : P.rk S.zero = 0 := by
  rw [rk, ← P.map_id ⊤, S.id_zero, P.map_zero, len_bot_eq]

lemma reg_sup {x y : P.Cut A} (hx : P.Reg x) (hy : P.Reg y) : P.Reg (x ⊔ y) :=
  (P.full A).sup hx hy

lemma reg_inf {x y : P.Cut A} (hx : P.Reg x) (hy : P.Reg y) : P.Reg (x ⊓ y) :=
  (P.full A).inf hx hy

@[simp] lemma reg_top (A) : P.Reg (⊤ : P.Cut A) := (P.full A).top
@[simp] lemma reg_bot (A) : P.Reg (⊥ : P.Cut A) := (P.full A).bot
@[simp] lemma deg_bot (A) : P.deg (⊥ : P.Cut A) = 0 := (P.full A).deg_bot

lemma supermod {x y : P.Cut A} (hx : P.Reg x) (hy : P.Reg y) :
    P.deg x + P.deg y ≤ P.deg (x ⊓ y) + P.deg (x ⊔ y) :=
  (P.full A).supermod hx hy

section Wire
variable (f : S.Hom A B)

lemma gap_map (x y) : gap (P.map f x) y = gap x (P.comap f y) :=
  (P.rank_nullity f x y).symm

lemma map_comap_le (x) : P.map f (P.comap f x) ≤ x := (P.galois f).l_u_le _
lemma le_comap_map (x) : x ≤ P.comap f (P.map f x) := (P.galois f).le_u_l _

@[simp] lemma comap_id (x : P.Cut A) : P.comap (S.id A) x = x :=
  eq_of_forall_le_iff fun _ => by rw [← P.gc, P.map_id]

lemma comap_comp (g : S.Hom B C) (f : S.Hom A B) (x) :
    P.comap (S.comp g f) x = P.comap f (P.comap g x) :=
  eq_of_forall_le_iff fun _ => by rw [← P.gc, P.map_comp, P.gc, P.gc]

lemma comap_inf (x y) : P.comap f (x ⊓ y) = P.comap f x ⊓ P.comap f y :=
  (P.galois f).u_inf

lemma gap_map_le (x y) : gap (P.map f x) (P.map f y) ≤ gap x y := by
  rw [gap_map]
  exact gap_anti_right x (P.le_comap_map ..)

lemma gap_comap_le (x y) : gap (P.comap f x) (P.comap f y) ≤ gap x y := by
  rw [← gap_map]
  exact gap_mono_left (P.map_comap_le ..) y

lemma dist_map_le (x y) : dist (P.map f x) (P.map f y) ≤ dist x y := by
  rw [dist_eq_d1, dist_eq_d1]
  exact add_le_add (P.gap_map_le ..) (P.gap_map_le ..)

lemma dist_comap_le (x y) : dist (P.comap f x) (P.comap f y) ≤ dist x y := by
  rw [dist_eq_d1, dist_eq_d1]
  exact add_le_add (P.gap_comap_le ..) (P.gap_comap_le ..)

lemma lipschitz_map : LipschitzWith 1 (P.map f) :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using P.dist_map_le f x y

lemma lipschitz_comap : LipschitzWith 1 (P.comap f) :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using P.dist_comap_le f x y

lemma len_map (x) :
    len (P.map f x) = len x - len (x ⊓ P.comap f ⊥) := by
  simpa only [inf_bot_eq, len_bot_eq, sub_zero] using (P.rank_nullity f x ⊥).symm

lemma len_map_le (x) : len (P.map f x) ≤ len x := by
  rw [len_map]
  exact sub_le_self _ (len_nonneg _)

lemma map_inf_comap (x y) :
    P.map f (x ⊓ P.comap f y) = P.map f x ⊓ y := by
  refine eq_of_len_eq (le_inf (P.monotone_map f inf_le_left)
    ((P.gc ..).mpr inf_le_right)) ?_
  have h := P.rank_nullity f x y
  rw [P.len_map] at h ⊢
  rw [inf_assoc, inf_of_le_right (P.monotone_comap f bot_le)]
  linarith only [h]

lemma comap_sup_map (y x) :
    P.comap f (y ⊔ P.map f x) = P.comap f y ⊔ x := by
  symm
  refine eq_of_len (sup_le (P.monotone_comap f le_sup_left) ((P.gc ..).mp le_sup_right)) ?_
  have h := P.gap_comap_le f (y ⊔ P.map f x) y
  rw [gap_sup', gap_map, gap_eq_sup x, sup_comm x,
      gap_of_ge (P.monotone_comap f le_sup_left)] at h
  exact sub_le_sub_iff_right _ |>.mp h

lemma map_comap (y) : P.map f (P.comap f y) = P.map f ⊤ ⊓ y := by
  simpa using P.map_inf_comap f ⊤ y

lemma comap_map (x) : P.comap f (P.map f x) = P.comap f ⊥ ⊔ x := by
  simpa using P.comap_sup_map f ⊥ x

variable {f} {g : S.Hom B A}

lemma map_cancel (h : S.comp g f = S.id A) (x) : P.map g (P.map f x) = x := by
  rw [← P.map_comp, h, P.map_id]
lemma comap_cancel (h : S.comp g f = S.id A) (x) : P.comap f (P.comap g x) = x := by
  rw [← P.comap_comp, h, P.comap_id]

lemma len_map_cancel (h : S.comp g f = S.id A) (x) : len (P.map f x) = len x :=
  le_antisymm (P.len_map_le ..) (by nth_rw 1 [← P.map_cancel h x]; exact P.len_map_le ..)

lemma map_reflect (h : S.comp g f = S.id A) (x y) :
    P.map f x ≤ P.map f y ↔ x ≤ y :=
  ⟨fun he => by simpa only [P.map_cancel h] using P.monotone_map g he,
    fun he => P.monotone_map f he⟩

lemma comap_map_cancel (h : S.comp g f = S.id A) (x) :
    P.comap f (P.map f x) = x :=
  eq_of_forall_le_iff fun _ => by rw [← P.gc, P.map_reflect h]

lemma map_inf_cancel (h : S.comp g f = S.id A) (x y) :
    P.map f (x ⊓ y) = P.map f x ⊓ P.map f y := by
  rw [← P.map_inf_comap, P.comap_map_cancel h]

lemma len_map_iso (h : S.IsIso f) (x) : len (P.map f x) = len x :=
  P.len_map_cancel h.inv_comp x

lemma map_inf (h : S.IsIso f) (x y) :
    P.map f (x ⊓ y) = P.map f x ⊓ P.map f y := P.map_inf_cancel h.inv_comp x y

@[simp] lemma map_inv_map (h : S.IsIso f) (x) : P.map h.inv (P.map f x) = x :=
  P.map_cancel h.inv_comp x

@[simp] lemma map_map_inv (h : S.IsIso f) (x) : P.map f (P.map h.inv x) = x :=
  P.map_cancel h.comp_inv x

def mapEquiv (h : S.IsIso f) : P.Cut A ≃o P.Cut B where
  toFun := P.map f
  invFun := P.map h.inv
  left_inv := P.map_inv_map h
  right_inv := P.map_map_inv h
  map_rel_iff' := P.map_reflect h.inv_comp _ _

lemma map_top (h : S.IsIso f) : P.map f ⊤ = ⊤ :=
  (P.mapEquiv h).map_top

lemma rk_iso (h : S.IsIso f) : P.rk A = P.rk B := by
  rw [rk, rk, ← P.len_map_iso h, P.map_top h]

lemma comap_iso (h : S.IsIso f) (x) : P.comap f x = P.map h.inv x := by
  rw [← P.comap_map_cancel h.inv_comp (P.map h.inv x), P.map_map_inv]

lemma dist_map_iso (h : S.IsIso f) (x y) :
    dist (P.map f x) (P.map f y) = dist x y :=
  le_antisymm (P.dist_map_le ..) (by simpa using P.dist_map_le h.inv (P.map f x) (P.map f y))

end Wire


section Transport
variable (e : A = B)

@[simp] lemma map_transport_map_transport (e' : B = C) (x) :
    P.map (S.transport e') (P.map (S.transport e) x) =
      P.map (S.transport (e.trans e')) x := by
  rw [← P.map_comp, S.comp_transport_transport]

@[simp] lemma len_map_transport (x) : len (P.map (S.transport e) x) = len x :=
  P.len_map_iso (S.transport_iso e) x

@[simp] lemma reg_map_transport (x) : P.Reg (P.map (S.transport e) x) ↔ P.Reg x := by
  subst e
  simp

@[simp] lemma deg_map_transport (x) : P.deg (P.map (S.transport e) x) = P.deg x := by
  subst e
  simp

@[simp] lemma map_transport_top : P.map (S.transport e) ⊤ = ⊤ :=
  P.map_top (S.transport_iso e)

lemma map_transport_inf (x y) :
    P.map (S.transport e) (x ⊓ y) =
      P.map (S.transport e) x ⊓ P.map (S.transport e) y :=
  P.map_inf (S.transport_iso e) x y

@[simp] lemma comap_transport (x) :
    P.comap (S.transport e) x = P.map (S.transport e.symm) x := by
  subst e
  simp

end Transport


namespace Move

variable {P} {f : S.Hom A B} {k : ℝ}

lemma deg (h : P.Move f 0) {x : P.Cut A} (hx : P.Reg x) :
    P.deg (P.map f x) = P.deg x := by
  have h := h.lip hx (P.reg_bot A)
  simpa [sub_eq_zero] using h

lemma of_deg (reg : ∀ x, P.Reg (P.map f x) ↔ P.Reg x)
    (deg : ∀ x, P.Reg x → P.deg (P.map f x) = P.deg x) : P.Move f 0 where
  reg := reg
  lip hx hy := by simp only [deg _ hx, deg _ hy, sub_self, abs_zero, zero_mul, le_refl]

lemma cong (h : P.Move f k) {D} {g : S.Hom C D} (e : A = C) (e' : B = D)
    (comm : S.comp (S.transport e') f = S.comp g (S.transport e)) :
    P.Move g k := by
  subst e e'
  simp only [Studio.transport_refl, S.id_comp, S.comp_id] at comm
  exact comm ▸ h

end Move

namespace Glide
variable {P} {f : S.Hom A B} {k : ℝ}

lemma whisker (h : P.Glide f k) (H) : P.Glide (S.whisker H f) k where
  iso := h.iso.whisker H
  nonneg := h.nonneg
  move_whisker K := (h.move_whisker _).cong _ _ (S.whisker_assoc K H f)

lemma move (h : P.Glide f k) : P.Move f k :=
  (h.move_whisker 1).cong _ _ (S.whisker_one f)

end Glide

lemma Split.cong {P : Carpet S} {i : S.Hom A C} {j : S.Hom B C}
    (h : P.Split i j) {A' B' C'} {i' : S.Hom A' C'} {j' : S.Hom B' C'}
    (e₁ : A = A') (e₂ : B = B') (e : C = C')
    (comm₁ : S.comp (S.transport e) i = S.comp i' (S.transport e₁))
    (comm₂ : S.comp (S.transport e) j = S.comp j' (S.transport e₂)) :
    P.Split i' j' := by
  subst e₁ e₂ e
  simp only [Studio.transport_refl, S.id_comp, S.comp_id] at comm₁ comm₂
  subst i' j'
  exact h

namespace Sym
variable {P}

lemma split (h : P.Sym) (A B) :
    P.Split (S.inl A B) (S.inr A B) :=
  (h.split_ctx 1 A B).cong _ _ _ (S.whisker_one _) (S.whisker_one _)

lemma glide_braid (h : P.Sym) (A B) :
    P.Glide (S.braid A B) 0 :=
  ⟨S.braid_iso _ _, le_rfl, fun H => h.braid_ctx H A B⟩

end Sym

end OAI.NumberTheory.BSD.RADCOM.Carpet
