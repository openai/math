module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Amp
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
public import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Interchange

/-!
# Amplification, lengths, rectangle approximation

An amplified approximation has the same relative tolerance and rectangle count.
For this we assume `FlatRects`, available e.g. by `ProductLength.flatRects`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.MRP.Pack
open OAI.NumberTheory.HeckeWeil.AR Sheet Sheet.Arr Sheet.Ob Sheet.Cut

universe u v
variable {C : Sheet} {I J : Type u} {K L : Type v}

@[simp, wt] theorem l_reindex (P : Pack C I J) (s : K → I) (t : L → J) (k : K) :
    (P.reindex s t).l k = P.l (s k) := rfl

@[simp, wt] theorem r_reindex (P : Pack C I J) (s : K → I) (t : L → J) (l : L) :
    (P.reindex s t).r l = P.r (t l) := rfl

theorem Live.reindex [C.Length] {P : Pack C I J} (h : P.Live) (s : K → I) (t : L → J) :
    (P.reindex s t).Live :=
  ⟨fun _ => h.l _, fun _ => h.r _⟩

variable [C.Tensor]
variable (P Q R : Pack C I J) (i : I) (j : J)

attribute [wt] l_mul r_mul l_one r_one
@[wt] theorem obj_eq : P.obj i j = P.l i * P.r j := rfl
@[wt] theorem full_eq : P.full i j = (P.obj i j).full := rfl

@[simp] theorem obj_one : (1 : Pack C I J).obj i j = 1 := by simp [obj]

@[simp, wt] theorem l_bit : (bit : Pack C I J).l i = 1 ⊞ 1 := rfl
@[simp, wt] theorem r_bit : (bit : Pack C I J).r j = 1 := rfl

@[simp] theorem obj_bit : (bit : Pack C I J).obj i j = 1 ⊞ 1 := by simp [obj]

section
variable [C.Rectangle] [C.Length] [C.ProductLength]

@[simp] theorem rk_obj_mul :
    ((P * Q).obj i j).rk = (P.obj i j).rk * (Q.obj i j).rk := by
  simp only [obj, l_mul, r_mul, rk_mul]
  exact mul_mul_mul_comm ..

theorem rk_obj_bit : ((bit : Pack C I J).obj i j).rk = 2 := by
  rw [obj_bit, rk_plus, rk_one, one_add_one_eq_two]

variable {P Q}

theorem Live.obj (h : P.Live) (i : I) (j : J) : 0 < (P.obj i j).rk := by
  rw [obj_eq, rk_mul]
  exact mul_pos (h.l i) (h.r j)

theorem Live.mul (h : P.Live) (k : Q.Live) : (P*Q).Live where
  l i := by rw [l_mul, rk_mul]; exact mul_pos (h.l i) (k.l i)
  r j := by rw [r_mul, rk_mul]; exact mul_pos (h.r j) (k.r j)

@[simp] theorem live_one : (1 : Pack C I J).Live where
  l _ := by rw [l_one, rk_one]; exact one_pos
  r _ := by rw [r_one, rk_one]; exact one_pos

@[simp] theorem live_bit : (bit : Pack C I J).Live where
  l _ := by rw [l_bit, rk_plus, rk_one]; exact add_pos one_pos one_pos
  r _ := by rw [r_bit, rk_one]; exact one_pos

end

theorem link_on : P.link Q i j :ₒ P.obj i j * Q.obj i j ⟶ (P*Q).obj i j :=
  interchange_on ..

theorem unlink_on : P.unlink Q i j :ₒ (P*Q).obj i j ⟶ P.obj i j * Q.obj i j :=
  interchange_on ..

@[simp, wt] theorem src_link : (P.link Q i j).src = P.obj i j * Q.obj i j :=
  (link_on ..).src
@[simp, wt] theorem tgt_link : (P.link Q i j).tgt = (P*Q).obj i j :=
  (link_on ..).tgt
@[simp, wt] theorem src_unlink : (P.unlink Q i j).src = (P*Q).obj i j :=
  (unlink_on ..).src
@[simp, wt] theorem tgt_unlink : (P.unlink Q i j).tgt = P.obj i j * Q.obj i j :=
  (unlink_on ..).tgt

@[simp, wt] theorem iso_link : (P.link Q i j).Iso := iso_interchange ..
@[simp, wt] theorem iso_unlink : (P.unlink Q i j).Iso := iso_interchange ..

@[simp] theorem link_unlink :
    P.link Q i j ⊚ P.unlink Q i j = ((P*Q).obj i j).id :=
  interchange_interchange ..

@[simp] theorem unlink_link :
    P.unlink Q i j ⊚ P.link Q i j = (P.obj i j * Q.obj i j).id :=
  interchange_interchange ..

@[simp] theorem inv_link : (P.link Q i j).inv = P.unlink Q i j := inv_interchange ..
@[simp] theorem inv_unlink : (P.unlink Q i j).inv = P.link Q i j := inv_interchange ..

@[simp] theorem link_one : P.link 1 i j = (P.obj i j).id := by simp [link, obj]

@[simp] theorem unlink_one : P.unlink 1 i j = (P.obj i j).id := by simp [unlink, obj]

theorem link_assoc :
    (P*Q).link R i j ⊚ P.link Q i j * (R.obj i j).id =
      P.link (Q*R) i j ⊚ (P.obj i j).id * Q.link R i j :=
  interchange_three_rows ..

theorem link_swap :
    Q.link P i j ⊚ (P.obj i j).swap (Q.obj i j) =
      (P.l i).swap (Q.l i) * (P.r j).swap (Q.r j) ⊚ P.link Q i j :=
  interchange_swap_rows ..

theorem link_nat (R S : Pack C I J) (i : I) (j : J) {f g h k : C.Arr}
    (hf : f :ₒ P.l i ⟶ R.l i) (hg : g :ₒ P.r j ⟶ R.r j)
    (hh : h :ₒ Q.l i ⟶ S.l i) (hk : k :ₒ Q.r j ⟶ S.r j) :
    R.link S i j ⊚ f*g*(h*k) = f*h*(g*k) ⊚ P.link Q i j :=
  interchange_nat_on hf hg hh hk

variable [C.Rectangle]

@[wt] theorem amp_le_full_apply (U : I → J → C.Cut) (i : I) (j : J) :
    P.amp Q U i j ≤ ((P*Q).obj i j).full := by
  unfold amp
  wt

theorem amp_le_full (U : I → J → C.Cut) : P.amp Q U ≤ (P*Q).full :=
  fun _ _ => amp_le_full_apply ..

variable {U V : I → J → C.Cut}

theorem amp_mono (h : U ≤ V) : P.amp Q U ≤ P.amp Q V :=
  fun i j => Arr.map_mono _ (mul_le_mul' (h i j) le_rfl)

theorem amp_one (h : U ≤ P.full) : P.amp 1 U = U := by
  funext i j
  rw [amp, link_one, obj_one, full_one, mul_one, map_id]
  exact inf_of_le_left (h i j)

@[simp] theorem amp_bot : P.amp Q ⊥ = ⊥ := by
  funext i j
  change (P.link Q i j).map (⊥ * _) = ⊥
  rw [bot_mul_cut, map_bot]

@[simp] theorem amp_full : P.amp Q P.full = (P*Q).full := by
  funext i j
  rw [amp, full_eq, ← full_mul, map_full (src_link ..), (iso_link ..).epi.im, tgt_link]
  rfl

theorem amp_amp (h : U ≤ P.full) :
    (P*Q).amp R (P.amp Q U) = P.amp (Q*R) U := by
  funext i j
  have h' : U i j ≤ (P.obj i j).full := h i j
  have hm : U i j * (Q.obj i j).full ≤ (P.link Q i j).src.full := by
    rw [src_link]; exact mul_le_full h' le_rfl
  rwₒ [amp, amp, amp, ← map_mul_id (Y := R.obj i j), ← map_comp,
    link_assoc, map_comp, mul_assoc, ← full_mul, map_id_mul,
    map_full (src_link ..), (iso_link ..).epi.im, tgt_link]

theorem amp_inf [C.FlatRects] (h : U ≤ P.full) (k : V ≤ P.full) :
    P.amp Q (U ⊓ V) = P.amp Q U ⊓ P.amp Q V := by
  funext i j
  have h' : U i j ≤ (P.obj i j).full := h i j
  change (P.link Q i j).map ((U i j ⊓ V i j) * _) = _
  rw [inf_mul_cut h' (k i j) le_rfl, (iso_link ..).mono.map_inf]
  rfl

variable {X : I → C.Cut} {Y : J → C.Cut}

theorem cross_le_full (hx : ∀ i, X i ≤ (P.l i).full) (hy : ∀ j, Y j ≤ (P.r j).full) :
    P.cross X Y ≤ P.full := by
  intro i j
  exact sup_le (mul_le_full (hx i) le_rfl) (mul_le_full le_rfl (hy j))

theorem amp_cross (hx : ∀ i, X i ≤ (P.l i).full) (hy : ∀ j, Y j ≤ (P.r j).full) :
    P.amp Q (P.cross X Y) =
      (P*Q).cross (fun i => X i * (Q.l i).full) (fun j => Y j * (Q.r j).full) := by
  funext i j
  unfold amp cross Ob.cross link obj
  rw [l_mul, r_mul, full_mul, full_mul, full_mul, sup_mul_cut, map_sup]
  rwₒ [map_interchange, map_interchange]

theorem len_amp [C.Length] [C.ProductLength] (h : U ≤ P.full) (i : I) (j : J) :
    len (P.amp Q U i j) = len (U i j) * (Q.obj i j).rk := by
  have h' : U i j ≤ (P.obj i j).full := h i j
  have hm : U i j * (Q.obj i j).full ≤ (P.link Q i j).src.full := by
    rw [src_link]; exact mul_le_full h' le_rfl
  rwₒ [amp, (iso_link ..).mono.len_map, Cut.len_mul h' le_rfl, len_full]

variable {P} {m n : ℕ}

theorem Simple.mono (h : P.Simple m U) (hm : m ≤ n) : P.Simple n U := by
  induction h generalizing n with
  | full => exact .full _
  | step _ hx hy ih =>
    cases n with
    | zero => omega
    | succ => exact .step (ih (Nat.le_of_succ_le_succ hm)) hx hy

theorem Simple.inf (h : P.Simple m U) (k : P.Simple n V) : P.Simple (m+n) (U ⊓ V) := by
  induction k with
  | full =>
    rw [inf_of_le_left h.le_full]
    exact h.mono (Nat.le_add_right ..)
  | step _ hx hy ih =>
    rw [← inf_assoc]
    exact .step ih hx hy

theorem Simple.cross (hx : ∀ i, X i ≤ (P.l i).full) (hy : ∀ j, Y j ≤ (P.r j).full) :
    P.Simple 1 (P.cross X Y) := by
  have h := Simple.step (.full 0) hx hy
  rwa [inf_of_le_right (P.cross_le_full hx hy)] at h

theorem Simple.left (hx : ∀ i, X i ≤ (P.l i).full) :
    P.Simple 1 (fun i j => X i * (P.r j).full) := by
  have h : P.Simple 1 (P.cross X (fun _ => ⊥)) := .cross hx (fun _ => bot_le)
  unfold Pack.cross Ob.cross at h
  simpa using h

theorem Simple.right (hy : ∀ j, Y j ≤ (P.r j).full) :
    P.Simple 1 (fun i j => (P.l i).full * Y j) := by
  have h : P.Simple 1 (P.cross (fun _ => ⊥) Y) := .cross (fun _ => bot_le) hy
  unfold Pack.cross Ob.cross at h
  simpa using h

theorem Simple.bot : P.Simple 1 ⊥ := by
  have h := Simple.left (P := P) (X := fun _ => ⊥) (fun _ => bot_le)
  simp only [bot_mul_cut] at h
  exact h

theorem Simple.rect [C.PureRects] (hx : ∀ i, X i ≤ (P.l i).full) (hy : ∀ j, Y j ≤ (P.r j).full) :
    P.Simple 2 (fun i j => X i * Y j) := by
  have e : (fun i j => X i * (P.r j).full) ⊓ (fun i j => (P.l i).full * Y j) =
      (fun i j => X i * Y j) := by
    funext i j
    exact exchange (hx i) (hy j)
  rw [← e]
  exact (Simple.left hx).inf (.right hy)

theorem Simple.reindex (h : P.Simple m U) (s : K → I) (t : L → J) :
    (P.reindex s t).Simple m (fun k l => U (s k) (t l)) := by
  induction h with
  | full m => exact .full m
  | @step _ _ _ X Y hx hy ih =>
    exact Simple.step (X := X ∘ s) (Y := Y ∘ t) ih (fun _ => hx _) (fun _ => hy _)

theorem Simple.amp [C.FlatRects] (h : P.Simple m U) (Q : Pack C I J) :
    (P*Q).Simple m (P.amp Q U) := by
  induction h with
  | full => rw [amp_full]; exact .full _
  | step h hx hy ih =>
    rw [amp_inf P Q h.le_full (P.cross_le_full hx hy), amp_cross P Q hx hy]
    exact .step ih (fun i => mul_le_full (hx i) le_rfl) (fun j => mul_le_full (hy j) le_rfl)

variable [C.Length] {δ ε : ℝ}

theorem Simple.approx (h : P.Simple m U) (hδ : 0 ≤ δ) : P.Approx m δ U :=
  ⟨_, h, le_rfl, fun _ _ => le_add_of_nonneg_right (mul_nonneg hδ (rk_nonneg _))⟩

theorem Approx.mono (h : P.Approx m δ U) (hm : m ≤ n) (hδ : δ ≤ ε) :
    P.Approx n ε U := by
  obtain ⟨_, h, k, e⟩ := h
  exact ⟨_, h.mono hm, k, fun i j => (e i j).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hδ (rk_nonneg _)))⟩

theorem Approx.reindex (h : P.Approx m δ U) (s : K → I) (t : L → J) :
    (P.reindex s t).Approx m δ (fun k l => U (s k) (t l)) := by
  obtain ⟨_, h, k, e⟩ := h
  exact ⟨_, h.reindex s t, fun _ _ => k .., fun _ _ => e ..⟩

theorem Approx.amp [C.ProductLength] [C.FlatRects] (h : P.Approx m δ U) (Q : Pack C I J) :
    (P*Q).Approx m δ (P.amp Q U) := by
  obtain ⟨_, h, k, e⟩ := h
  refine ⟨_, h.amp Q, amp_mono P Q k, fun i j => ?_⟩
  rw [len_amp P Q h.le_full, len_amp P Q (k.trans h.le_full), rk_obj_mul,
    ← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (e i j) (rk_nonneg _)

theorem Approx.inf (h : P.Approx m δ U) (k : P.Approx n ε V) :
    P.Approx (m+n) (δ+ε) (U ⊓ V) := by
  obtain ⟨A, hA, hU, h⟩ := h
  obtain ⟨B, hB, hV, k⟩ := k
  refine ⟨_, hA.inf hB, inf_le_inf hU hV, fun i j => ?_⟩
  change len (A i j ⊓ B i j) ≤ len (U i j ⊓ V i j) + _
  linarith only [len_mono (sup_le_sup (hU i j) (hV i j)), h i j, k i j,
    len_val (A i j) (B i j), len_val (U i j) (V i j)]

end OAI.NumberTheory.BSD.RADCOM.MRP.Pack
