module
public import OAI.NumberTheory.BSD.RADCOM.MRP.RightCost
public import OAI.NumberTheory.BSD.RADCOM.MRP.Correction

/-!
# Cheap simultaneous matching

For cuts U,V on all pairs with len(U)=codim(V), we can match U
modulo V at full rank, after amplification. If the communication
bound is sufficiently small, we can do this at arbitrarily small
shear cost (`Fee.match_cuts`). The threshold is uniform.

First, perform the triangular boosting step of Gain simultaneously
on all pairs, using a tensor swap implemented as product of left
and right local. Thus we get close enough at low cost. Then, amplify
for catalysis to correct by small relative rank on each pair.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.MRP
open Sheet Sheet.Arr Sheet.Ob OAI.NumberTheory.HeckeWeil.AR Pack

universe u
variable {C : Sheet} [C.Tensor] {I : Type u}
variable {P : Pack C I} {U V : I → I → C.Cut}

namespace Pack

/-- Amplify on right by a constant family. Then no reordering needed. -/
def rightAmp (W : C.Ob) : Pack C I := ⟨fun _ => 1, fun _ => W⟩

theorem live_rightAmp [C.Rectangle] [C.Length] [C.ProductLength] {W : C.Ob}
    (hw : 0 < W.rk) : (rightAmp (I := I) W).Live :=
  ⟨(live_one (J := I)).l, fun _ => hw⟩

variable (P) (W : C.Ob)

theorem obj_rightAmp (i j : I) :
    (rightAmp W).obj i j = W := by simp [obj, rightAmp]

theorem obj_mul_rightAmp (i j : I) :
    (P*rightAmp W).obj i j = P.obj i j * W := by simp [obj, rightAmp, mul_assoc]

theorem link_rightAmp (i j : I) :
    P.link (rightAmp W) i j = (P.obj i j * W).id := by simp [link, obj, rightAmp, mul_assoc]

theorem unlink_rightAmp (i j : I) :
    P.unlink (rightAmp W) i j = (P.obj i j * W).id := by simp [unlink, obj, rightAmp, mul_assoc]

theorem amp_rightAmp [C.Rectangle] (hu : U ≤ P.full) (i j : I) :
    P.amp (rightAmp W) U i j = U i j * W.full := by
  rw [amp, obj_rightAmp, link_rightAmp, map_id]
  exact inf_of_le_left (Cut.mul_le_full (hu i j) le_rfl)

end Pack

namespace Table
variable (P)

/-- Left swap and right swap implement pair-object swap,
up to the canonical identification `link`. -/
def swapL : L (P*P) := fun i => ⟨(P.l i).swap (P.l i), by wt⟩
def swapR : R (P*P) := fun j => ⟨(P.r j).swap (P.r j), by wt⟩

theorem swapL_sq : swapL P * swapL P = 1 := by
  funext i
  exact Hom.ext (swap_swap ..)

theorem swapR_sq : swapR P * swapR P = 1 := by
  funext i
  exact Hom.ext (swap_swap ..)

def flip : Table (P*P) :=
  left (P*P) (swapL P) * right (P*P) (swapR P)

theorem flip_link (i j : I) :
    (flip P).arr i j ⊚ P.link P i j =
      P.link P i j ⊚ (P.obj i j).swap (P.obj i j) := by
  rw [link_swap, flip, arr_local]; rfl

variable {P}

theorem rise_rightAmp (W : C.Ob) (f : Table P) (i j : I) :
    (rise (rightAmp W) f).arr i j = f.arr i j * W.id := by
  rwₒ [arr_rise, grow, link_rightAmp, obj_rightAmp, unlink_rightAmp, comp_id, id_comp]

/-- Simultaneous boost. -/
def pump (f : Table P) : Table (P*P*bit) :=
  block (rise P f) (flip P) 0 (rise P f)

private def compare (P : Pack C I) (i j : I) : C.Arr :=
  (P.obj i j * P.obj i j).twice.diag ((P*P).fork i j)
    (P.link P i j) (P.link P i j)

private theorem compare_on (P : Pack C I) (i j : I) :
    compare P i j :ₒ P.obj i j * P.obj i j * (1 ⊞ 1) ⟶ (P*P*bit).obj i j := by
  unfold compare; wt

private theorem compare_iso (P : Pack C I) (i j : I) : (compare P i j).Iso := by
  unfold compare
  apply Fork.iso_diag <;> wt

private theorem compare_map [C.Rectangle] (hu : U ≤ P.full) (i j : I) :
    (compare P i j).map (U i j * (P.obj i j).full * (1 ⊞ 1 : C.Ob).full) =
      (P*P).amp bit (P.amp P U) i j := by
  have := hu i j
  rwₒ [compare, ← twice_box (X := P.obj i j * P.obj i j), Fork.map_diag_box, amp_bit]
  rfl

private theorem pump_compare (f : Table P) (i j : I) :
    f.pump.arr i j ⊚ compare P i j =
      compare P i j ⊚ boost (P.obj i j) (f.arr i j) := by
  rwₒ [compare, pump, arr_block, boost, Fork.mat_diag, Fork.diag_mat,
    flip_link, arr_zero, zero_comp, comp_zero, src_link, tgt_link, arr_rise, grow_link, twice_left]

variable [C.Length]

def Close (f : Table P) (U V : I → I → C.Cut) (δ : ℝ) : Prop :=
  ∀ i j, (f.arr i j).Adequate (P.obj i j) (U i j) (V i j) δ

def Hit (f : Table P) (U V : I → I → C.Cut) : Prop :=
  ∀ i j, (f.arr i j).gain (U i j) (V i j) = len (U i j)

variable [C.Rectangle] [C.ProductLength]

theorem Close.pump [C.PureRects] {f : Table P} {n : ℕ}
    (h : f.Close U V (boostRate n)) (hu : U ≤ P.full) (hv : V ≤ P.full) :
    f.pump.Close ((P*P).amp bit (P.amp P U)) ((P*P).amp bit (P.amp P V))
      (boostRate (n+1)) := by
  intro i j
  have k := (h i j).step (f.on i j) (hu i j) (hv i j)
  rw [← compare_map hu, ← compare_map hv]
  have := hu i j
  have := hv i j
  exact k.transport (boost_on ..) (by wt) (by wt) (compare_on ..) (compare_iso ..) (pump_compare ..)

theorem Close.correct [C.Catalytic] [C.Ab] [C.Ranked] [C.FlatRects] [Finite I]
    {f : Table P} {δ : ℝ} (h : f.Close U V δ)
    (hu : U ≤ P.full) (hv : V ≤ P.full)
    (bal : ∀ i j, len (U i j) = (P.obj i j).rk - len (V i j)) :
    ∃ Q : Pack C I, Q.Live ∧ ∃ g : Table (P*Q), g.SmallRank δ ∧
      (rise Q f + g).Hit (P.amp Q U) (P.amp Q V) := by
  obtain ⟨W, hw, k⟩ := Catalytic.correct
    (fun p : I × I => P.obj p.1 p.2) (fun p => U p.1 p.2)
    (fun p => V p.1 p.2) (fun p => f.arr p.1 p.2)
    (fun _ => hu ..) (fun _ => hv ..) (fun _ => bal ..)
    (fun _ => f.on ..) (fun _ => h ..)
  choose g ht hr hk using k
  refine ⟨rightAmp W, live_rightAmp hw, mk (fun i j => g (i,j)) ?_, ?_, ?_⟩
  · intro i j
    rw [obj_mul_rightAmp]
    exact ht (i,j)
  · intro i j
    rw [obj_mul_rightAmp]
    exact hr (i,j)
  · intro i j
    rw [arr_add, rise_rightAmp, amp_rightAmp _ _ hu, amp_rightAmp _ _ hv]
    exact hk (i,j)

end Table

open Table
namespace Fee

variable [C.Length] [C.Rectangle] [C.ProductLength] [C.Ranked] [Halves C]
variable [Fintype I] {b : ℝ} (F : Fee C I b)

theorem s_flip (P : Pack C I) : F.s (Table.flip P) ≤ 2*b := by
  have h : (Table.left (P*P) (swapL P)).Auto :=
    auto_of_sq (by rw [← map_mul, swapL_sq, map_one])
  rw [Table.flip, F.s_left_mul h (isLeft_left _)]
  exact F.s_right_invol (swapR_sq P)

theorem s_pump (hp : P.Live) (f : Table P) : F.s f.pump ≤ F.s f + 4*b := by
  have e : f.pump = rise bit (rise P f) + block 0 (Table.flip P) 0 0 := by
    simp [pump, rise_bit]
  rw [e]
  apply (F.s_add ..).trans
  rw [F.s_rise live_bit, F.s_rise hp]
  gcongr
  linarith only [F.s_entry (Table.flip P), F.s_flip P]

variable [C.PureRects]

theorem pump_many (hp : P.Live) (hu : U ≤ P.full) (hv : V ≤ P.full)
    (n : ℕ) :
    ∃ Q : Pack C I, Q.Live ∧
      ∃ f : Table (P*Q), f.Close (P.amp Q U) (P.amp Q V) (boostRate n) ∧
        F.s f ≤ 4*n*b := by
  induction n with
  | zero =>
    exact ⟨1, live_one, 0, fun _ _ => adequate_start .., by simp⟩
  | succ n ih =>
    obtain ⟨Q, hq, f, hf, hs⟩ := ih
    refine ⟨Q*(P*Q)*bit, (hq.mul (hp.mul hq)).mul live_bit, ?_⟩
    rw [← amp_amp _ _ _ hu, ← amp_amp _ _ _ hv, ← mul_assoc P _ bit,
        ← amp_amp _ _ _ hu, ← amp_amp _ _ _ hv, ← mul_assoc P Q]
    refine ⟨f.pump, hf.pump (amp_le_full _ _ _) (amp_le_full _ _ _), ?_⟩
    rw [Nat.cast_succ]
    linarith only [hs, F.s_pump (hp.mul hq) f]

variable [C.Ab] [C.Catalytic] [Nonempty I]

theorem match_n (hp : P.Live) (hu : U ≤ P.full) (hv : V ≤ P.full)
    (bal : ∀ i j, len (U i j) = (P.obj i j).rk - len (V i j)) (n : ℕ) :
    ∃ Q : Pack C I, Q.Live ∧
      ∃ f : Table (P*Q), f.Hit (P.amp Q U) (P.amp Q V) ∧
        F.s f ≤ 4*n*b + Real.sqrt (boostRate n) := by
  obtain ⟨Q, hq, f, hf, hs⟩ := F.pump_many hp hu hv n
  obtain ⟨R, hr, g, hg, hk⟩ := hf.correct (amp_le_full _ _ _) (amp_le_full _ _ _) (fun i j => by
    rw [len_amp _ _ hu, len_amp _ _ hv, rk_obj_mul, bal, sub_mul])
  refine ⟨Q*R, hq.mul hr, ?_⟩
  rw [← amp_amp _ _ _ hu, ← amp_amp _ _ _ hv, ← mul_assoc]
  refine ⟨_, hk, (F.s_add _ _).trans (add_le_add ?_ (F.s_le_sqrt g ?_ hg))⟩
  · rw [F.s_rise hr]
    exact hs
  · unfold boostRate; positivity

end Fee

/-- Turning estimates c(n)*b + sqrt(v(n)) into thresholds for b. -/
structure Scale where
  v : ℕ → ℝ
  c : ℕ → ℝ
  small {ε : ℝ} : 0 < ε → ∃ n, v n ≤ ε
  nonneg (n : ℕ) : 0 ≤ c n

namespace Scale
variable (s : Scale) {ε b : ℝ}

def stage (ε : ℝ) : ℕ :=
  if h : 0 < ε then (s.small (ε := (ε/2)^2) (by positivity)).choose else 0

def cap (ε : ℝ) : ℝ :=
  (ε/2) / (s.c (s.stage ε) + 1)

theorem cap_pos (h : 0 < ε) : 0 < s.cap ε :=
  div_pos (half_pos h) (add_pos_of_nonneg_of_pos (s.nonneg _) one_pos)

theorem bound (h : 0 < ε) (hb : b ≤ s.cap ε) :
    ∃ n, s.c n * b + Real.sqrt (s.v n) ≤ ε := by
  let n := s.stage ε
  refine ⟨n, ?_⟩
  have h₁ : s.c n * b ≤ ε/2 :=
    calc
      _ ≤ s.c n * s.cap ε := mul_le_mul_of_nonneg_left hb (s.nonneg _)
      _ ≤ (s.c n + 1) * s.cap ε :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (s.cap_pos h).le
      _ = ε/2 := mul_div_cancel₀ _ (add_pos_of_nonneg_of_pos (s.nonneg n) one_pos).ne'
  have h₂ : Real.sqrt (s.v n) ≤ ε/2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨(half_pos h).le, ?_⟩
    unfold n stage
    rw [dite_eq_left h]
    exact (s.small (by positivity)).choose_spec
  exact (add_le_add h₁ h₂).trans (add_halves ε).le

end Scale

def matchScale : Scale where
  v := boostRate
  c n := 4*n
  small := boostRate_small
  nonneg _ := by positivity

variable [C.Length] [C.Rectangle] [C.ProductLength] [C.Ranked] [Halves C]
variable [C.PureRects] [C.Ab] [C.Catalytic]
variable [Fintype I] [Nonempty I]

theorem Fee.match_cuts {b : ℝ} (F : Fee C I b)
    {ε : ℝ} (hε : 0 < ε) (hb : b ≤ matchScale.cap ε)
    (hp : P.Live) (hu : U ≤ P.full) (hv : V ≤ P.full)
    (bal : ∀ i j, len (U i j) = (P.obj i j).rk - len (V i j)) :
    ∃ Q : Pack C I, Q.Live ∧
      ∃ f : Table (P*Q), f.Hit (P.amp Q U) (P.amp Q V) ∧ F.s f ≤ ε := by
  obtain ⟨n, hn⟩ := matchScale.bound hε hb
  obtain ⟨Q, hq, f, hf, hs⟩ := F.match_n hp hu hv bal n
  exact ⟨Q, hq, f, hf, hs.trans hn⟩

end OAI.NumberTheory.BSD.RADCOM.MRP
