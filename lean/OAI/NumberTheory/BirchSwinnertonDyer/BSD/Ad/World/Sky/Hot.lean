module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Translate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.CapsDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Cross
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Temperature
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Defect

/-!
F.5 in a single finite sky, abstracting out a digit block as
a coordinate factor. Translation costs warm up this block,
and hence lower bound the distance to a step where the block
is still cold.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky

open Info CAT

variable {S : World} {X G Y : Type} [Finite X] [Finite G] [Finite Y] [Nonempty X] [Nonempty Y]
variable {x : S.Sky X}



theorem h_digit_le [AddCommGroup G] (e : X ≃ Y × G) (x : S.Sky X) (y : S.Sky G) :
    let j := fun a => (e a).2
    x.h j ≤ -(y.len) + √(bits G) * x.disp j y := by
  intro j
  let f (a : X × G) := a.2 - j a.1
  have eq : (x ⊗ₛ y).h (fun a => (f a,a.2)) = x.h j - y.len := by
    rw [(x ⊗ₛ y).h_congr (g:=Prod.map j id) ?_, h_prod, h_id, sub_eq_add_neg]
    intro a b
    rw [Prod.mk.injEq, Prod.ext_iff]
    exact and_congr_left fun (h : a.2 = b.2) => by simp [f,h]
  let z : X × G ≃ (G × G) × Y :=
    { toFun := fun a => ((f a,a.2),(e a.1).1)
      invFun := fun a => (e.symm (a.2,a.1.2-a.1.1),a.1.2)
      left_inv := fun a => by simp [f,j]
      right_inv := fun a => by simp [f,j] }
  have h := (x ⊗ₛ y).h_disjoint f Prod.snd (fun a => (e a.1).1) z.bijective
  rw [eq,h_snd] at h
  have d : (x ⊗ₛ y).h f + y.len ≤ _ := x.defect_le_disp j y
  linarith


theorem dist_of_hot [Nonempty G] {U V : Type}
    (e : X ≃ Y × G) (s : Y → U) (f : Y → V) {c : ℝ} (hc : 0 ≤ c)
    (h : ((S.lamp (fun a => f (e a).1)).flow x 1).h (fun a => (e a).2)
      ≤ -bits G + √(bits G)*c) :
    √(bits G) ≤ dist x (S.read (fun a => s (e a).1) 0 1) + c := by
  have hb := bits_nonneg G
  rcases hb.eq_or_lt with hb|hp
  · rw [← hb, Real.sqrt_zero]
    positivity
  let D := S.lamp fun a => f (e a).1
  let y := S.read (fun a => s (e a).1) 0 1
  have z : (e ◂ₛ D.flow y 1).h Prod.snd = 0 := by
    rw [perm_flow_pre y (fun a => f a.1) e,
      S.perm_read_pre (fun a => s a.1) e zero_le_one, S.read_left _ _ _ zero_le_one,
      flow_left, h_snd, len_beacon]
    simp
  have a := (abs_le.mp (abs_h_sub (e ◂ₛ D.flow y 1) (e ◂ₛ D.flow x 1) Prod.snd)).2
  rw [z, h_perm, shannon_proj_snd, dist_perm, dist_comm] at a
  replace a := a.trans (mul_le_mul_of_nonneg_left (D.short ..) (Real.sqrt_nonneg _))
  change (D.flow x 1).h _ ≤ _ at h
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos_of_pos hp)
  rw [← sq, Real.sq_sqrt hb]
  linear_combination h + a


variable {I : Type} [Fintype I] {L : I → Type} [∀ i, Finite (L i)] [∀ i, AddCommGroup (L i)]

private theorem disp_pi_aux (x : S.Sky X) (j : X → ∀ i, L i) :
    x.disp j (S.beacon _ 1) ≤ 2 * ∑ i, x.disp (fun a => j a i) (S.beacon _ 1) := by
  classical
  let m i := AddMonoidHom.single L i
  have aux (s : Finset I) :
      x.disp (fun a => ∑ i ∈ s, m i (j a i)) (S.beacon _ 1) ≤
        2 * ∑ i ∈ s, x.disp (fun a => j a i) (S.beacon _ 1) := by
    induction s using Finset.induction with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, mul_add]
      refine (x.disp_add ..).trans (add_le_add ?_ ih)
      have h : (S.beacon _ 1).Push (m i) (S.beacon _ 1) :=
        (caps_beacon le_rfl le_rfl).upper _
      simpa [h.disp] using x.disp_comp (S.beacon _ 1) (S.beacon _ 1)
        (fun a => j a i) (m i)
  simpa [m, Finset.univ_sum_single] using aux Finset.univ


variable {U V : Type}

@[expose] def Rings [AddCommGroup G] (x : S.Sky X) (f : X → V) (j : X → G) (c : ℝ) : Prop :=
  ∀ t, 1 ≤ t → ((S.lamp f).flow x t).disp j (S.beacon G 1) ≤ c

theorem Rings.nonneg [AddCommGroup G] {f : X → V} {j : X → G} {c : ℝ}
    (h : x.Rings f j c) : 0 ≤ c :=
  (disp_nonneg ..).trans (h 1 le_rfl)

theorem Rings.weaken [AddCommGroup G] {f : X → V} {j : X → G} {c c' : ℝ}
    (h : x.Rings f j c) (le : c ≤ c') : x.Rings f j c' :=
  fun t ht => (h t ht).trans le

theorem Rings.h_flow [AddCommGroup G] (e : X ≃ Y × G) {f : X → V} {c : ℝ}
    (h : x.Rings f (fun a => (e a).2) c) {t : ℝ} (ht : 1 ≤ t) :
    ((S.lamp f).flow x t).h (fun a => (e a).2) ≤ -bits G + √(bits G)*c := by
  refine (h_digit_le e _ (S.beacon G 1)).trans ?_
  rw [len_beacon, one_mul]
  gcongr; exact h t ht


theorem Rings.dist [AddCommGroup G] (e : X ≃ Y × G) (s : Y → U) (f : Y → V) {c : ℝ}
    (h : x.Rings (fun a => f (e a).1) (fun a => (e a).2) c) :
    √(bits G) ≤ dist x (S.read (fun a => s (e a).1) 0 1) + c :=
  dist_of_hot e s f h.nonneg (h.h_flow e le_rfl)

theorem Rings.pi {f : X → V} {j : X → ∀ i, L i} (c : I → ℝ)
    (h : ∀ i, x.Rings f (fun a => j a i) (c i)) :
    x.Rings f j (2 * ∑ i, c i) :=
  fun t ht => (disp_pi_aux _ j).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => h i t ht)) (by norm_num))

theorem rings_triv [AddCommGroup G] [Subsingleton G] {f : X → V} {j : X → G} :
    x.Rings f j 0 := by
  rw [show j = fun _ => 0 from funext fun _ => Subsingleton.elim ..]
  intro t _
  simp


variable {N : ℕ} [NeZero N] {j : X → ZMod N} {f : X → V} {z : ℂ}
  {q r : X → ℂ} {B : ℝ}

private theorem test_after_flow (hx : x.Lower 0)
    (eq : ∀ a, q a = z * ((j a).val / (N:ℂ)) + r a)
    (hr : Determines f r) (hb : 1 ≤ B) (hm : ∀ a, ‖r a‖ ≤ B) {t : ℝ} (ht : 1 ≤ t) :
    ((S.lamp f).flow x t).test (fun a => z * ((j a).val / (N:ℂ))) ≤ x.test q + 9*B := by
  rw [show (fun a => z * ((j a).val / (N:ℂ))) = q + -r from funext fun a => by simp [eq]]
  refine (test_add_le ..).trans (add_le_add (x.test_flow f q (zero_le_one.trans ht)) ?_)
  rw [test_neg]
  exact hx.test_flow hr hb hm ht

theorem Lower.rings_basic (hx : x.Lower 0) (hz : (N:ℝ) ≤ S.k * ‖z‖)
    (eq : ∀ a, q a = z * ((j a).val / (N:ℂ)) + r a)
    (hr : Determines f r) (hb : 1 ≤ B) (hm : ∀ a, ‖r a‖ ≤ B) :
    x.Rings f j (8 * (x.test q + 9*B)) := by
  intro t ht
  refine ((hx.flow_lamp f (zero_le_one.trans ht)).disp_le_toll j).trans ?_
  exact (toll_basic _ _ hz).trans
    (mul_le_mul_of_nonneg_left (test_after_flow hx eq hr hb hm ht) (by norm_num))


@[expose] def HasSpecial (S : World) : Prop :=
  ∀ (X P : Type) [Finite X] [Nonempty X] [Finite P] [Nonempty P],
    ∀ x : S.Sky X, x.Lower 0 → (x.fog _ 1).Smooth (special X P)

theorem Lower.rings_amp (hx : x.Lower 0) (hs : HasSpecial S)
    {b d D : ℕ} (hb : 0 < b) (hN : N ≤ b^D) (hd : N * (b:ℝ) * (d+1) ≤ S.k)
    (hz : (2^d : ℝ)⁻¹ ≤ ‖z‖)
    (eq : ∀ a, q a = z * ((j a).val / (N:ℂ)) + r a)
    (hr : Determines f r) (hB : 1 ≤ B) (hm : ∀ a, ‖r a‖ ≤ B) :
    x.Rings f j (D * (x.test q + 9*B + 24)) := by
  intro t ht
  have h := hx.flow_lamp f (zero_le_one.trans ht)
  refine (h.disp_le_toll j).trans
    ((toll_amp_of_smooth _ _ (hs _ _ _ h) hb hN hd hz).trans ?_)
  gcongr; exact test_after_flow hx eq hr hB hm ht

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky
