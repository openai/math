module

public import OAI.Geometry.Langlands.EF.UniversalAPI
import OAI.Geometry.Langlands.EF.Universal.Routes
import OAI.Geometry.Langlands.EF.Universal.Pad
import OAI.Geometry.Langlands.EF.XorOps
import OAI.Geometry.Langlands.EF.Fan
import OAI.Geometry.Langlands.EF.DSLOps
import Mathlib.Data.ZMod.Basic

/-!
# Universal XOR tensor theorem

Route all wirings by permutation tests. For fixed trivalent factor
positions, regard the triples as variables; then any condition specifying
which input bit to see in each triple-position is equality along cycles of a
permutation. Route with a single Beneš shift list using trivalent gates on
control bits. All controls (including for factor coefficients) vary
throughout the lanes; the tensor is shift-invariant in inputs AND controls.
-/

noncomputable section

namespace OAI.Geometry.Langlands.EF.Universal

variable {L G : Type} [AddCommGroup L] [Finite L] [AddCommGroup G] [Finite G]

private def step (a : L × G) (x : L → (G → Bool) × (G → Bool)) (l : L) (g : G) : Bool :=
  bif (x l).2 g then (x l).1 g else (x (l + a.1)).1 (g + a.2)

private theorem step_cost (a : L × G) : XC (Nat.card G * 3) (step a) := by
  refine (XC.pi (n := fun _ => 3) fun g => ?_).mono ?_
  · unfold step
    refine (XC.ofTC TC.selectBit).comp (n := 0)
      (f := fun (x : L → (G → Bool) × (G → Bool)) l =>
        ((x l).2 g, (x l).1 g, (x (l + a.1)).1 (g + a.2))) ?_
    refine XC.pair (m := 0) (n := 0) (.rewire (.comp (.eval g) .snd)) ?_
    refine XC.pair (m := 0) (n := 0) (.rewire (.comp (.eval g) .fst)) ?_
    exact XC.comp (n := 0) (m := 0) (.rewire (.comp (.eval _) .fst)) (.shift _)
  · let := Fintype.ofFinite G
    simp [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]

private theorem router (s : List (L × G)) :
    ∃ (C : Type) (_ : Bits C) (F : (L → (G → Bool) × C) → L → G → Bool),
      width C = Nat.card G * s.length ∧ XC (Nat.card G * 3 * s.length) F ∧
      ∀ p, Routes s p → ∃ c : L → C, ∀ (x : L → G → Bool) l g,
        F (fun i => (x i, c i)) l g = (Function.uncurry x) (p (l,g)) := by
  classical
  induction s with
  | nil =>
    refine ⟨Unit, inferInstance, _, by simp, XC.fst, fun p hp => ?_⟩
    obtain rfl : p = id := hp
    exact ⟨fun _ => (), fun _ _ _ => rfl⟩
  | cons a s ih =>
    obtain ⟨C, iC, F, hC, hF, spec⟩ := ih
    let D := C × (G → Bool)
    let H (x : L → (G → Bool) × D) l := (F (fun i => ((x i).1,(x i).2.1)) l,(x l).2.2)
    have hH : XC (Nat.card G * 3 * s.length) H :=
      (hF.comp (.rewire (.pair .fst (.comp .fst .snd)))).pair (.rewire (.comp .snd .snd))
    refine ⟨D, inferInstance, _, by simp [D,hC,mul_add],
      ((step_cost a).comp hH).mono (by simp [mul_add,add_comm]), ?_⟩
    rintro _ ⟨p,q,rfl,hp,hq⟩
    obtain ⟨c,hc⟩ := spec q hq
    refine ⟨fun l => (c l, fun g => decide (p (l,g) = (l,g))), fun x l g => ?_⟩
    simp [step,H,hc]
    by_cases he : p (l,g) = (l,g)
    · simp [he]
    simp [he]
    rw [(hp _).resolve_left he]
    rfl

variable {A B : Type} [Bits A] [Bits B]

omit [AddCommGroup L] [AddCommGroup G] in
private theorem packing (h : width A + width B + 2 ≤ Nat.card G) :
    ∃ P : A × B → G → Bool, Rewire P ∧
      ∀ f : (L → A) → L → B, Rewire f → ∃ p : Equiv.Perm (L × G),
        ∀ x y, let z (k : L × G) := P (x k.1, y k.1) k.2
        (∀ k, z (p k) = z k) ↔ f x = y := by
  let R := Fin (Nat.card G - (width A + width B + 2))
  have c : Nat.card G = Nat.card ((pos A ⊕ pos B) ⊕ Bool ⊕ R) := by
    simp [R,Nat.card_sum, Nat.card_eq_fintype_card]
    unfold width at *
    omega
  obtain ⟨e⟩ := Finite.card_eq.mp c
  let P (x : A × B) (g : G) :=
    Sum.elim (bits x) (Sum.elim id (fun _ => false)) (e g)
  refine ⟨P, Rewire.pi fun g => ?_, fun f hf => ?_⟩
  · unfold P
    cases e g with
    | inl i => exact fun _ => Or.inl ⟨i,rfl⟩
    | inr _ => exact .const _
  · let label (k : L × G) (x : L → A) := P (x k.1, f x k.1) k.2
    obtain ⟨p,hp⟩ := exists_fiber_fan label
    refine ⟨p, ?_⟩
    intro x y z
    refine (hp z).trans ⟨fun inv => ?_, ?_⟩
    · funext l
      apply bits.injective
      ext i
      let k := (l, e.symm (.inl (.inr i)))
      have lk (x) : label k x = bits (f x l) i := by
        simp [k,label,P]; rfl
      have zk : z k = bits (y l) i := by simp [z,k,P]; rfl
      obtain ⟨j,lj,zj⟩ : ∃ j, label j = label k ∧ z j = label j x := by
        rcases hf ⟨l,i⟩ with ⟨⟨m,r⟩,hr⟩|⟨b,hb⟩
        · refine ⟨(m,e.symm (.inl (.inl r))), funext fun t => ?_, ?_⟩
          · rw [lk]
            simp [label,P]
            exact (congrFun hr t).symm
          · simp [label,P,z]
            rfl
        · refine ⟨(l,e.symm (.inr (.inl b))), funext fun t => ?_, ?_⟩
          · rw [lk]
            simp [label,P]
            exact (congrFun hb t).symm
          · simp [label,P,z]
      rw [← lk, ← zk, ← inv j k lj, zj, lj]
    · rintro rfl _ _ h'
      exact congrFun h' x

private theorem wiring (h : width A + width B + 2 ≤ Nat.card G)
    (s : List (L × G)) (hs : ∀ p : Equiv.Perm _, Routes s p) :
    ∃ (C : Type) (_ : Bits C) (W : (L → (A × B) × C) → ℤ),
      width C = Nat.card G * s.length ∧
      XV (Nat.card G + Nat.card G * 3 * s.length) W ∧
      ∀ f : (L → A) → L → B, Rewire f → ∃ c : L → C, ∀ x y,
        W (fun l => ((x l, y l), c l)) = iv (f x = y) := by
  obtain ⟨P,hP,spec⟩ := packing (L := L) h
  obtain ⟨C,iC,F,hC,hF,out⟩ := router s
  let U (v : L → (G → Bool) × C) := ∏ᶠ l, iv (F v l = (v l).1)
  have hU : XV (Nat.card G + Nat.card G * 3 * s.length) U :=
    ((XV.ofTV TV.eq).comp (hF.pair XC.fst)).mono (by simp)
  refine ⟨C,iC,_,hC,hU.rewire (.pair (hP.comp .fst) .snd),fun f hf => ?_⟩
  obtain ⟨p,hp⟩ := spec f hf
  obtain ⟨c,hc⟩ := out p (hs p)
  refine ⟨c, fun x y => ?_⟩
  simp only [U, ← iv_forall, funext_iff, hc]
  congr 1
  exact propext (Prod.forall.symm.trans ((hp x y).trans funext_iff))

private theorem tensor (V : Type) [Finite V] (hv : 2 * width B ≤ Nat.card V)
    (h : width (A × B) + width (V → Triple) + 2 ≤ Nat.card G)
    (s : List (L × G)) (hs : ∀ p : Equiv.Perm _, Routes s p) :
    ∃ (D : Type) (_ : Bits D) (U : (L → A × D) → ℤ),
      width D = Nat.card G * s.length + width (V → Table) ∧
      XV (Nat.card G + Nat.card G * 3 * s.length + Nat.card V * 5376 +
        width (V → Triple) + width B) U ∧
      ∀ T, TV (width B * Nat.card L) T → ∃ d : L → D, ∀ x : L → A,
        U (fun l => (x l, d l)) = T x := by
  obtain ⟨C,iC,W,hC,hW,spec⟩ := wiring h s hs
  let D := C × (V → Table)
  let X := ((A × D) × B) × (V → Triple)
  have hw : Rewire (fun x : X => (((x.1.1.1,x.1.2),x.2),x.1.1.2.1)) :=
    .pair (.pair (.comp (.pair (.comp .fst .fst) .snd) .fst) .snd)
      (.comp .fst (.comp .snd (.comp .fst .fst)))
  have hp : Rewire (fun x : X => (x.2,x.1.1.2.2)) :=
    .pair .snd (.comp .snd (.comp .snd (.comp .fst .fst)))
  refine ⟨D,inferInstance,_,by simp [D,hC],
    ((hW.rewire hw).mul ((XV.ofTV panel_tv).rewire hp)).trace.trace, fun T ht => ?_⟩
  obtain ⟨f,d,hf,hd⟩ := normal ht hv
  obtain ⟨c,hc⟩ := spec f hf
  refine ⟨fun l => (c l,d l), fun x => ?_⟩
  rw [hd]
  apply finsum_congr
  intro y
  simp only [hc (fun l => (x l,y l))]
  rw [finsum_eq_single _ (f (fun l => (x l,y l)))]
  · simp
  · intro _ hne
    simp [Ne.symm hne]

end OAI.Geometry.Langlands.EF.Universal

namespace OAI.Geometry.Langlands.EF

open Universal

public theorem universalTheorem : UniversalTheorem := by
  intro L _ _ A D _ _ m n hL hc hn hw ht
  let B := Fin n → Bool
  let V := Fin (2*n)
  have hb : width B = n := by simp [B]
  have hv : Nat.card V = 2*n := Nat.card_fin _
  let k := Nat.log 2 n + 5
  let G := Fin k → ZMod 2
  have hg : Nat.card G = 2^k := by
    simp [G]
  have hg₁ : 16*n ≤ Nat.card G := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rw [pow_succ] at this
    rw [hg, pow_add]
    omega
  have hg₂ : Nat.card G ≤ 32*n := by
    have := Nat.pow_log_le_self 2 hn.ne'
    rw [hg, pow_add]
    omega
  have two : ∀ x : ZMod 2, x+x=0 := by decide
  have sq (x : L × G) : x+x=0 := Prod.ext (hL _) (funext fun _ => two _)
  obtain ⟨s,len,hs⟩ := exists_routes sq (m+k) (by rw [Nat.card_prod,hc,hg,← pow_add])
  have tr : width Triple = 3 := by simp [Triple]
  have ta : width Table = 16 := by simp [Table,Triple]
  have big : width (A × B) + width (V → Triple) + 2 ≤ Nat.card G := by
    rw [width_prod,hb,width_fun,tr]
    omega
  obtain ⟨C,iC,U,w,hU,spec⟩ := tensor V (by rw [hb,hv]) big s hs
  let q := m + Nat.clog 2 n + 1
  have vol : universalVolume m n = 1000000 * (n*q) := mul_assoc ..
  have nq : n ≤ n*q := Nat.le_mul_of_pos_right _ (by omega)
  have cost : Nat.card G * s.length ≤ 320 * (n*q) := calc
    _ ≤ 32*n * (10*q) := Nat.mul_le_mul hg₂ (by have := Nat.log_le_clog 2 n; omega)
    _ = _ := mul_mul_mul_comm 32 n 10 q
  have wide : width C ≤ width D := by
    rw [w,width_fun,ta]
    omega
  obtain ⟨f,g,-,hg,left⟩ := rewire_embed wide
  refine ⟨_,(hU.rewire (.pair .fst (hg.comp .snd))).mono ?_, fun T hT => ?_⟩
  · rw [width_fun,tr,mul_right_comm _ 3]
    omega
  · obtain ⟨d,hd⟩ := spec T (by rwa [hb,hc])
    refine ⟨fun l => f (d l), fun x => ?_⟩
    simp only [left _, hd]

end OAI.Geometry.Langlands.EF
