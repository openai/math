module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Switch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.CapExtension

/-! Thermal bound by cold via powering a local scalar lift. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Flat H H.Row _root_.Filter Filter Topology
open scoped Classical


open scoped _root_.Matrix
open Long
namespace Cap

namespace Lift

variable {K L D : Type} [Field K] [Field L] {lam : ℝ}
variable {p : Base} {s : Finset Base}

theorem cut {b : Box Base} (G : TF Base L) (p) {c : b.I → Prop} [DecidablePred c]
    (h : b.fmt.Local p c) (y : b.I → L) :
    G (b.tensor (fun i => if c i then y i else 0)) ≤ G (b.tensor y) := by
  let e (i) : L := if c i then 1 else 0
  have he : b.fmt.Local p e := by
    intro i j g
    simp [e,h g]
  let m : Ker b b L := ⟨fun i j => (Ker.id b L).val i j * e j,
    (Ker.id b L).sep.mul he.sep.snd⟩
  have act : (fun i => if c i then y i else 0) = m.act y := by
    let := Fintype.ofFinite b.I
    funext i
    rw [Ker.act_apply,finsum_eq_sum_of_fintype]
    simp [m,e,Ker.id,Ker.delta_val]
  rw [act]
  refine G.act_le m ?_ _
  intro i j
  simp [m,Ker.id,Ker.delta_val,e]
  split_ifs <;> simp

variable {P : Price Base lam} {G : TF Base L} {τ : K →+* L} {σ : K →+* ℂ}
variable (hP : P.Inherits (G.pullCoeff τ) σ)
variable [Fintype D]
include hP

theorem scored_error (t : Ten Base K) (hon : t.On s)
    {d : t.I → D} (hd : t.fmt.Local p d) (z : D → ℂ) (w : D → L)
    (h : ∀ k, fee lam ‖z k‖ = G.logVal (w k))
    {x : t.I → ℂ} {y : t.I → L}
    (ex : ∀ i, x i = z (d i) * σ (t.val i))
    (ey : ∀ i, y i = w (d i) * τ (t.val i)) :
    P (t.tensor x) ≤ G (t.tensor y) + fee lam (t.mapCoeff σ).frob +
      ↑(P.slope s * Real.log (Fintype.card D)) := by
  let u k := t.tensor (fun i => if d i = k then t.val i else 0)
  have e : x = ∑ k, z k • (fun i => σ (if d i = k then t.val i else 0)) := by
    funext i
    simp [ex,Finset.sum_apply,mul_ite,apply_ite σ]
  rw [e,← Finset.card_univ]
  apply P.sum_le hon
  intro k _
  rw [P.apply_tensor_smul,h]
  apply (add_le_add le_rfl (hP.le (u k))).trans
  rw [← add_assoc,TF.pullCoeff_apply,← G.apply_smul]
  apply add_le_add
  · convert cut G p (c:=fun i => d i = k) (fun _ _ e => by simp only [hd e]) y using 2
    apply congrArg (Box.tensor _)
    funext i
    simp [ey,u]
    split
    · rename_i hi
      simp [hi]
    · simp
  · apply fee_mono P.pos.le
    exact l2_mono (fun i => by simp [u]; split <;> simp)

omit hP

variable {n : ℕ}

def mon {E : Type} [CommMonoid E] (z : D → E) (d : D → Fin (n+1)) :=
  ∏ k, z k ^ (d k : ℕ)

theorem mon_hist {E : Type} [CommMonoid E] (z : D → E) (g : Fin n → D) :
    mon z (hist g) = ∏ i, z (g i) := by
  simpa [mon,hist,Nat.card_eq_fintype_card,Fintype.card_subtype] using
    Finset.prod_fiberwise' Finset.univ g z

theorem mon_match {z : D → ℂ} {w : D → L}
    (h : ∀ k, fee lam ‖z k‖ = G.logVal (w k)) (d : D → Fin (n+1)) :
    fee lam ‖mon z d‖ = G.logVal (mon w d) := by
  unfold mon
  generalize (Finset.univ : Finset D) = s
  induction s using Finset.induction with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.prod_insert hk,norm_mul,
      fee_mul _ (norm_nonneg _),ih,LogVal.map_mul]
    congr 1
    induction (d k : ℕ) with
    | zero => simp
    | succ n hn =>
      rw [pow_succ,pow_succ,norm_mul,fee_mul _ (norm_nonneg _), hn,h,LogVal.map_mul]

include hP in
theorem scored (t : Ten Base K)
    {d : t.I → D} (hd : t.fmt.Local p d) (z : D → ℂ) (w : D → L)
    (h : ∀ k, fee lam ‖z k‖ = G.logVal (w k))
    {x : t.I → ℂ} {y : t.I → L}
    (ex : ∀ i, x i = z (d i) * σ (t.val i))
    (ey : ∀ i, y i = w (d i) * τ (t.val i)) :
    P (t.tensor x) ≤ G (t.tensor y) + fee lam (t.mapCoeff σ).frob := by
  let C := P.slope t.support * Fintype.card D * Real.log 2
  apply le_of_binary_loss C
  intro k n hn
  have d' : (t^n).fmt.Local p (fun i => hist (fun j => d (i j))) :=
    fun _ _ e => congrArg _ (funext fun j => hd (e j))
  have b := scored_error hP (t^n) (Box.On.pow t.on_support _) d' (mon z) (mon w)
    (mon_match h) (x:=((t.tensor x)^n).val) (y:=((t.tensor y)^n).val)
    (by intro i; simp [ex,mon_hist,map_prod,Finset.prod_mul_distrib])
    (by intro i; simp [ey,mon_hist,map_prod,Finset.prod_mul_distrib])
  change P ((t.tensor x)^n) ≤ G ((t.tensor y)^n) + _ + _ at b
  have mc : (t^n).mapCoeff σ = (t.mapCoeff σ)^n := by
    apply congrArg (Box.tensor ((t^n).toBox))
    funext i
    simp [finprod_eq_prod_of_fintype]
  rw [P.pow,G.pow,mc,← P.push_const _ 0,Ten.push_pow,P.pow,P.push_const,← smul_add,
    Fintype.card_fun,Fintype.card_fin,hn,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
    Real.log_pow,Real.log_pow] at b
  exact b.trans_eq (by unfold C; congr 2; ring)

end Lift

namespace Lift

variable {K L D I A : Type} [Field K] [Field L] {lam : ℝ}
variable {p : Base} {P : Price Base lam} {G : TF Base L}
variable {τ : K →+* L} {σ : K →+* ℂ}
variable (hP : P.Inherits (G.pullCoeff τ) σ)
include hP

theorem plot [Fintype I] [Fintype D] [Nonempty D]
    (R : Rack I) (t : I → K)
    (d : I → D) (hd : ∀ i j, R.same p i j → d i = d j)
    (z : D → ℂ) (w : D → L) (h : ∀ k, fee lam ‖z k‖ = G.logVal (w k))
    {x : I → ℂ} {y : I → L}
    (ex : ∀ i, x i = z (d i) * σ (t i))
    (ey : ∀ i, y i = w (d i) * τ (t i)) :
    P (R.plot x) ≤ G (R.plot y) + fee (lam/2) (∑ i, ‖σ (t i)‖ ^ 2) := by
  obtain ⟨v,hv,e,-⟩ := Rack.local_score p d Classical.ofNonempty hd
  have frob : ((R.plot t).mapCoeff σ).frob ^ 2 = ∑ i, ‖σ (t i)‖ ^ 2 := by
    let := Fintype.ofFinite R.box.I
    change l2 (fun a => σ (R.pack t a)) ^ 2 = _
    rw [l2_sq]
    symm
    exact Fintype.sum_of_injective R.code R.code.injective _ _
      (fun a ha => by simp [R.pack_of_not t ha]) (fun i => by simp)
  rw [← frob,fee_half_sq _ (Ten.frob_nonneg _)]
  refine scored hP (R.plot t) hv z w h (x:=R.pack x) (y:=R.pack y) ?_ ?_ <;>
    intro a <;> rw [Rack.plot_val]
  · by_cases ha : a ∈ Set.range R.code
    · obtain ⟨i,rfl⟩ := ha
      rw [Rack.pack_code,Rack.pack_code,e,ex]
    simp [R.pack_of_not x ha,R.pack_of_not t ha]
  · by_cases ha : a ∈ Set.range R.code
    · obtain ⟨i,rfl⟩ := ha
      rw [Rack.pack_code,Rack.pack_code,e,ey]
    simp [R.pack_of_not y ha,R.pack_of_not t ha]

open Fan
variable (F H : Fan) (A) [Fintype A] [DecidableEq A] [Nonempty A]

/-- Warm short ≤ cold normalized switch price up to λ/2 log(2). -/
theorem switch (s x a b : ℝ) (u v : L)
    (hu : G.logVal u = ↑(a + F.center lam (Nat.card A)))
    (hv : G.logVal v = ↑(b + H.center lam (Nat.card A))) :
    ↑(s * Real.log (Nat.card A) + F.short H A P x s a b) ≤
      G ((F.bundle H A lam).tensor
          (cat (u • (1 : Matrix A A L)) (v • 1)) (point s lam x)) +
        ↑(lam/2 * Real.log 2) := by
  rw [← WithBot.add_le_add_iff_right
    (WithBot.coe_ne_bot (a:=lam/2 * Real.log (Nat.card A))), ← WithBot.coe_add,
    short,add_right_comm,← add_mul, add_comm (_ * _), ← tariff,
    ← stamp _ _ _ _ (F.full_both ..)]
  rw [add_assoc,← WithBot.coe_add, ← mul_add]
  have hp : 0 < (Nat.card A : ℝ) := by exact_mod_cast Nat.card_pos
  rw [← Real.log_mul (by norm_num) hp.ne',← fee_of_pos _ (mul_pos (by norm_num) hp),
    Rack.tensor_eq_plot,Rack.tensor_eq_plot]
  let t (i : A × (A ⊕ A)) := (cat 1 1 : Matrix A (A ⊕ A) K) i.1 i.2
  have e : ∑ i, ‖σ (t i)‖ ^ 2 = 2 * (Nat.card A : ℝ) := by
    simp [t, Fintype.sum_prod_type, Matrix.one_apply, apply_ite σ, apply_ite norm,
      ite_pow,Nat.card_eq_fintype_card]
    ring
  rw [← e]
  apply plot hP _ t (p:=0) (fun i => i.2.isLeft) _
    (fun k => coin lam (cond k (a + F.center lam (Nat.card A)) (b + H.center lam (Nat.card A))))
    (fun k => cond k u v)
  · intro k
    rw [fee_coin P.pos]
    cases k
    exacts [hv.symm,hu.symm]
  · rintro ⟨i,j|j⟩ <;> simp [both,wand,t,Matrix.one_apply,apply_ite σ]
  · rintro ⟨i,j|j⟩ <;> simp [t,Matrix.one_apply,apply_ite τ]
  · rintro ⟨_,_|_⟩ ⟨_,_|_⟩ e <;> first | rfl | simp [bundle] at e

end Lift
end Cap
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
