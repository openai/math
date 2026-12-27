module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.CrossingImpl.Route

/-! Single-leg crossing gadget. Apply a shifted rank decomposition
to the alphabet at one point of a placed tensor, adding a wire between
two marked points. Obtains two summands and a family of upper bounds
under arbitrary placements. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
open BSD.H

variable {P Q K L M : Type}

namespace CrossingImpl

open Set Filter Topology
open scoped Classical

variable [Field K]

section

variable (t : Ten Q K) (q y y' : Q) {J : Type} [Finite J]

def other (i j : t.I) : Prop := ∀ p, p ≠ q → t.fmt.agrees p i j

omit [Field K] in
theorem other_coord (i j : t.I) : other t q i j ∧ t.coord q i = t.coord q j ↔ i = j := by
  constructor
  · rintro ⟨a,b⟩
    exact t.fmt.sep fun p => if h : p = q then h ▸ Box.coord_eq.mp b else a p h
  · rintro rfl
    exact ⟨fun _ _ => t.fmt.refl ..,rfl⟩

/-- Contract one alphabet with the first port of a plate,
replacing it by the second port and adding two terminals. -/
def contract (C : Plate (t.alphabet q) J K) (z : t.I × (J × J)) : K :=
  ∑ᶠ i, if other t q i z.1 then
    t.val i * C ((t.coord q i, t.coord q z.1), z.2) else 0

def run (C : Plate (t.alphabet q) J K) : Ten Q K :=
  (t * Ten.wire K y y' J).toBox.tensor (contract t q C)

omit [Finite J] in
theorem contract_add (C C' : Plate (t.alphabet q) J K) :
    contract t q (C+C') = contract t q C + contract t q C' := by
  let := Fintype.ofFinite t.I
  funext z
  simp [contract,finsum_eq_sum_of_fintype,mul_add,ite_add_ite,← Finset.sum_add_distrib]

theorem contract_identity :
    contract t q (identity (t.alphabet q) J K) = (t * Ten.wire K y y' J).val := by
  let := Fintype.ofFinite t.I
  funext z
  rcases z with ⟨a,j,j'⟩
  simp only [contract,identity,finsum_eq_sum_of_fintype,Ten.mul_val,Ten.wire_val,mul_ite,mul_zero,
    mul_one,← ite_and, ← and_assoc,other_coord]
  simp [ite_and]

private theorem other_sep {f g : Q → P} (h : ∀ p, p ≠ q → f p = g p) :
    ((t.push f).fmt.prod (t.push g).fmt).Sep
      (fun z => if other t q z.1 z.2 then (1:K) else 0) := by
  let B := (t.push f).fmt.prod (t.push g).fmt
  let mix (z : t.I × t.I) := t.fmt.mix {q} z.1 z.2
  have hm : B.Morph (t.push f).fmt mix := by
    intro a z w e p ep
    by_cases hp : p ∈ ({q} : Set Q)
    · exact t.fmt.trans (t.fmt.mix_in hp) (t.fmt.trans (e.1 p ep)
        (t.fmt.symm (t.fmt.mix_in hp)))
    · exact t.fmt.trans (t.fmt.mix_out hp) (t.fmt.trans (e.2 p ((h p hp).symm.trans ep))
        (t.fmt.symm (t.fmt.mix_out hp)))
  have e (z) : z.1 = mix z ↔ other t q z.1 z.2 := by
    constructor
    · intro he p hp
      rw [he]; exact t.fmt.mix_out (s := {q}) hp
    · intro ho
      exact t.fmt.eq_mix (fun _ _ => t.fmt.refl ..) ho
  exact (Format.Sep.delta _ _ Format.morph_fst hm).congr (fun z => by simp [e])

theorem run_cost (F : TF P K) (C : Plate (t.alphabet q) J K)
    {f g : Q → P} (h : ∀ p, p ≠ q → f p = g p) :
    F ((run t q y y' C).push g) ≤
      F (t.push f) + F (receipt C (f q) (g q) (g y) (g y')) := by
  let C₀ := receipt C (f q) (g q) (g y) (g y')
  let a := t.push f * C₀
  let b := (run t q y y' C).push g
  let D := a.fmt.prod b.fmt
  let L (z : a.I × b.I) := if other t q z.1.1 z.2.1 then (1:K) else 0
  let check (z : a.I × b.I) : C₀.I :=
    ((t.coord q z.1.1,t.coord q z.2.1),z.2.2)
  have hl : D.Sep L :=
    (other_sep t q h).comp (F := D) (fun z => (z.1.1,z.2.1))
      (fun _ _ _ e => ⟨e.1.1,fun p hp => (e.2 p hp).1⟩)
  have hc : D.Morph C₀.fmt check := by
    intro p z w e
    exact ⟨⟨fun he => Box.coord_eq.mpr (e.1.1 q he),
      fun he => Box.coord_eq.mpr (e.2 q he).1⟩,
      fun he => (e.2 y he).2.1 rfl, fun he => (e.2 y' he).2.2 rfl⟩
  rw [← F.mul]
  apply F.gate_le
  refine ⟨⟨fun i j => L (i,j) * if i.2 = check (i,j) then 1 else 0,
    hl.mul (Format.Sep.delta (F := D) (G := C₀.fmt) (fun z => z.1.2) check (fun _ _ _ e => e.1.2) hc)⟩,?_,?_⟩
  · intro i j
    dsimp [L]; split <;> split <;> simp
  funext j
  let := Fintype.ofFinite t.I
  let := Fintype.ofFinite C₀.I
  change ∑ᶠ i : t.I × C₀.I, (t.val i.1 * C i.2) *
    (L (i,j) * if i.2 = check (i,j) then 1 else 0) = contract t q C j
  simp [finsum_eq_sum_of_fintype,Fintype.sum_prod_type,contract,L,check]

theorem run_wins (G : TF Q K) {v} (ht : t.On v) (hy : y ∈ v) (hy' : y' ∈ v)
    (C : Bool → Plate (t.alphabet q) J K)
    (hc : C false + C true = identity _ _ _) :
    ∃ s, G (t * Ten.wire K y y' J) ≤ G (run t q y y' (C s)) + ↑(G.width v * Real.log 2) := by
  have e : contract t q (C false) + contract t q (C true) = (t * Ten.wire K y y' J).val := by
    rw [← contract_add,hc,contract_identity]
  have hv : (t * Ten.wire K y y' J).On v :=
    Format.On.prod ht (.prod (Format.leg_on hy _) (Format.leg_on hy' _))
  have h : G (t * Ten.wire K y y' J) ≤
      max (G (run t q y y' (C false))) (G (run t q y y' (C true))) + ↑(G.width v * Real.log 2) :=
    (G.apply_mk_congr e.symm).trans_le (G.add_le hv _ _)
  rcases max_choice (G (run t q y y' (C false))) (G (run t q y y' (C true))) with a|a
  · exact ⟨false, by rwa [a] at h⟩
  · exact ⟨true, by rwa [a] at h⟩

end

private theorem rates (t c ε : ℝ) (h : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ 0 < u+(c+ε) ∧ 0 < u+(-c+ε) ∧
      2*(t^2+u^2) < (u+(c+ε))^2+(u+(-c+ε))^2 := by
  obtain ⟨u,hu⟩ := exists_gt (max |c| (t^2/ε))
  rw [max_lt_iff, abs_lt, div_lt_iff₀ h] at hu
  refine ⟨u, ?_, ?_, ?_, ?_⟩ <;> linarith [sq_nonneg c,sq_nonneg ε,sq_nonneg t]

variable (F : TF P K)

/-- Affine rescaling of a price profile. -/
def Profile (w : (Q → P) → ℝ) : Prop :=
  ∃ (t : Ten Q K) (r b : ℝ), 0 < r ∧ ∀ f, w f = r * F.real (t.push f) + b

private theorem power_alphabet (t : Ten Q K) (q : Q) (n : ℕ) :
    Nonempty ((t^n).alphabet q ↪ Letters (n * (Nat.card t.I + 1 : ℝ))) := by
  apply embedding_of_card_le
  apply (Nat.card_le_card_of_surjective _ ((t^n).fmt.coord_surjective q)).trans
  change Nat.card (Fin n → t.I) ≤ Nat.card (Fin _)
  rw [Nat.card_fun,Nat.card_fin,Nat.card_fin]
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_trans _ (Nat.le_ceil _)
  rw [Real.exp_nat_mul,Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity)
    (by linarith [Real.add_one_le_exp (Nat.card t.I + 1)]) _

/-- Balance a cut. If in comparing `f` to `g` the distinguished point
moves along the marked segment in the winning direction, apply the
shifted cut bound. Includes stationary comparisons at any point of
the segment. -/
theorem winner (t : Ten Q K) (ht : t.NZ) (q y y' : Q) (z : Q → P)
    (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Bool, ∃ w, Profile F w ∧ F.real (t.push z) ≤ w z + ε ∧
      ∀ f g : Q → P, (∀ p, p ≠ q → f p = g p) →
        F.dist (side s (g y) (g y')) (f q) +
          F.dist (side s (g y') (g y)) (g q) + F.dist (f q) (g q) ≤
          F.dist (z y) (z y') →
        w g ≤ F.real (t.push f) + side s c (-c) * F.dist (f q) (g q) + ε := by
  let D := F.dist (z y) (z y')
  have hD : 0 ≤ D := F.dist_nonneg ..
  let δ := ε / (D+1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨u,hu,h₁,h₂,h⟩ := rates (Nat.card t.I + 1) c δ hδ
  let v := insert y (insert y' t.support)
  let G := F.pull z
  let loss := G.width v * Real.log 2
  obtain ⟨n,cr,hn,hlarge⟩ := ((eventually_crosses (by positivity) hu h₁ h₂ h).and
    ((eventually_gt_atTop 0).and (eventually_ge_atTop ⌈loss / ε⌉₊))).exists
  have hn' : 0 < (n : ℝ) := by positivity
  have hl : loss ≤ n * ε := (div_le_iff₀ hε).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hlarge))
  let J := Letters (n*u)
  obtain ⟨i⟩ := power_alphabet t q n
  obtain ⟨C,sum,route⟩ := routed F (cr.embedding i (Function.Embedding.refl J))
  have hv : (t^n).On v := Box.On.pow
    (t.on_iff.mpr ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))) n
  obtain ⟨s,win⟩ := run_wins (t^n) q y y' G hv (by simp [v]) (by simp [v]) C sum
  let k := run (t^n) q y y' (C s)
  let l := logSize J
  change G ((t^n)*Ten.wire K y y' J) ≤ G k + ↑loss at win
  rw [G.mul,G.wire, ← G.coe_real (ht.pow n),G.real_pow, ← WithBot.coe_add] at win
  have hk : k.NZ := by
    by_contra h0
    rw [(G.eq_bot_iff k).mpr h0,WithBot.bot_add,le_bot_iff] at win
    exact WithBot.coe_ne_bot win
  rw [← G.coe_real hk, ← WithBot.coe_add, WithBot.coe_le_coe, TF.pull_dist] at win
  refine ⟨s,fun g => (F.real (k.push g) - D*l) / n,
    ⟨k,(n:ℝ)⁻¹,-(D*l)/n, by positivity, fun _ => by ring⟩,?_,?_⟩
  · rw [← sub_le_iff_le_add,le_div_iff₀ hn']
    change n * F.real (t.push z) + D*l ≤ F.real (k.push z) + loss at win
    linarith only [win,hl]
  intro f g hfg hd
  let d := F.dist (f q) (g q)
  let a := F.dist (side s (g y) (g y')) (f q) + F.dist (side s (g y') (g y)) (g q)
  let c' := side s c (-c)
  change a+d ≤ D at hd
  have cost : F.real (k.push g) ≤
      n * F.real (t.push f) + (l*a + (n * (u + (c' + δ))) * d) := by
    have b := (run_cost (t^n) q y y' F (C s) hfg).trans
      (add_le_add le_rfl (route s _ _ _ _ (f q) (g q)))
    simp only [TF.dist_self,add_zero,mul_zero,zero_add] at b
    rw [show side s (n*(u+(c+δ))) (n*(u+(-c+δ))) = n * (u + (c' + δ)) by cases s <;> rfl,
        ← TF.pull_apply, ← TF.pull_apply,
        ← (F.pull g).coe_real hk, ← (F.pull f).coe_real (ht.pow n),
        TF.real_pow, ← WithBot.coe_add, WithBot.coe_le_coe] at b
    exact b
  have ha : 0 ≤ a := add_nonneg (F.dist_nonneg ..) (F.dist_nonneg ..)
  have de : δ * d ≤ ε := calc
    _ ≤ δ * (D+1) := mul_le_mul_of_nonneg_left (by linarith only [ha,hd]) hδ.le
    _ = ε := div_mul_cancel₀ ε (by positivity)
  have hlower : n*u ≤ l := letters_lower _
  rw [div_le_iff₀ hn']
  linarith only [cost,
    mul_le_mul_of_nonneg_left hd (show 0 ≤ l from le_trans (by positivity) hlower),
    mul_le_mul_of_nonneg_left de hn'.le,
    mul_le_mul_of_nonneg_right hlower (show 0 ≤ d from F.dist_nonneg ..)]

end CrossingImpl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
