module

public import OAI.NumberTheory.Langlands.Stripe
import OAI.NumberTheory.Langlands.PagesChain
import OAI.NumberTheory.Langlands.PagesProd

/-!
# A page outside the stripe
-/

@[expose] public section
noncomputable section
namespace OAI.Combinatorics.Langlands.StairAux

open NumberTheory.Langlands

variable {Ω G : Type}

structure Head (S : Stripe Ω G) (P Q : Reading Ω) where
  H : Type
  e : Ω ≃ H × G
  x_eq : ∀ w, S.x w = (e w).2
  page : Page H (Fin 4)
  p_eq : (page.part (Set.Iic 0)).comap (fun w ↦ (e w).1) = P.part
  q_eq : (page.part (Set.Iic 1)).comap (fun w ↦ (e w).1) = Q.part
  a_eq : (page.part (Set.Iic 2)).comap (fun w ↦ (e w).1) = S.base.part

theorem exists_head [Finite Ω] [Nonempty Ω] [Finite G] (S : Stripe Ω G)
    {P Q : Reading Ω} (pq : P ≤ Q) (qa : Q ≤ S.base) :
    Nonempty (Head S P Q) := by
  obtain ⟨T, e₀, he₀⟩ := S.equip
  let H := S.base.part.Label × T
  let e : Ω ≃ H × G := e₀.trans
    ⟨fun ((a, g), t) ↦ ((a, t), g), fun ((a, t), g) ↦ ((a, g), t), fun _ ↦ rfl, fun _ ↦ rfl⟩
  let h w := (e w).1
  have ident (w) : (h w).1 = S.base.part.label w := congrArg Prod.fst (he₀ w).symm
  let g₀ := (e (Classical.ofNonempty)).2
  have surj : Function.Surjective h := fun a ↦
    ⟨e.symm (a, g₀), congrArg Prod.fst (e.apply_symm_apply _)⟩
  have : Finite H := Finite.of_surjective _ surj
  have : Nonempty H := ⟨h (Classical.ofNonempty)⟩
  have : Nonempty G := ⟨g₀⟩
  have descend (R : Reading Ω) (le : R ≤ S.base) :
      ∃ r : Reading H, r.part.comap h = R.part := by
    let p := Partn.ofFun (fun x : H ↦ Partn.forget (p := R.part) le x.1)
    have hp : p.comap h = R.part := by
      ext
      simp [p, ident]
    refine ⟨⟨p, ?_⟩, hp⟩
    have prod : (R.comap e.symm).part = p.prod ⊥ := by
      ext
      simp [← hp, h]
    intro a b
    have bal := (R.comap e.symm).balanced (a, g₀) (b, g₀)
    apply mul_right_cancel₀ (show Nat.card G ≠ 0 from Nat.card_pos.ne')
    rw [prod] at bal
    simpa [Set.ncard_prod] using bal
  obtain ⟨p, hp⟩ := descend P (pq.trans qa)
  obtain ⟨q, hq⟩ := descend Q qa
  obtain ⟨a, ha⟩ := descend _ le_rfl
  have reflect (u v : Reading H) (le : u.part.comap h ≤ v.part.comap h) : u ≤ v := by
    apply Partn.le_def.mpr
    intro x y
    obtain ⟨x, rfl⟩ := surj x
    obtain ⟨y, rfl⟩ := surj y
    exact Partn.le_def.mp le (x := x) (y := y)
  let r : Fin 4 → Reading H := ![p, q, a, ⊤]
  have mono : Monotone r := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i
    · exact reflect p q (by rw [hp, hq]; exact pq)
    · exact reflect q a (by rw [hq, ha]; exact qa)
    · exact le_top
  have top : (⨆ i, (r i).part) = ⊤ := top_unique (le_iSup_of_le 3 le_rfl)
  refine ⟨⟨H, e, (fun w ↦ congrArg Prod.snd (he₀ w)), Reading.chainPage r mono top, ?_, ?_, ?_⟩⟩
  all_goals rw [Reading.part_Iic_chainPage]
  · exact hp
  · exact hq
  · exact ha

end OAI.Combinatorics.Langlands.StairAux
