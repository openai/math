module

public import OAI.NumberTheory.EllipticRank.Ambient.Supply.Steps

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

namespace Rect

open Frost Real NumberField Module DeskTheory Usher

variable {K L J : Type} [Field K] [NumberField K] {S : Scene}
  {P : Setup K S} {α : Type}

local notation "D" => (finrank ℚ K : ℝ)
local notation "C" => (D * Nat.card L)
local notation "ΣK" => Gal(K/ℚ)

/-- A desk carrying, per block, a letter plus a pad for each branch;
together these data (all blocks) recover the symbol. -/
structure Roller (P : Setup K S) (L J : Type) where
  I : Type
  [finite : Fintype I]
  [nonempty : Nonempty I]
  α : Type
  x : Desk P α
  rods : α → I → Letter K L J
  pads : α → I → ΣK → Rod K L
  inj : ∀ a b, rods a = rods b → pads a = pads b → a = b

attribute [instance] Roller.finite Roller.nonempty

variable [Fintype J]

structure Roller.Ready (r : Roller P L J) (k : Kit K) (s : Stamp) (n : ℕ)
    (c g : ℝ) (u : J → ℝ) (v w : ℝ) : Prop where
  tag (i σ j) : r.x.Tagged (entry n s σ) (fun a => r.pads a i σ j)
  pad (a i σ) : Tin.Box (k.coord L) w (r.pads a i σ)
  bound (a i) : Rect.bound k u v (r.rods a i)
  ent : C * ((∑ j, u j) + v + (D*w - bill s n g D)) ≤ r.x.e / Nat.card r.I
  ht : r.x.ht / Nat.card r.I ≤ C * dutyB k s n c g w

variable [Grading P] (k : Kit K) [Fintype L] [Nonempty L]
variable [PrismAPI] [IsGalois ℚ K]

lemma spin (s : Stamp) {n : ℕ} (hn : 0 < s.m n) {c : ℝ} (pack : Sharp.Packets P c)
    (u : J → ℝ) (v : ℝ) {w g : ℝ} (hw : 10 ≤ w) (hg : 1 ≤ g) :
    ∃ r : Roller P L J, r.Ready k s n c g u v w := by
  classical
  choose a sw en ht using fun σ => mono_paint pack k s hn hw hg σ
  obtain ⟨I,fJ,nJ,b,copy⟩ := align L a
  have sw' (σ) := (sw σ).copy (copy σ)
  obtain ⟨α,x,l,il,bl,el,hl⟩ := fresh (P := P) (I := I) (L := L) k u
  obtain ⟨β,y,r,ir,br,er,hr⟩ := rod_block (P := P) (I := I) (L := L) k v
  let z σ := (b σ).desk
  let X := x.pair y
  let Y := Desk.pi z
  let wheel : Roller P L J := {
    I := I
    α := _
    x := X.pair Y
    rods := fun a i => (l a.1.1 i, r a.1.2 i)
    pads := fun a i σ j => (b σ).signal (a.2 σ) (i,j)
    inj := fun _ _ e h => Prod.ext (Prod.ext
      (il (funext fun i => congrArg Prod.fst (congrFun e i)))
      (ir (funext fun i => congrArg Prod.snd (congrFun e i))))
      (funext fun σ => (b σ).inj (funext fun ij =>
        congrFun (congrFun (congrFun h ij.1) σ) ij.2))
  }
  have tot (p : ℝ) : C * p = ∑ _ : ΣK, Nat.card L * p := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card (α := ΣK),
      IsGalois.card_aut_eq_finrank, nsmul_eq_mul, mul_assoc]
  refine ⟨wheel, ⟨?_, (fun _ i σ j => (sw' σ).mem _ (i,j.1) _),
    (fun _ _ => ⟨bl _ _,br _ _⟩), ?_,?_⟩⟩
  · intro i σ j
    let f a := (b σ).signal a (i,j)
    let m := hue P n s σ
    exact m.carry (m.carry ((sw' σ).tag (i,j)) ((Desk.carry_pi z σ).comp f))
      ((X.carry_snd Y).comp (fun y => f (y σ)))
  · change _ ≤ ((x.pair y).pair (Desk.pi z)).e / Nat.card I
    rw [Desk.e_pair, Desk.e_pair, add_div, add_div, mul_add, mul_add]
    refine add_le_add (add_le_add el er) ?_
    rw [Desk.e_pi, Finset.sum_div, tot]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [batch_units L (b σ)]
    exact mul_le_mul_of_nonneg_left ((en σ).trans_eq (copy σ).e.symm) (by positivity)
  · have high : (X.pair Y).ht ≤ ∑ σ, (z σ).ht :=
      (X.ht_pair Y).trans ((add_le_of_nonpos_left
        ((x.ht_pair y).trans (add_nonpos hl hr))).trans (Desk.ht_pi z))
    change (X.pair Y).ht / Nat.card I ≤ _
    apply (div_le_div_of_nonneg_right high (by positivity)).trans
    rw [Finset.sum_div,tot]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [batch_units L (b σ)]
    exact mul_le_mul_of_nonneg_left ((copy σ).h.trans (ht σ)) (by positivity)

end Rect
end OAI.NumberTheory.EllipticRank.Casting
