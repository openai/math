module

public import OAI.NumberTheory.EllipticRank.Star.Power.Keys
public import OAI.NumberTheory.EllipticRank.Star.Twist.Cut
public import OAI.NumberTheory.EllipticRank.Star.Twist.Route

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

namespace Twist
open OAI.NumberTheory.RankCircuits.Modular
open OAI.NumberTheory.Transcendence.Tensor
open Pump Equiv

local notation "PureK" => OAI.NumberTheory.RankCircuits.Modular.Pure
local notation "Sm" => OAI.NumberTheory.RankCircuits.Modular.Small

variable {S X Y Z I : Type} {C : Cut S} {L : Layout S X} {M : Layout S Y} {N : Layout S Z}

/-- Tag the rotated payload. -/
def twist (F : Fork C L) (t : X → ℚ) {n : ℕ} {v : Z → ℚ} (T : Signal C N v (Perm (Fin n))) :=
  tag v (fun z x => tpow t n (F.rotate (T.msg z) x))

variable {n k : ℕ} {v : Z → ℚ}

/-- One site. Given the word and the permuted word, the local restriction kernel can be
implemented locally on the controlled twist. -/
private theorem site
    (F : Fork C L) (G : Fork C M) (T : Signal C N v (Perm (Fin n)))
    (s : S) (f : I → X × Y → ℚ) (hf : ∀ i, (L.prod M).At s (f i))
    (hk : ∀ i w, Sm k (f i w)) (a b : Fin n → I) :
    ∃ g, (((L.pow n).prod (M.pow n)).prod N).At s g ∧
      (∀ w, Sm (k*n) (g w)) ∧
      ∀ z, v z ≠ 0 → b = a ∘ (T.msg z).symm → ∀ x y,
        g ((x,y),z) = ∏ i, f (a i) (F.rotate (T.msg z) x i, G.rotate (T.msg z) y i) := by
  let eval (c : Fin n → I) (x : Fin n → X) (y : Fin n → Y) :=
    ∏ i, f (c i) (x i, y i)
  have loc (c) {x x' : Fin n → X} {y y' : Fin n → Y}
      (hx : ∀ i, L.rel s (x i) (x' i)) (hy : ∀ i, M.rel s (y i) (y' i)) :
      eval c x y = eval c x' y' :=
    Finset.prod_congr rfl fun i _ => hf _ _ _ ⟨hx i,hy i⟩
  have sm (c x y) : Sm (k*n) (eval c x y) := by
    have : Sm (k * (Finset.univ (α := Fin n)).card) (eval c x y) :=
      OAI.NumberTheory.RankCircuits.Modular.Small.prod (fun i _ => hk _ _)
    simpa using this
  by_cases hl : s ∈ C.left
  · refine ⟨fun w => eval a w.1.1 w.1.2, fun _ _ h => loc a h.1.1 h.1.2,
      fun _ => sm .., fun z _ _ x y => ?_⟩
    exact (loc a (x := F.rotate (T.msg z) x) (y := G.rotate (T.msg z) y)
      (fun i => F.left hl _ _) (fun i => G.left hl _ _)).symm
  by_cases hr : s ∈ C.right
  · refine ⟨fun w => eval b w.1.1 w.1.2, fun _ _ h => loc b h.1.1 h.1.2,
      fun _ => sm .., fun z _ e x y => ?_⟩
    change eval b x y = _
    unfold eval
    rw [← Equiv.prod_comp (T.msg z),e]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    symm
    exact hf _ _ _ ⟨F.right hr _ _, G.right hr _ _⟩
  have hw : s ∈ C.wall := by simpa [Cut.wall] using And.intro hl hr
  refine ⟨fun w => eval a (F.rotate (T.read s hw w.2) w.1.1)
      (G.rotate (T.read s hw w.2) w.1.2), ?_, fun _ => sm .., ?_⟩
  · intro p q h
    dsimp only
    rw [T.at_site s hw _ _ h.2]
    exact loc a (fun i => F.local_mix s (h.1.1 _) (h.1.1 _))
      (fun i => G.local_mix s (h.1.2 _) (h.1.2 _))
  · intro z hz _ x y
    dsimp only
    rw [T.agree s hw hz]; rfl

variable [Fintype S] [Fintype Y]

/-- Twist a word and supply by a pure kernel. -/
private theorem tiles
    (F : Fork C L) (G : Fork C M) (T : Signal C N v (Perm (Fin n)))
    (w : I → X → ℚ) (u : Y → ℚ) (fix : G.Fixed u)
    (hw : ∀ i, ∃ f, PureK k (L.prod M) f ∧ ∀ x, w i x = ∑ y, f (x,y) * u y)
    (a b : Fin n → I) :
    ∃ g, PureK (k*n) (((L.pow n).prod (M.pow n)).prod N) g ∧
      ∀ z, v z ≠ 0 → b = a ∘ (T.msg z).symm → ∀ x,
        (∑ y, g ((x,y),z) * tpow u n y) = message w a (F.rotate (T.msg z) x) := by
  choose f hf e using hw
  choose h hh hk he using fun i => OAI.NumberTheory.RankCircuits.Modular.Pure.iff.mp (hf i)
  choose g gh gk ge using fun s => site F G T s (fun i => h i s)
    (fun i => hh i s) (fun i => hk i s) a b
  refine ⟨fun p => ∏ s, g s p, OAI.NumberTheory.RankCircuits.Modular.Pure.iff.mpr
    ⟨g,gh,gk,fun _ => rfl⟩, ?_⟩
  intro z hz hb x
  simp only [message,e,Fintype.prod_sum]
  apply Fintype.sum_equiv (G.rotate (T.msg z))
  intro y
  simp only [ge _ z hz hb, Finset.prod_mul_distrib, he]
  rw [Finset.prod_comm, ← fix (T.msg z) y]
  rfl

variable {t : X → ℚ} {u : Y → ℤ} {prec : ℕ}

/-- A ticket book twists uniformly at linear height and twice the broadcast rate. -/
theorem shift [Finite X]
    (P : Book L t M u prec) (hu : ∃ y, u y = 1)
    (F : Fork C L) (G : Fork C M) (fix : G.Fixed (fun y => (u y : ℚ))) :
    ∃ k, ∀ (n : ℕ) {Z : Type} [Fintype Z] {N : Layout S Z} {v : Z → ℚ}
      (T : Signal C N v (Perm (Fin n))),
    Approx (prec*n) (k*n) (2*(P.bits*n))
      ((L.pow n).prod N) (twist F t T)
      ((M.pow n).prod N) (tmul (tpow (fun y => (u y : ℚ)) n) v) := by
  let : Nonempty S := ⟨C.root⟩
  choose cost f hf e using fun i => (P.valid i).kernel hu
  let k := Finset.univ.sup cost
  refine ⟨k, ?_⟩
  intro n Z _ N v T
  let W := P.train.use n
  let perm (a : W) (σ : Perm (Fin n)) : W :=
    ⟨a.val ∘ σ.symm, (P.train.perm _ _ _).mpr a.property⟩
  let pick a z := perm a (T.msg z)
  choose g hg ge using fun (a b : W) =>
    tiles F G T P.w _ fix (k := k)
      (fun i => ⟨f i, (hf i).mono (Finset.le_sup (Finset.mem_univ i)), e i⟩)
      a b
  refine route (t := fun z x => tpow t n (F.rotate (T.msg z) x))
    (u := fun _ => tpow (fun y => (u y : ℚ)) n) T.bit C.root pick
    (fun a _ _ h => congrArg (perm a) (T.at_root _ _ h)) g hg ?_ ?_
  · rw [Fintype.card_coe, two_mul, pow_add]
    exact Nat.mul_le_mul (P.train.card _) (P.train.card _)
  · intro z hz x
    have err := P.train.error n (F.rotate (T.msg z) x)
    rw [← Finset.sum_attach] at err
    simp_rw [ge _ (pick _ z) z hz (show (pick _ z).val = _ from rfl)]
    exact err

end Twist
end OAI.NumberTheory.EllipticRank.Star
