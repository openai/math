module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.Cost
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.Trans
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.PriceChain

/-!
# Cost chain inequality

Two-copy construction and lifting to transfer product price lower bound.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout

open Set

variable {W : Field} {α β : Type} {p q : Endo W}

private theorem product (c : Pairing univ p q) (x : Tu W α) (y : Tu W β) :
    orb (Sum.elim (p • x) (q • y)) = times (orb x) (orb y) := by
  apply Subset.antisymm
  · rintro _ ⟨m,rfl⟩
    exact ⟨⟨m*p,rfl⟩,⟨m*q,rfl⟩⟩
  · rintro z ⟨⟨m,h⟩,⟨n,g⟩⟩
    obtain ⟨k,rfl,rfl⟩ := c.surj m trivial n trivial
    exact ⟨k,funext (by rintro (i|i); exact congrFun h i; exact congrFun g i)⟩

private theorem bridge (R : Set (Endo W × Endo W)) (U : Set (Endo W))
    [Countable α] [Countable β] (x : Tu W α) (y : Tu W β)
    {Z} (k : Kpt Z) (sub : Z ⊆ times (orb x) (orb y))
    (link : ∀ z ∈ Z, ∀ m n : Endo W, m • x = fst z → n • y = snd z → (m,n) ∈ R)
    {A} (a : Kpt A) (solve : hit x A ⊆ U) (fin : price (orb x) A ≠ ⊤) :
    cost (Prod.fst '' R) + cost (Prod.snd '' (R ∩ Prod.fst ⁻¹' U)) ≤
      price (times (orb x) (orb y)) Z := by
  apply le_trans _ (price_chain (k_orb _) (k_orb _) (orb_ne _) (orb_ne _) k a fin)
  apply add_le_add
  · refine pay _ (k.net.project _ Sum.inl_injective).kpt ?_
    rintro m ⟨z,h,e⟩
    obtain ⟨n,g⟩ := (sub h).2
    exact ⟨_,link z h m n e.symm g,rfl⟩
  · refine pay _ (((k.inter (a.sub Sum.inl)).net.project _ Sum.inr_injective).kpt) ?_
    rintro n ⟨z,⟨h,t⟩,g⟩
    obtain ⟨m,e⟩ := (sub h).1
    refine ⟨(m,n),⟨link z h m n e g.symm,solve ?_⟩,rfl⟩
    change m • x ∈ A
    rw [show m • x = _ from e]; exact t

private theorem combine (c : Pairing univ p q) (R : Set (Endo W × Endo W))
    (U) (fin : cost U ≠ ⊤) :
    cost (Prod.fst '' R) + cost (Prod.snd '' (R ∩ Prod.fst ⁻¹' U)) ≤
      cost {m | (m*p,m*q) ∈ R} := by
  obtain ⟨u,hu⟩ := iInf_lt_iff.mp (lt_top_iff_ne_top.mpr fin)
  refine le_iInf fun t => ?_
  obtain ⟨a,y,lift⟩ := c.lift t.x
  let x := Sum.elim u.x a
  obtain ⟨Z,k,h,out⟩ := t.outcomes (Sum.elim (p • x) (q • y))
  rw [product c] at h
  refine le_trans (bridge R U x y k ?_ ?_ (u.kpt.sub Sum.inl) (fun _ h => u.solve h) ?_) h
  · intro z hz
    rw [← product c]
    obtain ⟨r,_,e⟩ := out z hz
    exact ⟨r,e⟩
  · intro z hz m n e g
    obtain ⟨r,d,rfl⟩ := out z hz
    obtain ⟨b,rfl,rfl,j⟩ := lift m trivial n trivial r
      (funext fun i => congrFun e (.inr i)) g
    apply t.solve (show b ∈ hit t.x t.Y from ?_)
    change b • t.x ∈ t.Y
    rw [j]
    exact d
  · exact (price_restr _ u.kpt _ Sum.inl_injective).trans_ne hu.ne

variable {X' Y : Type} [MulAction (Endo W) X'] [MulAction (Endo W) Y]

public theorem chain {A : Set X'} {B : Set Y}
    (a : Pre.stable (Endo W) A) (b : Pre.stable (Endo W) B)
    (an : A.Nonempty) (bn : B.Nonempty)
    (T : Set (X' × Y)) {U : Set X'} (fin : Pre.h (cost (W := W)) A U ≠ ⊤) :
    Pre.h (cost (W := W)) A (Prod.fst '' T) +
      Pre.h (cost (W := W)) B (Prod.snd '' (T ∩ Prod.fst ⁻¹' U)) ≤
        Pre.h (cost (W := W)) (A ×ˢ B) T := by
  obtain ⟨p,q,c⟩ : ∃ p q : Endo W, Pairing univ p q :=
    k_pair Empty.elim k_univ ⟨1,trivial⟩
  have : Nonempty (Subtype (· ∈ A)) := an.to_subtype
  have : Nonempty (Subtype (· ∈ B)) := bn.to_subtype
  rw [Pre.h,Pre.h,iSup_subtype',iSup_subtype',ENNReal.iSup_add]
  refine iSup_le fun ⟨x,hx⟩ => ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun ⟨y,hy⟩ => le_iSup₂_of_le (p • x,q • y) ⟨a p hx,b q hy⟩ ?_
  let R : Set (Endo W × Endo W) := {z | (z.1 • x,z.2 • y) ∈ T}
  have hx' : cost {m : Endo W | m • x ∈ U} ≠ ⊤ :=
    ne_top_of_le_ne_top fin (le_iSup₂_of_le x hx le_rfl)
  refine (le_trans ?_ (combine c R _ hx')).trans (cost_anti ?_)
  · refine add_le_add (cost_anti ?_) (cost_anti ?_)
    · rintro _ ⟨_,h,rfl⟩
      exact ⟨_,h,rfl⟩
    · rintro _ ⟨_,⟨h,u⟩,rfl⟩
      exact ⟨_,⟨h,u⟩,rfl⟩
  · intro m h
    change ((m*p) • x,(m*q) • y) ∈ T
    rw [mul_smul,mul_smul]
    exact h

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout
