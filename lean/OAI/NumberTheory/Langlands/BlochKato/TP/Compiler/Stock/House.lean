module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Trade
public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Speed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Reactor

/-!
# Stock wallets

A free wallet on drivers and move monomials. This will provide
formal formulas in those drivers.
The cap wallet bounds actual support: include an error per unit of degree.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock

variable {ι R : Type} [CommRing R]
    (g : Speed) (r : Reactor ι R g.N)

/-- Move monomials at their actual posted point. -/
def Moves (W : Purse ι R) : Prop :=
  ∀ z, W.has (r.move z) (post g.N z, 0, 0)

/-- Free wallet on drivers. -/
def free (G : Finset R) : Purse ι R where
  has x c := ∀ W : Purse ι R,
    Moves g r W → (∀ y ∈ G, W.has y (count 1)) → W.has x c
  zero _ _ _ _ := Wallet.zero ..
  one W _ _ := W.one
  add hx hy W hm hg := W.add (hx W hm hg) (hy W hm hg)
  mul hx hy W hm hg := W.mul (hx W hm hg) (hy W hm hg)
  mono hx h W hm hg := W.mono (hx W hm hg) h

lemma moves_free (G : Finset R) : Moves g r (free g r G) :=
  fun z _ hm _ => hm z

lemma driver_free (G : Finset R) : ∀ y ∈ G, (free g r G).has y (count 1) :=
  fun y hy _ _ hi => hi y hy

lemma free_mono {G H : Finset R} (h : G ⊆ H) :
    free g r G ≤ free g r H :=
  fun _ _ hx W hm hi => hx W hm fun y hy => hi y (h hy)

def cap : Purse ι R where
  has x c := r.shift x (c.1 + pad (c.2.1 * g.err)) ∧ (x ≠ 0 → 0 ≤ c.2.2)
  zero c := ⟨r.laws.zero _, fun h => (h rfl).elim⟩
  one := ⟨by simpa [pad_zero] using r.laws.one, fun _ => le_rfl⟩
  add {x y c} hx hy := by
    refine ⟨r.laws.add hx.1 hy.1, fun h => ?_⟩
    by_cases hx0 : x = 0
    · rw [hx0,zero_add] at h
      exact hy.2 h
    exact hx.2 hx0
  mul hx hy := by
    refine ⟨?_, fun h => add_nonneg (hx.2 (left_ne_zero_of_mul h)) (hy.2 (right_ne_zero_of_mul h))⟩
    rw [Prod.fst_add,Prod.snd_add,Prod.fst_add,add_mul,pad_add,add_add_add_comm]
    exact r.laws.mul hx.1 hy.1
  mono hx h :=
    ⟨r.laws.mono hx.1 (add_le_add h.1
       (pad_mono (mul_le_mul_of_nonneg_right h.2.1 g.err_nonneg))),
     fun k => (hx.2 k).trans h.2.2⟩

def Small (x : R) : Prop := r.shift x (pad g.err)

lemma small_of_zero {x : R} (hx : r.shift x 0) : Small g r x :=
  r.laws.mono hx (pad_nonneg g.err_nonneg)

lemma free_cap (G : Finset R) (h : ∀ y ∈ G, Small g r y) :
    free g r G ≤ cap g r := by
  intro _ _ hx
  refine hx _ (fun z => ⟨?_,fun _ => le_rfl⟩)
    (fun y hy => ⟨?_,fun _ => le_rfl⟩)
  · simpa [pad_zero] using r.move_shift z
  · simpa [count] using! h y hy

/-- Ordinary penalty per spend M (table denominator), release penalty
per spend `pulse`. -/
def house (M : ℕ) : Shop ι R where
  base := free g r ∅
  cap := cap g r
  small := Small g r
  penalty := M
  leak := g.pulse
  penalty_nonneg := Nat.cast_nonneg _
  leak_nonneg := g.pulse_pos'.le

lemma base_free (M : ℕ) (G : Finset R) :
    (house g r M).base ≤ free g r G := free_mono g r (Finset.empty_subset _)

end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock
