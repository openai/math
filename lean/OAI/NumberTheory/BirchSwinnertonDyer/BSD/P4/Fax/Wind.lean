module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Pirouette
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Tariff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Letter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Shim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Crank

/-!
# Spinning
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 SharedCat Msg Node Tile

variable {C : Context} {W : WX C} {m : Msg} {ℓ : Nat.Primes}
  {b : m.Bind ℓ} {R : Reel W b} {n : ℕ}

theorem spins (C : Context) (b : m.Bind ℓ) : Spins C b := by
  refine ⟨b.pilot,?_⟩
  intro W _ _ R tune i j P
  apply P.loops
  intro L _
  obtain ⟨E,D,c,cut,n,q,w,c0,c1,h⟩ := b.budget C.R.b C.R.b_pos L
  refine ⟨c,c0,fun H J p a => ?_⟩
  obtain ⟨K,e,s,d,x,⟨red⟩,⟨blue⟩⟩ := h H J p
  refine Crank.adjust p P.pair.ne (P.border a) D.val.nu (fun t u v => ?_)
  have f : Frequency b i j E t :=
    ⟨⟨P.pair,⟨P.pair.ne,n.compact⟩,q.symm ▸ u⟩,n⟩
  have g : Frequency b j i D t :=
    ⟨⟨P.pair.flip,⟨P.pair.flip.ne,w.compact⟩,v⟩,w⟩
  exact (x.roll f g (red.passage f tune) (blue.passage g tune)).shim c1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
