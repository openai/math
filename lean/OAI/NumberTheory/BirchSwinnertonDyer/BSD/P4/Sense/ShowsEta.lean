module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.DisplayEta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Effective
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.AddOnDisplay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LampEta

/-! # Reading in étale coordinates via accuracy -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 SharedCat
variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]
variable {S : Sense R p I} {x y : Wrd I} {ps : List (Cut (STw p I))} {d : STw p I}
variable {K : WKey I → Prop}

lemma DisplayX.shows {f : Sat (S.X x) (S.X y) d} {N : S.TestMatrix x y}
    (h : S.DisplayX f N) :
    S.Shows K (f.qslot ps) (fun _ => N) :=
  .inr ⟨{
    support := []
    family ps := f.qslot ps
    descend _ _ := Sat.descend_qslot ..
    display _ _ := h.qslot
  },rfl,by simp,by simp⟩

lemma Shows.η (k : I → ℕ) (hk : (S.basis x).Clears k) (a : x.ι) :
    S.Shows K (S.η x ps k hk a) (fun _ => Coord.row _ a) := by
  have h : S.DisplayX ((S.eta x).out k hk a) (Coord.row _ a) :=
    S.displayX_addOn_out x none k hk a
  exact h.shows

namespace Accurate
variable {T : (I → GQ) → Prop} {f : Sat (S.slot x ps) (S.slot y ps) d}
variable {M : S.TestMat x y}

lemma eq_η (acc : S.Accurate K ps T) (hf : S.Shows K f M)
    (N : Matrix y.ι x.ι ℤ) (h : ∀ g, T g → M g = N.castInt _)
    {k l} (hk : (S.basis x).Clears k) (hl : (S.basis y).Clears l)
    {e} (hd : d + (S.net.cost l).val ≤ e) (he : (S.net.cost k).val ≤ e) (j : y.ι) :
    (f.comp (S.η y ps l hl j)).relax hd = (∑ i, N j i • S.η x ps k hk i).relax he := by
  let m (i) : S.TestMat x 1 := N j i • (fun _ => Coord.row _ i)
  refine acc.eq ((hf.comp (Shows.η l hl j)).relax _)
    ((Shows.sum (M := m) _ (fun i _ => (Shows.η k hk i).zsmul (N j i))).relax _) ?_
  intro g hg
  rw [h g hg, Finset.sum_apply]
  ext
  simp [m,Matrix.sum_apply]
  exact Coord.row_mul_apply j (N.castInt _) _ _

lemma display (acc : S.Accurate K ps T) (hf : S.Shows K f M)
    (hd : STw.Lit d)
    {N : S.TestMatrix x y} (h : ∀ g, T g → M g = N) :
    S.Display f N := by
  obtain ⟨L,rfl⟩ : ∃ L : Matrix y.ι x.ι ℤ, L.castInt _ = N := by
    choose L hL using fun i j => ZMod.intCast_surjective (N i j)
    exact ⟨.of L, Matrix.ext hL⟩
  obtain ⟨k,hk⟩ := (S.basis x).clear
  obtain ⟨l,hl⟩ := (S.basis y).clear
  rw [display_iff_η hk hl]
  obtain ⟨c,hc,he⟩ := hd
  have le : (S.net.cost k).val ≤ d + (S.net.cost l).val + (c + S.net.cost k).val := by
    change _ ≤ _ + (c.val + _)
    rw [← add_assoc, add_right_comm d]
    exact le_add_of_nonneg_left (add_nonneg he (S.net.cost l).2)
  exact ⟨L,rfl,_,hc.add (S.fog_cost k),le,fun _ =>
    .ctor le (acc.eq_η hf L h hk hl _ le _)⟩

end Accurate
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
