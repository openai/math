module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Theory
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Chamber.Theory
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.NTheory
import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Widths
import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Chamber.Build
import OAI.NumberTheory.BSD.RADCOM.C03.NeutralScale
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralLinear
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace OAI.NumberTheory.BSD.RADCOM.Paired

open SF Filter

lemma inert (P : GoodSet) : ∃ q ∈ P, q.val % 4 = 3 := by
  have inf := Nat.infinite_setOfPred_prime_and_modEq (q := 4) (a := 3) (by decide) (by decide)
  obtain ⟨q,⟨prime,mod⟩,good⟩ := (inf.sdiff (P.cofinite.image Subtype.val)).nonempty
  exact ⟨⟨q,prime⟩, by_contra fun h => good ⟨⟨q,prime⟩, h, rfl⟩, mod⟩

public theorem proveTheory [Sheet.UPTheory] [Coh.NSatTheory]
    [Last] [Play] [StageTheory] [AntiTheory] : Theory where
  seed T _ _ _ W P _ _ _ _ _ _ _ good mark := by
    refine ⟨level / 2, half_pos level_pos, ?_⟩
    intro p h size kind
    obtain ⟨K,v,nonneg,strong⟩ := mark h (yAxes p) (by simpa) (by
      intro i hi
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
      exact x.color_b)
    have sess : Session v p K :=
      ⟨strong, nonneg, fun hx => congrArg Prod.snd (kind _ hx), good⟩
    let U := Ultrafilter.of (Filter.atTop (α := ℕ))
    have : FreeUl U := FreeUl.of_nat (Ultrafilter.of_le _)
    obtain ⟨q,hq,mod⟩ := inert P
    obtain ⟨k,k',g,g',dub⟩ := Chamber.exists_shrinks q (FreeUl.le_atTop U)
    obtain ⟨s,F,d⟩ := StageTheory.stage sess g
    obtain ⟨s',F',d'⟩ := StageTheory.stage sess g'
    let := Coh.NSatTheory.sat W
    refine Last.raw (Play.test s s' ?_ d d')
    intro σ test A fit _
    have eh : h = .M := (sess.color σ.x_mem).symm.trans test
    subst h
    filter_upwards [g.good,g'.good,s.sound,s'.sound] with i a b c e
    exact AntiTheory.test σ sess a b (dub i) hq mod c e fit

end OAI.NumberTheory.BSD.RADCOM.Paired
