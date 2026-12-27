module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.BC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Chow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Show.Open
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Prism
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.FiberProper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ThinBC

/-! Proof of proper base change: reduction via Chow. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.Moon.Box

variable {X Y Z W T : Land} {p : Nat.Primes} {f : X ⟶ Y}

private lemma finite (hf : FinMap f) : PBC p f := by
  intro _ _ _ _ _ _ _ sq
  exact bc_thin sq hf.thin _

private lemma comp {g : Y ⟶ Z} (hg : Proper g)
    (cf : PBC p f) (cg : PBC p g) : PBC p (f ≫ g) := by
  intro A hA T W a b k sq
  obtain ⟨V,c,d,bot⟩ := hg.ft.pb k
  obtain ⟨u,top,rfl⟩ := sq.factorVert bot
  exact (cf hA top).paste_vert (cg (Show.good_rt f hA) bot)

/-- Cancellation: objects pushed forward from upstairs. -/
private lemma upstairs {g : Z ⟶ X} (hg : Proper g)
    (cg : PBC p g) (cgf : PBC p (g ≫ f))
    {A : Box Z} (hA : Primary p A)
    {a : W ⟶ X} {b : W ⟶ T} {k : T ⟶ Y} (sq : PB a b f k) :
    BC sq.w (R g A) := by
  obtain ⟨V,c,d,top⟩ := hg.ft.pb a
  exact ((cg hA top).vert_iff sq.w).mp (cgf hA (top.paste_vert sq))

public theorem pbc_impl (v : Y.Inv p) (hf : Proper f) : PBC p f := by
  refine proper_elim (fun _ Y f => Y.Inv p → PBC p f) ?_ ?_ ?_ ?_ hf v
  · exact fun h _ => finite h
  · intro _ _ _ h v A ha _ _ _ _ _ sq
    exact bc_isP v h sq ha
  · intro _ _ _ _ g _ hg cf cg v
    exact comp hg (cf (v.pull g)) (cg v)
  · intro _ _ _ _ _ f i k q _ hi hk hq hj e cq cqf cif v A ha _ _ _ _ _ sq
    obtain ⟨_,_,_,s⟩ := Show.refined_triangle hi hk hq hj e (cq (v.pull f)) ha
    exact s.bc_middle
      (upstairs hq (cq (v.pull f)) (cqf v)
        (Show.good_lt hk.et (ha.pull _)) sq)
      (upstairs hi.proper (finite hi.finMap) (cif v) (ha.pull _) sq)

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer
