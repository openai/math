module

public import OAI.NumberTheory.Langlands.Drop
public import OAI.NumberTheory.Langlands.Porthole.Core

/-! A term cut is the cylinder of its badge cut. -/

public section

namespace OAI.NumberTheory.Langlands
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C] {F : AF N C}

namespace Porthole
variable (p : Porthole F) {X X' : N}

theorem gap_cyl (Y : N) (a b : Sb (F X)) :
    gap (p.cyl Y a) (p.cyl Y b) = gap a b * p.rank Y := by
  have inf : p.cyl Y (a ⊓ b) = p.cyl Y a ⊓ p.cyl Y b := p.ten.cyl_inf ..
  have sz (s : Sb (F X)) : rk (p.cyl Y s) = rk s * p.rank Y := p.sz ..
  rw [gap,gap,← inf,sz,sz,sub_mul]

theorem dist_cyl (Y : N) (a b : Sb (F X)) :
    dist (p.cyl Y a) (p.cyl Y b) = dist a b * p.rank Y := by
  change gap _ _ + gap _ _ = (gap a b + gap b a) * _
  rw [gap_cyl,gap_cyl,add_mul]

theorem cyl_ker_map (Y : N) (f : Mor X X') :
    p.cyl Y (F.map f).ker = (F.map (f ▷ₐ Y)).ker := by
  have bot : p.cyl Y (⊥ : Sb (F X')) = ⊥ := p.ten.cyl_bot ..
  have e : p.cyl Y ((F.map f).pull ⊥) =
      (F.map (f ▷ₐ Y)).pull (p.cyl Y ⊥) := p.ten.cyl_pre ..
  rwa [bot,Mor.pull_bot,Mor.pull_bot] at e

end Porthole

namespace LatticeModifications.Dust.Chart
variable {K : Ac.{0}} [Tensor K] {G : TFun K N}
variable {m : Mill K Badge} (g : Chart m G)

theorem cyl_base (p : Porthole F) (A H) :
    (p.pull G).cyl (m.car H) ((g.base A).drop F) = (g.term A H).drop F := by
  rw [Porthole.pull_cyl, Slice.drop, p.cyl_ker_map]
  let s := (g.base A).wr (G (m.car H))
  let e := G.mul (m.b.v A) (m.car H)
  change (F.map e.hom).push (s.drop F) = ((s.move e).drop F)
  refine le_antisymm (s.feed ..) ?_
  have k := (F.map e.hom).push_mono (s.pull_back F e)
  rwa [← Mor.seq_push,← F.map_seq, e.inv_hom, F.map_aid, Mor.aid_push] at k

end LatticeModifications.Dust.Chart
end OAI.NumberTheory.Langlands
