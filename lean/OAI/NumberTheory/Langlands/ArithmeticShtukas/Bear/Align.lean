module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Pile
import OAI.NumberTheory.Langlands.AFExact

/-! Compatibility of sensor kernels with heart changes. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications

open scoped Ac

section
variable {C D : Type*} [Category* C] [Category* D]
  {X Y X' Y' X'' Y'' : C}
  {f : X ⟶ Y} {g : X' ⟶ Y'} {k : X'' ⟶ Y''}
  {i : X ≅ X'} {j : X' ≅ X''}

theorem Align.tr (a : Align f g i) (b : Align g k j)
    {t : X ≅ X''} (h : t.hom = i.hom ≫ j.hom) : Align f k t :=
  (show t = i ≪≫ j from Iso.ext h).symm ▸ a.trans b

theorem Align.cmp {i : X ≅ X''} {j : X' ≅ X''}
    (a : Align f k i) (b : Align g k j)
    {t : X ≅ X'} (h : t.hom ≫ j.hom = i.hom) : Align f g t :=
  a.tr b.symm (by simp [← h])

end

variable {C : Ac} [Abel C] {D : Ac} [Abel D]

def asIsoA {X Y : C} (i : X ≅ Y) : IsoA X Y :=
  ⟨i.hom,i.inv,i.hom_inv_id,i.inv_hom_id⟩

def ofIsoA {X Y : C} (i : IsoA X Y) : X ≅ Y :=
  ⟨i.hom,i.inv,i.hom_inv,i.inv_hom⟩

theorem Align.proj {X Y Z : C} {f : Mor X Y} {i : X ≅ Z} {T : Sb Z}
    (epi : f.Epic) (e : Mor.push i.hom f.ker = T) :
    Align f T.proj i := by
  let g := i.hom ≫ₐ T.proj
  have g_epi : g.Epic := (asIsoA i).hom_isIso.epic.seq T.proj_epic
  have eq : f.ker = g.ker := by
    rw [Mor.ker_seq, Sb.ker_proj, ← e]
    exact ((asIsoA i).hom_isIso.monic.pull_push _).symm
  exact ⟨ofIsoA (epi.iso g_epi eq), epi.iso_hom g_epi eq⟩

variable {H J : Heart} {F : AF H.C J.C} {Y : Mint J}

theorem Reads.pull {V : H.C} {S : Sb V}
    {X Z : Y.metal.C.Obj} {u : X ⟶ Z} {i : X ≅ Y.up.obj (F V)}
    (f : F.Exact) (read : Reads (Y.pull F) u S i) :
    Reads Y u (F.sub S) i := by
  have p : Align (F.map S.proj).cat (F.sub S).proj.cat (Iso.refl _) :=
    Align.proj (f S.short).epic (by rw [← f.sub_ker,Sb.ker_proj]; exact Mor.aid_push _)
  exact Align.tr read (p.map Y.up) (by simp; exact (Category.comp_id i.hom).symm)

theorem Reads.change {V V' : J.C} {S : Sb V} {S' : Sb V'}
    {X Z : Y.metal.C.Obj} {u : X ⟶ Z} {i : X ≅ Y.up.obj V}
    (read : Reads Y u S i) (j : V ≅ V') (e : Mor.push j.hom S = S') :
    Reads Y u S' (i ≪≫ Y.up.mapIso j) :=
  Align.trans read ((Align.proj S.proj_epic (by rw [Sb.ker_proj]; exact e)).map Y.up)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
