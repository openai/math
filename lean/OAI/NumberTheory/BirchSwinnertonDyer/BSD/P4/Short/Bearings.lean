module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Unit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Abelian
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.Len
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsSES.ExactPairMore

/-!
# Probe lemma on a slot

If a homogeneous map between two diagrams is monic and becomes
invertible after imposing a cut regular for both diagrams, that cut
acts invertibly on its cokernel.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
open _root_.CategoryTheory CategoryTheory Limits SharedCat QSlot

variable {T D C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* D] [Abelian D] [Category* C] [Abelian C]
variable {X Y Z : T ⥤ D} {e : T} {f : Sat X Y e} {g : Sat.translate e ⋙ Y ⟶ Z}

theorem probe {p : Cut T} (s : IsSES f.asNat g)
    (hx : Reg X p) (hy : Reg Y p)
    (hp : (f.qslot [p]).IsInvertible)
    {a b : T} (h : a + p = b) :
    IsIso (Z.map (homOfLE ((le_add_of_nonneg_right p.2).trans h.le))) := by
  have h' : a + e + p = b + e := by rw [add_right_comm, h]
  let r := (f.qslot [p]).app b _ le_rfl
  have : IsIso r := hp.app₀ b
  let t := IsSES.cokernel r
  have z := t.isIso_f_iff.mp this

  let u := homOfLE ((le_add_of_nonneg_right p.2).trans h.le)
  have v : IsSES (Z.map u) (0 : Z.obj b ⟶ cokernel r) :=
    (s.app a).nine_right (s.app b) t (hx.ses_app' h.le h.ge) (hy.ses_app' h'.le h'.ge)
      (f.asNat.naturality u).symm (g.naturality u).symm
      (f.π_qslot _ _ _ le_rfl).symm (z.eq_of_tgt _ _)
  exact v.isIso_f_iff.mpr z

variable (H : D ⥤ C) [PreservesFiniteLimits H]

theorem sections_bill {F G Z : D} {a : F ⟶ G} {b : G ⟶ Z}
    (s : IsSES a b) (L : Len C ENNReal) :
    L (cokernel (H.map a)) ≤ L (H.obj Z) := by
  have := s.mono
  have h : ExactPair (H.map a) (H.map b) :=
    .of_isKernel (by rw [← H.map_comp,s.zero,H.map_zero])
      (KernelFork.mapIsLimit _ s.isKernel H)
  have : Mono (cokernel.desc _ _ h.zero) :=
    h.sc.exact_iff_mono_cokernel_desc.mp h.exact
  exact L.len_le_of_mono (cokernel.desc _ _ h.zero)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
