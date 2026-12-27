module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.QDetect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Descend

/-!
# Returns for a binary cut

If the two-cut sequence is regular and its slot killed by a guard
`g`, construct maps of cost `g` from each single-cut slot to the
slot for their sum. These restrict to increase on their piece and
to zero on the other.

A consequence `Pays` detecting *up to the guard fee* persists on
further slots, even irregular.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.SharedCat
open _root_.CategoryTheory CategoryTheory Limits
open scoped Cut
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C : Type*} [Category* C] [Abelian C]
variable {F G : T ⥤ C} {p q r g : Cut T} {ps qs : List (Cut T)}

namespace QSlot

/-- A return for a pair of restrictions, landing on the first. -/
def Returns {F₁ F₂ : T ⥤ C} (i : F ⟶ F₁) (j : F ⟶ F₂) (g : Cut T) : Prop :=
  ∃ a : Sat F₁ F g.val, a.append i = (Sat.id _).relax g.2 ∧ a.append j = 0

lemma Returns.of_pullback {F₁ F₂ : T ⥤ C} {i : F ⟶ F₁} {j : F ⟶ F₂}
    {m : F₁ ⟶ G} {n : F₂ ⟶ G}
    (h : IsPullback i j m n) (hk : Killed G g) :
    Returns i j g := by
  have he : increase F₁ g ≫ m = 0 ≫ n := by
    rw [zero_comp]
    ext t
    exact (m.naturality _).trans (by change _ ≫ inc G g t = _; rw [hk t, comp_zero]; rfl)
  refine ⟨Sat.ofAsNat' (h.lift _ _ he),?_,?_⟩
  · apply Function.LeftInverse.injective Sat.ofAsNat'_asNat'
    change (Sat.ofAsNat' _).asNat' ≫ i = increase F₁ g
    rw [Sat.asNat'_ofAsNat',IsPullback.lift_fst]
  · apply Function.LeftInverse.injective Sat.ofAsNat'_asNat'
    change (Sat.ofAsNat' _).asNat' ≫ j = 0
    rw [Sat.asNat'_ofAsNat',IsPullback.lift_snd]

lemma returns_pair (h : p+q=r) (hr : Reg (QSlot F [p]) q)
    (hk : Killed (QSlot F [q,p]) g) :
    Returns (shrink F (le_self_add.trans h.le)) (shrink F (le_add_self.trans h.le)) g := by
  subst r
  exact Returns.of_pullback (isPullback_shrink F hr) hk

/-- Vanishing on increases. -/
def Snaps {d : T} (a : Sat F G d) (p : Cut T) : Prop :=
  ∀ x y h, inc F p x ≫ a.app x y h = 0

lemma Snaps.prepend {d} {a : Sat F G d} (hk : Killed F p)
    {H : T ⥤ C} (i : H ⟶ F) :
    Snaps (a.prepend i) p := by
  intro x y h
  rw [Sat.prepend_app, inc, i.naturality_assoc]
  change _ ≫ inc F p x ≫ _ = 0
  rw [hk x,zero_comp,comp_zero]

lemma Snaps.descend {d} {a : Sat (QSlot F ps) (QSlot G ps) d}
    (ha : Snaps a p) (hf : Restr F ps qs) (hg : Restr G ps qs) :
    Snaps (a.descend hf hg) p := by
  intro x y h
  rw [← cancel_epi ((res _ _ _ hf).app _),comp_zero,
    ← Category.assoc,inc,← NatTrans.naturality,Category.assoc,Sat.res_descend,
    ← Category.assoc]
  change (inc _ _ _ ≫ _) ≫ _ = 0
  rw [ha, zero_comp]

lemma Snaps.zero {d} {a : Sat F G d} (ha : Snaps a p)
    {M : C} {x} {z : M ⟶ F.obj x} (hz : z ≫ (π F [p]).app x = 0)
    (y h) :
    z ≫ a.app x y h = 0 := by
  obtain ⟨t,ht⟩ := (π_isProjection F [p] x).factors (a.app x y h) (by
    intro p' hp
    rw [List.mem_singleton.mp hp]
    exact ha ..)
  rw [← ht, ← Category.assoc, hz, zero_comp]

/-- Pay to detect via two cuts. -/
def Pays (F : T ⥤ C) (p q g : Cut T) : Prop :=
  ∃ a b : Sat F F g.val, Snaps a p ∧ Snaps b q ∧ a+b = (Sat.id F).relax g.2

lemma Pays.res (h : Pays (QSlot F ps) p q g) (k : Restr F ps qs) :
    Pays (QSlot F qs) p q g :=
  let ⟨_,_,ha,hb,e⟩ := h
  ⟨_,_,ha.descend k k,hb.descend k k,
   by rw [← Sat.descend_add, e, Sat.descend_relax, Sat.descend_id]⟩

lemma Pays.of_pullback {F₁ F₂ : T ⥤ C} {i : F ⟶ F₁} {j : F ⟶ F₂}
    {m : F₁ ⟶ G} {n : F₂ ⟶ G}
    (h : IsPullback i j m n) (hk : Killed G g)
    (hp : Killed F₁ p) (hq : Killed F₂ q) :
    Pays F p q g := by
  obtain ⟨a,ai,aj⟩ := Returns.of_pullback h hk
  obtain ⟨b,bj,bi⟩ := Returns.of_pullback h.flip hk
  refine ⟨a.prepend i,b.prepend j,Snaps.prepend hp _,Snaps.prepend hq _,?_⟩
  apply Function.LeftInverse.injective Sat.ofAsNat'_asNat'
  apply h.hom_ext <;> ext t
  · rw [NatTrans.comp_app, NatTrans.comp_app, Sat.asNat'_app, Sat.add_app]
    erw [Preadditive.add_comp,Sat.prepend_app,Sat.prepend_app,
      Category.assoc,Category.assoc,← Sat.append_app,← Sat.append_app,ai,bi,
      Sat.zero_app,comp_zero,add_zero]
    exact (i.naturality _).symm
  · rw [NatTrans.comp_app, NatTrans.comp_app, Sat.asNat'_app, Sat.add_app]
    erw [Preadditive.add_comp,Sat.prepend_app,Sat.prepend_app,
      Category.assoc,Category.assoc,← Sat.append_app,← Sat.append_app,aj,bj,
      Sat.zero_app,comp_zero,zero_add]
    exact (j.naturality _).symm

lemma pays_pair (h : p+q=r) (hr : Reg (QSlot F [p]) q)
    (hk : Killed (QSlot F [q,p]) g) :
    Pays (QSlot F [r]) p q g := by
  subst r
  exact Pays.of_pullback (isPullback_shrink F hr) hk (killed F (by simp)) (killed F (by simp))

lemma Pays.zero (h : Pays F p q g)
    {M : C} {x} {z : M ⟶ F.obj x}
    (hp : z ≫ (π F [p]).app x = 0)
    (hq : z ≫ (π F [q]).app x = 0)
    (y) (hle : x + g ≤ y) :
    z ≫ F.map (homOfLE ((le_add_of_nonneg_right g.2).trans hle)) = 0 := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  change z ≫ ((Sat.id F).relax g.2).app x y hle = 0
  rw [← e, Sat.add_app, Preadditive.comp_add, ha.zero hp, hb.zero hq, add_zero]

lemma Pays.zero_slot (h : Pays (QSlot F ps) p q g)
    {M : C} {x} {z : M ⟶ (QSlot F ps).obj x}
    (kp : Restr F ps (p::ps)) (kq : Restr F ps (q::ps))
    (hp : z ≫ (QSlot.res _ _ _ kp).app x = 0)
    (hq : z ≫ (QSlot.res _ _ _ kq).app x = 0)
    (y) (hle : x + g ≤ y) :
    z ≫ (QSlot F ps).map (homOfLE ((le_add_of_nonneg_right g.2).trans hle)) = 0 := by
  rw [res_cons_pi] at hp hq
  exact h.zero hp hq y hle

end QSlot
end BSD.SharedCat

namespace BSD.SharedCat
open _root_.CategoryTheory CategoryTheory Limits
open scoped Cut

lemma QSlot.res_vanish {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C : Type*} [Category* C] [Abelian C] {M : C} {t : T}
    {F : T ⥤ C} {p q r : Cut T} {ps qs rs : List (Cut T)}
    (h : p+q=r) (es : qs = p::ps) (et : rs = r::ps)
    (hr : QSlot.Regular F rs)
    (k : QSlot.Restr F rs qs)
    {a : M ⟶ (QSlot F rs).obj t}
    (ea : a ≫ (QSlot F rs).map (homOfLE (le_add_of_nonneg_right q.2)) = 0) :
    a ≫ (QSlot.res _ _ _ k).app t = 0 := by
  subst qs rs r
  rw [QSlot.res_head k le_self_add]
  have hq : QSlot.Reg (QSlot F ps) q :=
    (hr _ _ (.refl _)).of_le le_add_self
  have := hq.mono_tailTo (p := p) (x := t) le_rfl le_rfl le_rfl le_rfl
  erw [← cancel_mono ((QSlot.tailTo (QSlot F ps) p q _ le_rfl).app t _ le_rfl),zero_comp,
      Category.assoc,QSlot.shrink_tailTo]
  exact ea

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
