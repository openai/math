module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Deck
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Clear

/-!
# Paid separators

`Panel`: page cut with restrictions to its pieces. `Split`: maps splitting
those restrictions, up to paying one fee, on a given system of slots. We
construct a split for a sum of pairwise regular pieces, given a guard
killing the pairwise overlaps.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide

open _root_.CategoryTheory CategoryTheory Limits SharedCat QSlot
open scoped Cut

variable {ι T C : Type*} [AddCommGroup T] [Preorder T]

variable (ι T) in
structure Panel where
  page : Cut T
  leaf : ι → Cut T
  le i : leaf i ≤ page
  fee : Cut T

namespace Panel

variable (P : Panel ι T)

theorem read (i : ι) : Press [P.page] [P.leaf i] := .single (P.le i)

variable [Fintype ι] [IsOrderedAddMonoid T] [Category* C] [Abelian C]

structure Split (Y : Deck T C) where
  sep (i : ι) : Sat (Y.slot [P.leaf i]) (Y.slot [P.page]) P.fee
  reg : Reg (Y.slot [P.page]) P.fee
  hit i x y h :
    (sep i).app x y h ≫ (Y.drop (P.read i)).app y =
      (Y.slot [P.leaf i]).map (homOfLE ((le_add_of_nonneg_right P.fee.2).trans h))
  miss {i j} : i ≠ j → ∀ x y h, (sep i).app x y h ≫ (Y.drop (P.read j)).app y = 0
  total x y h : ∑ i, (Y.drop (P.read i)).app x ≫ (sep i).app x y h =
      (Y.slot [P.page]).map (homOfLE ((le_add_of_nonneg_right P.fee.2).trans h))

variable {P} {X Y : Deck T C} {a : T}

namespace Split

variable (S : P.Split Y)

include S in
/-- Restriction to the leaves is jointly mono (even upon left exact functors). -/
theorem map_joint {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D)
    [F.Additive] [F.PreservesMonomorphisms] {x} {W : D}
    (f g : W ⟶ F.obj ((Y.slot [P.page]).obj x))
    (h : ∀ i, f ≫ F.map ((Y.drop (P.read i)).app x) =
      g ≫ F.map ((Y.drop (P.read i)).app x)) : f = g := by
  have := S.reg.mono_map (x:=x) (homOfLE (le_add_of_nonneg_right P.fee.2)) le_rfl
  rw [← cancel_mono (F.map ((Y.slot [P.page]).map
    (homOfLE (le_add_of_nonneg_right P.fee.2)))),
    ← S.total x _ le_rfl, F.map_sum, Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [F.map_comp, ← Category.assoc, h, Category.assoc]

include S in
theorem joint {x} {W : C} (f g : W ⟶ (Y.slot [P.page]).obj x)
    (h : ∀ i, f ≫ (Y.drop (P.read i)).app x = g ≫ (Y.drop (P.read i)).app x) : f = g :=
  S.map_joint (𝟭 C) _ _ h

include S in
theorem dip_ext (f g : Sat (X.slot [P.page]) (Y.slot [P.page]) a)
    (h : ∀ i, dip (P.read i) f = dip (P.read i) g) : f = g :=
  Sat.ext fun _ _ _ => S.joint _ _ fun i => by rw [← dip_app, h, dip_app]

variable (f : ∀ i, Sat (X.slot [P.leaf i]) (Y.slot [P.leaf i]) a)

def assemble : Sat (X.slot [P.page]) (Y.slot [P.page]) (a + P.fee) :=
  ∑ i, ((f i).comp (S.sep i)).prepend (X.drop (P.read i))

theorem dip_assemble (i : ι) :
    dip (P.read i) (S.assemble f) = (f i).relax (le_add_of_nonneg_right P.fee.2) := by
  refine (dip_eq ..).mpr fun x y h => ?_
  rw [assemble, Sat.sum_app, Preadditive.sum_comp, Fintype.sum_eq_single i]
  · rw [Sat.prepend_app, Sat.comp_app', Category.assoc, Category.assoc, S.hit, Sat.post]; rfl
  · intro j hj
    rw [Sat.prepend_app, Sat.comp_app', Category.assoc, Category.assoc, S.miss hj,
      comp_zero, comp_zero]

end Split

section

open P2

variable {I D : Type*} [Category* D] [Abelian D] {Z : Deck T (Chart I ⥤ C)}
  (S : P.Split Z) (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]

def Split.push : P.Split (Z.push F) :=
  let G := (Functor.whiskeringRight (Chart I) C D).obj F
  { sep i := (S.sep i).push F
    reg x := by
      have := S.reg x
      exact inferInstanceAs (Mono (G.map (inc (Z.slot [P.page]) P.fee x)))
    hit i x y h := (G.map_comp ..).symm.trans (congrArg G.map (S.hit i x y h))
    miss ne x y h := (G.map_comp ..).symm.trans
      ((congrArg G.map (S.miss ne x y h)).trans (G.map_zero _ _))
    total x y h := by
      have := G.additive_of_preserves_binary_products
      have e := congrArg G.map (S.total x y h)
      rw [G.map_sum] at e
      exact (Finset.sum_congr rfl fun i _ => (G.map_comp ..).symm).trans e }

end

/-! ## Splitting by a guard -/

open Finset

section
omit [Fintype ι]

omit [Abelian C] in
private theorem reg_sum {A : T ⥤ C} (f : ι → Cut T)
    (s : Finset ι) (h : ∀ i ∈ s, Reg A (f i)) : Reg A (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact reg_zero _
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (mem_insert_of_mem hj))

omit [Abelian C] in
private theorem slide_sum {A : T ⥤ C} (f : ι → Cut T) (w : Cut T)
    (s : Finset ι) (h : ∀ i ∈ s, Sat.Slides A ((w : T) - f i) (f i)) :
    Sat.Slides A (s.card • (w : T) - ((∑ i ∈ s, f i : Cut T) : T)) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, card_empty, zero_smul]
    exact .nonneg _ (by simp) _
  | @insert i s hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, add_comm s.card, add_smul, one_smul]
    rw [show ∀ a b : Cut T, ((a+b : Cut T) : T) = a+b from fun _ _ => rfl, add_sub_add_comm]
    exact (h i (by simp)).add (ih fun j hj => h j (mem_insert_of_mem hj))

private theorem joint_sum (A : T ⥤ C) (v : ι → Cut T)
    (reg : Pairwise fun i j => Reg (QSlot A [v i]) (v j))
    (s : Finset ι) {p : Cut T} (e : p = ∑ i ∈ s, v i) {x : T} {W : C}
    (f g : W ⟶ ((Deck.plain A).slot [p]).obj x)
    (h : ∀ i ∈ s, ∀ l : Press [p] [v i],
      f ≫ ((Deck.plain A).drop l).app x = g ≫ ((Deck.plain A).drop l).app x) :
    f = g := by
  classical
  let Y := Deck.plain A
  induction s using Finset.induction_on generalizing p with
  | empty =>
    rw [sum_empty] at e; subst p
    have z : (Y.slot [0]).map (𝟙 x) = 0 :=
      (Y.killed List.mem_cons_self).eq_zero _ (by simp)
    rw [CategoryTheory.Functor.map_id] at z
    exact (IsZero.iff_id_eq_zero _ |>.mpr z).eq_of_tgt _ _
  | @insert i s hi ih =>
    let q := ∑ j ∈ s, v j
    rw [sum_insert hi] at e; subst p
    have pb := Deck.plain_joins A (p:=v i) (q:=q) <|
      reg_sum _ _ fun j hj => reg (ne_of_mem_of_not_mem hj hi).symm
    unfold Deck.Joins at pb
    refine (pb.map ((evaluation _ _).obj x)).hom_ext (h i (by simp) .left) ?_
    change f ≫ ((Deck.plain A).drop .right).app x = g ≫ ((Deck.plain A).drop .right).app x
    apply ih rfl
    intro j hj l
    rw [Category.assoc, Category.assoc, Deck.chain_app]
    exact h j (mem_insert_of_mem hj) (Press.right.trans l)

end

private theorem tail_read (A : T ⥤ C) {p q r : Cut T} (l : p ≤ r) (u : r ≤ p + q)
    (x y : T) (h) :
    (tailTo A p q r u).app x y h ≫ ((Deck.plain A).drop (.single l)).app y =
      ((Deck.plain A).slot [p]).map (homOfLE ((le_add_of_nonneg_right q.2).trans h)) := by
  rw [← cancel_epi (((Deck.plain A).drop (.single l)).app x), ← Category.assoc]
  change ((shrink A l).app _ ≫ _) ≫ _ = _
  rw [shrink_tailTo]
  exact ((Deck.plain A).drop (.single l)).naturality _

/-- Make a separator by sliding past all other leaves and then including
the paid tail into page. -/
private theorem exists_sep (A : T ⥤ C) (w : Cut T)
    (page : P.page = ∑ i, P.leaf i)
    (fee : Fintype.card ι • w ≤ P.fee)
    (reg : Pairwise fun i j => Reg (QSlot A [P.leaf i]) (P.leaf j))
    (guard : Pairwise fun i j => Killed (QSlot A [P.leaf j,P.leaf i]) w)
    (i : ι) :
    let Y := Deck.plain A
    ∃ s : Sat (Y.slot [P.leaf i]) (Y.slot [P.page]) P.fee,
      (∀ x y h, s.app x y h ≫ (Y.drop (P.read i)).app y =
        (Y.slot [P.leaf i]).map (homOfLE ((le_add_of_nonneg_right P.fee.2).trans h))) ∧
      (∀ j, i ≠ j → ∀ x y h, s.app x y h ≫ (Y.drop (P.read j)).app y = 0) := by
  classical
  intro Y
  let v := P.leaf i
  let s := univ.erase i
  let q := ∑ j ∈ s, P.leaf j
  have e : v + q = P.page := (univ.add_sum_erase P.leaf (mem_univ i)).trans page.symm
  have fee' : s.card • (w : T) ≤ P.fee := by
    calc
      _ ≤ Fintype.card ι • (w : T) := nsmul_le_nsmul_left w.2 s.card_le_univ
      _ ≤ _ := fee
  have slide : Sat.Slides (Y.slot [v]) ((P.fee : T) - q) q :=
    (slide_sum _ w s fun j hj => .of_killed (reg (mem_erase.mp hj).1.symm)
      (guard (mem_erase.mp hj).1.symm)).relax (by gcongr)
  refine ⟨(slide.sat.comp (tailTo A v q _ e.ge)).relax (sub_add_cancel ..).le, ?_, ?_⟩
  · intro x y h
    rw [Sat.relax_app, Sat.comp_app', Category.assoc, tail_read A (P.le i)]
    exact (slide.refines x _ le_rfl).post_eq _ (by rw [add_assoc, sub_add_cancel]; exact h)
  · intro j ne x y h
    have l : q ≤ P.page := le_add_self.trans e.le
    have m : P.leaf j ≤ q := single_le_sum (fun _ _ => zero_le)
      (mem_erase.mpr ⟨ne.symm, mem_univ j⟩)
    rw [Sat.relax_app, Sat.comp_app', Category.assoc,
      ← Y.chain_app (.single l) (.single m)]
    change _ ≫ _ ≫ (shrink A l).app y ≫ _ = _
    rw [tailTo_shrink_zero_assoc, zero_comp, comp_zero]

theorem nonempty_split (A : T ⥤ C) (w : Cut T)
    (page : P.page = ∑ i, P.leaf i)
    (fee : Fintype.card ι • w ≤ P.fee)
    (reg : Pairwise fun i j => Reg (QSlot A [P.leaf i]) (P.leaf j))
    (guard : Pairwise fun i j => Killed (QSlot A [P.leaf j,P.leaf i]) w)
    (reg' : Reg (QSlot A [P.page]) P.fee) :
    Nonempty (P.Split (Deck.plain A)) := by
  choose sep hit miss using exists_sep A w page fee reg guard
  refine ⟨⟨sep, reg', hit, fun {i j} => miss i j, ?_⟩⟩
  intro x y h
  apply joint_sum A _ reg _ page
  intro i _ l
  rw [Preadditive.sum_comp, Fintype.sum_eq_single i]
  · rw [Category.assoc, hit, NatTrans.naturality]
  · intro j hj; rw [Category.assoc, miss j i hj, comp_zero]

/-! ## Assembly against pin-compatible data -/

omit [Fintype ι] [IsOrderedAddMonoid T] in
lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Press.thin {p q : Cut T} (le : q ≤ p) {ps : List (Cut T)} :
    Press (p::ps) (q::ps) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact ⟨_, List.mem_cons_self, le⟩
  · exact ⟨r, List.mem_cons_of_mem _ hr, le_rfl⟩

/-- If leaf data admit a common lift upon restriction by a pin, then
their paid sum (separator assembly) vanishes on that pin — provided
the pin is within the separating fee.
-/
theorem Split.short (S : P.Split Y) {k : Cut T} (hk : k ≤ P.fee)
    {W : C} {x y : T} (h : x + P.fee ≤ y)
    (t : ∀ i, W ⟶ (Y.slot [P.leaf i]).obj x)
    (b : W ⟶ (Y.slot [P.page,k]).obj x)
    (hb : ∀ i, b ≫ (Y.drop (.thin (P.le i))).app x =
      t i ≫ (Y.drop .head).app x) :
    ∑ i, t i ≫ (S.sep i).app x y h ≫ (Y.drop .head (qs:=[P.page,k])).app y = 0 := by
  have kz : Killed (Y.slot [P.page,k]) k := Y.killed (by simp)
  have fac (i : ι) : ∃ a : (Y.slot [P.leaf i,k]).obj x ⟶ (Y.slot [P.page,k]).obj y,
      (Y.drop .head).app x ≫ a = (S.sep i).app x y h ≫ (Y.drop .head).app y := by
    apply (Y.quot .head x).factors
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [Y.killed List.mem_cons_self, zero_comp]
    · obtain rfl := List.mem_singleton.mp hp
      exact kz.comp_zero ((S.sep i).append _) x y h
  choose a ha using fac
  have z : ∑ i, (Y.drop (.thin (P.le i))).app x ≫ a i = 0 := by
    rw [← cancel_epi ((Y.drop .head).app x), comp_zero, Preadditive.comp_sum]
    calc
      _ = (∑ i, (Y.drop (P.read i)).app x ≫ (S.sep i).app x y h) ≫
          (Y.drop .head).app y := by
            rw [Preadditive.sum_comp]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Y.chain_app_assoc, ← Y.chain_app (P.read i) .head, Category.assoc, ha,
              Category.assoc]
      _ = _ := by
        rw [S.total, NatTrans.naturality, (kz.mono hk).eq_zero _ h, comp_zero]
  calc
    _ = b ≫ ∑ i, (Y.drop (.thin (P.le i))).app x ≫ a i := by
      rw [Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← ha, ← Category.assoc, ← hb, Category.assoc]
    _ = _ := by rw [z, comp_zero]

namespace Split

/-- One term of assembly, followed by restriction at the target. -/
def packet (S : P.Split Y) (k : Cut T) (i : ι)
    (f : Sat (X.slot [P.leaf i]) (Y.slot [P.leaf i]) a) :
    Sat (X.slot [P.page]) (Y.slot [P.page,k]) (a + P.fee) :=
  ((f.comp (S.sep i)).prepend (X.drop (P.read i))).append (Y.drop .head)

/-- Sensor test: with natural multipliers, vanishing of the pin-restricted sum. -/
def Null (S : P.Split Y) (k : Cut T) (u : ι → ℕ)
    (f : ∀ i, Sat (X.slot [P.leaf i]) (Y.slot [P.leaf i]) a) : Prop :=
  ∑ i, u i • S.packet k i (f i) = 0

end Split
end Panel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide
