module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange.Shelf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange.Slab

/-!
# A market of shelf items
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange

open Flat Filter Mat Real
open scoped Topology ENNReal Classical

variable {J K : Type} [Field K] {A B C D : Shape J} {m : Hub J K}

open Plane Item Finset

private theorem collect {E F : Type*} [SemilatticeSup E] [OrderBot E]
    [SemilatticeSup F] [OrderBot F] (f : E → F) (bot : f ⊥ = ⊥)
    (join : ∀ x y, f (x ⊔ y) = f x ⊔ f y) {I : Type} [Fintype I] (g : I → E) :
    f (univ.sup g) = univ.sup (fun i => f (g i)) :=
  map_finset_sup (⟨⟨f,join⟩,bot⟩ : SupBotHom E F) _ _

variable {e : Axis} {d : ℝ}

structure Tray (m : Hub J K) (e : Axis) (d : ℝ) (I : Type) where
  shape : Shape J
  r : Probe m e d shape
  items : I → Item r

section

variable {G H : Type} [Fintype G] [Fintype H]
variable (X : Tray m e d G) (Y : Tray m e d H)

private def pile (a : G → ℝ) : Item X.r := univ.sup fun i => resize (a i) (X.items i)

private def tab (a) := (pile X a).worth

@[instance_reducible] private def both : Tray m e d (G × H) :=
  ⟨_, X.r.ten Y.r, fun i => (X.items i.1).ten (Y.items i.2)⟩

private theorem pile_mono : Monotone (pile X) :=
  fun _ _ h => sup_mono_fun fun i _ => resize_mono _ (h i)

private theorem pile_sup (a b) : pile X (a ⊔ b) = pile X a ⊔ pile X b := by
  unfold pile
  rw [← sup_sup]
  exact congrArg _ (funext fun _ => (resize_mono _).map_sup _ _)

private theorem tab_stack : Stack (tab X) where
  mono := Item.mono.comp (pile_mono X)
  clip a := by
    have z : pile X 0 = ⊥ := by simp [pile]
    rw [tab,pile_sup,z,sup_bot_eq]; rfl
  hom a c hc := by
    have k : pile X (c • a) = resize c (pile X a) := by
      rw [pile,pile, collect (resize c) (resize_bot _) (fun _ _ => resize_sup ..)]
      exact congrArg _ (funext fun _ => (resize_mul _ hc _).symm)
    rw [tab,tab,k,worth_resize _ hc]
  submod a b := by
    unfold tab; rw [pile_sup]
    exact Item.submod _ _ (pile_mono X inf_le_left) (pile_mono X inf_le_right)

private theorem tab_pair (a : G → ℝ) {b : H → ℝ} (hb : 0 ≤ b) :
    tab (both X Y) (fun k => a k.1 * b k.2) = tab X a * tab Y b := by
  have k : pile (both X Y) (fun k => a k.1 * b k.2) = (pile X a).ten (pile Y b) := by
    have e (p : Item X.r) := collect p.ten p.ten_bot (p.ten_sup) (fun i => resize (b i) (Y.items i))
    unfold pile
    conv_rhs =>
      rw [show Item.ten (univ.sup _) _ = _ from collect (fun p => Item.ten p _)
        (bot_ten _) (fun _ _ => Item.sup_ten ..) _]
    simp_rw [e]
    simp only [both,scale_product _ _ (hb _)]
    exact eq_of_forall_ge_iff fun _ => by simp
  rw [tab,tab,tab,k,worth_ten]

private theorem tab_via {f} (h : X.r.toTester.EqualVia Y.r.toTester f)
    (v : H ≃ G) (e : ∀ i, act f (X.items (v i)).val = (Y.items i).val)
    (a) : tab X a = tab Y (a ∘ v) := by
  refine Item.via _ _ h ?_
  rw [pile,pile,collect Item.val Item.bot Item.sup,collect Item.val Item.bot Item.sup,
    collect (act f) (act_bot _) (act_sup _)]
  apply eq_of_forall_ge_iff
  intro z
  simp only [Finset.sup_le_iff,mem_univ,forall_true_left]
  rw [← v.forall_congr_right]
  simp only [act_resize _ _ (e _),Function.comp_apply]

end

private def counter (m : Hub J K) (e : Axis) (d : ℝ) : Bourse where
  Panel := fun I _ => Tray m e d I
  price := tab
  pair := both
  stack := tab_stack
  factor := tab_pair
  rotate X Y := tab_via (both X Y) (both Y X)
    (Tester.swap X.r.toTester Y.r.toTester) (Equiv.prodComm ..)
    (fun i => ten_swap (X.items i.2).val (Y.items i.1).val)
  assoc X Y Z := tab_via (both (both X Y) Z) (both X (both Y Z))
    (Tester.assoc X.r.toTester Y.r.toTester Z.r.toTester) (Equiv.prodAssoc ..).symm
    (fun i => ten_assoc (X.items i.1).val (Y.items i.2.1).val (Z.items i.2.2).val)

section
variable {I : Type} [Fintype I]

@[instance_reducible] private def focus (X : Tray m e d I) (a : I → ℝ) :
    Tray m e d I := ⟨_,X.r, fun i => resize (a i) (X.items i)⟩

private theorem focused (X : Tray m e d I) {a} (ha : 0 ≤ a) (x) :
    tab (focus X a) x = tab X (a*x) := by
  suffices pile (focus X a) x = pile X (a*x) from congrArg worth this
  unfold pile
  refine congrArg _ (funext fun i => (resize_mul' _ (ha i) _).trans ?_)
  rw [mul_comm,Pi.mul_apply]

end

private theorem slice (X Y : Tray m e d Bool) (p : Profile (tab X ∘ flag))
    (q : Profile (tab Y ∘ flag)) (c) :
    Slice (tab X ∘ flag) (tab Y ∘ flag) c (fun u v => tab (both X Y) (slate c u v)) := by
  apply (counter m e d).slice X Y p q
  intro a b ha hb
  refine ⟨focus X a,focus Y b,focused X ha,focused Y hb, ?_⟩
  intro x
  suffices pile (both (focus X a) (focus Y b)) x = pile (both X Y)
      (fun k => a k.1 * b k.2 * x k) from congrArg worth this
  simp only [pile,both,focus,scale_product _ _ (hb _),
    resize_mul' _ (mul_nonneg (ha _) (hb _)), mul_comm _ (x _)]

variable {r : Probe m e d A} {s : Probe m e d B}

/-- Normalized binary-stack contract. -/
structure Contract (r : Probe m e d A) where
  num : Item r
  base : Item r
  unit : base.worth = 1

namespace Contract

variable (X : Contract r) (Y : Contract s)

@[instance_reducible]
def ten : Contract (r.ten s) :=
  ⟨X.num.ten Y.num,X.base.ten Y.base, by rw [worth_ten,X.unit,Y.unit,one_mul]⟩

def bundle (c) := X.num ⊔ resize c X.base

def fee (c) := (X.bundle c).worth

@[instance_reducible] private def drawer : Tray m e d Bool :=
  ⟨_,r, fun i => if i then X.base else X.num⟩

private theorem two (a) :
    tab X.drawer a = (resize (a false) X.num ⊔ resize (a true) X.base).worth := by
  rw [tab,pile,show univ = ({false,true}:Finset Bool) from by decide]
  simp [drawer]

private theorem fee_eq : X.fee = tab X.drawer ∘ flag := by
  ext; simp [fee,bundle,two,flag]

theorem profile : Profile X.fee := by
  rw [X.fee_eq]
  exact (tab_stack _).profile (by simp [two,X.unit])

theorem slice (c) :
    ∃ H, Slice X.fee Y.fee c H ∧ (X.ten Y).fee c = H 0 0 := by
  have p := X.profile
  have q := Y.profile
  rw [fee_eq] at p q
  rw [X.fee_eq,Y.fee_eq]
  refine ⟨_, Exchange.slice _ _ p q c, ?_⟩
  rw [tab,pile, show univ = ({(false,false),(false,true),(true,false),(true,true)} :
    Finset (Bool × Bool)) by decide]
  simp [slate,fee,bundle,both,drawer,ten]

end Contract
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange
