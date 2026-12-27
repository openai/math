module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Fix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Algebra
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Pivot


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv

open CategoryTheory BSD.P3.Vol BSD.P3.Paired

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    [HasTower C] [Linear ℝ C] [CostLinear ℝ C] [TowerCost C]
    {r : ℝ} {D : Type*} [Category* D] [Preadditive D]
    {F : LSeries C r ⥤ D} {β γ : Slow}

namespace Slack

/-! ### A single pivot -/

variable {X : LCat C r} {p : X ⟶ X} {s t : Speed}
    {a b : stand X ⟶ stand X}
    {n : Nursery β F X} {g : n.pool ⟶ n.pool}

lemma leg_runup (h : Slack (p - 𝟙 _) β t t) (hr : Reach F)
    (ha : Operates p (geo β t) (geo β t) a)
    (hg : Pools n n p g) :
    Nonempty (Runup (F.map a) g (n.leg t)) := by
  obtain ⟨G,_,hk,rfl⟩ := hr
  exact Single.leg ⟨G, inferInstance, hk⟩ h ha hg

lemma send_runup (h : Slack (p - 𝟙 _) linear s s) (hr : Reach F)
    (hg : Pools n n p g)
    (hb : Operates p (geo linear s) (geo linear s) b) :
    Nonempty (Runup g (F.map b) (n.send h.source s)) := by
  obtain ⟨G,_,hk,rfl⟩ := hr
  exact Single.send ⟨G, inferInstance, hk⟩ h hg hb

end Slack

variable {I : Type*} [AddCommGroup I] [One I]

/-- This pair map induces a homotopy equivalence. -/
abbrev HomotopyComparison {A B : Pair D I} (g : A ⟶ B) : Prop :=
  ∀ x y, ∃ e : HomotopyEquiv (A.complex' x) (B.complex' y),
    e.hom = Pair.complexMap' x y g

variable [F.Additive] {Q : Pair (LCat C r) I} {s t : I → Speed}
    {n : ∀ i, Nursery β F (Q.R i)} {m : ∀ i, Nursery γ F (Q.R i)}

theorem compare_levels (ht : Scheduled Q β t) (hs : Scheduled Q linear s)
    (u : Taken Q n) (hr : Reach F) :
    HomotopyComparison (ht.fixed.leg u) ∧
    HomotopyComparison (u.send hs.fixed hs.nonneg) ∧
    HomotopyComparison (Pair.mapHom F (ht.fixed.fast hs.fixed hs.nonneg)) := by
  obtain ⟨G,_,hk,rfl⟩ := hr
  exact
    let d : Stage C r D := ⟨G,inferInstance,hk⟩
    ⟨fun _ _ => ⟨(hs.rideLeg (d := d) ht u).equiv _ _, rfl⟩,
      fun _ _ => ⟨(hs.rideSend (d := d) u).equiv _ _, rfl⟩,
      fun _ _ => ⟨(hs.ride ht d).equiv _ _, rfl⟩⟩

private lemma cancel {A B Z : Pair D I} {g : A ⟶ B} {k : B ⟶ Z} (z : Sums Z.R)
    (h : HomotopyComparison (g ≫ k)) (h' : HomotopyComparison k) :
    HomotopyComparison g := by
  intro x y
  obtain ⟨d,hd⟩ := h x z
  obtain ⟨e,he⟩ := h' y z
  let a := Pair.complexMap' x y g
  have eq : d.hom = a ≫ e.hom := by
    rw [hd, he]
    exact (Pair.complexMap'_comp ..).symm
  let v := d.trans e.symm
  let p : Homotopy v.hom a :=
    (Homotopy.ofEq ((congrArg (· ≫ e.inv) eq).trans (Category.assoc ..))).trans
      (e.homotopyHomInvId.compLeftId a)
  exact ⟨⟨a, v.inv, (p.symm.compRight v.inv).trans v.homotopyHomInvId,
      (p.symm.compLeft v.inv).trans v.homotopyInvHomId⟩, rfl⟩

/-- Comparison of unions via a common exponential realization. -/
theorem Taken.relay_equiv (u : Taken Q n) (v : Taken Q m)
    (e : β.val.val < γ.val.val)
    (hs : Scheduled Q linear s) (hr : Reach F)
    (z : Sums (hs.fixed.pair.map F).R) :
    HomotopyComparison (u.relay v hs.nonneg e) := by
  refine cancel z ?_ (compare_levels (hs.temper γ) hs v hr).2.1
  rw [relay_send]
  exact (compare_levels (hs.temper β) hs u hr).2.1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv
