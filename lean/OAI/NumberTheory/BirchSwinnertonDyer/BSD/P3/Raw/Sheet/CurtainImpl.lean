module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Portal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Tests
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Trim

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Raw.Sheet
open P2 P4 Common

variable {C : Context} {v : Place ℚ} {y : ℝ} {α : Type*} {z : GQ → α}

open Stars

private lemma detect_system {D : Type*} [Category* D]
    {F : Wheel C (.laur v) ⥤ D} (sd : Subdivision F)
    {a : Wheel C (.laur v)} (leaf : a.val.Leaf y) (hz : IsLocallyConstant z)
    {X : D} {f g : X ⟶ F.obj a}
    (check : ∀ (b : Wheel C (.laur v)) (le : a ≤ b),
      b.val.root = a.val.root → b.val.face = a.val.face →
      b.val.wind y ≤ a.val.wind y →
      ∀ h, (∀ k, b.val.wind y k ≠ 0 → z k = z h) →
      f ≫ F.map (homOfLE le) = g ≫ F.map (homOfLE le)) : f = g := by
  classical
  suffices aux : ∀ s : Finset α, (s : Set α) ⊆ Set.range z →
      ∀ (b : Wheel C (.laur v)) (le : a ≤ b),
      b.val.root = a.val.root → b.val.face = a.val.face →
      b.val.wind y ≤ a.val.wind y →
      (∀ k, b.val.wind y k ≠ 0 → z k ∈ s) →
      f ≫ F.map (homOfLE le) = g ≫ F.map (homOfLE le) by
    simpa using aux hz.range_finite.toFinset (by simp) a le_rfl rfl rfl le_rfl (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ b le r e w m
    exact check b le r e w 1 fun k hk => (Finset.notMem_empty _ (m k hk)).elim
  | @insert c s _ ih =>
    intro sub b le r e w m
    have hy : b.val.Leaf y := ⟨e.symm ▸ leaf.1, r.symm ▸ leaf.2⟩
    let t : ShardTint (.laur v) :=
      ⟨fun k => z k = c, .laur (hz.comp (· = c))⟩
    let d := t.cut hy
    let hd := t.within hy
    let l : Wheel C (.laur v) := ⟨d.left, hd.left⟩
    let u : Wheel C (.laur v) := ⟨d.right, hd.right⟩
    have lw : l.val.wind y = t.trim (b.val.wind y) := Aster.setWind_wind_self ..
    have uw : u.val.wind y = t.other.trim (b.val.wind y) := Aster.setWind_wind_self ..
    have ul : u.val.wind y ≤ b.val.wind y := uw.le.trans (t.other.trim_le _)
    refine (sd.pullback d hd).hom_ext ?_ ?_ <;>
      rw [arrow, Category.assoc, Category.assoc, ← F.map_comp]
    · obtain ⟨h,hh⟩ := sub (Finset.mem_insert_self c s)
      refine check l (le.trans d.toLeft) r e (lw.le.trans ((t.trim_le _).trans w)) h ?_
      rw [lw,hh]
      intro k hk
      by_contra he
      exact hk (t.trim_neg he _)
    · refine ih (fun _ h => sub (Finset.mem_insert_of_mem h)) u (le.trans d.toRight)
        r e (ul.trans w) ?_
      intro k hk
      have ne : z k ≠ c := fun e => hk (by
        rw [uw]; exact t.other.trim_neg (fun n => n e) _)
      have hk' : b.val.wind y k ≠ 0 := ne_of_gt
        ((lt_of_le_of_ne (Window.zero_le _) hk.symm).trans_le (ul k))
      exact (Finset.mem_insert.mp (m k hk')).resolve_left ne

lemma deck_detect_impl {D : Sheet C} {A : Primary} {a : Spokes}
    {c p n} {X : C.R.sat.RAb}
    {f g : X ⟶ ((D.deck a A c p n).band v).L}
    (ha : Valid C a) (hy : a.Leaf y)
    (hz : IsLocallyConstant z)
    (check : ∀ b : Spokes, Valid C b → a ≤ b →
      b.root = a.root → b.face = a.face → b.spoke y ≤ a.spoke y →
      ∀ h, (∀ k, b.wind y k ≠ 0 → z k = z h) →
      let t := ((D.deckRes D a b A c c p n).localMap v).mapL
      f ≫ t = g ≫ t) : f = g := by
  have := D.isIso_portal ha A c p n
  let r := ((inv (D.portal a A c p n)).localMap v).mapL
  have rr : r ≫ ((D.portal a A c p n).localMap v).mapL = 𝟙 _ := by
    unfold r
    rw [← Wide.Band.Hom.mapL_comp, ← Wide.Hom.localMap_comp, IsIso.inv_hom_id]
    simp
  suffices h : f ≫ r = g ≫ r by
    rw [← Category.comp_id f, ← rr, ← Category.assoc, h, Category.assoc, rr, Category.comp_id]
  refine detect_system (D.subdivisionV (.laur v) (A.obj.floe p n))
    (a := ⟨a,ha.ok v⟩) hy hz ?_
  intro b le rt face wind h cond
  have := D.isIso_portal b.valid A c p n
  have sq :
      inv (D.portal a A c p n) ≫ D.shift D a b.val _ =
        D.deckRes D a b.val A c c p n ≫ inv (D.portal b.val A c p n) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, portal_res ⟨le_rfl,le,ha,b.valid⟩ rt.symm le_rfl,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  change (f ≫ r) ≫ ((D.shift D a b.val _).localMap v).mapL =
    (g ≫ r) ≫ ((D.shift D a b.val _).localMap v).mapL
  unfold r
  rw [Category.assoc, Category.assoc, ← Wide.Band.Hom.mapL_comp,
    ← Wide.Hom.localMap_comp, sq, Wide.Hom.localMap_comp, Wide.Band.Hom.mapL_comp,
    ← Category.assoc, check _ b.valid le rt face wind h cond, Category.assoc]

end BSD.P3.Raw.Sheet

end OAI.NumberTheory.BirchSwinnertonDyer
