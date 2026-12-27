module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Fusion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.SatAdd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Spot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Splice.White
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.StripTest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.Unary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Kernel

/-!
# Existence and decomposition for tensor-built splices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat _root_.CategoryTheory CategoryTheory CategoryTheory.Limits Function
open scoped BSD.SharedCat.Cut

namespace BSD.P3.Patch

universe u v w z
open Space
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {I : Type}

open BSD.P2
variable {P : Type*} [Category* P] [Preadditive P] {N : Net I T}
variable {F G H : T ⥤ C ⥤ Obj P}
variable {u : Skylight N F} {v : Skylight N G} {w : Skylight N H}
variable {s : Type} [Fintype s] [DecidableEq s]
variable {B : Grid I N.P s}
variable [Finite I]

/-- Patching theorem: existence for grids built from unary ones. -/
theorem Skylight.exists_splice (u : Skylight N F) (hb : B.Built) :
    ∃ (G : T ⥤ C ⥤ Obj P) (v : Skylight N G), Nonempty (Splice u v B) := by
  induction hb generalizing F with
  | @one s' _ _ =>
    obtain ⟨G,f,h⟩ := exists_patch u (Grid.Clears.one (s := s') (k := 0))
    obtain ⟨v,η,-⟩ := Splice.assemble Grid.Clears.one f h (fun r => (h r).one_win)
    exact ⟨G,v,⟨η⟩⟩
  | unary hi =>
    classical
    obtain ⟨k,hk⟩ := hi.clear
    obtain ⟨G,f,h⟩ := exists_patch u hk
    obtain ⟨v,η,-⟩ := Splice.assemble hk f h (fun r =>
      (h r).unary_win hi (fun _ he => Pi.single_eq_of_ne he _))
    exact ⟨G,v,⟨η⟩⟩
  | tensor _ _ ih jh =>
    obtain ⟨G,v,⟨θ⟩⟩ := jh u
    obtain ⟨H,w,⟨η⟩⟩ := ih v
    obtain ⟨ζ,-⟩ := η.tensor θ
    exact ⟨H,w,⟨ζ⟩⟩
  | reindex _ e ih =>
    obtain ⟨G,v,⟨θ⟩⟩ := ih u
    exact ⟨G,v,⟨θ.permute e⟩⟩

namespace Splice
variable {t : Type} [Fintype t] [DecidableEq t] {D : Grid I N.P t}

/-- Factor a splice through the inner grid (the second factor here), if
that factor is tensor-built. -/
theorem split (ζ : Splice u w (B.tensor D)) (hd : D.Built) :
    ∃ (G : T ⥤ C ⥤ Obj P) (v : Skylight N G) (θ : Splice u v D)
      (η : Splice v w B), Stitch η θ ζ (Equiv.refl _) := by
  obtain ⟨G,v,⟨θ⟩⟩ := u.exists_splice hd
  exact ⟨G,v,θ,Stitch.peel θ ζ (Equiv.refl _) rfl⟩

theorem of_permute {e : s ≃ t} (η : Splice u v (B.reindex e)) :
    Nonempty (Splice u v B) := by
  have := η.permute e.symm
  rw [Grid.reindex_symm] at this
  exact ⟨this⟩

end Splice

/-- Invariant propagation along tensor-built splices, by reduction
to unary splices and identity-grid splices. -/
theorem Splice.preserves
    (Q : ∀ {D : T ⥤ C ⥤ Obj P}, Skylight N D → Prop)
    (one : ∀ {F G} {u : Skylight N F} {v : Skylight N G} {s : Type} [Fintype s] [DecidableEq s],
      Splice u v (1 : Grid I N.P s) → Q u → Q v)
    (unary : ∀ {F G} {u : Skylight N F} {v : Skylight N G} {s : Type} [Fintype s] [DecidableEq s]
      {B : Grid I N.P s} {i}, B.Unary i → Splice u v B → Q u → Q v)
    (η : Splice u v B) (hb : B.Built) : Q u → Q v := by
  induction hb generalizing F G with
  | one => exact one η
  | unary hi => exact unary hi η
  | tensor _ hd ih jh =>
    obtain ⟨_,_,θ,ζ,-⟩ := η.split hd
    exact fun h => ih ζ (jh θ h)
  | reindex _ _ ih =>
    obtain ⟨ζ⟩ := η.of_permute
    exact ih ζ


namespace Splice
variable (η : Splice u v B) (is : List I)

include η
/-- If the necessary clearances miss the active loci, simply use étale coordinates. -/
theorem spotlight_etale {k} (hk : B.Clears k) (hl : Grid.Clears B⁻¹ k)
    (hz : ∀ i ∈ is, k i = 0) :
    Nonempty (Spotlight u v s is) := by
  refine ⟨{
    k := k
    free := hz
    forward := fun a => TowerSat.ofSat _ (η.out k hk a)
    reverse := fun a => TowerSat.ofSat _ (η.back k hl a)
    forward_lit := fun a _ _ _ i => (η.respects_out k hk a).slot i
    reverse_lit := fun a _ _ _ i => (η.respects_back k hl a).slot i
    round := ?_
  }⟩
  apply TowerSat.ext
  intro n
  let p := QSlot.Live.level F (is.map N.c) n
  let q := QSlot.Live.level G (is.map N.c) n
  simp only [TowerSat.atLevel, TowerSat.slot_sum, TowerSat.slot_comp _ _ q p q,
    TowerSat.slot_ofSat]
  simp_rw [← Sat.comp_qslot]
  rw [← Sat.sum_qslot, out_back, Sat.relax_qslot, Sat.id_qslot]
  rfl

omit η [Finite I] in
private theorem rel_comm {f : F ⟶ G} {x : End F} {y : End G} (h : x ≫ f = f ≫ y)
    (c : Cut T) :
    ((Sat.ofNat f).relax c.2).prepend x = ((Sat.ofNat f).relax c.2).append y := by
  apply Sat.ext
  intro a b w
  have e := NatTrans.congr_app h a
  simp only [NatTrans.comp_app] at e
  rw [Sat.prepend_app, Sat.append_app, Sat.relax_app, Sat.ofNat_app, ← Category.assoc,
    e, Category.assoc, Category.assoc, y.naturality]

omit η [Finite I] [DecidableEq s] in
private theorem rel_sum (p : Parts (fun _ : s => F) G) (c : Cut T) :
    ∑ a, ((Sat.ofNat (p.π a)).relax c.2).comp ((Sat.ofNat (p.ι a)).relax c.2) =
      (Sat.id _).relax (add_nonneg c.2 c.2) := by
  have he := p.total (s := Finset.univ) (by simp)
  simp_rw [Sat.relax_comp]
  refine testMap_ext fun r => ?_
  apply Map.ext; intro x
  have w := Map.congr_fun (congrArg (testNat · (Obj.eval r)) he) x
  simp [testNat_sum, testNat_comp, Map.sum_apply] at w
  simp [testMap_sum, testMap_relax, testMap_comp, Map.sum_apply, ← map_sum, w]

theorem spotlight_strip {i} (h : B.Unary i) (hi : i ∈ is) :
    Nonempty (Spotlight u v s is) := by
  let w := η.strip i h
  have sub : [N.c i] ⊆ is.map N.c := by
    intro _ h; rw [List.mem_singleton.mp h]; exact List.mem_map_of_mem hi
  refine ⟨{
    k := 0
    free := fun _ _ => rfl
    forward := fun a => ((w.towerπ a).widen sub).relax (N.cost 0).2
    reverse := fun a => ((w.towerι a).widen sub).relax (N.cost 0).2
    forward_lit := fun a _ q p j qj pj x =>
      rel_comm (w.act_π (p.subset sub) (q.subset sub) j pj qj x a) (N.cost 0)
    reverse_lit := fun a _ p q j pj qj x =>
      rel_comm (w.act_ι (p.subset sub) (q.subset sub) j pj qj x a) (N.cost 0)
    round := ?_
  }⟩
  apply TowerSat.ext
  intro n
  let p := QSlot.Live.level F (is.map N.c) n
  let q := QSlot.Live.level G (is.map N.c) n
  simp only [TowerSat.atLevel, TowerSat.slot_sum, TowerSat.slot_comp _ _ q p q]
  exact rel_sum (w.parts _ (p.subset sub) (q.subset sub)) (N.cost 0)

/-- For any active set there is a spotlight, i.e., comparison costing
only spectator shifts. -/
theorem spotlight (hb : B.Built) : Nonempty (Spotlight u v s is) := by
  induction hb generalizing F G with
  | one =>
    exact η.spotlight_etale is (k := 0) .one (by rw [inv_one]; exact .one) (fun _ _ => rfl)
  | @unary _ _ _ _ i h =>
    by_cases hi : i ∈ is
    · exact η.spotlight_strip is h hi
    classical
    obtain ⟨k,hk⟩ := h.clear
    obtain ⟨l,hl⟩ := h.inv.clear
    refine η.spotlight_etale is (hk.mono le_sup_left) (hl.mono le_sup_right) ?_
    intro j hj
    have ne : j ≠ i := by rintro rfl; contradiction
    simp [ne]
  | tensor _ hd ih jh =>
    obtain ⟨_,_,θ,ζ,-⟩ := η.split hd
    obtain ⟨x⟩ := ih ζ
    obtain ⟨y⟩ := jh θ
    exact ⟨(y.trans x).reindex (Equiv.prodComm ..)⟩
  | reindex _ e ih =>
    obtain ⟨ζ⟩ := η.of_permute
    obtain ⟨x⟩ := ih ζ
    exact ⟨x.reindex e⟩

end Splice
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
