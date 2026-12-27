module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Skylight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Pull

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
variable {U : Type} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]

variable (τ : TMap T U)

namespace Net

variable (N : Net I T)

/-- Push the cuts by an affine map. -/
abbrev push : Net I U := ⟨N.P, fun i => τ.cut (N.c i)⟩

theorem map_subcost (A k) :
    τ.cut (N.subcost A k) = (N.push τ).subcost A k := by
  simp [subcost]

theorem map_box (L k) :
    (N.box L k).map τ.cut = (N.push τ).box L k := by
  simp [box, Function.comp_def]

variable [Finite I]

theorem map_cost (k) : τ.cut (N.cost k) = (N.push τ).cost k :=
  N.map_subcost ..

theorem map_off (A k) : τ.cut (N.off A k) = (N.push τ).off A k := by
  apply add_right_cancel (b := τ.cut (N.subcost A k))
  rw [← map_add, off_add_subcost, map_subcost, off_add_subcost, map_cost]

theorem lin_cost (k) : τ.lin (N.cost k) = (N.push τ).cost k :=
  congrArg Subtype.val (N.map_cost τ k)

theorem add_cost (k x) : τ (x + N.cost k) = τ x + (N.push τ).cost k := by
  rw [τ.add, lin_cost]

end Net

variable {D : Type*} [Category* D]
variable {F G : U ⥤ C ⥤ D}
variable {a b : Cut T}


private theorem iso_app {e : U} (f : Sat F G e) (hf : IsIso f.asNat)
    {x y : U} (h : x + e = y) : IsIso (f.app x y h.le) := by
  subst y
  exact inferInstanceAs (IsIso (f.asNat.app x))

theorem NatDuration.reindex {f : F ⟶ F} (h : NatDuration f (τ.cut b)) :
    NatDuration (CategoryTheory.Functor.whiskerLeft τ.functor f) b := by
  obtain ⟨g, hg, rfl⟩ := h
  have e (x) : τ x + -(τ.cut b).val = τ (x + -b.val) := by
    rw [τ.add, map_neg]
    rfl
  let g' : Sat (τ.functor ⋙ F) (τ.functor ⋙ F) (-b.val) :=
    g.reindex τ.functor (fun x => (e x).le)
  refine ⟨g', ?_, rfl⟩
  have iso (x) : IsIso (g'.asNat.app x) := iso_app g hg (e x)
  exact NatIso.isIso_of_isIso_app _

theorem NatDuration.of_iso {F G : T ⥤ C ⥤ D} (e : F ≅ G)
    {f : G ⟶ G} (h : NatDuration f b) : NatDuration (e.hom ≫ f ≫ e.inv) b := by
  obtain ⟨g, hg, rfl⟩ := h
  let g' := (g.append e.inv).prepend e.hom
  refine ⟨g', ?_, rfl⟩
  have iso (x) : IsIso (g'.asNat.app x) := by
    have := iso_app g hg (x := x) rfl
    exact inferInstanceAs (IsIso (e.hom.app x ≫ g.app x _ le_rfl ≫ e.inv.app _))
  exact NatIso.isIso_of_isIso_app _

variable [Abelian D]

private theorem transfer_aux {f : TowerEnd F [τ.cut a]}
    (h : LevelDuration f (τ.cut b))
    (n) (ps : List (Cut U)) (he : ps = QSlot.level [τ.cut a] n)
    (hl : QSlot.Live F [τ.cut a] ps) :
    NatDuration (TowerEnd.slot ps hl f) (τ.cut b) := by
  subst ps
  exact h n

theorem LevelDuration.pull {f : TowerEnd F [τ.cut a]}
    (h : LevelDuration f (τ.cut b)) : LevelDuration (TowerEnd.pull τ F [a] f) b := by
  intro n
  change NatDuration (TowerEnd.atLevel n _) b
  rw [TowerEnd.atLevel_pull]
  exact NatDuration.of_iso (QSlot.reindex ..) (NatDuration.reindex τ
    (transfer_aux τ h n _ (QSlot.map_level τ [a] n) _))

namespace Skylight

variable (N : Net I T)

/-- Pull back window structure. -/
def pull (s : Skylight (N.push τ) F) : Skylight N (τ.functor ⋙ F) where
  op i := (TowerEnd.pull τ F [N.c i]).comp (s.op i)
  dur i := LevelDuration.pull τ (s.dur i)
  joint i j x y := TowerEnd.Comm.pull τ (s.joint i j x y)
  box i L h k := by
    refine QSlot.Reg.of_iso (QSlot.Reg.reindex τ ?_) (QSlot.reindex ..).symm
    rw [N.map_box τ]
    exact s.box i L h k

theorem op_pull (s : Skylight (N.push τ) F) (i x) :
    (pull τ N s).op i x = TowerEnd.pull τ F [N.c i] (s.op i x) := rfl

@[reassoc] theorem pull_hom_app (s : Skylight (N.push τ) F) (i x)
    {ps} (h : QSlot.Live F [(N.push τ).c i] (ps.map τ.cut)) (u : T) :
    TowerEnd.app ps (QSlot.Live.reindex τ (ps := [N.c i]) h) u ((pull τ N s).op i x) ≫
      (QSlot.reindex F ps τ).hom.app u =
      (QSlot.reindex F ps τ).hom.app u ≫ TowerEnd.app _ h (τ u) (s.op i x) :=
  TowerEnd.pull_hom_app τ _ h u

section

variable {s : Skylight (N.push τ) F} {t : Skylight (N.push τ) G}
variable {e : U} {f : Sat F G e}

private theorem respects_at_level_app (hf : s.Respects t f)
    (i n x) (ps : List (Cut U)) (he : ps = QSlot.level [(N.push τ).c i] n)
    (h : QSlot.Live F [(N.push τ).c i] ps)
    (k : QSlot.Live G [(N.push τ).c i] ps)
    (u v : U) (w) :
    TowerEnd.app ps h u (s.op i x) ≫ (f.qslot ps).app u v w =
      (f.qslot ps).app u v w ≫ TowerEnd.app ps k v (t.op i x) := by
  subst ps
  exact congrArg (fun g => g.app u v w) (hf i n x)

theorem Respects.reindex (hf : s.Respects t f) {d : T}
    (hd : ∀ x, τ x + e ≤ τ (x + d)) :
    (pull τ N s).Respects (pull τ N t) (f.reindex τ.functor hd) := by
  intro i n x
  let ps := QSlot.level [N.c i] n
  let h := TowerEnd.liveLevel τ F [N.c i] n
  let k := TowerEnd.liveLevel τ G [N.c i] n
  apply Sat.ext
  intro u v w
  change TowerEnd.app ps _ u ((pull τ N s).op i x) ≫
    ((f.reindex τ.functor hd).qslot ps).app u v w =
      ((f.reindex τ.functor hd).qslot ps).app u v w ≫
        TowerEnd.app ps _ v ((pull τ N t).op i x)
  erw [← cancel_mono ((QSlot.reindex G ps τ).hom.app v),
    Category.assoc, Category.assoc, QSlot.reindex_sat,
    pull_hom_app_assoc τ N s i x h, pull_hom_app τ N t i x k,
    QSlot.reindex_sat_assoc,
    respects_at_level_app τ N hf i n x _ (QSlot.map_level ..) h k]

end

end Skylight
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
