module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Compact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Tiles
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.CompactKernel


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Rect
open SharedCat Category

attribute [local instance_reducible] IP.const PIP.const

variable {C : Type*} [Category* C] {p : Cfg}

/-- Enlarge a plate on its old face. -/
private def broad (A B : Plate) : Plate :=
  { A with slab := fun j => A.slab j ⊓ B.slab j }

private lemma broad_left (A B) : broad A B ≤ A :=
  ⟨le_rfl, fun _ _ => inf_le_left⟩

private lemma broad_right {A B : Plate} (h : A.face ⊆ B.face) : broad A B ≤ B :=
  ⟨h, fun _ _ => inf_le_right⟩

namespace SightLaw

variable [HasZeroMorphisms C] {X : Sight p C} (h : SightLaw X)
variable {B D E : Plate}

/-- Padded observation. Faces may grow. -/
private def imprint (sub : B.face ⊆ D.face) : X.cell B ⟶ X.cell D :=
  h.inset (broad_left B D) rfl ≫ X.act (broad_right sub)

@[reassoc]
private lemma imprint_act (sub : B.face ⊆ D.face) (e : D ≤ E) :
    h.imprint sub ≫ X.act e = h.imprint (sub.trans e.1) := by
  apply h.joint (.boundary (sub.trans e.1))
  intro M k _ _ g
  rw [imprint, imprint, assoc, assoc, assoc, h.act_act, h.act_act, h.act_act]
  rcases g with bm | dis
  · rw [h.inset_act_on _ _ _ bm, h.inset_act_on _ _ _ bm]
  · rw [h.inset_act_off _ _ _ dis, h.inset_act_off _ _ _ dis]

private lemma imprint_off (sub : B.face ⊆ D.face) (dis : Disjoint B.set D.set) :
    h.imprint sub = 0 :=
  h.inset_act_off _ _ _ dis

private lemma imprint_self (B) : h.imprint (B := B) le_rfl = 𝟙 _ :=
  h.inset_act ..

end SightLaw

section generosity

variable {s t : Scene} {d : ℝ → ℝ} {I J : Slab} {A : Plate}

private lemma generous_broad (g : Gen s A) (B : Plate)
    (ij : A.slab s.root ≤ B.slab s.root) :
    Gen s (broad A B) ∧ (broad A B).slab s.root = A.slab s.root := by
  have e : (broad A B).slab s.root = A.slab s.root := inf_eq_left.mpr ij
  refine ⟨⟨g.face, by rw [e]; exact g.thin, fun i hi => ?_⟩, e⟩
  rw [e]
  exact (g.generous i hi).mono le_rfl inf_le_left

private lemma target (τ : Pass s t I J) (h : Clear d t J.lo) :
    ∃ B, Gen t B ∧ B.slab t.root = J ∧ I ≤ B.slab s.root := by
  obtain ⟨B, g, rfl, -⟩ := h.plate
  by_cases eq : s.root = t.root
  · exact ⟨B, g, rfl, by rw [eq]; exact τ.narrow eq⟩
  refine ⟨B.replace s.root I, ⟨g.face, ?_, ?_⟩, B.replace_slab_ne (Ne.symm eq) I, by simp⟩
  · rw [B.replace_slab_ne (Ne.symm eq)]
    exact g.thin
  · intro i hi
    rw [B.replace_slab_ne (Ne.symm eq)]
    by_cases w : i = s.root
    · subst i; rw [B.replace_slab_same]; exact (τ.move eq).2.2
    · rw [B.replace_slab_ne w]; exact g.generous i hi

private lemma generous_pair (τ : Pass s t I J)
    (hi : Clear d s I.lo) (hj : Clear d t J.lo) :
    ∃ A B, A ≤ B ∧ Gen s A ∧ Gen t B ∧ A.slab s.root = I ∧ B.slab t.root = J := by
  obtain ⟨A, g, rfl, -⟩ := hi.plate
  obtain ⟨B, k, rfl, le⟩ := target τ hj
  have b := generous_broad g B le
  have sub := g.face.ge.trans (τ.le.1.trans k.face.le)
  exact ⟨_, _, broad_right sub, b.1, k, b.2, rfl⟩

end generosity

namespace SightLaw

variable [HasZeroMorphisms C] {X : Sight p C} (h : SightLaw X)
variable {B D E : Plate} {s t : p.Plays} {I J : Slab}

private def imprintSkim (sub : B.face ⊆ s.val.face) (g : Gen s D) :=
  h.imprint (sub.trans g.face.le) ≫ X.skim g

private lemma imprintSkim_turn (sub : B.face ⊆ s.val.face)
    (g : Gen s D) (k : Gen t E) (st : s ≤ t) (le : D ≤ E) :
    h.imprintSkim sub g ≫ X.turn (g.pass k st le) = h.imprintSkim (sub.trans st.1) k := by
  rw [imprintSkim, assoc, h.skim_turn st le g k, h.imprint_act_assoc]
  rfl

private lemma imprintSkim_proj (sub : B.face ⊆ s.val.face)
    (g : Gen s D) (k : Gen s E) (le : D ≤ E) :
    h.imprintSkim sub g ≫ X.proj s (le.2 _ (g.face ▸ s.val.root_mem)) =
      h.imprintSkim sub k :=
  h.imprintSkim_turn sub g k le_rfl le

private lemma imprintSkim_narrow (sub : B.face ⊆ s.val.face)
    (g : Gen s D) (k : Gen s E) (ij : D.slab s.val.root ≤ E.slab s.val.root) :
    h.imprintSkim sub g ≫ X.proj s ij = h.imprintSkim sub k := by
  obtain ⟨m, -⟩ := generous_broad g E ij
  rw [← h.imprintSkim_proj sub m g (broad_left ..), assoc, h.proj_proj]
  exact h.imprintSkim_proj sub m k (broad_right (g.face.ge.trans k.face.le))

variable [fl : Flooring p]

private lemma has_row (sub : B.face ⊆ s.val.face) (hi : Clear p.level s I.lo) :
    ∃ f : X.cell B ⟶ X.step s I, ∀ (D : Plate) (g : Gen s D) (ij : I ≤ D.slab s.val.root),
      f ≫ X.proj s ij = h.imprintSkim sub g := by
  obtain ⟨D, g, rfl, -⟩ := hi.plate
  exact ⟨_, fun _ => h.imprintSkim_narrow sub g⟩

private def row (sub : B.face ⊆ s.val.face) (hi : Clear p.level s I.lo) :=
  (h.has_row sub hi).choose

private lemma row_of (sub : B.face ⊆ s.val.face) (g : Gen s D)
    (hi : Clear p.level s (D.slab s.val.root).lo) :
    h.row sub hi = h.imprintSkim sub g := by
  simpa only [h.proj_id, comp_id] using! (h.has_row sub hi).choose_spec D g le_rfl

private lemma row_turn (sub : B.face ⊆ s.val.face) (τ : Pass s t I J)
    (hi : Clear p.level s I.lo) (hj : Clear p.level t J.lo) :
    h.row sub hi ≫ X.turn τ = h.row (sub.trans τ.le.1) hj := by
  obtain ⟨D, E, le, g, k, rfl, rfl⟩ := generous_pair τ hi hj
  rw [h.row_of _ g, h.row_of _ k]
  exact h.imprintSkim_turn sub g k τ.le le

private lemma row_late (sub : B.face ⊆ s.val.face) :
    ∃ c, ∀ (I : Slab) (hi : Clear p.level s I.lo), c ≤ I.lo → h.row sub hi = 0 := by
  obtain ⟨i, mem⟩ := B.nonempty
  obtain ⟨c, hc⟩ := (eventually_clear (fun _ => (B.slab i).hi) s).exists
  refine ⟨c, fun I hi l => ?_⟩
  obtain ⟨D, g, rfl, high⟩ := (hc.mono l).plate
  have mem' := g.face.le (sub mem)
  have dis : Disjoint B.set D.set := Set.disjoint_left.mpr fun _ f k =>
    (f i mem).2.not_ge ((high i mem').trans (k i mem').1)
  rw [h.row_of sub g, imprintSkim, h.imprint_off _ dis, zero_comp]

end SightLaw

namespace Valid

variable [Abelian C] {X : Raw p C} (x : Valid X) {B : Plate} {s t : p.Plays} {a b : ℝ} [fl : Flooring p]

@[instance_reducible]
private def imprintPacket (sub : B.face ⊆ s.val.face) (ha : Clear p.level s a) :
    (x.panel s).ip.Packet a (IP.const.obj (X.sight.cell B)) where
  row hi := IP.const.map (x.sight.row sub (ha.mono hi))
  narrow hi ij := ((IP.const.map_comp ..).symm.trans (congrArg IP.const.map
    (x.sight.row_turn sub (Pass.self s ij) (ha.mono hi) (ha.mono (hi.trans ij.1)))))

private lemma imprint_sparse (sub : B.face ⊆ s.val.face) (ha : Clear p.level s a) :
    (x.imprintPacket sub ha).Sparse := by
  intro _ f
  obtain ⟨c, hc⟩ := x.sight.row_late sub
  refine ⟨c, fun hi l => ?_⟩
  change f ≫ IP.const.map (x.sight.row sub (ha.mono hi)) = 0
  rw [hc _ _ l, Functor.map_zero, comp_zero]

private def imprintExplore (sub : B.face ⊆ s.val.face) (ha : Clear p.level s a) :
    IP.const.obj (X.sight.cell B) ⟶ (x.E s).obj a :=
  (x.imprintPacket sub ha).into (x.imprint_sparse sub ha)

@[reassoc]
private lemma imprint_get (sub : B.face ⊆ s.val.face) (ha : Clear p.level s a)
    {I : Slab} (i : a ≤ I.lo) :
    x.imprintExplore sub ha ≫ (x.E s).get i =
      IP.const.map (x.sight.row sub (ha.mono i)) :=
  (x.imprintPacket sub ha).into_get _ i

private lemma imprint_go (sub : B.face ⊆ s.val.face) (h : Flow s t a b)
    (ha : Clear p.level s a) (hb : Clear p.level t b) :
    x.imprintExplore sub ha ≫ x.eMove.go h =
      x.imprintExplore (sub.trans h.le.1) hb := by
  refine (x.E t).ext fun {J} j => ?_
  obtain ⟨I, i, τ⟩ := h.lift j
  rw [assoc, x.eMove.get h j i τ, imprint_get_assoc, imprint_get,
    ← IP.const.map_comp, x.sight.row_turn sub τ (ha.mono i) (hb.mono j)]

private def imprintRoof (B) : PIP.const.obj (X.sight.cell B) ⟶ x.roof B.face :=
  x.roofLift (fun _ _ sub => PIP.const.map (x.sight.imprint sub))
    (fun l _ _ sub => (PIP.const.map_comp ..).symm.trans (congrArg PIP.const.map
      (x.sight.imprint_act sub l)))

@[reassoc]
private lemma imprintRoof_cell (B D) hi (sub : B.face ⊆ D.face) :
    x.imprintRoof B ≫ x.cell D hi sub = PIP.const.map (x.sight.imprint sub) :=
  x.roofLift_cell _
    (fun l _ _ k => (PIP.const.map_comp ..).symm.trans (congrArg PIP.const.map
      (x.sight.imprint_act k l))) B.nonempty D hi sub

private def imprintRead (B : Plate) :
    x.Reading B.face (PIP.const.obj (X.sight.cell B)) where
  top := x.imprintRoof B
  probe _ sub _ ha := Pro.const.map (x.imprintExplore sub ha)
  pass p ha hb sub := (Pro.const.map_comp ..).symm.trans (congrArg Pro.const.map
    (x.imprint_go sub (p.flow ha hb) ha hb))
  agree {s D} g _ ha i hi sub := by
    refine (Pro.const.map_comp _ ((x.E s).get i)).symm.trans ?_
    refine Eq.trans (congrArg Pro.const.map
      ((x.imprint_get sub ha i).trans (congrArg IP.const.map
        (x.sight.row_of sub g (ha.mono i))))) ?_
    exact (PIP.const.map_comp (x.sight.imprint (sub.trans g.face.le))
      (X.sight.skim (s := s) g)).trans
      (x.imprintRoof_cell_assoc B D hi (sub.trans g.face.le) _).symm
  zero e := (B.nonempty.ne_empty e).elim

private lemma imprintRead_cell (D) hi (sub : B.face ⊆ D.face) :
    x.read (x.imprintRead B) ≫ x.RA.app B.face ≫ x.cell D hi sub =
      PIP.const.map (x.sight.imprint sub) :=
  (x.read_ra_assoc _ _).trans (x.imprintRoof_cell B D hi sub)

/-- A plate cell lifts to compact readings on its face. -/
public theorem liftCell (B) (high : B.Above p.level) :
    ∃ j : PIP.const.obj (X.sight.cell B) ⟶ x.R.obj B.face,
      j ≫ x.RA.app B.face ≫ x.cell B high le_rfl = 𝟙 _ ∧
      ∀ D hi (sub : B.face ⊆ D.face), Disjoint B.set D.set →
        j ≫ x.RA.app B.face ≫ x.cell D hi sub = 0 :=
  ⟨x.read (x.imprintRead B),
   (x.imprintRead_cell B high le_rfl).trans ((congrArg PIP.const.map
     (x.sight.imprint_self B)).trans (PIP.const.map_id _)),
   fun D hi sub dis => (x.imprintRead_cell D hi sub).trans
     ((congrArg PIP.const.map (x.sight.imprint_off sub dis)).trans (PIP.const.map_zero ..))⟩

end Valid
end BSD.P4.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
