module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Shelf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Cochain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cube
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Book.Family
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.ImageStep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.CubeEnds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SplitCube.SplitContraction


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {C : Type*} [Category* C] [Abelian C] [HasLimitsOfSize.{0,0} C]
variable {ι : Type} [DecidableEq ι] {k : Schedule ι}
variable {L : Ledger k C} {t : Track k} {F : Finset ℕ ⥤ C}

namespace Book

variable (b : Book L t F)

local notation "Q" => (cube ℕ)

lemma contraction : Nonempty (Homotopy (𝟙 ((Q).cochain b.K)) 0) := by
  let R : SplitCube b.K.obj := SplitCube.of b.K
    (fun e => b.down e.subset)
    (fun e => b.up_down e.subset)
    (fun e e' f f' => (b.down_up e.subset f'.subset f.subset e'.subset (by
      intro x hx
      obtain ⟨h,h'⟩ := Finset.mem_inter.mp hx
      refine (e.mem_iff.mp h).resolve_left (fun eq => f'.notMem (eq ▸ h')))).symm)
  exact ⟨R.contraction b.K (fun _ => rfl) rfl⟩

lemma exists_s (I : Finset ℕ) :
    ∃ s, (I.Nonempty → s ≫ b.delta.app I = 𝟙 _) ∧ s ≫ b.coord I 0 = 0 ∧
      ∀ o : b.Op, s ≫ o.onK.app I = o.onK.app I ≫ s := by
  by_cases h : I.Nonempty
  · obtain ⟨s, hs, h⟩ := b.delta_section h
    exact ⟨s, fun _ => hs, h⟩
  · exact ⟨0, fun h' => absurd h' h, zero_comp, fun _ => zero_comp.trans comp_zero.symm⟩

def sectionTerm (n) :=
  (Q).lift b.K n (fun I _ => (Q).π b.K n I ≫ (b.exists_s I).choose)

@[reassoc]
lemma section_π (n) (I) (h : (Q).deg I = n) :
    b.sectionTerm n ≫ (Q).π b.K n I = (Q).π b.K n I ≫ (b.exists_s I).choose :=
  (Q).lift_π b.K _ I h

lemma section_commutes (o : b.Op) (n) :
    b.sectionTerm n ≫ ((Q).cochainMap o.onK).f n =
      ((Q).cochainMap o.onK).f n ≫ b.sectionTerm n := by
  refine (Q).π_ext _ fun I h => ?_
  rw [Category.assoc, Category.assoc, Cell.cochainMap_π, b.section_π n I h,
    b.section_π_assoc n I h, Cell.cochainMap_π_assoc,
    (b.exists_s I).choose_spec.2.2]

local notation "R" => Desk.reference k

abbrev D := 𝟙 _ - b.P.rot R 1

def bridge : ((Q).cochain b.K).X 0 ≅ L.seat R :=
  have := Cube.solo_empty.isIso_π b.K
  asIso ((Q).π b.K 0 ∅ ≫ b.base)

@[reassoc]
lemma across : b.bridge.hom = (Q).π b.K 0 ∅ ≫ b.base := rfl

lemma positive {I} {n : ℤ} (h : (Q).deg I = n) (hn : 0 < n) : I.Nonempty :=
  Finset.card_pos.mp (by rw [cube_deg] at h; omega)

def shiftStep : ImageStep ((Q).cochain F) ((Q).cochain b.K) b.D where
  δ := (Q).cochainMap b.delta
  base := b.bridge
  substD := by
    rw [across, Cell.cochainMap_π_assoc, delta_base, Category.assoc, D]
  s := b.sectionTerm
  section_ {n} hn := (Q).π_ext _ fun I h => by
    rw [Category.assoc, Cell.cochainMap_π, b.section_π_assoc n I h,
      (b.exists_s I).choose_spec.1 (positive h hn), Category.comp_id, Category.id_comp]
  contract := b.contraction
  vanish := (Q).isZero_cochain_X _ _ fun I h => by rw [cube_deg] at h; omega
  j := (Q).cochainMap b.inclusion
  mono n := by
    constructor
    intro X g k h
    refine (Q).π_ext F fun I _ => ?_
    rw [← cancel_mono (b.inclusion.app I), Category.assoc, Category.assoc,
      ← Cell.cochainMap_π, ← Category.assoc, h, Category.assoc]
  zero n := (Q).π_ext _ fun I _ => by
    have z : b.inclusion.app I ≫ b.delta.app I = 0 :=
      congrArg (fun η => η.app I) b.inj_delta
    rw [Category.assoc, Cell.cochainMap_π, Cell.cochainMap_π_assoc, z, comp_zero, zero_comp]
  small n hn := (Q).isZero_cochain_X _ _ fun I h => by
    rw [(Cube.solo_empty I).mp (by rw [cube_deg] at h ⊢; omega)]
    exact b.v.empty
  kernel {n} hn {X} x hx := by
    have lift (I) (h : (Q).deg I = n) :
        ∃ y, y ≫ b.inclusion.app I = x ≫ (Q).π b.K n I := by
      apply b.lift_diff (positive h hn)
      rw [← delta_app, Category.assoc, ← Cell.cochainMap_π, ← Category.assoc, hx, zero_comp]
    choose y hy using lift
    exact ⟨(Q).lift F n y, (Q).π_ext _ fun I h => by
      rw [Category.assoc, Cell.cochainMap_π, (Q).lift_π_assoc F y I h, hy]⟩

lemma commute (o : b.Op) :
    ∃ w, Model.map b.D b.D (o.α.seat R) (o.α.seat R) w ≫ b.shiftStep.q =
      b.shiftStep.q ≫ (Q).cochainMap o.β := by
  have w : o.α.seat R ≫ b.D = b.D ≫ o.α.seat R := by
    rw [D, Preadditive.comp_sub, Preadditive.sub_comp, o.page.commute,
      Category.id_comp, Category.comp_id]
  refine ⟨w, b.shiftStep.commutes ((Q).cochainMap o.onK) _ _ ?_ ?_ (b.section_commutes o 1) w⟩
  · simpa only [Functor.map_comp] using! congrArg (Q).cochainFunctor.map o.inclusion_comm
  · change _ ≫ b.bridge.hom = b.bridge.hom ≫ _
    rw [across, Cell.cochainMap_π_assoc, o.onK_base, Category.assoc]

/-! ### Normalization on the singleton -/

@[reassoc]
lemma read_zero (i : ℕ) :
    b.bridge.hom ≫ b.shiftStep.q.f 1 ≫ (Q).π F 1 {i} ≫ b.read {i} 0 =
      (Q).π b.K 0 ∅ ≫ b.coord ∅ 0 ≫ b.send (Finset.empty_subset {i}) := by
  -- The based section doesn't affect this readout.
  have z : b.shiftStep.u ≫ (Q).π b.K 1 {i} ≫ b.coord {i} 0 = 0 := by
    rw [ImageStep.u, Category.assoc]
    change _ ≫ b.sectionTerm 1 ≫ _ = _
    rw [b.section_π_assoc 1 {i} (by simp), (b.exists_s _).choose_spec.2.1,
      comp_zero, comp_zero]
  have read : (Q).π F 1 {i} ≫ b.read {i} 0 =
      b.shiftStep.j.f 1 ≫ (Q).π b.K 1 {i} ≫ b.coord {i} 0 := by
    change _ = ((Q).cochainMap b.inclusion).f 1 ≫ _
    rw [Cell.cochainMap_π_assoc, ← b.inject_coord]
    rfl
  rw [read, ImageStep.one_assoc, Preadditive.sub_comp, Category.assoc, z,
    comp_zero, sub_zero, ImageStep.a, Category.assoc]
  change b.bridge.hom ≫ b.bridge.inv ≫ _ = _
  rw [Iso.hom_inv_id_assoc, Cube.d_π_singleton_assoc, K_map_coord]

lemma normalize (i : ℕ) (S) (a : t.At {i} S) (u : R ≤ t.stage {i} (L.deep S)) :
    b.shiftStep.q.f 1 ≫ (Q).π F 1 {i} ≫ b.v.proj a =
      L.send u ≫ b.P.eval (a.ready le_rfl) := by
  have ident (x) (hx : x ∈ S.face) : x = S.root := by
    have := S.root_mem
    simp [a.face, Track.face] at hx this
    exact hx.trans this.symm
  have tiny : Tiny S.toAster := fun x h => absurd (ident x h.1) h.2
  have read : b.read {i} 0 ≫ b.gauge a 0 = b.v.proj a := by
    refine (b.P.star S).detect a.sub fun c => ?_
    rw [Category.assoc]
    exact b.read_spec tiny a (fun _ _ _ _ x h => by rw [ident x h, sub_self, sub_self])
  rw [← cancel_epi b.bridge.hom, ← read, read_zero_assoc, gauge,
    Pi.zero_apply, neg_zero, rot_zero, Category.id_comp, send_π_assoc,
    across, base, ref]
  simp only [Category.assoc]
  rw [← b.π_drop_assoc ∅ (Nat.zero_le (L.deep S)), b.send_send_assoc, b.send_send_assoc]

end Book

namespace FaceProof

public theorem faceQuasi (P : Page L) (v : View L t F) :
    let R := Desk.reference k
    let D := 𝟙 _ - P.rot R 1
    ∃ q : Model D ⟶ (cube ℕ).cochain F, QuasiIso q ∧
      (∀ (i : ℕ) (S) (a : t.At {i} S) (u : R ≤ t.stage {i} (L.deep S)),
        q.f 1 ≫ (cube ℕ).π F 1 {i} ≫ v.proj a = L.send u ≫ P.eval (a.ready le_rfl)) ∧
      (∀ (α : L.Operator) (β : F ⟶ F),
        P.Compatible α → v.Compatible α β →
        ∃ w, Model.map D D (α.seat R) (α.seat R) w ≫ q = q ≫ (cube ℕ).cochainMap β) := by
  let b : Book L t F := ⟨P,v⟩
  exact ⟨b.shiftStep.q, b.shiftStep.quasi, b.normalize,
    fun α β hα hβ => b.commute ⟨α,hα,β,hβ⟩⟩

end FaceProof
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
