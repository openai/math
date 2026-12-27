module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CarrierFormula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Zone.AnchorRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual

/-!
# Construction of the carrier projector

For each unary axis choose a tame projector onto the docked
box, simultaneously over all dock positions and scales. Multiply
over a finite zone. That this indeed gives a projector onto the
carrier summand follows by stacking.
-/

set_option maxHeartbeats 30000

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory SharedCat P6 Motion P2 P3.Vol Log BSD.Bound

private lemma kron_mat {I : Type} {R : I → Type*} [∀ i, Ring (R i)] {A B C : Control R}
    [C.Exact] (k : Kronecker A B C)
    (m : vunit (Proj A) ⟶ vunit _) (n : vunit (Proj B) ⟶ vunit _) (i : I) :
    ((Vec.prodIso k.biAdd).hom ≫ k.biAdd.map m n ≫ (Vec.prodIso k.biAdd).inv).mat i () () =
      m.mat i () () * n.mat i () () := by
  change (k.unitRelabel.hom ≫ k.map m n ≫ k.unitRelabel.symm.hom).mat i () () = _
  rw [Proj.Hom.mat_comp,Proj.Hom.mat_comp, k.mat_map, k.unitRelabel.mat_hom,
    k.unitRelabel.symm.mat_hom, MF.mul_apply,MF.mul_apply]
  let : Unique ((k.obj (vunit _) (vunit _)).n i) :=
    ⟨⟨((),())⟩, fun _ => rfl⟩
  rw [Matrix.mul_apply,Fintype.sum_unique, Matrix.mul_apply,Fintype.sum_unique]
  change (1 : R i) * _ * (1 * 1) = _
  rw [one_mul,mul_one,mul_one]
  rfl

namespace P4.Context

variable {C : Context} {s t z : Finset ℝ} {I J : Type}
variable {h : C.Zone s} {u : I → ℝ} {v : J → ℝ}
variable {k : I → ℝ → Dock} {l : J → ℝ → Dock} {p p' : I → End C.R.W.arch}

namespace Zone

lemma IsCarrier.mem (hp : h.IsCarrier u k p) (i : I) : p i ∈ C.RS s := by
  obtain ⟨e,_,he⟩ := hp
  rw [← he]
  exact e.good.mem _ _ _

lemma IsCarrier.idem (hp : h.IsCarrier u k p) (i : I) : p i * p i = p i := by
  obtain ⟨e,he,a⟩ := hp
  rw [← a]
  have v := congrArg (fun f => f.mat i () ()) he.idem
  rw [Proj.Hom.mat_comp, MF.mul_apply, Matrix.mul_apply] at v
  exact (Fintype.sum_unique (fun _ : Unit => _)).symm.trans v

lemma IsCarrier.weight (hp : h.IsCarrier u k p) : Weight u (fun _ => 0) p := by
  obtain ⟨e,_,a⟩ := hp
  obtain ⟨P,w⟩ := e.good.wt
  refine ⟨P,fun i => ?_⟩
  rw [← a]
  exact w ⟨i,(),()⟩

lemma iso_anchorInc (eq : h.anchor u k = .base (h.wx u).ref) : IsIso (h.anchorInc u k) := by
  have : IsIso (homOfLE (h.anchor_le u k)) :=
    inferInstanceAs (IsIso (eqToHom eq))
  unfold anchorInc
  infer_instance

lemma IsCarrier.full (hp : h.IsCarrier u k p) (eq : h.anchor u k = .base (h.wx u).ref) (i : I) :
    p i = 1 := by
  obtain ⟨e,he,a⟩ := hp
  have := iso_anchorInc eq
  rw [← a, he.eq_id, Proj.Hom.mat_id]
  rfl

lemma IsCarrier.one (eq : h.anchor u k = .base (h.wx u).ref) :
    h.IsCarrier u k (fun _ => 1) :=
  have := iso_anchorInc eq
  ⟨𝟙 _, .id .., fun _ => by rw [Proj.Hom.mat_id]; rfl⟩

lemma IsCarrier.pull (hp : h.IsCarrier u k p)
    (r : J → I) (hr : Lin v (u ∘ r))
    (hk : ∀ i, Set.EqOn (k (r i)) (l i) s) :
    h.IsCarrier v l (p ∘ r) := by
  obtain ⟨e,he,a⟩ := hp
  have eq := h.step_base hr
  have eq' := (h.step_anchor u r hr k).trans (h.anchor_congr v hk)
  let S := (h.inkAlong hr).txn ((h.wx u).blank_unit _) ((h.wx v).blank_unit _) (h.step r hr).match_unit
  refine ⟨(C.exactPull s hr).map e,
    (he.change (C.exactPull s hr)).iso (S.appTo eq) (S.appTo eq') (Iso.refl _)
      ((h.inkAlong hr).rel_unit (h.inkAlong_pointed hr) eq)
      (S.naturalityTo _ _ _ _) ?_, fun i => ?_⟩
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact a (r i)

lemma IsCarrier.product {hz : C.Zone z} (d : SplitZone s t z)
    (hp : (hz.mono d.sub_left).IsCarrier u k p)
    (hp' : (hz.mono d.sub_right).IsCarrier u k p') :
    hz.IsCarrier u k (fun i => p i * p' i) := by
  obtain ⟨e,h,a⟩ := hp
  obtain ⟨f,h',b⟩ := hp'
  let M := hz.exactTensor d u
  let i := Vec.prodIso M
  have eq := hz.tm_base d u
  have eq' := d.tm_anchor hz u k
  let S := (hz.inkPair d u).stack (hz.scalarWeft d u)
  refine ⟨i.hom ≫ M.map e f ≫ i.inv,
    (h.day M h').iso (S.appTo eq) (S.appTo eq') i.symm
      ((hz.inkPair d u).rel_unit (hz.inkPair_pointed d u) (hz.scalarWeft d u) eq)
      (S.naturalityTo _ _ _ _ _) ?_, fun j => ?_⟩
  · exact (i.inv_hom_id_assoc _).symm
  · change _ = p j * p' j
    rw [← a,← b]
    exact kron_mat (hz.exactKron d u) e f j

private lemma split_of_square {D : Type*} [Category* D] {X Y X' Y' : D}
    (a : X ≅ X') (b : Y ≅ Y') (f : X ⟶ Y) (g : X' ⟶ Y') (hf : IsSplitMono f)
    (h : f ≫ b.hom = a.hom ≫ g) :
    IsSplitMono g := by
  rw [← a.inv_hom_id_assoc g, ← h]
  infer_instance

lemma exists_isCarrier (h : C.Zone s) (u : I → ℝ) (k : I → ℝ → Dock) :
    ∃ p, h.IsCarrier u k p := by
  let S := (h.ink u).txn (fun _ => 1) []
  have := h.anchor_split u k (.clear _)
  have : IsSplitMono (h.anchorInc u k) :=
    split_of_square _ _ ((Obj.change (h.ink u).f).map
      ((Γ ((h.wx u).XG (.clear _) (fun _ => 1))).map (homOfLE (h.anchor_le u k)))) _
      (by infer_instance) (S.naturality _)
  obtain ⟨e,he⟩ := (h.ink u).unitRep.exists_projects (h.anchorInc u k)
  exact ⟨fun i => e.mat i () (), e, he, fun _ => rfl⟩

lemma IsCarrier.nz [Nonempty I] (hp : h.IsCarrier u k p) : p ≠ 0 := by
  rintro rfl
  obtain ⟨e,he,a⟩ := hp
  have dz := he.id_zero (by
    apply Proj.Hom.ext
    rw [Proj.Hom.mat_zero]
    ext i _ _
    exact a i)
  obtain ⟨x,⟨r⟩⟩ := RepBy.exists_repBy
    (((h.wx u).isPMatG _ ((h.wx u).blank_unit (.clear _)).valid).repr (h.anchor_conc u k (.clear _)))
  apply h.anchor_ne_zero u k r
  have : (h.ink u).f.Faithful := WX.ink_faithful _
  apply (h.ink u).f.map_injective
  rw [Functor.map_zero,CategoryTheory.Functor.map_id]
  let s := r.viaTxn ((h.ink u).txn _ [])
  exact (s.send_id.symm.trans (congrArg (s.send s) dz)).trans (s.send_zero _)

end Zone

namespace CarrierImpl

/-- Unary choice over all docks simultaneously. -/
private def unary (C : Context) (a : ℝ) : Dock → End C.R.W.arch := by
  classical
  exact if h : C.Zone {a}
    then (h.exists_isCarrier (fun _ => 0) (fun d _ => d)).choose
    else fun _ => 1

private lemma unary_carrier {a : ℝ} (ha : C.Zone {a}) :
    ha.IsCarrier (fun _ => 0) (fun d _ => d) (unary C a) := by
  rw [unary,dite_eq_left ha]
  exact (ha.exists_isCarrier ..).choose_spec

private lemma pairwise (C : Context) (k : ℝ → Dock) :
    Pairwise (fun a b => Commute (unary C a (k a)) (unary C b (k b))) := by
  intro a b h
  by_cases ha : C.Zone {a}
  · by_cases hb : C.Zone {b}
    · exact ha.RS_comm hb (by simpa) ((unary_carrier ha).mem _) ((unary_carrier hb).mem _)
    · rw [show unary C b = _ by rw [unary,dite_eq_right hb]]
      exact Commute.one_right _
  · rw [unary,dite_eq_right ha]
    exact Commute.one_left _

public noncomputable def project (C : Context) (s : Finset ℝ) (k : ℝ → Dock) :
    End C.R.W.arch :=
  s.noncommProd (fun a => unary C a (k a)) (fun _ _ _ _ e => pairwise C k e)


public section

lemma empty (C : Context) (k : ℝ → Dock) : project C ∅ k = 1 := by simp [project]

lemma criterion (h : C.Zone s) (u : I → ℝ) (k : I → ℝ → Dock) :
    h.IsCarrier u k (project C s ∘ k) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Function.comp_def,empty]
    apply Zone.IsCarrier.one
    exact (h.anchor_congr u (by simp)).trans (h.anchor_full u)
  | @insert a s ha ih =>
    have b : project C (insert a s) ∘ k =
        fun i => unary C a (k i a) * project C s (k i) :=
      funext fun i => Finset.noncommProd_insert_of_notMem _ _ _
        (fun _ _ _ _ e => pairwise C (k i) e) ha
    rw [b]
    have d : SplitZone {a} s (insert a s) := by constructor <;> simp [ha]
    exact Zone.IsCarrier.product d
      ((unary_carrier (h.mono d.sub_left)).pull (fun i => k i a) (Lin.const ..) (by simp))
      (ih (h.mono d.sub_right))

lemma weight (h : C.Zone s) (u : I → ℝ) (k : I → ℝ → Dock) :
    Weight u (fun _ => 0) (project C s ∘ k) :=
  (criterion h u k).weight

lemma mem (h : C.Zone s) (k : ℝ → Dock) : project C s k ∈ C.RS s :=
  (criterion h (fun _ => 0) (fun _ => k)).mem ()

lemma ne_zero (h : C.Zone s) (k : ℝ → Dock) : project C s k ≠ 0 :=
  fun e => (criterion h (fun _ : Unit => 0) (fun _ => k)).nz (funext fun _ => e)

lemma full (h : C.Zone s) : project C s (fun _ => Dock.full) = 1 :=
  (criterion h (fun _ => 0) (fun _ _ => Dock.full)).full (h.anchor_full _) ()

lemma congr (C : Context) {k k' : ℝ → Dock} (hk : Set.EqOn k k' s) :
    project C s k = project C s k' := by
  unfold project
  apply Finset.noncommProd_congr rfl
  intro a ha
  rw [hk ha]

private lemma union (C : Context) (h : Disjoint s t) (k : ℝ → Dock) :
    project C (s ∪ t) k = project C s k * project C t k := by
  unfold project
  apply Finset.noncommProd_union_of_disjoint h

lemma mul (hs : C.Zone s) (k : ℝ → Dock) :
    project C s k * project C t k = project C (s ∪ t) k := by
  have e := (criterion (hs.mono (s := s ∩ t) Finset.inter_subset_left)
    (fun _ => 0) (fun _ => k)).idem ()
  change project C (s ∩ t) k * project C (s ∩ t) k = project C (s ∩ t) k at e
  have hs' := union C (Finset.disjoint_sdiff_inter s t) k
  rw [Finset.sdiff_union_inter] at hs'
  have ht' := union C (Finset.disjoint_sdiff_inter t s).symm k
  rw [Finset.union_comm, Finset.sdiff_union_inter, Finset.inter_comm t s] at ht'
  rw [hs', ht', mul_assoc, ← mul_assoc (project C (s ∩ t) k), e, ← mul_assoc, ← hs',
    ← union C Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]

end
end CarrierImpl
end P4.Context
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
