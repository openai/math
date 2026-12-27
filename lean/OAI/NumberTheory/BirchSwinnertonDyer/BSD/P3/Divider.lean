module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Sounder.Repair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift

/-!
# Dividing a tower operator by the shift
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer
open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3

open _root_.CategoryTheory CategoryTheory Limits
open SharedCat QSlot P2 TowerEnd

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {d k m : Cut T}

def Splice (d k m : Cut T) : Prop := k + d = m

namespace Splice
variable (s : Splice d k m) (gs : List (Cut T))

include s in
lemma back (x : T) : Stripe (x + -d.val) x (gs++[k]) (gs++[m]) (gs++[d]) :=
  (Stripe.tail (s := gs) (neg_add_cancel_right x d.val) s).perm
    (@List.perm_append_comm _ [k] _) (@List.perm_append_comm _ [m] _) (@List.perm_append_comm _ [d] _)

include s in
lemma front (x : T) : Stripe (x + -k.val) x (gs++[d]) (gs++[m]) (gs++[k]) :=
  Splice.back (show Splice k d m from (add_comm ..).trans s) gs x


include s in
lemma entry (x : T) : Stamp x (gs++[m]) x (gs++[k]) := (s.front gs x).snd

include s in
lemma exit (x : T) : Stamp (x + -d.val) (gs++[k]) x (gs++[m]) := (s.back gs x).fst

section
variable {C : Type*} [Category* C] [Abelian C] {F : T ⥤ C} {ps : List (Cut T)}

def Divides (a : TowerEnd F ps) (lm : Live F ps (gs++[m]))
    (f : Sat (QSlot F (gs++[k])) (QSlot F (gs++[k])) (-d.val)) : Prop :=
  ∀ x, (s.entry gs x).step.hom ≫ f.app x _ le_rfl ≫ (s.exit gs x).step.hom =
    (slot _ lm a).app x

private lemma factor {A B C₀ D E : C} {f : A ⟶ B} {g : B ⟶ C₀}
    {h : D ⟶ B} {k : B ⟶ E} (p : IsSES f g) (q : IsSES h k)
    (x : B ⟶ B) (l : f ≫ x = 0) (r : x ≫ k = 0) :
    ∃ y, g ≫ y ≫ h = x := by
  have := p.epi
  have z : p.desc x l ≫ k = 0 := by rw [← cancel_epi g]; rw [p.g_desc_assoc,r,comp_zero]
  exact ⟨q.lift _ z,by rw [q.lift_f,p.g_desc]⟩

@[reassoc]
private lemma square {qs qs' rs rs'} {x x' y y' : T}
    (a : Step F x qs y rs) (b : Step F y rs y' rs')
    (c : Step F x qs x' qs') (d : Step F x' qs' y' rs') :
    a.hom ≫ b.hom = c.hom ≫ d.hom := by simp

private lemma copy {gs gs'} {x x' : T} (a : TowerEnd F ps)
    (lm : Live F ps (gs++[m])) (lm' : Live F ps (gs'++[m]))
    {y y'}
    (h : (s.entry gs x).step.hom ≫ y ≫ (s.exit gs x).step.hom = (slot _ lm a).app x)
    (rd : Step F x (gs++[k]) x' (gs'++[k]))
    (rd' : Step F (x + -d.val) (gs++[k]) (x' + -d.val) (gs'++[k]))
    (rw' : Step F x (gs++[m]) x' (gs'++[m]))
    (eq : rd.hom ≫ y' = y ≫ rd'.hom) :
    rw'.hom ≫ (s.entry gs' x').step.hom ≫ y' ≫ (s.exit gs' x').step.hom =
      rw'.hom ≫ (slot _ lm' a).app x' := by
  have comm := rw'.hom_tower a lm lm'
  rw [square_assoc _ _ (s.entry gs x).step rd, ← Category.assoc rd.hom,eq,Category.assoc,
    square _ _ (s.exit gs x).step rw', ← Category.assoc y, ← Category.assoc,h]
  exact comm.symm

lemma divide (a : TowerEnd F ps)
    (lm : Live F ps (gs++[m])) (ld : Live F ps (gs++[d]))
    (z : slot _ ld a = 0) (rk : Regular F (gs++[k])) (rd : Regular F (gs++[d])) :
    ∃ f, s.Divides gs a lm f := by
  have fac x : ∃ y, (s.entry gs x).step.hom ≫ y ≫ (s.exit gs x).step.hom =
      (slot _ lm a).app x := by
    refine factor ((s.front gs x).ses rk) ((s.back gs x).ses rd) _ ?_ ?_
    · have h := (s.front gs x).fst.step.hom_tower a ld lm
      change _ ≫ (slot _ lm a).app x = (slot _ ld a).app _ ≫ _ at h
      rw [h,z]; change (0 : _ ⟶ _) ≫ _ = 0; simp
    · have h := (s.back gs x).snd.step.hom_tower a lm ld
      change _ ≫ (slot _ ld a).app _ = (slot _ lm a).app x ≫ _ at h
      rw [← h,z]; change _ ≫ (0 : _ ⟶ _) = 0; simp
  choose y fac using fac
  have nat (x x') (l : x ≤ x') :
      (Stamp.inc l).step.hom ≫ y x' = y x ≫ (Stamp.inc (add_le_add_left l _)).step.hom := by
    have : Epi ((s.entry gs x).step (F := F)).hom := ((s.front gs x).ses rk).epi
    have : Mono ((s.exit gs x').step (F := F)).hom := ((s.back gs x').ses rd).mono
    rw [← cancel_mono (s.exit gs x').step.hom, ← cancel_epi (s.entry gs x).step.hom,
      Category.assoc, Category.assoc,
      square_assoc _ _ (Stamp.inc l).step (s.entry gs x').step, fac,
      square _ (s.exit gs x').step (s.exit gs x).step (Stamp.inc l).step]
    rw [← Category.assoc (y x), ← Category.assoc, fac]
    exact (Stamp.inc l).step.hom_tower a lm lm
  let v : QSlot F (gs++[k]) ⟶ Sat.translate (-d.val) ⋙ QSlot F (gs++[k]) :=
    { app := y
      naturality := fun x x' l => by
        have h := nat x x' l.le
        rw [Step.hom_eq_map, Step.hom_eq_map] at h
        exact h }
  refine ⟨Sat.ofAsNat v, fun x => ?_⟩
  change _ ≫ (Sat.ofAsNat v).asNat.app x ≫ _ = _
  rw [Sat.asNat_ofAsNat]; exact fac _


private lemma epi {qs rs} {x : T} (h : Step F x qs x rs) : Epi h.hom := by
  rw [Step.hom_eq_res]; infer_instance

namespace Divides
variable {s gs}
variable {a : TowerEnd F ps} {lm : Live F ps (gs++[m])}
variable {f : Sat (QSlot F (gs++[k])) (QSlot F (gs++[k])) (-d.val)}
variable (h : s.Divides gs a lm f)
include h

lemma descend {gs'} (rk : Restr F (gs++[k]) (gs'++[k])) (rm : Restr F (gs++[m]) (gs'++[m])) :
    s.Divides gs' a (lm.res rm) (f.descend rk rk) := by
  intro x
  have v : Step F x (gs++[m]) x (gs'++[m]) := Step.self.mpr rm
  have := epi v
  rw [← cancel_epi v.hom]
  exact s.copy a _ _ (h x) (Step.self.mpr rk) (Step.self.mpr rk) v (by
    rw [Step.hom_eq_res,Step.hom_eq_res,Sat.res_descend])

lemma relax (lk : Live F ps (gs++[k])) :
    (f.relax (neg_nonpos.mpr d.prop)).nat = slot _ lk a := by
  ext x
  have := epi ((s.entry gs x).step (F := F))
  change f.app x x _ = (slot _ lk a).app x
  rw [← cancel_epi (s.entry gs x).step.hom]
  have e := (s.entry gs x).step.hom_tower a lm lk
  change _ ≫ (slot _ lk a).app x = (slot _ lm a).app x ≫ _ at e
  rw [e, ← h x, Category.assoc, Category.assoc, Step.hom_trans, Step.hom_eq_map, Sat.post]

end Divides
end

section
variable {I : Type} [Finite I] {C A : Type*} [Category* C] [Abelian C] [Category* A] [Abelian A]
variable {X : Sh I T C} {ps : List (Cut T)}

namespace Divides
variable {s gs}
variable {a : TowerEnd X ps} {lm : Live X ps (gs++[m])}
variable {f : Sat (QSlot X (gs++[k])) (QSlot X (gs++[k])) (-d.val)}
variable (h : s.Divides gs a lm f)

include h in
lemma factor_sections (x : T) :
    (s.entry gs x).step.sections ≫ f.Γ.app x _ le_rfl ≫ (s.exit gs x).step.sections =
      (TowerEnd.gamma _ lm x a).coeHom := by
  rw [Sat.Γ_app,TowerEnd.gamma_coeHom]
  have z := congrArg (sections I C).map (h x)
  rw [Functor.map_comp,Functor.map_comp] at z
  exact z

private lemma mono_factor {a b c : A} (p : a ⟶ b) (g : b ⟶ c) (v : c ⟶ a)
    (w : a ⟶ a) [Epi p] (h : p ≫ g ≫ v = w)
    (k : ∀ {N} (x : N ⟶ a), x ≫ w = 0 → x ≫ p = 0) : Mono g := by
  refine (Preadditive.mono_iff_cancel_zero _).mpr (fun N y hy => ?_)
  rw [← cancel_epi (pullback.fst y p),pullback.condition,comp_zero]
  exact k _ (by rw [← h, ← pullback.condition_assoc, ← Category.assoc y,hy,zero_comp,comp_zero])

include h in
lemma probe_mono [LinearOrder I] (Q : C ⥤ A) [Q.Additive] [PreservesFiniteColimits Q]
    (x : T) (r : Restr X (gs++[m]) (gs++[k])) (reg : Regular X (gs++[k]))
    (hc : Concentrated (QSlot X (gs++[d])) (x + -k.val))
    (ker : ∀ {N : A} (y : N ⟶ _), y ≫ (probe Q _ lm x a).coeHom = 0 →
      y ≫ Q.map ((Γmap (res _ _ _ r)).app x) = 0) :
    Mono (Q.map (f.Γ.app x _ le_rfl)) := by
  have : Epi ((s.entry gs x).step (F := X)).sections :=
    ((s.front gs x).sections_ses reg hc).epi
  refine mono_factor (Q.map (s.entry gs x).step.sections) _ (Q.map (s.exit gs x).step.sections)
    (probe Q _ lm x a).coeHom ?_ ?_
  · rw [← Q.map_comp, ← Q.map_comp, h.factor_sections, probe_coeHom]
  · rw [Step.sections_res]; exact ker

end Divides
end
end Splice

open Filter
variable {I W : Type} [Finite I] [LinearOrder I]
variable [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [IsDirectedOrder W]
variable {r : RayData I W T}
variable {M D : Type*} [Category* M] [Preadditive M] [Category* D] [Abelian D]
variable {X : Sh I T (Obj M)} {Y : Sh I T D}

def ReadsIso (F : Obj M ⥤ D) : Prop :=
  ∀ {X Y}, (reps M).essImage X → (reps M).essImage Y →
    ∀ f : X ⟶ Y, IsIso (F.map f) → IsIso f

variable [HasExactColimitsOfShape (Cut W) (Obj M)]

omit [Abelian D] in
lemma ReadsIso.check {F : Obj M ⥤ D} (H : ReadsIso F) {u} (f : Sat X X u)
    (mat : IsPMat r X)
    (ok : ∀ᶠ x in r.high, IsIso (F.map (f.Γ.app x _ le_rfl))) :
    IsIso f.asNat := by
  apply mat.toIsSheaf.isIso_of_high (mat.toIsSheaf.translate u)
  filter_upwards [mat.repr_high, (r.high_shift u).eventually mat.repr_high, ok] with x h k i
  exact H h k (f.Γ.app x _ le_rfl) i

namespace Splice.Divides
omit [Abelian D] in
private lemma transport_factor
    {A B C A' B' C' : D} (p : A ⟶ B) (f : B ⟶ C) (k : C ⟶ A)
    (p' : A' ⟶ B') (f' : B' ⟶ C') (k' : C' ⟶ A')
    (a : A ≅ A') (b : B ≅ B') (c : C ≅ C')
    (hp : p ≫ b.hom = a.hom ≫ p') (hk : k ≫ a.hom = c.hom ≫ k')

    (h : (p ≫ f ≫ k) ≫ a.hom = a.hom ≫ p' ≫ f' ≫ k')
    (ep : Epi p) (mo : Mono k') (i : IsIso f') : IsIso f := by
  have w : f ≫ c.hom = b.hom ≫ f' := by
    rw [← cancel_epi p, ← cancel_mono k']
    simp only [Category.assoc, ← hk]
    simpa only [Category.assoc,reassoc_of% hp] using h
  rw [← Category.comp_id f, ← c.hom_inv_id, ← Category.assoc,w]; infer_instance

lemma ascends {F : Obj M ⥤ D} [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (reads : ReadsIso F)
    (hx : IsPMat r X) (hy : r.IsWeak Y)
    (U : Txn F (.id _) X Y)
    {gs ps} {a : TowerEnd X ps} {b : TowerEnd Y ps}
    {lx : Live X ps (gs++[m])} {ly : Live Y ps (gs++[m])} {s : Splice d k m}
    {f g} (hf : s.Divides gs a lx f) (hg : s.Divides gs b ly g)
    (xm : Regular X (gs++[m])) (xk : Regular X (gs++[k]))
    (ym : Regular Y (gs++[m])) (yk : Regular Y (gs++[k])) (yd : Regular Y (gs++[d]))
    (mat : IsPMat r (QSlot X (gs++[k]))) (xd : IsPMat r (QSlot X (gs++[d])))
    (rel : U.TowerRel a b) (i : IsIso g.asNat) : IsIso f.asNat := by
  have dk := U.descends (.id _) hx.toIsSheaf.toIsWeak hy hx.conc_high xk yk (by simp)
  have dm := U.descends (.id _) hx.toIsSheaf.toIsWeak hy hx.conc_high xm ym (by simp)
  apply reads.check f mat
  filter_upwards [(r.high_shift (-k.val)).eventually xd.conc_high] with x e
  have hp := Txn.step_comm (.id _) hx.conc_high hy xm (U.natRel_π dm) (U.natRel_π dk)
    (s.entry gs x).step (s.entry gs x).step
  have hk := Txn.step_comm (.id _) hx.conc_high hy xk (U.natRel_π dk) (U.natRel_π dm)
    (s.exit gs x).step (s.exit gs x).step
  refine transport_factor _ _ _ _ (g.Γ.app x _ le_rfl) _ _ _ _ hp hk ?_ ?_ ?_ ?_

  · erw [← F.map_comp, ← F.map_comp, hf.factor_sections, hg.factor_sections x,
      gamma_coeHom, gamma_coeHom]
    exact rel xm ym lx ly (U.natRel_π dm) x
  · have := ((s.front gs x).sections_ses xk e).epi
    exact F.map_epi _
  · exact (s.back gs x).sections_mono yd
  · rw [Sat.Γ_app]
    exact (sections I D).map_isIso (g.asNat.app x)

end Splice.Divides
end BSD.P3

namespace BSD.P3.Splice.Divides

open _root_.CategoryTheory CategoryTheory Limits
open SharedCat P2 QSlot TowerEnd Sounder

variable {I : Type} [Finite I] [LinearOrder I]
variable {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [HasOrdinary P]
variable [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
variable {C A : Type*} [Category* C] [Category* A] [Abelian C] [Abelian A] [LengthInf A]
variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
variable {X : Sh I (Twist I P Seam) C} {Q : C ⥤ A} {c : ℝ} (S : Sounder X Q c)
variable [Q.Additive] [PreservesFiniteColimits Q] [PreservesFiniteLimits Q]

lemma mesh {d k m} {s : Splice d k m} {ps} {a : TowerEnd X ps} {lm} {f}
    (h : s.Divides [] a lm f) (B : S.Beacon) (v : Place ℚ) {i}
    (kd : Gate Twist.rectangleHom i d) (kk : Gate Twist.rectangleHom i k)
    (r : ∀ gs, Restr X (gs++[m]) (gs++[k]))
    (x : Twist I P Seam) (width : ∀ j, j ≠ i → x.width j = (x + -d.val).width j)
    (full : ∀ {gs ws}, List.Forall₂ (Peg v) ws gs → (ws++[i]).Nodup →
      (∀ j, j ∈ ws++[i]) →
      ∀ {N : A} (y : N ⟶ _), y ≫ (probe Q _ (lm.res (Grid.append _ [m] gs)) x a).coeHom = 0 →
        y ≫ Q.map ((Γmap (res _ _ _ (r gs))).app x) = 0) :
    IsIso (Q.map (f.Γ.app x _ le_rfl)) := by
  refine S.repair f le_rfl B v (.cons kk .nil) (by simp)
    (fun j hj => width j (mt List.mem_singleton.mpr hj)) ?_
  intro gs ws pg nd all
  have g (p) (hp : Gate Twist.rectangleHom i p) :
      Gates Twist.rectangleHom (ws++[i]) (gs++[p]) :=
    List.rel_append (pg.imp (fun _ _ => Peg.gate)) (.cons hp .nil)
  exact (h.descend (Grid.append _ _ gs) (Grid.append _ _ gs)).probe_mono _ x
    (r gs) (S.regular_gates (g k kk) nd)
    (S.frame.gates_full S.sheaf (g d kd) nd all _) (full pg nd all)
end BSD.P3.Splice.Divides

end OAI.NumberTheory.BirchSwinnertonDyer
