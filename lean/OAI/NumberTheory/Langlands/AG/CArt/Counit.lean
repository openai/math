module

public import OAI.NumberTheory.Langlands.AG.CArt.Resident

/-!
# Adjunction maps
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace CArt

open Function Space Mesh BComplex

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
variable {s t : EStamp G} {u : Set X.Pt}
variable {A B C : CommAlgCat.{0} k} {φ : A ⟶ B} {ψ : B ⟶ C}
variable {x : X A} {y : X B} {z : X C}

section
variable {R S : Type} [CommRing R] [CommRing S] {σ τ : R →+* S}
variable {D : BComplex R} {E : BComplex S}

def adjust (e : ∀ x, σ x = τ x) (a : BComplex.Map σ D E) : BComplex.Map τ D E :=
  (RingHom.ext e) ▸ a

lemma adjust_cmp (e : ∀ x, σ x = τ x) (a : BComplex.Map σ D E) : adjust e a ≈ₘ a := by
  obtain rfl : σ = τ := RingHom.ext e
  exact .refl _

lemma cart_bij_qi {a : BComplex.Map σ D E} (h : a.IsCart) (i : Bijective σ) : a.QI := by
  have v := h.qi_tensor (unitMap σ) i
  have e : ((unitMap σ).tensor a).QI :=
    qi_right (isEqv_comm ..).qi (((isEqv_comm ..).qi.comp v).congr (comm_nat ..))
  exact isEqv_lun.qi.cancel_left ((e.comp isEqv_lun.qi).congr (lun_nat _ (map_one σ) _))

end

def mMap {Y : Space k} {H : GD Y} {f : X ⟶ Y} (m : G.Map H f) :
    G.mesh.Map H.mesh where
  app x := f.app x
  arr := m.steps.arr
  comp := m.steps.arr_comp

abbrev iMap (s : EStamp G) := mMap s.incGD

lemma arrow_cmp (P : CD G.mesh) {φ' : A ⟶ B} {a : G.Step φ x y} {b : G.Step φ' x y}
    (e : φ = φ') (v : a.val = b.val) :
    P.map a ≈ₘ P.map b := by
  subst φ'
  obtain rfl := GD.Step.ext v
  exact .refl _

variable {w : s.cut B} {w' : s.cut C}
variable (P : CD s.cutGD.mesh)

def ashore (a : G.Step φ x (s.inc.app w)) :
    BComplex.Map (ring φ) ((resident P).obj x) (P.obj w) :=
  adjust (fun r => congrArg (· r) (fac a).ring)
    ((P.map (fac a).step).comp (sail P x))

lemma ashore_cmp (a : G.Step φ x (s.inc.app w)) :
    ashore P a ≈ₘ (P.map (fac a).step).comp (sail P x) :=
  adjust_cmp ..

lemma pre_ashore (a : G.Step φ x y) (b : G.Step ψ y (s.inc.app w')) :
    (ashore P b).comp ((resident P).map a) ≈ₘ ashore P (a.trans b) := by
  suffices n : (P.map (fac b).step).comp (P.map (forward s a).step) ≈ₘ
      P.map (fac (a.trans b)).step from
    ((ashore_cmp P b).pre _).trans
      (((sail_nat P a).post2 _).trans ((n.pre2 _).trans (ashore_cmp ..).symm))
  refine (Cmp.intro (P.comp _ _)).trans (map_cmp P (a := (forward s a).step.trans _) ?_ ?_)
  · rw [←Category.assoc, (forward s a).ring, Category.assoc, (fac b).ring, (fac _).ring]
  · rw [(fac (a.trans b)).val]
    simp only [GD.Step.trans, s.incGD.comp, s.incGD.arr.naturality,
      forward_val, (fac b).val]
    apply G.comp_congr _ rfl
    rw [←G.arr.map_comp, (fac b).ring]

lemma post_ashore (a : G.Step φ x (s.inc.app w)) (b : s.cutGD.Step ψ w w') :
    (P.map b).comp (ashore P a) ≈ₘ ashore P (a.trans (b.push s.incGD)) := by
  suffices n : (P.map b).comp (P.map (fac a).step) ≈ₘ
      P.map (fac (a.trans (b.push s.incGD))).step from
    ((ashore_cmp P a).post _).trans ((n.pre2 _).trans (ashore_cmp ..).symm)
  refine (Cmp.intro (P.comp _ _)).trans (map_cmp P (a := (fac a).step.trans _) ?_ ?_)
  · rw [←Category.assoc, (fac a).ring, (fac _).ring]
  · rw [(fac _).val]
    simp only [GD.Step.trans, GD.Step.push, s.incGD.comp, s.incGD.arr.naturality, (fac a).val]

def still (G : GD X) (x : X A) := G.step (X.map_id x)

def landAt (w : s.cut B) : BComplex.Hom ((resident P).obj (s.inc.app w)) (P.obj w) :=
  ashore P (still G _)

lemma land_comp (a : G.Step φ x (s.inc.app w)) :
    (landAt P w).comp ((resident P).map a) ≈ₕ ashore P a := by
  have e : a.trans (still G _) = a := by
    apply GD.Step.ext
    simp only [GD.Step.trans, still, GD.step, G.comp_id, Space.map_id]
  exact ((pre_ashore P a (still G _)).trans
    (Cmp.intro (Rel.of (congrArg (fun a' : G.Step φ _ _ => ashore P a') e)))).rel

def land : (resident P).pull (iMap s) ⟶ P where
  app w := landAt P w
  nat {A B φ x y} b := by
    let a := GD.Step.push b s.incGD
    have e : (still G _).trans a = a := by
      apply GD.Step.ext
      simp only [GD.Step.trans, still, GD.step, ←G.id.naturality, G.id_comp]
    have d := congrArg (fun a' : G.Step φ _ _ => ashore P a') e
    exact ((post_ashore P (still G _) b).rel.trans (.of d)).trans (land_comp P a).symm

lemma ashore_qi (a : G.Step φ x (s.inc.app w))
    (sur : Surjective φ) (ker : RingHom.ker φ.hom = I s x)
    (cart : P.Cart) : (ashore P a).QI := by
  refine (ashore_cmp P a).symm.qi ((cart_bij_qi (cart _) ?_).comp (sail_qi P x))
  have e r : ring (fac a).f ((q s x) r) = φ r := congrArg (· r) (fac a).ring
  constructor
  · rw [RingHom.injective_iff_ker_eq_bot]
    refine le_bot_iff.mp ?_
    intro z h
    obtain ⟨r, rfl⟩ := (cut s x).sur z
    change r ∈ RingHom.ker (cut s x).q.hom
    rw [(cut s x).ker, ←ker]
    change φ r = 0
    rw [←e]
    exact h
  · intro z
    obtain ⟨r, rfl⟩ := sur z
    exact ⟨_, e r⟩

lemma land_qi (cart : P.Cart) (w : s.cut B) : ((land P).app w).QI :=
  ashore_qi P (still G _) surjective_id
    (((RingHom.injective_iff_ker_eq_bot _).mp injective_id).trans
      (show I s (s.inc.app w) = ⊥ from w.property).symm) cart

variable {P} {D : CD G.mesh}

lemma proj_nat (D : CD G.mesh) (s : EStamp G) (a : G.Step φ x y) :
    (D.map ((forward s a).step.push s.incGD)).comp (D.map (proj s x)) ≈ₘ
    (D.map (proj s y)).comp (D.map a) := by
  refine (Cmp.intro (D.comp _ _)).trans
    ((arrow_cmp D (a := (proj s x).trans _) (b := a.trans (proj s y))
      (forward s a).ring ?_).trans (Cmp.intro (D.comp a _)).symm)
  simp only [proj, GD.step, GD.Step.trans, GD.Step.push,
    ←G.id.naturality, G.id_comp, G.comp_id, forward_val]

def boardAt (f : D.pull (iMap s) ⟶ P) (x : X A) :
    BComplex.Hom (D.obj x) ((resident P).obj x) :=
  enter (τ := ring (q s x)) (fun _ => rfl)
    ((f.app (pt s x)).comp (D.map (proj s x)))

lemma sail_boardAt (f : D.pull (iMap s) ⟶ P) (x : X A) :
    (sail P x).comp (boardAt f x) ≈ₘ (f.app (pt s x)).comp (D.map (proj s x)) :=
  leave_enter ..

def board (f : D.pull (iMap s) ⟶ P) : D ⟶ resident P where
  app x := boardAt f x
  nat {A B φ x y} a := by
    have v : (P.map (forward s a).step).comp (f.app (pt s x)) ≈ₘ
        (f.app (pt s y)).comp (D.map ((forward s a).step.push s.incGD)) :=
      .intro (f.nat (forward s a).step)
    refine sail_cancel P (((sail_nat P a).pre_sq _).trans ?_)
    refine ((sail_boardAt f x).post _).trans ((v.pre_sq _).trans ?_)
    exact ((proj_nat D s a).post _).trans ((sail_boardAt f y).pre_sq _).symm

lemma board_qi (f : D.pull (iMap s) ⟶ P) (x : X A) :
    ((board f).app x).QI ↔ ((f.app (pt s x)).comp (D.map (proj s x))).QI :=
  ⟨fun h => (sail_boardAt f x).qi ((sail_qi P x).comp h),
   fun h => (sail_qi P x).cancel_left ((sail_boardAt f x).symm.qi h)⟩

end CArt
end OAI.NumberTheory.Langlands.AG
