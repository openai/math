module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Ledge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Transgress
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Head
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ConeLes

/-! # Action on the second cone -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open CategoryTheory

open Function Common TruncPath

namespace Dia
namespace Ledge

variable {X R : Type} [TopologicalSpace X] [CommRing R]
section
variable {D F C : Dia (QP R)} {τ : Param R X} {t : X}
variable {f : D ⟶ᵈ F}

variable (b : ConeView f C) (i : ℤ)

section
variable (e : R →+* ℂ)

abbrev left (b : ConeView f C) (e : R →+* ℂ) (i : ℤ) :=
  ((b.π.pt e).B ℚ).sliceMapQ i (i+1) rfl

abbrev right (b : ConeView f C) (e : R →+* ℂ) (j : ℤ) :=
  ((b.ι.pt e).B ℚ).sliceQ j

lemma exR (j) : Exact (b.ι.height e j) (f.height e j) :=
  DG.exact_iff_slice.mp ((b.map (QP.ptFunctor e)).les (Sing ℚ)).left j

lemma ex : Exact (left b e i) (right b e (i+1)) :=
  DG.exact_sliceMap ((b.map (QP.ptFunctor e)).les (Sing ℚ)).right i (i+1) (i+1) rfl (add_zero _)
end
variable (tD : D.Threaded τ) (tC : C.Threaded τ) (j : ℤ)
variable {d : ℕ}
local notation "op" => tC.actionN (i+1) d t t
variable (k : tC.IndexN (i+1) t (d+1))
include k
local notation "bar" => left b (τ t) i ∘ₗ DG.Hom.sliceQ (D.toFiber τ ℚ t) i

include tD in
lemma fixed (z p) : op ((bar) z) p = aug p • (bar) z := by
  induction p with
  | cls p =>
    rw [tC.actionN_cls k, aug_cls, one_smul]
    exact Subtype.ext ((tC.motionQ_natural tD ℚ b.π _ _).trans
      (congrArg _ (tD.motionQ_toFiber ℚ p z)))
  | zero => simp
  | add _ _ a b => rw [map_add, a, b, map_add, add_smul]
  | smul _ _ a => rw [map_smul, a, map_smul, smul_eq_mul, mul_smul]

include tD in
lemma bounce₀ (d1 : 1 ≤ d) (c)
    (surj : Surjective ((D.toFiber τ ℚ t).sliceQ i))
    (α : (Sing.Betti X ℚ).slice 1) (z : ((D.total τ).B ℚ).slice i)
    (w : ((F.total τ).B ℚ).slice (i+1))
    (eqn : (f.total τ).B ℚ w = D.baseCup τ α z)
    (ew : F.toFiber τ ℚ t w = (right b (τ t) (i+1) c).val) (p) :
    op c p - aug p • c = Sing.head t d1 p α • (bar) z := by
  obtain ⟨v,dv,hv,mv⟩ :=
    b.eval_motion_deg τ tC α.property w.property z.property eqn t
  rw [ew] at hv
  let cv : ((C.pt (τ t)).B ℚ).slice (i+1) := ⟨v,dv⟩
  have ev : right b (τ t) (i+1) cv = right b (τ t) (i+1) c := Subtype.ext hv
  obtain ⟨a,ha⟩ := (ex b i (τ t) (c - cv)).mp (by rw [map_sub, ev, sub_self])
  have formula q : op cv q = aug q • cv + Sing.head t d1 q α • (bar) z := by
    induction q with
    | cls q =>
      rw [tC.actionN_cls k, Sing.head_cls, aug_cls, one_smul]
      obtain ⟨q,rfl⟩ := Quotient.exists_rep q
      exact Subtype.ext (mv q)
    | zero => simp
    | add _ _ a b =>
      rw [map_add, a, b, map_add, map_add, LinearMap.add_apply, add_smul, add_smul]
      exact add_add_add_comm ..
    | smul _ _ a =>
      rw [map_smul, a, map_smul, map_smul, LinearMap.smul_apply,
        smul_add, smul_eq_mul, smul_eq_mul, mul_smul, mul_smul]
  obtain ⟨x,rfl⟩ := surj a
  have hc : (bar) x + cv = c := eq_sub_iff_add_eq.mp ha
  rw [← hc, map_add, LinearMap.add_apply, fixed b i tD tC k, formula, smul_add,
    ← add_assoc, add_sub_cancel_left]

end

variable {F Q C A : Dia (QP R)} {τ : Param R X} {t : X}
variable {f : F ⟶ᵈ C} {l : F ⟶ᵈ Q}
variable (b : ConeView (plusLift l f) A)

variable (e : R →+* ℂ) (i j : ℤ)

abbrev roof (e : R →+* ℂ) (j) :=
  (Q.inl C ≫ᵈ b.ι).height e j

abbrev pr (e : R →+* ℂ) (j) :=
  (Q.inr C ≫ᵈ b.ι).height e j

lemma joint_ker (a) :
    roof b e (i+1) a = 0 ∧ pr b e (i+1) a = 0 ↔ a ∈ (left b e i).range := by
  rw [roof,pr,Hom.height_post,Hom.height_post,height_plus_zero]
  exact ex b i e a

variable {g : ((Q.pt (τ t)).B ℚ).Hom ((F.total τ).B ℚ)}
variable (h : Ledge τ t f l g)
include h

lemma inj (van : Subsingleton (C.height (τ t) i)) : Injective (left b (τ t) i) := by
  have e : Exact ((plusLift l f).height (τ t) i) (left b (τ t) i) :=
    DG.exact_sliceMap ((b.map _).les (Sing ℚ)).middle i i _ (add_zero _) rfl
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨z,rfl⟩ := (e x).mp hx
  exact h.zero i van z


lemma joint (q c) :
    (F.toFiber τ ℚ t).sliceQ j (g.sliceQ j q) + f.height (τ t) j c = 0 ↔
      ∃ a, roof b (τ t) j a = q ∧ pr b (τ t) j a = c := by
  simp only [roof,pr,Hom.height_post]
  rw [← h.down]
  exact height_joint _ _ (exR b (τ t) j) q c

variable (tf : F.Threaded τ) (ta : A.Threaded τ)

include tf in
lemma bounce {d : ℕ} (k : ta.IndexN (i+1) t (d+1)) (hd : 1 ≤ d)
    (surj : Surjective ((F.toFiber τ ℚ t).sliceQ i))
    (α : (Sing.Betti X ℚ).slice 1) (z : ((F.total τ).B ℚ).slice i)
    (a)
    (eqn : g (roof b (τ t) (i+1) a) = F.baseCup τ α z)
    (ca : pr b (τ t) (i+1) a = 0) (p) :
    ta.actionN (i+1) d t t a p - aug p • a =
      Sing.head t hd p α • left b (τ t) i ((F.toFiber τ ℚ t).sliceQ i z) := by
  obtain ⟨u,h₁,h₂⟩ := h.lifts
  let q := roof b (τ t) (i+1) a
  refine bounce₀ b i tf ta k hd a surj α z
    ((((Q.plusFst C).total τ).B ℚ).sliceQ (i+1) (u.sliceQ _ q)) ?_ ?_ p
  · change ((plusLift l f).total τ).B ℚ (((Q.plusFst C).total τ).B ℚ (u q)) = _
    have e := congrArg (fun m => (m.total τ).B ℚ) (lift_fst l f)
    unfold Hom.B Hom.total at e
    rw [Hom.map_post,Hom.ev_post] at e
    exact (DFunLike.congr_fun e (u q)).trans ((h₂ _).trans eqn)

  · change (Q.plus C).toFiber τ ℚ t (((Q.plusFst C).total τ).B ℚ (u q)) = _
    rw [← toFiber_natural,h₁]
    suffices (Q.plusFst C).height (τ t) (i+1) q = right b (τ t) (i+1) a from congrArg Subtype.val this
    have m := Hom.height_id (τ t) (i+1) (Q.plus C) (b.ι.height (τ t) (i+1) a)
    rw [← plus_total,Hom.height_add,Hom.height_post,Hom.height_post,
      ← Hom.height_post (f := Q.inl C), ← Hom.height_post (f := Q.inr C)] at m
    unfold pr at ca
    rw [ca,map_zero,add_zero] at m
    exact m

lemma roof_step (p : PathQ t t) (a) :
    roof b (τ t) j (ta.stepN j p a) = roof b (τ t) j a := by
  refine Subtype.ext ((h.threaded.motionQ_natural ta ℚ (Q.inl C ≫ᵈ b.ι) p _).symm.trans ?_)
  suffices ∀ y, h.threaded.motionQ ℚ p y = y from this _
  obtain ⟨u,hu,_⟩ := h.lifts
  intro y
  rw [← hu y, h.threaded.motionQ_toFiber]

end Ledge
end Dia
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
