module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.FrDer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Cyclo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Scale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.dgCot.DGQI

/-!
# Cotensor and transport
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

public noncomputable section

namespace BSD.Moon.Box

open CategoryTheory Plate

variable {X : Land} {p : Nat.Primes}
variable {A B : Box X} {x y : X.Pt}

theorem fly_boxdot_sym {n} {a : A.stalk x} {b : B.stalk x}
    (ha : Killed p n a) (hb : Killed p n b) (t : Jet x y) :
    (boxdot p A B).fly t (Cot.sym p n a b) =
      Cot.sym p n (A.fly t a) (B.fly t b) := by
  refine realizeKilled₂ A B p n (fun x a b => ∀ y (t : Jet x y),
    (boxdot p A B).fly t (Cot.sym p n a b) = Cot.sym p n (A.fly t a) (B.fly t b))
    ?_ x a b ha hb y t
  intro Z f hf s r hs hr z
  refine hf.jet_ind z _ ?_
  intro w u
  erw [fly_map A, fly_map B, s.fly,r.fly]
  exact (gl_boxdot_sym hs hr).fly u

variable (p A B) in
theorem fly_boxdot (t : Jet x y) :
    (boxdot p A B).fly t = dgCot.map p (A.fly t) (B.fly t) := by
  ext z
  induction z using Cot.induction with
  | sym n a b ha hb => erw [fly_boxdot_sym ha hb,dgCot.map_sym _ _ ha hb]
  | add => simp [*]

variable (p)

theorem qi_fly_boxdot (a : A.IsDivisible) (b : B.IsDivisible)
    {t : Jet x y} (ha : (A.fly t).QI) (hb : (B.fly t).QI) :
    ((boxdot p A B).fly t).QI := by
  rw [fly_boxdot]
  exact dgCot.qi_map (stalk_bddBelow ..) (stalk_bddBelow ..)
    (stalk_bddBelow ..) (stalk_bddBelow ..) (a _) (a _) (b _) (b _) ha hb

variable (A) in
theorem qi_fly_inflate (t : Jet x y) :
    (A.inflate.fly t).QI ↔ (A.fly t).QI := by
  have e : (A.inflate.fly t).comp (A.closed_infIn.hom x) =
      (A.closed_infIn.hom y).comp (A.fly t) := by
    ext z
    exact A.infIn.fly t z
  rw [← (A.qi_infIn.bij x).comp_right_iff,e,(A.qi_infIn.bij y).comp_left_iff]

theorem qi_fly_tensor {t : Jet x y} (ha : (A.fly t).QI) (hb : (B.fly t).QI) :
    ((A ⊙[p] B).fly t).QI :=
  qi_fly_boxdot p A.divisible_inflate B.divisible_inflate
    ((qi_fly_inflate ..).mpr ha) ((qi_fly_inflate ..).mpr hb)

theorem Lisse.tensor (a : A.Lisse) (b : B.Lisse) : (A ⊙[p] B).Lisse :=
  fun _ _ t => qi_fly_tensor p (a t) (b t)

theorem Lives.boxdot (a : A.Lives) (b : B.Lives) : (boxdot p A B).Lives := by
  intro x y t
  rw [fly_boxdot]
  refine Function.bijective_iff_has_inverse.mpr
    ⟨dgCot.map p ((A.fly t).inverse₀ (a t)) ((B.fly t).inverse₀ (b t)),?_,?_⟩
  · have l (C : Box X) (c : C.Lives) :
        ((C.fly t).inverse₀ (c t)).comp (C.fly t) = (C.stalk x).id := by ext; simp
    intro z
    erw [dgCot.map_map, l, l, dgCot.map_id]
  · have r (C : Box X) (c : C.Lives) :
        (C.fly t).comp ((C.fly t).inverse₀ (c t)) = (C.stalk y).id := by ext; simp
    intro z
    erw [dgCot.map_map, r, r, dgCot.map_id]

end BSD.Moon.Box

end

/-!
# Frobenius on tensors
-/

public noncomputable section

namespace BSD.Moon.Box

open CategoryTheory Plate

variable {X Y : Land} {k : Type} [Field k] [Finite k] (p : Nat.Primes)

section

variable (f : X ⟶ spec k) {a b : X ⟶ Y}
    (e : Frob f ≫ a = b) (A B : Box Y)

theorem frMove_boxdot :
    frMove f e (boxdot p A B) = boxdot.map p (frMove f e A) (frMove f e B) := by
  ext x z
  erw [frMove_apply,fly_boxdot,
    boxdot.map_germ (closed_frMove ..) (closed_frMove ..)]
  have t (C : Box Y) : (closed_frMove f e C).hom x = C.fly (frJet f e x) := by
    ext
    simp [RawMap.Closed.hom,frMove_apply]
    rfl
  erw [t,t]
  rfl

private theorem infMap_fr :
    infMap (dcl (frMove f e A)) = dcl (frMove f e A.inflate) := by
  erw [← cancel_epi (dcl (pull b A).infIn), infIn_infMap,
    ← (closed_infIn _).dcl_comp (closed_frMove ..),
    ← rp_infIn, ← rp_infIn, frMove_nat]
  exact (closed_frMove f e A.inflate).dcl_comp ((closed_infIn A).rp b)

theorem frMove_tensor :
    dcl (frMove f e (A ⊙[p] B)) =
      tensorHom p (dcl (frMove f e A)) (dcl (frMove f e B)) := by
  erw [frMove_boxdot,tensorHom,tensorL,tensorR,infMap_fr,infMap_fr,
    boxdot.qL_dcl ((divisible_inflate B).pull a) (closed_frMove f e B.inflate).cyc,
    boxdot.qR_dcl ((divisible_inflate A).pull a) (closed_frMove f e A.inflate).cyc]
  exact (boxdot.closed_whiskerRight (closed_frMove f e A.inflate)).dcl_comp
    (boxdot.closed_whiskerLeft (closed_frMove f e B.inflate))

end

theorem frDer_tensor (f : X ⟶ spec k) (A B : Box X) :
    frDer f (A ⊙[p] B) = tensorHom p (frDer f A) (frDer f B) :=
  frMove_tensor p f (Category.comp_id _) A B

theorem frEnd_tensor (A B : Box (spec k)) :
    frEnd (A ⊙[p] B) = tensorHom p A.frEnd B.frEnd :=
  frMove_tensor p (𝟙 _) (Frob_over (𝟙 _)) A B

variable {p}

open Common Modular.Auto

theorem frEndRaw_Tate (v : (spec k).Inv p) (j : ℤ)
    (x : (spec k).Pt) (s : PMod p) :
    (Tate v j).frEndRaw x s = cyc k p (fr k) ^ j • s := by
  obtain ⟨q,rfl⟩ := Pin.pt_surj x
  exact ((Tate v j).frEndRaw_apply q s).trans (gal_Tate v j q (fr k) s)

/-- Identification of a scalar when it is realized by an explicit raw map. -/
theorem scale_eq_dcl {A : Box X} (a : RawPrimary p A)
    (r : ℤ_[p]) {u : A.raw A} (d : u.Closed 0)
    (val : ∀ n x t, Killed p n t → u x t = (PadicInt.toZModPow n r).val • t) :
    scale a.primary r = dcl u := by
  have eq :
      (boxdot.unit p A).comp (boxdot.whiskerRight p A (uScale p X r)) =
        u.comp (boxdot.unit p A) := by
    ext x z
    rw [raw.comp_apply, raw.comp_apply, DG.iHom.comp_apply, DG.iHom.comp_apply,
      boxdot.unit_apply, boxdot.whiskerRight_apply]
    induction z using dgCot.induction_unit with
    | sym n t _ ht _ =>
      erw [DG.iHom.ofHom_apply, DG.iHom.ofHom_apply, dgCot.unit_gen ht,
        dgCot.whiskerRight_sym _ killed_gen ht,
        uScale_apply, killed_gen.smul_toZModPow r, Cot.sym_nsmul_left killed_gen,
        map_nsmul, dgCot.unit_gen ht, val _ _ _ ht]
    | add => simp only [map_add, *]
  have := isIso_fromRaw_of_left p (isDivisible_U p X) a.divMod
  have := isIso_leftUnitor a.primary
  rw [← cancel_epi (leftUnitor p A),leftUnitor_scale,
    ← cancel_epi (fromRaw p (U p X) A),
    fromRaw_whiskerRight_assoc (closed_uScale r).cyc,
    fromRaw_leftUnitor_assoc,fromRaw_leftUnitor,
    ← boxdot.closed_unit.dcl_comp (boxdot.closed_whiskerRight (closed_uScale r)),
    ← d.dcl_comp boxdot.closed_unit,eq]

theorem frEnd_Tate (v : (spec k).Inv p) (j : ℤ) :
    (Tate v j).frEnd = scale (primary_Tate v j) ((cyc k p (fr k)) ^ j).val := by
  symm
  apply scale_eq_dcl (rawPrimary_Tate v j) _ (closed_frEndRaw _)
  exact fun _ _ _ ht => (frEndRaw_Tate ..).trans (Killed.smul_toZModPow ht _)

end BSD.Moon.Box

end
end OAI.NumberTheory.BirchSwinnertonDyer
