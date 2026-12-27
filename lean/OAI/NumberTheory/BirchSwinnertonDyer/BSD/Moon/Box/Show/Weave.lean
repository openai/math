module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Show.KSim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Projection
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactProper

/-! Proofs of the tensor formulae for compact pushforward. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits
namespace BSD.Moon.Box.Show

variable {I : Type*} [Quiver I] {X Y Z W : Land} {f : X ⟶ Y}

section
variable (p : Nat.Primes)

def weave (A B : Show I X) : Show I X where
  obj i := A.obj i ⊙[p] B.obj i
  map t := tensorHom p (A.map t) (B.map t)

lemma weave_good (A B : Show I X) : Good p (weave p A B) :=
  fun _ => primary_tensor p _ _

lemma weave_over (A B : Show I Y) (f : X ⟶ Y) :
    (weave p A B).over f ≈₀ weave p (A.over f) (B.over f) :=
  Sim.of_same fun _ => pb_tensorHom ..

lemma Sim.weave {A A' B B' : Show I X} (ha : A ≈₀ A') (hb : B ≈₀ B') :
    weave p A B ≈₀ weave p A' B' := by
  obtain ⟨e,de,_,ne⟩ := ha
  obtain ⟨v,dv,_,nv⟩ := hb
  refine ⟨fun i => tensorHom p (e i) (v i),
    fun i => (de i).tensorHom (dv i),
    fun i => inferInstanceAs (IsIso (tensorHom p (e i) (v i))), ?_⟩
  intro i j t
  change tensorHom _ _ _ ≫ _ = _ ≫ tensorHom _ _ _
  rw [tensorHom_comp_right _ _ _ (dv j), tensorHom_comp_left (de i), ne, nv]

lemma zleft {A : Box X} (z : IsZero A) (B : Box X) :
    IsZero (A ⊙[p] B) := by
  rw [IsZero.iff_id_eq_zero] at *
  rw [← whiskerRight_id, z, map_zero]

lemma zright {B : Box X} (z : IsZero B) (A : Box X) :
    IsZero (A ⊙[p] B) := by
  rw [IsZero.iff_id_eq_zero] at *
  rw [← whiskerLeft_id, z, map_zero]

lemma Held.weave {A : Show I Y} (h : Held A f) (B : Show I Y) :
    Held (weave p A B) f :=
  fun _ g n i => zleft p (h g n i) (pull g (B.obj i))

lemma Held.weave' {B : Show I Y} (h : Held B f) (A : Show I Y) :
    Held (Show.weave p A B) f :=
  fun _ g n i => zright p (h g n i) (pull g (A.obj i))

lemma lt_weave (hf : Op f) (A : Show I X) (B : Show I Y) :
    (weave p A (B.over f)).lt hf.et ≈₀ weave p (A.lt hf.et) B := by
  have h := (held_lt A hf.et).weave p B
  apply Sim.trans _ (h.recover hf)
  apply Sim.lt
  exact ((weave_over ..).trans ((lt_over_self A hf).weave p (.refl _))).symm

lemma lt_weave' (hf : Op f) (A : Show I Y) (B : Show I X) :
    (weave p (A.over f) B).lt hf.et ≈₀ weave p A (B.lt hf.et) := by
  have h := (held_lt B hf.et).weave' p A
  apply Sim.trans _ (h.recover hf)
  apply Sim.lt
  exact ((weave_over ..).trans (Sim.weave p (.refl _) (lt_over_self B hf))).symm

end

variable {p : Nat.Primes}

lemma rt_weave (v : Y.Inv p) (hf : Proper f)
    (A : Show I X) (B : Show I Y) :
    (weave p A (B.over f)).rt f ≈₀ weave p (A.rt f) B := by
  symm
  apply via_rt (fun i => tensorHom p (rev f (A.obj i)) (𝟙 (pull f (B.obj i))))
  · intro i
    rw [tensorHom_id]
    exact (cartR f _).project_right hf.ft (pbc v hf) (B.obj i)
  · intro i j t
    change pb f (tensorHom p (rm f _) _) ≫ _ = _ ≫ tensorHom p _ (pb f _)
    rw [pb_tensorHom, tensorHom_comp_right _ _ _ (deg_id _),
      tensorHom_comp_left (deg_rev ..), rev_nat, Category.comp_id, Category.id_comp]

lemma rt_weave' (v : Y.Inv p) (hf : Proper f)
    (A : Show I Y) (B : Show I X) :
    (weave p (A.over f) B).rt f ≈₀ weave p A (B.rt f) := by
  symm
  apply via_rt (fun i => tensorHom p (𝟙 (pull f (A.obj i))) (rev f (B.obj i)))
  · intro i
    rw [id_tensorHom]
    exact (cartR f _).project hf.ft (pbc v hf) (A.obj i)
  · intro i j t
    change pb f (tensorHom p _ (rm f _)) ≫ _ = _ ≫ tensorHom p (pb f _) _
    rw [pb_tensorHom, tensorHom_comp_right _ _ _ (deg_rev ..),
      tensorHom_comp_left (deg_id _), rev_nat, Category.comp_id, Category.id_comp]

lemma projection {A : Show I X}
    (v : Y.Inv p) (hf : Compact f)
    (ha : Good p A) (B : Show I Y) :
    (weave p A (B.over f)).shr f ≈₀ weave p (A.shr f) B := by
  obtain ⟨D,j,q,hj,hq,rfl⟩ := hf
  apply (formula v hj hq (weave_good p _ _)).trans
  calc
    _ ≈₀ ((weave p A ((B.over q).over j)).lt hj.et).rt q :=
      ((Sim.weave p (.refl _) (over_over B q j).symm).lt _).rt _
    _ ≈₀ (weave p (A.lt hj.et) (B.over q)).rt q := (lt_weave p hj ..).rt _
    _ ≈₀ weave p ((A.lt hj.et).rt q) B := rt_weave v hq _ _
    _ ≈₀ _ := (formula v hj hq ha).symm.weave p (.refl _)

lemma projection' {B : Show I X}
    (v : Y.Inv p) (hf : Compact f)
    (A : Show I Y) (hb : Good p B) :
    (weave p (A.over f) B).shr f ≈₀ weave p A (B.shr f) := by
  obtain ⟨D,j,q,hj,hq,rfl⟩ := hf
  apply (formula v hj hq (weave_good p _ _)).trans
  calc
    _ ≈₀ ((weave p ((A.over q).over j) B).lt hj.et).rt q :=
      (((over_over A q j).symm.weave p (.refl _)).lt _).rt _
    _ ≈₀ (weave p (A.over q) (B.lt hj.et)).rt q := (lt_weave' p hj ..).rt _
    _ ≈₀ weave p A ((B.lt hj.et).rt q) := rt_weave' v hq _ _
    _ ≈₀ _ := Sim.weave p (.refl _) (formula v hj hq hb).symm

lemma external {A : Show I X} {B : Show I Z}
    {g : Z ⟶ Y} {a : W ⟶ X} {b : W ⟶ Z}
    (v : Y.Inv p) (hf : Compact f) (hg : Compact g) (sq : PB a b f g)
    (ha : Good p A) (hb : Good p B) :
    (weave p (A.over a) (B.over b)).shr (a ≫ f) ≈₀ weave p (A.shr f) (B.shr g) := by
  apply (shr_comp v hf (hf.prod hg sq) (weave_good p _ _)).trans
  calc
    _ ≈₀ (weave p A ((B.over b).shr a)).shr f :=
      (projection' (v.pull f) (hg.bc sq.flip) A (hb.over _)).shr _
    _ ≈₀ (weave p A ((B.shr g).over f)).shr f :=
      (Sim.weave p (.refl _) (shr_over v hg sq.flip hb).symm).shr _
    _ ≈₀ _ := projection v hf ha _

def duet₁ (p : Nat.Primes) (X Y : Land) :=
  duetShow (Primary (X := X) p) (Primary (X := Y) p) (fun A _ => A) (fun t _ => t)

def duet₂ (p : Nat.Primes) (X Y : Land) :=
  duetShow (Primary (X := X) p) (Primary (X := Y) p) (fun _ A => A) (fun _ t => t)

lemma good₁ : Good p (duet₁ p X Y) := fun i => i.good₁
lemma good₂ : Good p (duet₂ p X Y) := fun i => i.good₂

end BSD.Moon.Box.Show

end OAI.NumberTheory.BirchSwinnertonDyer
