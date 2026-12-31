module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Grassy
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Grass.Cut.GrassMV
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.AtPrime
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.RingSpec

/-! # Proof of the Zariski acyclicity criterion -/



noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Grass

open CategoryTheory NumberTheory.Langlands.AG Space

variable {O : CommAlgCat.{0} ℤ}

lemma vanishes (P : Psh (Spec O))
    (h : ∀ {A : CommAlgCat.{0} ℤ} (f : O ⟶ A) (c : Cut A),
      c.Sep (P.pull (Spec.map f)))
    (h0 : ∀ {A : CommAlgCat.{0} ℤ} [Subsingleton A] (f : O ⟶ A),
      Subsingleton (P.val (Spec.map f)))
    (x : P.Ob) (hl : ZLocal O fun φ ↦ P.ρ (Spec.map φ) x = 0) :
    x = 0 := by
  let S : Set O := {s | ∀ {A : CommAlgCat.{0} ℤ} (f : O ⟶ A),
    IsUnit (f s) → P.ρ (Spec.map f) x = 0}
  have zero : (0:O) ∈ S := by
    intro A f hf
    rw [map_zero] at hf
    have : Subsingleton A := by
      by_contra H
      have := not_subsingleton_iff_nontrivial.mp H
      exact hf.ne_zero rfl
    exact (h0 f).elim ..
  have mul (a : O) {b} (hb : b ∈ S) : a*b ∈ S := by
    intro A f hf
    rw [map_mul] at hf
    exact hb f (isUnit_of_dvd_unit (dvd_mul_left ..) hf)
  have add {a b} (ha : a ∈ S) (hb : b ∈ S) : a+b ∈ S := by
    intro A f hf
    rw [map_add] at hf
    let c : Cut A := ⟨f a, f b, ⟨_,_,by rw [← mul_add,hf.val_inv_mul]⟩⟩
    refine h f c _ ?_ ?_
    · exact (P.r_ρ _ _ x).trans (ha (f ≫ c.i) (isUnit_toAway _))
    · exact (P.r_ρ _ _ x).trans (hb (f ≫ c.j) (isUnit_toAway _))

  let I : Ideal O := { carrier := S, zero_mem' := zero, add_mem' := add, smul_mem' := mul }
  have e : I = ⊤ := by
    by_contra hh
    obtain ⟨M,hM,hm⟩ := I.exists_le_maximal hh
    obtain ⟨a,ha,t⟩ := hl ⟨M,hM.isPrime⟩
    exact ha (hm (show a ∈ I from fun {_} f ↦ t f))
  have hone : (1:O) ∈ I := by rw [e]; trivial
  exact (P.ρ_id x).symm.trans ((show _ ∈ S from hone) (𝟙 _) isUnit_one)

variable {R : Type} [CommRing R]

def Good (F : Coeff (spec R)) : Prop :=
  (∀ i, (F.term i).Grassy) ∨ (∀ i, (F.H i).Grassy)

variable {F : Coeff (spec R)}

lemma good_pull (h : Good F) {A : Type} [CommRing A] (u : spec A ⟶ spec R) :
    Good (F.pull u) := by
  obtain ⟨x,rfl⟩ := spec.sp_surjective u
  exact h.imp (fun H i ↦ grassy_pull (H i) x) (fun H i ↦ grassy_pull (H i) x)

abbrev err (F : Coeff (spec R)) := (F.unit zariski).fiber

lemma zero_ob (C : Cx) (h : ∀ i, Subsingleton (C.X i)) : C.Acyclic := by
  intro i
  constructor
  intro x y
  induction x using C.induction
  induction y using C.induction
  exact C.cls_congr ((h i).elim ..)

lemma err_sub [Subsingleton R] (h : Good F) : (err F).Ob.Acyclic := by
  refine (F.unit zariski).atX.qi_fiber.mp ((F.unit zariski).atX.qi_of_acyclic ?_ (zero_ob _ ?_))
  · exact h.elim (fun H ↦ zero_ob _ fun i ↦ sub _ (H i)) (fun H i ↦ sub _ (H i))
  · intro i
    obtain ⟨D⟩ := F.discontinuous_derived zariski i
    refine ⟨fun _ _ ↦ (D.bij (zariski.id _)).1 (funext ?_)⟩
    rintro ⟨K,q⟩
    change GeoFld at K
    change spec K ⟶ spec R at q
    obtain ⟨x,_⟩ := spec.sp_surjective q
    exact False.elim (zero_ne_one ((map_zero x).symm.trans
      ((congrArg x (Subsingleton.elim _ _)).trans (map_one x))))

def Holds (i : ℕ) : Prop :=
  ∀ {R : Type} [CommRing R] (F : Coeff (spec R)), Good F →
    Subsingleton (((err F).H i).Ob)

lemma Holds.res {i} (H : Holds i) (h : Good F) (u : Spec O ⟶ spec R) :
    Subsingleton (((err F).H i).val u) := by
  cases O using intA_cases
  exact H _ (good_pull h u)

lemma sep_here (i) (ih : ∀ j < i, Holds j) (h : Good F)
    (c : Cut (intA R)) : c.Sep ((err F).H i) :=
  c.fiber_sep _ (h.imp (fun H ↦ (c.mv_iff).mpr fun j ↦ c.part (H j))
      (fun H j ↦ c.part (H j))) (c.derived F) i
    (fun j e ↦ Holds.res (i:=j) (ih j (by omega)) h _)

lemma holds [Concrete] (i : ℕ) : Holds i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro R _ F h
    refine ⟨fun x y ↦ sub_eq_zero.mp (vanishes ((err F).H i) ?_ ?_ _
      (Inf.fiber_zero (F.local_unit zariski) i (x-y)))⟩
    · intro A
      cases A using intA_cases
      exact fun f c ↦ sep_here i ih (good_pull h (Spec.map f)) c
    · intro A
      cases A using intA_cases
      intro hA f
      exact err_sub (good_pull h (Spec.map f)) i

lemma zar [Concrete] (h : Good F) : F.ZarGrass :=
  fun x ↦ ((F.unit zariski).app (sp x)).qi_fiber.mpr
    (fun i ↦ holds i _ (good_pull h (sp x)))


def conjug {M N : Ab} (e : M ≃+ N) : AddMonoid.End N →+* AddMonoid.End M where
  toFun r := e.symm.toAddMonoidHom.comp (r.comp e.toAddMonoidHom)
  map_zero' := AddMonoidHom.ext fun _ ↦ map_zero e.symm
  map_add' r s := AddMonoidHom.ext fun x ↦ map_add e.symm (r (e x)) (s (e x))
  map_one' := AddMonoidHom.ext fun x ↦ e.symm_apply_apply x
  map_mul' r s := AddMonoidHom.ext fun x ↦
    congrArg (fun y ↦ e.symm (r y)) (e.apply_symm_apply (s (e x))).symm

lemma transfer {P : Psh (spec R)}
    {F : ∀ {A : Type} [CommRing A], (R →+* A) → Ab}
    {r : ∀ {A B : Type} [CommRing A] [CommRing B] (x : R →+* A) (u : A →+* B),
      F x →+ F (u.comp x)}
    (h : Nonempty (Grass F r))
    (e : ∀ {A : Type} [CommRing A] (x : R →+* A), P.val (sp x) ≃+ F x)
    (he : ∀ {A B : Type} [CommRing A] [CommRing B] (x : R →+* A) (u : A →+* B) (m),
      r x u (e x m) = e (u.comp x) (P.r (sp x) (sp u) m)) :
    P.Grassy := by
  obtain ⟨h⟩ := h
  let act {A : Type} [CommRing A] (x : R →+* A) := (conjug (e x)).comp (h.act x)
  have eq {A} [CommRing A] (x : R →+* A) a m : e x (act x a m) = h.act x a (e x m) :=
    (e x).apply_symm_apply _

  refine ⟨⟨act,?_,?_⟩⟩
  · intro A B _ _ x u a m
    apply (e (u.comp x)).injective
    erw [eq, ← he, ← he, eq, h.linear]
  · intro A B _ _ _ x a _
    obtain ⟨up,ker⟩ := h.loc (B:=B) x a
    constructor
    · intro m
      obtain ⟨n,k,hk⟩ := up (e _ m)
      obtain ⟨k,rfl⟩ := (e _).surjective k
      exact ⟨n,k,(e ((algebraMap A B).comp x)).injective (by erw [eq,← he,hk])⟩
    · intro m hm
      obtain ⟨n,hn⟩ := ker (e x m) (by erw [he,hm,map_zero])
      exact ⟨n,(e x).injective (by rw [eq,hn,map_zero])⟩

public theorem proof [Concrete] : GrassyAPI where
  term _ h := zar (.inl h)
  coh _ h := zar (.inr h)
  affTerm F h := zar (.inl fun i ↦ transfer (h i)
    (fun x ↦ .ofBijective _ (F.ev_bijective x i))
    (fun x u ↦ F.ev_r x u i))
  affCoh F h := zar (.inr fun i ↦ transfer (h i)
    (fun x ↦ .ofBijective _ (F.ev_qi x i))
    (fun x u ↦ Cx.comm_H (F.ev_r x u) i))

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Grass
