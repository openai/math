module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.Decode
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Graded
public import Mathlib.Algebra.Category.Ring.Constructions

/-! # Künneth for differential forms -/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms

open scoped TensorProduct

variable {K L A B Z : Type} [CommRing K] [CommRing L] [CommRing A] [CommRing B] [CommRing Z]
  {f : K →+* A} {g : L →+* B} {h : L →+* Z}
  {i : A →+* Z} {j : B →+* Z} {n : ℕ}

public lemma prod_span [Algebra K A] [Algebra K B]
    (hi : Allows f h i) (hj : Allows g h j)
    (e : A ⊗[K] B ≃+* Z) (he : ∀ a b, e (a ⊗ₜ b) = i a * j b)
    (U : AddSubgroup (Forms h))
    (prod : ∀ x y, map i hi x * map j hj y ∈ U) (z) : z ∈ U := by
  suffices ∀ x y, map i hi x * z * map j hj y ∈ U by simpa using this 1 1
  induction z using induction with
  | add _ _ ih ik =>
    intro x y; rw [mul_add,add_mul]; exact U.add_mem (ih ..) (ik ..)
  | sym c l =>
    induction l generalizing c with
    | nil =>
      rw [sym_nil]
      obtain ⟨t,rfl⟩ := e.surjective c
      induction t with
      | add _ _ ih ik =>
        intro x y; rw [map_add,map_add,mul_add,add_mul]; exact U.add_mem (ih ..) (ik ..)
      | tmul a b =>
        intro x y
        rw [he,map_mul (C _), ← mul_assoc,mul_assoc _ (C _ (j _)),
          ← map_C _ hi, ← map_C _ hj, ← map_mul (map i hi), ← map_mul (map j hj)]
        apply prod
    | cons d l ih =>
      revert c; revert d; apply coproduct_ind i j e he
      · rintro _ (⟨a,rfl⟩|⟨b,rfl⟩) c x y
        · rw [← D_sym, ← mul_assoc, ← map_D _ hi, ← map_mul]; apply ih
        · rw [← D_sym,D_sym_comm,mul_smul_comm,smul_mul_assoc,
            ← mul_assoc (map _ _ _),mul_assoc, ← map_D _ hj, ← map_mul (map j hj)]
          exact zsmul_mem (ih ..) _
      · intro a b h k c x y
        rw [show sym _ c ((a+b)::l) = _ from (good _).sum _ [] ..,mul_add,add_mul]
        exact U.add_mem (h ..) (k ..)
      · intro a b h k c x y
        rw [show sym _ c ((a*b)::l) = _ from (good _).prod _ [] ..,mul_add,add_mul]
        exact U.add_mem (k ..) (h ..)

lemma proj_eq_zero {x} (hx : x ∈ grade f n) {m} (hne : n ≠ m) :
    proj f m x = 0 := by
  induction x, hx using grade_induction with
  | sym _ _ h => rw [proj_sym,h,ite_eq_right hne]
  | add _ _ _ _ ih ik => rw [map_add,ih,ik,add_zero]

lemma prod_graded [Algebra K A] [Algebra K B]
    (hi : Allows f h i) (hj : Allows g h j)
    (e : A ⊗[K] B ≃+* Z) (he : ∀ a b, e (a ⊗ₜ b) = i a * j b)
    (U : AddSubgroup (Forms h))
    (prod : ∀ {s t}, s+t=n → ∀ x ∈ grade f s, ∀ y ∈ grade g t,
      map i hi x * map j hj y ∈ U) {z} (hz : z ∈ grade h n) : z ∈ U := by
  rw [← mem_grade.mp hz]
  refine prod_span hi hj e he (U.comap (proj h n)) ?_ z
  intro x y
  change proj h n _ ∈ U
  induction x using induction with
  | add _ _ h k => rw [map_add,add_mul,map_add]; exact U.add_mem h k
  | sym a l =>
    induction y using induction with
    | add _ _ h k => rw [map_add,mul_add,map_add]; exact U.add_mem h k
    | sym b r =>
      have hx := sym_mem f a l rfl
      have hy := sym_mem g b r rfl
      have hm := mul_mem_grade (map_mem _ hi hx) (map_mem _ hj hy)
      by_cases eq : l.length+r.length = n
      · subst n; rw [mem_grade.mp hm]; exact prod rfl _ hx _ hy
      · rw [proj_eq_zero hm eq]; exact U.zero_mem

section
variable {X : GMod K}

public structure Presentation (σ : K →+* B) (g : L →+* B) (X : GMod K) where
  val (n : ℕ) : X n →+ Forms g
  inj (n : ℕ) : Function.Injective (val n)
  mem {n : ℕ} (x) : val n x ∈ grade g n
  range {n : ℕ} {x} : x ∈ grade g n → ∃ y, val n y = x
  smul {n : ℕ} (r x) : val n (r • x) = σ r • val n x

lemma project [Algebra K B] [Algebra K (Forms g)] [IsScalarTower K B (Forms g)]
    (p : Presentation (algebraMap K B) g X) :
    ∃ q : ∀ n, Forms g →ₗ[K] X n, (∀ n x, q n (p.val n x) = x) ∧
      ∀ m n, m ≠ n → ∀ x, q n (p.val m x) = 0 := by
  choose q eq using fun n x => p.range (n:=n) (proj_mem x)
  let r (n) : Forms g →ₗ[K] X n :=
    { toFun := q n
      map_add' := fun x y => p.inj n (by rw [map_add,eq,eq,eq,map_add])
      map_smul' := fun a x => p.inj n (by
        change _ = p.val n (a • _)
        rw [eq,p.smul,eq,← algebraMap_smul B a,proj_smul]) }
  exact ⟨r, fun n x => p.inj n ((eq n _).trans (mem_grade.mp (p.mem x))), fun m n h x =>
    p.inj n ((eq n _).trans ((proj_eq_zero (p.mem x) h).trans (map_zero _).symm))⟩
end

variable {X Y W : GMod K}

lemma kuni [Algebra K A] [Algebra K B] [Algebra K Z]
    (hf : ∀ r, D f (algebraMap K A r) = 0)
    (hg : ∀ r, D g (algebraMap K B r) = 0)
    (e : A ⊗[K] B ≃+* Z) (he : ∀ a b, e (a ⊗ₜ b) = i a * j b)
    (sq : ∀ s, h s = j (g s))
    (hi : Allows f h i) (hj : Allows g h j)
    (x : Presentation (algebraMap K A) f X)
    (y : Presentation (algebraMap K B) g Y)
    (z : Presentation (algebraMap K Z) h W)
    (p : X.Bilin Y W)
    (hp : ∀ {n s t} (l : s+t=n) u v, z.val n (p l u v) = map i hi (x.val s u) * map j hj (y.val t v)) :
    GMod.Kunneth p := by
  intro n
  let F := GMod.lift (@p n)
  change Function.Bijective F
  constructor
  · let := ((C f).comp (algebraMap K A)).toAlgebra' (fun _ => C_comm _ _)
    let := ((C g).comp (algebraMap K B)).toAlgebra' (fun _ => C_comm _ _)
    have : IsScalarTower K A (Forms f) := .of_algebraMap_eq fun _ => rfl
    have : IsScalarTower K B (Forms g) := .of_algebraMap_eq fun _ => rfl
    obtain ⟨L,hL⟩ := decode hf hg i j h e he sq hi hj
    obtain ⟨u,u_self,u_ne⟩ := project x
    obtain ⟨v,v_self,_⟩ := project y
    have eq (w) (s : GMod.Split n) :
        TensorProduct.map (u s.i) (v s.j) (L (z.val n (F w))) = w s := by
      induction w using GMod.tensor_induction with
      | zero => simp
      | add _ _ a b => simp [a,b]
      | @tmul i j l a b =>
        unfold F; rw [GMod.lift_tmul,hp,hL,TensorProduct.map_tmul]
        change _ = Pi.single (M := fun t : GMod.Split n => X t.i ⊗[K] Y t.j) ⟨i,j,l⟩ _ s
        by_cases he : i = s.i
        · obtain rfl : s = ⟨i,j,l⟩ := GMod.Split.i_inj he.symm
          rw [Pi.single_eq_same,u_self,v_self]; rfl
        · rw [Pi.single_eq_of_ne (fun e => he (congrArg GMod.Split.i e.symm)),u_ne _ _ he,
            TensorProduct.zero_tmul]
    intro a b h
    funext s; rw [← eq a,← eq b,h]
  · intro w
    have mem : z.val n w ∈ AddMonoidHom.range ((z.val n).comp F.toAddMonoidHom) := by
      refine prod_graded hi hj e he _ ?_ (z.mem w)
      intro s t l a ha b hb
      obtain ⟨a,rfl⟩ := x.range ha
      obtain ⟨b,rfl⟩ := y.range hb
      refine ⟨GMod.tmul _ _ l a b, ?_⟩
      change z.val n (GMod.lift (@p n) _) = _
      rw [GMod.lift_tmul,hp]
    obtain ⟨b,hb⟩ := mem
    exact ⟨b, z.inj n hb⟩

open CommRingCat CategoryTheory

public theorem kun_prod (σ : K →+* L)
    (sq : ∀ s, h s = j (g s))
    (po : IsPushout (ofHom f) (ofHom (g.comp σ)) (ofHom i) (ofHom j))
    (hi : Allows f h i) (hj : Allows g h j)
    (x : Presentation f f X)
    (y : Presentation (g.comp σ) g Y)
    (z : Presentation (h.comp σ) h W)
    (p : X.Bilin Y W)
    (hp : ∀ {n s t} (l : s+t=n) u v, z.val n (p l u v) =
      map i hi (x.val s u) * map j hj (y.val t v)) :
    GMod.Kunneth p := by
  let := f.toAlgebra
  let := (g.comp σ).toAlgebra
  let := (h.comp σ).toAlgebra
  let := i.toAlgebra
  let := j.toAlgebra
  have : IsScalarTower K B Z := .of_algebraMap_eq fun r => sq _
  have : IsScalarTower K A Z :=
    .of_algebraMap_eq fun r => (sq _).trans (congrArg (·.hom r) po.w.symm)
  have : Algebra.IsPushout K A B Z := isPushout_iff_isPushout.mp po
  exact kuni (f:=f) (g:=g) (h:=h) (i:=i) (j:=j)
    (D_const _) (fun r => D_const g (σ r))
    (Algebra.IsPushout.equiv K A B Z).toRingEquiv
    (Algebra.IsPushout.equiv_tmul K A B Z) sq hi hj x y z p hp

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms
