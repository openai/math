module

public import OAI.NumberTheory.Langlands.AG.WP.Vec

/-! # The punctured cone -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.WP

variable {k : Type} [CommRing k] {X : Space k}
  {I : Type} (w : Weights I) {E : I → QC X} {A B C : CommAlgCat.{0} k}
  {x : X A} {y : X B} {v : X C}

namespace Vec

lemma map_id (z : Vec E x) : z.map (𝟙 _) (X.map_id _) = z := by
  refine (map_eq_iff ..).mpr ⟨rfl,fun i v => ?_⟩
  rw [QC.map_id]; rfl

lemma map_comp (φ : A ⟶ B) (ψ : B ⟶ C) (h : X.map φ x = y) (g : X.map ψ y = v)
    (z : Vec E x) :
    z.map (φ ≫ ψ) (by rw [Space.map_comp,h,g]) = (z.map φ h).map ψ g := by
  refine (map_eq_iff ..).mpr ⟨rfl,fun i a => ?_⟩
  rw [← QC.map_map _ φ ψ h g,map_v,map_v]
  rfl

end Vec

variable (E)

def baseMove (φ : A ⟶ B) (p : (x : X A) × Vec E x) : (y : X B) × Vec E y :=
  ⟨_,p.2.map φ rfl⟩

private lemma move_mk (φ : A ⟶ B) (h : X.map φ x = y) (z : Vec E x) :
    baseMove E φ ⟨x,z⟩ = ⟨y,z.map φ h⟩ := by cases h; rfl

def cone : Space k where
  obj A := (x : X A) × Vec E x
  map φ := baseMove E φ
  map_id := by
    rintro A ⟨x,z⟩
    rw [move_mk _ _ (X.map_id x),Vec.map_id]
  map_comp := by
    rintro A B C φ ψ ⟨x,z⟩
    rw [move_mk _ _ (X.map_comp φ ψ x), Vec.map_comp _ _ rfl rfl]
    rfl

lemma cone_map (φ : A ⟶ B) (h : X.map φ x = y) (z : Vec E x) :
    (cone E).map φ ⟨x,z⟩ = ⟨y,z.map φ h⟩ := move_mk ..

lemma cone_map_eq_iff (φ : A ⟶ B) (p q) :
    (cone E).map φ p = q ↔ ∃ h : X.map φ p.1 = q.1, p.2.map φ h = q.2 := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  · rcases p with ⟨x,z⟩
    rcases q with ⟨y,a⟩
    rintro ⟨h,he⟩
    exact (cone_map E φ h z).trans (congrArg (Sigma.mk y) he)

def coneProj : cone E ⟶ X := ⟨fun p => p.1, fun _ _ => rfl⟩

variable [Finite I]

def punctured : Subsp (cone E) where
  mem p := p.2.Regular w
  map φ _ h := h.map φ rfl

def quotient : (punctured w E).space ⟶ space w E where
  app p := p.val.2.pt p.property
  naturality φ p := (Vec.map_pt φ rfl p.property).symm

@[reassoc] lemma quotient_π :
    quotient w E ≫ π w E = (punctured w E).ι ≫ coneProj E := rfl

variable {E}

def Weights.mult (i : I) := w.D / w.b i

omit [Finite I] in
lemma Weights.mult_pos (i : I) : 0 < w.mult i :=
  Nat.div_pos (w.le i) (w.pos i)

omit [Finite I] in
lemma Weights.mult_mul (i : I) : w.mult i * w.b i = w.D :=
  Nat.div_mul_cancel (w.dvd i)

omit [Finite I] in
lemma Weights.slack_power (i : I) : w.slack (w.power i) = 0 := by
  simp [slack, wt,power,Nat.div_mul_cancel (w.dvd i)]

def mono (i : I) :
    QC.word E (w.power i).val ⟶ forms w E :=
  QC.wordHom (fun i => QC.inr _ (E i) : ∀ i, E i ⟶ block (E i)) _ ≫
    part w E (w.power i)

lemma eval_mono (i : I) (z : Vec E x) (a) :
    z.eval w ((mono w i).app x a) =
      WordTensor.eval z.v (w.power i).val a := by
  rw [mono, QC.comp_app, Vec.eval_part,Weights.slack_power,pow_zero,one_mul]
  exact WordTensor.eval_map
    (fun i => (QC.inr (QC.unit X) (E i)).appL x)
    z.v (z.coord w)
    (fun i a => by
      change z.u ^ w.b i * 0 + z.v i a = z.v i a
      simp only [mul_zero,zero_add]) _ a

lemma frame_edge (i : I) (z : Vec E x) (hz : z.Regular w) (a) :
    (z.frame hz).coeff ((edge w E i).app (z.pt hz) a) =
      WordTensor.eval z.v (w.power i).val a :=
  eval_mono w i z a

end OAI.NumberTheory.Langlands.AG.WP

namespace OAI.NumberTheory.Langlands.AG.WordTensor

open scoped TensorProduct
variable {I R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
  {M : I → ModuleCat.{0} R} {N : I → ModuleCat.{0} S}

def power (i : I) (a : M i) :
    ∀ n, carrier M (List.replicate n i)
  | 0 => (1:R)
  | n+1 => a ⊗ₜ[R] power i a n

lemma map_power (f : ∀ i, M i →ₛₗ[σ] N i) (i : I) (a : M i) (n) :
    map f _ (power i a n) = power i (f i a) n := by
  induction n with
  | zero => exact map_one σ
  | succ n ih =>
    exact congrArg (TensorProduct.tmul S (f i a)) ih

lemma eval_power (f : ∀ i, M i →ₗ[R] R) (i : I) (a : M i) (n) :
    eval f _ (power i a n) = f i a ^ n := by
  induction n with
  | zero => exact (pow_zero _).symm
  | succ n ih =>
    rw [pow_succ',← ih]
    exact eval_tmul ..

end OAI.NumberTheory.Langlands.AG.WordTensor

namespace OAI.NumberTheory.Langlands.AG.WP.Vec

variable {k : Type} [CommRing k] {X : Space k} {I : Type}
  (w : Weights I) {E : I → QC X} {A : CommAlgCat.{0} k} {x : X A} (z : Vec E x)

private lemma coord_mem {J : Ideal A} (hu : z.u ∈ J)
    (hv : ∀ i a, z.v i a ∈ J) (i b) :
    z.coord w i b ∈ J := by
  rcases b with ⟨a,b⟩
  rw [coord_pair]
  exact J.add_mem (J.mul_mem_right _ (J.pow_mem_of_mem hu _ (w.pos i))) (hv i b)

private lemma tensor_mem {J : Ideal A} (hu : z.u ∈ J)
    (hv : ∀ i a, z.v i a ∈ J) (i l t) :
    WordTensor.eval (z.coord w) (i :: l) t ∈ J := by
  induction t using TensorProduct.inductionOn with
  | add _ _ h h' => rw [map_add]; exact J.add_mem h h'
  | tmul =>
    rw [WordTensor.eval_tmul]
    exact J.mul_mem_right _ (z.coord_mem w hu hv i _)

variable [Finite I]

lemma eval_mem {J : Ideal A} (hu : z.u ∈ J)
    (hv : ∀ i a, z.v i a ∈ J) (a) :
    z.eval w a ∈ J := by
  rw [eval_apply]
  apply J.sum_mem
  rintro ⟨l,h⟩ _
  cases l with
  | nil =>
    refine J.mul_mem_right _ ?_
    simpa only [Weights.slack,Weights.wt,List.map_nil,List.sum_nil,Nat.sub_zero] using
      J.pow_mem_of_mem hu _ w.posD
  | cons =>
    exact J.mul_mem_left _ (z.tensor_mem w hu hv _ _ _)

lemma eval_power (i : I) (a : (E i).obj x) :
    z.eval w ((mono w i).app x (WordTensor.power i a (w.mult i))) =
      z.v i a ^ w.mult i := by
  erw [eval_mono]
  exact WordTensor.eval_power z.v i a _

variable {w z}

lemma regular_of_v (i : I) (a : (E i).obj x) (hu : IsUnit (z.v i a)) :
    z.Regular w := by
  apply regular_of_eval
    (a := (mono w i).app x (WordTensor.power i a (w.mult i)))
  rw [eval_power]
  exact hu.pow _

lemma regular_iff [IsLocalRing A] :
    z.Regular w ↔ IsUnit z.u ∨ ∃ i a, IsUnit (z.v i a) := by
  constructor
  · intro h
    by_contra! hc
    obtain ⟨b,hb⟩ := h 1
    have a := z.eval_mem w (J := IsLocalRing.maximalIdeal A) hc.1 hc.2 b
    rw [hb] at a
    exact a isUnit_one
  · rintro (hu|⟨i,a,ha⟩)
    · exact regular_of_u hu
    · exact regular_of_v i a ha

end OAI.NumberTheory.Langlands.AG.WP.Vec
