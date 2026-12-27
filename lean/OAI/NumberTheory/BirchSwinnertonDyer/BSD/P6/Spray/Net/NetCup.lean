module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Net
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Simplex.LensSimplex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGPair

/-!
# Net operations: cup, pullback, change of coefficients
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open Plate

namespace Net
open Common Simplex

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {p : Y → X} {A : Type} [CommRing A]

structure Split (n : ℕ) where
  i : ℕ
  j : ℕ
  eq : i+j=n

lemma Split.ext_i {n} {s t : Split n} (e : s.i = t.i) : s = t := by
  have eq : s.j = t.j := by have := s.eq; have := t.eq; omega
  cases s; cases t; congr

instance {n} : Fintype (Split n) :=
  let f : Split n → Fin (n+1) := fun s => ⟨s.i, by have := s.eq; omega⟩
  Fintype.ofInjective f (fun _ _ e => Split.ext_i (congrArg Fin.val e))

private def product (a b : Net p A) (n) (t : Tuple p n) : A :=
  ∑ s : Split n, val a s.i (t.sub (front s.eq)) * val b s.j (t.sub (back s.eq))

private def mul : Net p A →+ Net p A →+ Net p A :=
  biHom (fun a b => of (product a b)
    (fun n t t' h => Finset.sum_congr rfl fun s _ =>
      congrArg₂ _ (steady a _ (h.map (Arrayed.continuous_sub _)))
        (steady b _ (h.map (Arrayed.continuous_sub _))))
    (by
      obtain ⟨N,ha⟩ := bound a
      obtain ⟨M,hb⟩ := bound b
      refine ⟨N+M, fun n hn t => Finset.sum_eq_zero fun s _ => ?_⟩
      by_cases h : N ≤ s.i
      · rw [ha s.i h,zero_mul]
      · rw [hb s.j (by have := s.eq; omega),mul_zero]))
    (by intros; apply ext; simp [product,add_mul,Finset.sum_add_distrib])
    (by intros; apply ext; simp [product,mul_add,Finset.sum_add_distrib])

private lemma deg_mul {i j : ℤ} {a b : Net p A}
    (ha : (Net p A).Deg i a) (hb : (Net p A).Deg j b) :
    (Net p A).Deg (i+j) (mul a b) := by
  refine (deg_iff _).mpr fun n hn t => Finset.sum_eq_zero fun s _ => ?_
  by_cases h : i ≠ s.i
  · rw [(deg_iff _).mp ha s.i h,zero_mul]
  · rw [(deg_iff _).mp hb s.j (by have := s.eq; omega),mul_zero]

private lemma val_mul {i j n : ℕ} (e : i+j=n) {a : Net p A} (b)
    (ha : (Net p A).Deg i a) (t) :
    val (mul a b) n t = val a i (t.sub (front e)) * val b j (t.sub (back e)) := by
  exact Fintype.sum_eq_single (⟨i,j,e⟩ : Split n) fun s h => by
    have h' : s.i ≠ i := fun k => h (Split.ext_i k)
    rw [(deg_iff _).mp ha s.i (by omega), zero_mul]

lemma tw_nat {A : Type} [AddCommGroup A] (i : ℕ) (x : A) :
    tw i x = (-1 : ℤ)^i • x := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.cast_succ,tw_add_one,ih,pow_succ,mul_neg_one,neg_smul]

private lemma d_mul_deg {i j : ℕ} {a b : Net p A}
    (ha : (Net p A).Deg i a) (hb : (Net p A).Deg j b) :
    (Net p A).d (mul a b) =
    mul ((Net p A).d a) b + mul ((Net p A).odd a) ((Net p A).d b) := by
  rw [ha.odd, map_tw, tw_hom_apply]
  apply ext_deg (i+j+1)
    ((deg_mul ha hb).d.cast (by omega))
    (((deg_mul ha.d hb).cast (by omega)).add (((deg_mul ha hb.d).tw _).cast (by omega)))
  intro t
  cases t using Arrayed.over_cases with
  | _ x v =>
    rw [val_d_delta,delta_over,val_add,val_tw]
    simp_rw [val_mul (Nat.succ_add i j) b (ha.d.cast (by omega)),
      val_mul (show i+(j+1)=i+j+1 by omega) _ ha,val_mul (j:=j) rfl b ha]
    rw [tw_nat]
    exact δ_aw AddMonoidHom.mul (fun w => val a i (.over x w)) (fun w => val b j (.over x w)) rfl v

private lemma d_mul (a b : Net p A) :
    (Net p A).d (mul a b) =
    mul ((Net p A).d a) b + mul ((Net p A).odd a) ((Net p A).d b) := by
  induction a using Net.induction with
  | add _ _ h k => simp [h,k]; abel
  | deg i a ha =>
    induction b using Net.induction with
    | add _ _ h k => simp [h,k]; abel
    | deg j b hb => exact d_mul_deg ha hb

/-- Cup via overlap of tuples. -/
def cup (p : Y → X) (A : Type) [CommRing A] :
    (Net p A).Pair (Net p A) (Net p A) :=
  ⟨mul,fun _ _ _ _ => deg_mul,d_mul⟩

lemma val_cup_sum (a b : Net p A) (n) (t) :
    val (cup p A a b) n t =
      ∑ s : Split n, val a s.i (t.sub (front s.eq)) * val b s.j (t.sub (back s.eq)) := by rfl

lemma val_cup {i j n : ℕ} (e : i+j=n) {a : Net p A}
    (ha : (Net p A).Deg i a) (b) (t) :
    val (cup p A a b) n t = val a i (t.sub (front e)) * val b j (t.sub (back e)) :=
  val_mul e b ha t

lemma val_cup' {i j n : ℕ} (e : i+j=n) (a : Net p A) {b}
    (hb : (Net p A).Deg j b) (t) :
    val (cup p A a b) n t = val a i (t.sub (front e)) * val b j (t.sub (back e)) := by
  rw [val_cup_sum]
  exact Fintype.sum_eq_single (⟨i,j,e⟩ : Split n) fun s h => by
    have h' : s.i ≠ i := fun k => h (Split.ext_i k)
    rw [(deg_iff _).mp hb s.j (by have := s.eq; omega),mul_zero]

lemma bilinear_cup : (cup p A).Bilinear A := by
  constructor <;> intros <;> apply ext <;> intros <;>
    simp only [val_smul,val_cup_sum,smul_mul_assoc,mul_smul_comm,Finset.smul_sum]

lemma cup_assoc (a b c : Net p A) :
    cup p A (cup p A a b) c = cup p A a (cup p A b c) := by
  induction a using Net.induction with
  | add _ _ h k => simp [h,k]
  | deg i a ha =>
    induction b using Net.induction with
    | add _ _ h k => simp [h,k]
    | deg j b hb =>
      induction c using Net.induction with
      | add _ _ h k => simp [h,k]
      | deg k c hc =>
        apply ext_deg (i+j+k)
          (((cup p A).deg ((cup p A).deg ha hb) hc).cast (by omega))
          (((cup p A).deg ha ((cup p A).deg hb hc)).cast (by omega))
        intro t
        rw [val_cup' rfl _ hc,val_cup rfl ha,
          val_cup (Nat.add_assoc i j k).symm ha,val_cup rfl hb,mul_assoc]
        simp only [Arrayed.sub_sub]
        rw [back_back _ _ (show i + j = i+j from rfl)]
        rfl

/-- Degree zero cochain from function on X. -/
def dye (p : Y → X) (f : X → A) (hf : Steady f) : Net p A :=
  single 0 (fun t => f t.x) (fun _ _ h => hf (h.map Arrayed.continuous_x))

lemma deg_dye (f : X → A) (hf) : (Net p A).Deg 0 (dye p f hf) :=
  deg_single ..

@[simp] lemma val_dye (f : X → A) (hf t) : val (dye p f hf) 0 t = f t.x :=
  val_single_apply ..

lemma cycle_dye (f : X → A) (hf) : (Net p A).Cycle (dye p f hf) := by
  apply (cycle_iff_deg 0 (deg_dye ..)).mpr
  intro t
  simp [delta, Fin.sum_univ_two]


@[simp] lemma val_dye_cup (f : X → A) (hf b n t) :
    val (cup p A (dye p f hf) b) n t = f t.x * val b n t := by
  rw [val_cup (Nat.zero_add n) (deg_dye ..),val_dye,back_id]
  rfl

@[simp] lemma val_cup_dye (f : X → A) (hf a n t) :
    val (cup p A a (dye p f hf)) n t = val a n t * f t.x := by
  rw [val_cup' (Nat.add_zero n) _ (deg_dye ..),val_dye]
  rfl

@[simp] lemma dye_const_cup (c : A) (b : Net p A) :
    cup p A (dye p (fun _ => c) (fun _ _ _ => rfl)) b = c • b :=
  ext (by simp)

@[simp] lemma cup_dye_const (c : A) (a : Net p A) :
    cup p A a (dye p (fun _ => c) (fun _ _ _ => rfl)) = c • a :=
  ext (by simp [mul_comm])

variable {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y'] {q : Y' → X'}
variable {B : Type} [CommRing B]

/-- Lift a degreewise transformation to a map of complexes. -/
def transform (F : ∀ n : ℕ, (Tuple p n → A) →+ Tuple q n → B)
    (hs : ∀ n f, Steady f → Steady (F n f))
    (hd : ∀ n f, delta (F n f) = F (n+1) (delta f)) :
    (Net p A).Hom (Net q B) := DG.Hom.mkZero {
      toFun c := of (fun n => F n (val c n))
        (fun n => hs n _ (steady c n))
        (by
          obtain ⟨N,h⟩ := bound c
          exact ⟨N, fun n hn =>
            congrFun ((congrArg (F n) (funext (h n hn))).trans (map_zero _))⟩)
      map_zero' := ext fun n => congrFun (map_zero (F n))
      map_add' c d := ext fun n => congrFun (map_add (F n) (val c n) (val d n))
    }
    (fun i c hc => (deg_iff _).mpr fun n hn =>
      congrFun ((congrArg (F n) (funext ((deg_iff _).mp hc n hn))).trans (map_zero _)))
    (fun c => ext (by
      rintro (_|n)
      · exact congrFun (map_zero (F 0)).symm
      · exact congrFun (hd n (val c n))))

lemma val_transform (F hs hd) (c : Net p A) (n) (t : Tuple q n) :
    val (transform (B := B) F hs hd c) n t = F n (val c n) t := by rfl

def pull (s : Boxed p q) (A : Type) [CommRing A] :
    (Net q A).Hom (Net p A) :=
  transform (fun _ => {
    toFun f := f ∘ s.map
    map_zero' := rfl
    map_add' _ _ := rfl
  }) (fun _ _ hf _ _ h => hf (h.map s.continuous_map))
     (fun _ _ => rfl)

@[simp] lemma val_pull (s : Boxed p q) (c : Net q A) (n t) :
    val (pull s A c) n t = val c n (s.map t) := by rfl


lemma linear_pull (s : Boxed p q) : (pull s A).Linear A :=
  fun _ _ => ext (by simp)

lemma pull_cup (s : Boxed p q) (a b : Net q A) :
    pull s A (cup q A a b) = cup p A (pull s A a) (pull s A b) :=
  ext (by intros; simp only [val_pull,val_cup_sum,Boxed.map_sub])

@[simp] lemma pull_id (a : Net p A) : pull (.id p) A a = a :=
  ext (by simp)

@[simp] lemma pull_comp {X'' Y'' : Type} [TopologicalSpace X''] [TopologicalSpace Y'']
    {r : Y'' → X''} (t : Boxed q r) (s : Boxed p q) (a : Net r A) :
    pull (t.comp s) A a = pull s A (pull t A a) :=
  ext (by simp)

/-- Change coefficient ring. -/
def coeff (p : Y → X) (φ : A →+* B) : (Net p A).Hom (Net p B) :=
  transform (fun _ => {
    toFun f := φ ∘ f
    map_zero' := funext fun _ => map_zero _
    map_add' _ _ := funext fun _ => map_add _ _ _
  }) (fun _ _ hf _ _ h => congrArg φ (hf h))
     (fun n f => funext fun t => by
       change delta (φ ∘ f) t = φ (delta f t)
       simp [delta,map_sum])

@[simp] lemma val_coeff (φ : A →+* B) (c : Net p A) (n t) :
    val (coeff p φ c) n t = φ (val c n t) := by rfl

lemma semilinear_coeff (φ : A →+* B) : (coeff p φ).Semilinear φ :=
  fun _ _ => ext (by simp)

lemma coeff_cup (φ : A →+* B) (a b : Net p A) :
    coeff p φ (cup p A a b) = cup p B (coeff p φ a) (coeff p φ b) :=
  ext (by simp [val_cup_sum,map_sum])

lemma coeff_pull (φ : A →+* B) (s : Boxed p q) (a : Net q A) :
    coeff p φ (pull s A a) = pull s B (coeff q φ a) :=
  ext (by simp)

@[simp] lemma coeff_id (a : Net p A) : coeff p (.id A) a = a :=
  ext (by simp)

@[simp] lemma coeff_comp {C : Type} [CommRing C] (ψ : B →+* C) (φ : A →+* B) (a : Net p A) :
    coeff p (ψ.comp φ) a = coeff p ψ (coeff p φ a) :=
  ext (by simp)

omit [TopologicalSpace X] [TopologicalSpace Y] in
lemma delta_zero_one (f : Tuple p 0 → A) (t : Tuple p 1) :
    delta f t = f (.pt p (t.v 1)) - f (.pt p (t.v 0)) := by
  have h0 : (Tuple.pt p (t.v 1)) = t.sub (0 : Fin 2).succAbove :=
    Arrayed.ext_v (by intro i; fin_cases i; rfl)
  have h1 : (Tuple.pt p (t.v 0)) = t.sub (1 : Fin 2).succAbove :=
    Arrayed.ext_v (by intro i; fin_cases i; rfl)
  rw [h0,h1]
  simp [delta,Fin.sum_univ_two, sub_eq_add_neg]


omit [TopologicalSpace X] [TopologicalSpace Y] in
lemma delta_one_two (f : Tuple p 1 → A) (t : Tuple p 2) :
    delta f t =
        f (Tuple.pair _ _ (t.eq 1 2))
      - f (Tuple.pair _ _ (t.eq 0 2))
      + f (Tuple.pair _ _ (t.eq 0 1)) := by
  have h0 : Tuple.pair _ _ (t.eq 1 2) = t.sub (0 : Fin 3).succAbove :=
    Tuple.pair_eq rfl rfl
  have h1 : Tuple.pair _ _ (t.eq 0 2) = t.sub (1 : Fin 3).succAbove :=
    Tuple.pair_eq rfl rfl
  have h2 : Tuple.pair _ _ (t.eq 0 1) = t.sub (2 : Fin 3).succAbove :=
    Tuple.pair_eq rfl rfl
  rw [h0,h1,h2]
  rw [delta,Fin.sum_univ_three]
  norm_num [sub_eq_add_neg]

omit [TopologicalSpace X] [TopologicalSpace Y] in
lemma delta_two_three (f : Tuple p 2 → A) (t : Tuple p 3) :
    delta f t =
        f (Tuple.triple _ _ _ (t.eq 1 2) (t.eq 2 3))
      - f (Tuple.triple _ _ _ (t.eq 0 2) (t.eq 2 3))
      + f (Tuple.triple _ _ _ (t.eq 0 1) (t.eq 1 3))
      - f (Tuple.triple _ _ _ (t.eq 0 1) (t.eq 1 2)) := by
  have h0 : Tuple.triple _ _ _ (t.eq 1 2) (t.eq 2 3) = t.sub (0 : Fin 4).succAbove :=
    Tuple.triple_eq rfl rfl rfl
  have h1 : Tuple.triple _ _ _ (t.eq 0 2) (t.eq 2 3) = t.sub (1 : Fin 4).succAbove :=
    Tuple.triple_eq rfl rfl rfl
  have h2 : Tuple.triple _ _ _ (t.eq 0 1) (t.eq 1 3) = t.sub (2 : Fin 4).succAbove :=
    Tuple.triple_eq rfl rfl rfl
  have h3 : Tuple.triple _ _ _ (t.eq 0 1) (t.eq 1 2) = t.sub (3 : Fin 4).succAbove :=
    Tuple.triple_eq rfl rfl rfl
  rw [h0,h1,h2,h3]
  rw [delta,Fin.sum_univ_four]
  norm_num [sub_eq_add_neg]

end Net
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
