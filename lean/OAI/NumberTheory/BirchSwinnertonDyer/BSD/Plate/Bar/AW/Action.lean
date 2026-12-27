module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.AW.Context
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TensorOf

/-!
# Action by paths in the syntax

For any diagram E (depending e.g. on z), supported in degrees [-d,0],
construct syntax for acting on E by paths b→z of length d.
The result preserves arrows into the point diagram; this suffices to
check its interpretation, in applications using contractible test spaces.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.AW
open CategoryTheory ProdCat

open Dia DMat

abbrev dot := Dia.of One

abbrev merge : dot.tensor dot ⟶ᵈ dot :=
  (ofProd ..).hom ≫ᵈ ofHom (fst ..)

namespace Action

variable (E : Dia Ctx)

abbrev S := E.map reset
abbrev L (d : ℕ) := (S E).tensor (BZ.W d)

/-! ### Associating the fresh slot -/

variable (D : Dia Ctx)

/-- Associate the new slot with the second tensorand, the first being independent of z. -/
@[instance_reducible] def assoc :
    DMat ((S E).tensor (D.map fresh)).X (((S E).tensor D).map fresh).X :=
  diag fun _ => (associator ..).inv

lemma assoc_closed :
    ((S E).tensor (D.map fresh)).δ ≫ₘ assoc E D =
      assoc E D ≫ₘ (((S E).tensor D).map fresh).δ := by
  funext ⟨i,j⟩
  simp [seq_apply, δ_tensor_apply, S, assoc, δ_map, DMat.map_apply]
  rfl

/-! ### Coefficient extension -/

variable {I J K : Type} {X : I → Ctx} {Y : J → Ctx} {Z : K → Ctx}

@[instance_reducible] def extend (n : ℤ) (m : DMat X Y) :
    DMat (objProd (S E).X X) (objProd (S E).X Y) :=
  DMat.tensor (S E).deg n (DMat.id _) m

lemma extend_seq (n n' : ℤ) (m : DMat X Y) (m' : DMat Y Z) :
    extend E n m ≫ₘ extend E n' m' = extend E (n+n') (m ≫ₘ m') := by
  simp [extend, tensor_seq _ _ _ _ Deg.id]

lemma extend_seq_zero (m : DMat X Y) (m' : DMat Y Z) :
    extend E 0 m ≫ₘ extend E 0 m' = extend E 0 (m ≫ₘ m') :=
  extend_seq ..

lemma extend_reset (n : ℤ) (m : DMat X Y) :
    (extend E n m).map reset = extend E n (m.map reset) := rfl

lemma extend_homotopy (D' : Dia Ctx) (k h : DMat D.X D'.X)
    (hk : D.δ ≫ₘ k = h - k ≫ₘ D'.δ) :
    ((S E).tensor D).δ ≫ₘ extend E (-1) k =
      extend E 0 h - extend E (-1) k ≫ₘ ((S E).tensor D').δ := by
  rw [δ_tensor, δ_tensor]
  unfold extend
  rw [tensorδ_seq _ _ _ _ Deg.id, seq_tensorδ, hk]
  simp
  rw [← sub_sub, sub_neg_eq_add, add_comm (DMat.tensor _ 0 _ _), add_sub_assoc]

/-! ### Primitive for entering the fresh slot -/

variable (d : ℕ)

@[instance_reducible] def enter (D : Dia Ctx) : DMat D.X (D.map fresh).X :=
  nat D.X η

abbrev π : L E (d+1) ⟶ᵈ L E d :=
  (S E).id.tensor (BZ.i d)
abbrev aug : L E d ⟶ᵈ (S E).tensor dot :=
  (S E).id.tensor (BZ.u d)
abbrev bp : (S E).tensor dot ⟶ᵈ (L E d).map reset :=
  (S E).id.tensor (unitPath d)

/-- The portion via endpoint reset and the unit path b→b. -/
def marked : DMat (L E d).X ((L E d).map fresh).X :=
  (aug E d).mat ≫ₘ (bp E d).mat ≫ₘ (enter (L E d)).map reset

/-- Homotopy operator connecting marked and enter, on extending bar length by one. -/
def P : DMat (L E (d+1)).X ((L E d).map fresh).X :=
  extend E (-1) (BZ.k d) ≫ₘ assoc E (BZ.W d)

lemma P_deg : (P E d).Deg (L E (d+1)).deg (L E d).deg (-1) :=
  ((Deg.id.tensor (BZ.kdeg d)).seq .diag)

lemma P_bp : (bp E (d+1)).mat ≫ₘ (P E d).map reset = 0 := by
  change extend E 0 (unitPath (d+1)).mat ≫ₘ _ = _
  rw [P, DMat.map_seq, ← DMat.seq_assoc, extend_reset, extend_seq, unit_k]
  simp [extend]

lemma extend_f :
    extend E 0 (BZ.f d).mat ≫ₘ assoc E (BZ.W d) = enter (L E d) := by
  rw [f_η]
  rfl

lemma extend_g :
    extend E 0 (BZ.g d).mat ≫ₘ assoc E (BZ.W d) =
      (bp E d).mat ≫ₘ (enter (L E d)).map reset := by
  rw [g_unit, ← extend_f, DMat.map_seq, extend_reset]
  rw [← extend_seq_zero E (unitPath d).mat ((BZ.f d).mat.map reset), DMat.seq_assoc]
  rfl

lemma extend_face :
    extend E 0 (BZ.f d - BZ.u d ≫ᵈ BZ.g d).mat ≫ₘ assoc E (BZ.W d) =
      enter (L E d) - marked E d := by
  have h : extend E 0 (BZ.f d - BZ.u d ≫ᵈ BZ.g d).mat =
      extend E 0 (BZ.f d).mat - extend E 0 (BZ.u d).mat ≫ₘ extend E 0 (BZ.g d).mat := by
    rw [Hom.mat_sub, Hom.mat_post, extend_seq]
    exact tensor_sub ..
  rw [h, sub_seq, extend_f, DMat.seq_assoc, extend_g]
  rfl

lemma δP :
    (L E (d+1)).δ ≫ₘ P E d =
      (π E d).mat ≫ₘ (enter (L E d) - marked E d) -
        (P E d ≫ₘ ((L E d).map fresh).δ) := by
  let face := BZ.f d - BZ.u d ≫ᵈ BZ.g d
  have h : (BZ.W (d+1)).δ ≫ₘ BZ.k d =
      (BZ.i d).mat ≫ₘ face.mat - BZ.k d ≫ₘ ((BZ.W d).map fresh).δ := by
    rw [δ_fresh]
    exact BZ.δk d
  have h' := extend_homotopy E (BZ.W (d+1)) ((BZ.W d).map fresh) _ _ h
  have hm : (π E d).mat = extend E 0 (BZ.i d).mat := rfl
  rw [hm]
  unfold P
  rw [DMat.after h', sub_seq, ← extend_seq_zero E (BZ.i d).mat face.mat, DMat.seq_assoc,
    extend_face, DMat.seq_assoc, assoc_closed, DMat.seq_assoc]

/-! ### Solving by degree -/

section
variable (F : Dia Ctx)

/-- Defect of a matrix of degree zero. -/
def defect (D E : Dia Ctx) (m : DMat D.X E.X) :=
  D.δ ≫ₘ m - m ≫ₘ E.δ

lemma defect_cycle (m : DMat D.X E.X) :
    D.δ ≫ₘ defect D E m = -(defect D E m ≫ₘ E.δ) := by
  simp [defect, DMat.after D.δδ, E.δδ]

lemma defect_seq (m : DMat D.X E.X) (n : DMat E.X F.X) :
    defect D F (m ≫ₘ n) = defect D E m ≫ₘ n + m ≫ₘ defect E F n := by
  simp [defect, ← add_sub_assoc]

lemma defect_sub (m n : DMat D.X E.X) :
    defect D E (m - n) = defect D E m - defect D E n := by
  simp [defect]
  exact sub_sub_sub_comm ..

lemma enter_seq (m : DMat D.X E.X) :
    enter D ≫ₘ m.map fresh = m ≫ₘ enter E :=
  (DMat.naturality m η).symm

end

structure Partial where
  H : DMat (L E d).X E.X
  deg : H.Deg (L E d).deg E.deg 0
  augments (u : E ⟶ᵈ dot) :
    H ≫ₘ u.mat = ((u.map reset).tensor (BZ.u d) ≫ᵈ merge).mat
  unit : (bp E d).mat ≫ₘ (defect (L E d) E H).map reset = 0
  low (i) (hi : -(d : ℤ) < (L E d).deg i) :
    defect (L E d) E H i = 0

abbrev plus := E.map fresh

/-- Drop the new slot. Not closed. -/
def drop : DMat (plus E).X E.X :=
  diag fun _ => fst ..

lemma enter_drop : enter E ≫ₘ drop E = DMat.id _ := rfl

namespace Partial

variable {E d} (p : Partial E d)

abbrev A := defect (L E d) E p.H

lemma A_deg : p.A.Deg (L E d).deg E.deg 1 :=
  (((L E d).δ_deg.seq p.deg).sub (p.deg.seq E.δ_deg))

lemma marked_A :
    marked E d ≫ₘ p.A.map fresh = 0 := by
  have h := congrArg (fun m => DMat.map m reset) (enter_seq E (L E d) p.A)
  simp only [DMat.map_seq] at h
  erw [marked, DMat.seq_assoc, DMat.seq_assoc, h, DMat.after p.unit]
  simp

/-- A correction term with an extra slot. -/
def Q : DMat (L E (d+1)).X (plus E).X :=
  P E d ≫ₘ p.A.map fresh

lemma Q_deg : p.Q.Deg (L E (d+1)).deg (plus E).deg 0 :=
  (P_deg E d).seq (p.A_deg.map fresh)

lemma Q_bp : (bp E (d+1)).mat ≫ₘ p.Q.map reset = 0 := by
  rw [Q, DMat.map_seq, DMat.after (P_bp E d), zero_seq]

lemma Q_defect :
    defect (L E (d+1)) (plus E) p.Q =
      (π E d).mat ≫ₘ p.A ≫ₘ enter E := by
  have h : ((L E d).map fresh).δ ≫ₘ p.A.map fresh =
      -(p.A.map fresh ≫ₘ (plus E).δ) := by
    have k := congrArg (fun m => DMat.map m fresh) (defect_cycle E (L E d) p.H)
    simp only [DMat.map_seq, DMat.map_neg] at k
    exact k
  unfold Q defect
  rw [DMat.after (δP E d), sub_seq, DMat.seq_assoc, sub_seq, p.marked_A,
    sub_zero, enter_seq E (L E d), DMat.seq_assoc, h, seq_neg, DMat.seq_assoc,
    sub_neg_eq_add, add_sub_cancel_right]

lemma Q_low (i) (hi : -((d+1 : ℕ) : ℤ) < (L E (d+1)).deg i) : p.Q i = 0 := by
  rw [Q, seq_apply]
  refine ((P_deg E d i).bind_congr (g := fun _ => 0) ?_).trans (by simp)
  intro a h
  rw [DMat.map_apply, A, p.low a.1 (by omega)]
  rfl

lemma Q_aug (u : E ⟶ᵈ dot) : p.Q ≫ₘ drop E ≫ₘ u.mat = 0 := by
  funext i
  by_cases hi : -((d+1 : ℕ) : ℤ) < (L E (d+1)).deg i
  · rw [seq_apply, p.Q_low i hi]; rfl
  have h : (drop E).Deg (plus E).deg E.deg 0 := .diag
  refine ((p.Q_deg.seq (h.seq u.deg)) i).eq_zero ?_
  intro _ eq
  change _ = 0 + (0 + (0 + 0)) at eq
  omega

def nextH : DMat (L E (d+1)).X E.X :=
  (π E d).mat ≫ₘ p.H - p.Q ≫ₘ drop E

lemma next_defect :
    defect (L E (d+1)) E p.nextH =
      -(p.Q ≫ₘ defect (plus E) E (drop E)) := by
  have h : defect (L E (d+1)) (L E d) (π E d).mat = 0 :=
    sub_eq_zero.mpr (π E d).closed₀
  rw [nextH, defect_sub, defect_seq (L E d), defect_seq (plus E),
    h, zero_seq, zero_add, Q_defect, DMat.seq_assoc, DMat.seq_assoc, enter_drop,
    seq_id, ← sub_sub, sub_self, zero_sub]

def next : Partial E (d+1) where
  H := p.nextH
  deg := ((π E d).deg.seq p.deg).sub (p.Q_deg.seq .diag)
  augments u := by
    rw [nextH, sub_seq, DMat.seq_assoc, p.augments, DMat.seq_assoc, Q_aug, sub_zero]
    change ((π E d) ≫ᵈ (u.map reset).tensor (BZ.u d) ≫ᵈ merge).mat = _
    rw [← Hom.post_assoc, π, Hom.tensor_post, Hom.id_post, BZ.u_step]
  unit := by
    rw [next_defect, DMat.map_neg, seq_neg, DMat.map_seq, DMat.after p.Q_bp,
      zero_seq, neg_zero]
  low i hi := by
    rw [next_defect, Pi.neg_apply, seq_apply, p.Q_low i hi]
    simp

end Partial

/-! ### Starting and ending the iteration -/

def projection : E.tensor dot ⟶ᵈ E :=
  (E.tensorOf One).hom ≫ᵈ E.nat (G := 𝟭 Ctx)
    ⟨fun _ => fst _ _, fun _ _ _ => rfl⟩

lemma projection_aug (u : E ⟶ᵈ dot) :
    (projection (S E)).mat ≫ₘ u.mat =
      ((u.map reset).tensor (BZ.u 0) ≫ᵈ merge).mat := rfl

def start (hi : ∀ i, E.deg i ≤ 0) : Partial E 0 where
  H := (projection (S E)).mat
  deg := (projection (S E)).deg
  augments := projection_aug E
  unit := by
    have h : (defect (L E 0) E (projection (S E)).mat).map reset = 0 := by
      rw [defect, DMat.map_sub, DMat.map_seq, DMat.map_seq]
      exact sub_eq_zero.mpr (projection (S E)).closed₀
    rw [h, seq_zero]
  low i k := by
    change -(↑(0:ℕ) : ℤ) < E.deg i.1 + 0 at k
    specialize hi i.1
    omega

theorem exists_action
    (lo : ∀ i, -(d:ℤ) ≤ E.deg i) (hi : ∀ i, E.deg i ≤ 0) :
    ∃ f : L E d ⟶ᵈ E, ∀ u : E ⟶ᵈ dot,
      f ≫ᵈ u = (u.map reset).tensor (BZ.u d) ≫ᵈ merge := by
  let p : Partial E d := Nat.rec (start E hi) (fun _ p => p.next) d
  have h : p.A = 0 := by
    funext i
    by_cases k : -(d:ℤ) < (L E d).deg i
    · exact p.low i k
    · exact (p.A_deg i).eq_zero fun a ha => by specialize lo a.1; omega
  exact ⟨.quick₀ p.H p.deg (sub_eq_zero.mp h), fun u => Hom.ext (p.augments u)⟩

end Action

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.AW
