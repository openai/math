module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Cells
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ev
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.SES

/-!
# Cellular arguments for cohomology

* SES evaluate to SES, and the connecting map is represented (uniformly for
  all theories) by a degree-one diagram morphism.
* Quasi-isomorphism and vanishing tests by vertices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

open Function

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']
variable {D E K L : Dia C} {k l m n : ℤ}
  {T U V W : Theory C}
  {R S : Type} [CommRing R] [CommRing S]
  {A B A' B' : Dia C}
  {i : A ⟶ᵈ B} {p : B ⟶ᵈ D}

namespace Dia

namespace SES

lemma eval (h : SES i p) (T : Theory C) : DG.SES (p.eval T) (i.eval T) := by
  obtain ⟨r,s,_,_,ir,sp,t⟩ := h.split
  constructor
  · exact LeftInverse.injective (g := D.pull B T s) fun x => by
      rw [Hom.eval_apply, ← pull_seq, sp, pull_id]
  · intro x
    constructor
    · intro hx
      refine ⟨D.pull B T s x, ?_⟩
      rw [Hom.eval_apply] at hx
      have hh := congrArg (fun a => B.pull B T a x) t
      rw [pull_add, pull_id, pull_seq B D, pull_seq B A, hx, map_zero, add_zero] at hh
      exact hh
    · rintro ⟨y,rfl⟩
      rw [Hom.eval_apply, Hom.eval_apply, ← pull_seq, h.zero_mat, pull_zero]
  · exact RightInverse.surjective (g := B.pull A T r) fun x => by
      rw [Hom.eval_apply, ← pull_seq, ir, pull_id]

lemma exact (h : SES i p) (T : Theory C) : Exact (p.ev T) (i.ev T) :=
  (h.eval T).les.middle

open DMat

lemma exists_connecting_mat (h : SES i p) :
    ∃ f : D.Hom A 1, ∃ r : DMat B.X A.X,
      r.Deg B.deg A.deg 0 ∧ i.mat ≫ₘ r = DMat.id _ ∧
      p.mat ≫ₘ f.mat = B.δ ≫ₘ r - r ≫ₘ A.δ := by
  obtain ⟨r,s,dr,ds,ir,sp,t⟩ := h.split
  let a := B.δ ≫ₘ r - r ≫ₘ A.δ
  have da : a.Deg B.deg A.deg 1 := (B.δ_deg.seq dr).sub (dr.seq A.δ_deg)
  have ia : i.mat ≫ₘ a = 0 := by
    simp [a, after i.closed₀.symm, ir, after ir]
  let f := s ≫ₘ a
  have pf : p.mat ≫ₘ f = a := by
    have hh := congrArg (fun z => z ≫ₘ a) t
    simpa [ia] using hh
  have aa : B.δ ≫ₘ a = -(a ≫ₘ A.δ) := by
    simp [a, after B.δδ, A.δδ]
  have ff : D.δ ≫ₘ f = -(f ≫ₘ A.δ) := by
    have hh : p.mat ≫ₘ D.δ ≫ₘ f = p.mat ≫ₘ (-(f ≫ₘ A.δ)) := by
      rw [after p.closed₀.symm, DMat.seq_assoc, pf, aa, seq_neg, after pf]
    simpa only [after sp, id_seq] using congrArg (s ≫ₘ ·) hh
  exact ⟨⟨f,ds.seq da,by simpa using ff⟩,r,dr,ir,pf⟩

lemma δ_eq (h : SES i p) (T : Theory C)
    (f : D.Hom A 1) (r : DMat B.X A.X) (dr : r.Deg B.deg A.deg 0)
    (ir : i.mat ≫ₘ r = DMat.id _)
    (pf : p.mat ≫ₘ f.mat = B.δ ≫ₘ r - r ≫ₘ A.δ) :
    (h.eval T).δ = f.ev T := by
  ext x
  induction x using DG.H_induction with
  | _ z hz =>
    rw [Hom.ev_cl, DG.SES.δ_eq_iff]
    refine ⟨B.pull A T r z, ?_, ?_⟩
    · rw [Hom.eval_apply, ← pull_seq, ir, pull_id]
    · rw [Hom.eval_apply, Hom.eval_apply, ← pull_seq,
        d_pull B A T dr, sg_zero, one_smul, pf, hz, _root_.map_zero]
      simp

/-- A choice representing the connecting morphism (not canonical as
an actual diagram morphism). -/
def connecting (h : SES i p) : D.Hom A 1 :=
  h.exists_connecting_mat.choose

lemma ev_connecting (h : SES i p) (T : Theory C) :
    h.connecting.ev T = (h.eval T).δ :=
  let ⟨r,dr,ir,pf⟩ := h.exists_connecting_mat.choose_spec
  (h.δ_eq T _ r dr ir pf).symm

lemma les (h : SES i p) (T : Theory C) :
    DG.LES (p.ev T) (i.ev T) (h.connecting.ev T) := by
  rw [h.ev_connecting]
  exact (h.eval T).les

end SES

section

variable (D : Dia C) (n : ℤ) (T : Theory C)

@[simp] lemma eval_up_down (x) :
    (D.up n).eval T ((D.down n).eval T x) = x := by
  have h := congrArg (fun f => f.eval T x) (D.up_down n)
  simpa using h

@[simp] lemma eval_down_up (x) :
    (D.down n).eval T ((D.up n).eval T x) = x := by
  have h := congrArg (fun f => f.eval T x) (D.down_up n)
  simpa using h

lemma eval_up_bijective : Bijective ((D.up n).eval T) :=
  ⟨LeftInverse.injective (D.eval_down_up n T), RightInverse.surjective (D.eval_up_down n T)⟩

lemma eval_down_bijective : Bijective ((D.down n).eval T) :=
  ⟨LeftInverse.injective (D.eval_up_down n T), RightInverse.surjective (D.eval_down_up n T)⟩

@[simp] lemma ev_up_down (x) :
    (D.up n).ev T ((D.down n).ev T x) = x := by
  have h := congrArg (fun f => f.ev T x) (D.up_down n)
  simpa using h

@[simp] lemma ev_down_up (x) :
    (D.down n).ev T ((D.up n).ev T x) = x := by
  have h := congrArg (fun f => f.ev T x) (D.down_up n)
  simpa using h

lemma ev_up_bijective : Bijective ((D.up n).ev T) :=
  ⟨LeftInverse.injective (D.ev_down_up n T), RightInverse.surjective (D.ev_up_down n T)⟩

lemma ev_down_bijective : Bijective ((D.down n).ev T) :=
  ⟨LeftInverse.injective (D.ev_up_down n T), RightInverse.surjective (D.ev_down_up n T)⟩

lemma eval_up_get (x) (i) :
    (D.raise n).get T ((D.up n).eval T x) i = D.get T x i := by
  rw [Hom.get_eval, mat_up]
  simp [DMat.id, DMat.diag]
  exact T.pull_id _ _

lemma eval_down_get (x) (i) :
    D.get T ((D.down n).eval T x) i = (D.raise n).get T x i := by
  rw [Hom.get_eval, mat_down]
  simp [DMat.id, DMat.diag]
  exact T.pull_id _ _

lemma eval_subsingleton [IsEmpty D.I] : Subsingleton (D.eval T) :=
  ⟨fun _ _ => eval_ext fun i => isEmptyElim i⟩

lemma ev_subsingleton [IsEmpty D.I] : Subsingleton (D.ev T) := by
  have := D.eval_subsingleton T
  constructor
  intro x y
  induction x using DG.H_induction
  induction y using DG.H_induction
  congr 1
  exact Subsingleton.elim _ _

end

lemma eval_vanishes (D : Dia C) (T : Theory C) (n : ℤ)
    (h : ∀ j, (T.obj (D.X j)).Vanishes (n - D.deg j)) :
    (D.eval T).Vanishes n := by
  refine D.cell_induction ?_ ?_ ?_
  · intro E _
    have := E.eval_subsingleton T
    exact fun _ _ => Subsingleton.elim _ _
  · intro j x dx
    let E := of (D.X j)
    obtain ⟨y,dy,rfl⟩ := ((E.up _).eval T).lift_deg dx ((E.eval_up_bijective _ T).2 x)
    have hy : y = 0 := h j dy
    rw [hy, map_zero]
  · exact fun s hi hp => .of_exact₀ ((s.eval T).exact) hp hi

lemma eval_ge (D : Dia C) (T : Theory C) (n : ℤ)
    (h : ∀ j, (T.obj (D.X j)).GE (n - D.deg j)) : (D.eval T).GE n :=
  fun m hm => D.eval_vanishes T m (fun j => h j (by omega))

lemma eval_le (D : Dia C) (T : Theory C) (n : ℤ)
    (h : ∀ j, (T.obj (D.X j)).LE (n - D.deg j)) : (D.eval T).LE n :=
  fun m hm => D.eval_vanishes T m (fun j => h j (by omega))

lemma ev_vanishes (D : Dia C) (T : Theory C) (n : ℤ)
    (h : ∀ j, (T.obj (D.X j)).H.Vanishes (n - D.deg j)) :
    (D.ev T).Vanishes n := by
  refine D.cell_induction ?_ ?_ ?_
  · intro E _
    have := E.ev_subsingleton T
    exact fun _ _ => Subsingleton.elim _ _
  · intro j x dx
    let E := of (D.X j)
    obtain ⟨y,dy,rfl⟩ := ((E.up _).ev T).lift_deg dx ((E.ev_up_bijective _ T).2 x)
    have hy : y = 0 := h j dy
    rw [hy, map_zero]
  · exact fun s hi hp => .of_exact₀ (s.exact T) hp hi

lemma ev_ge (D : Dia C) (T : Theory C) (n : ℤ)
    (h : ∀ j, (T.obj (D.X j)).H.GE (n - D.deg j)) : (D.ev T).GE n :=
  fun m hm => D.ev_vanishes T m (fun j => h j (by omega))

lemma ev_le (D : Dia C) (T : Theory C) (n : ℤ)
    (h : ∀ j, (T.obj (D.X j)).H.LE (n - D.deg j)) : (D.ev T).LE n :=
  fun m hm => D.ev_vanishes T m (fun j => h j (by omega))

lemma eval_acyclic (D : Dia C) (T : Theory C)
    (h : ∀ j, (T.obj (D.X j)).Acyclic) :
    (D.eval T).Acyclic := by
  rw [DG.acyclic_iff]
  intro x
  apply DG.part_ext; intro n; rw [map_zero]
  exact D.ev_vanishes T n (fun j _ _ => DG.acyclic_iff.mp (h j) _) (DG.deg_part ..)

end Dia

namespace Theory.Hom

open Dia

lemma ev_bijective_raise (α : T.Hom U k) (D : Dia C)
    (h : Bijective (α.ev D)) (n : ℤ) : Bijective (α.ev (D.raise n)) := by
  apply ((D.ev_up_bijective n T).of_comp_iff _).mp
  have e : α.ev (D.raise n) ∘ (D.up n).ev T =
      tw (k*n) ∘ (D.up n).ev U ∘ α.ev D :=
    funext (α.ev_natural_tw (D.up n))
  rw [e]
  have ht : Involutive (tw (k*n) : ((D.raise n).ev U) → _) := tw_tw _
  exact ht.bijective.comp ((D.ev_up_bijective n U).comp h)

lemma eval_natural₀ (α : T.Hom U k) (f : D ⟶ᵈ E) (x) :
    α.eval D (f.eval T x) = f.eval U (α.eval E x) := by
  simp [eval_natural_tw]

lemma ev_natural₀ (α : T.Hom U k) (f : D ⟶ᵈ E) (x) :
    α.ev D (f.ev T x) = f.ev U (α.ev E x) := by
  simp [ev_natural_tw]

lemma ev_bijective (α : T.Hom U k) (D : Dia C)
    (h : ∀ j, Bijective (α.app (D.X j)).H) :
    Bijective (α.ev D) := by
  refine D.cell_induction ?_ ?_ ?_
  · intro E _
    have := E.ev_subsingleton T
    have := E.ev_subsingleton U
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0,Subsingleton.elim _ _⟩⟩
  · exact fun j => α.ev_bijective_raise (of (D.X j)) (h j) (D.deg j)
  · intro A B E i p s hi hp
    exact (s.eval T).triangle.qi_middle (s.eval U).triangle
      (α.eval E) (α.eval B) (α.eval A)
      (fun x => (α.eval_natural₀ p x).symm) (fun x => (α.eval_natural₀ i x).symm) hp hi

lemma eval_qi (α : T.Hom U k) (D : Dia C)
    (h : ∀ j, (α.app (D.X j)).QI) :
    (α.eval D).QI :=
  α.ev_bijective D h

end Theory.Hom

lemma Dia.ev_nat_bijective (D : Dia C) {F G : C ⥤ C'} (η : F ⟶ G) (T : Theory C')
    (h : ∀ j, Bijective (T.pull (η.app (D.X j))).H) :
    Bijective ((D.nat η).ev T) :=
  (T.nat η).ev_bijective D h

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
