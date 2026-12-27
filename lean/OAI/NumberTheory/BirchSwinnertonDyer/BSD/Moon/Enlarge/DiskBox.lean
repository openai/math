module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Enlarge.Disk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Sub

/-!
# Divisible enlargement on boxes

The disk construction lifts to boxes: cells indexed by a homogeneous
section form a section, even where the labeling section vanishes (using
reduced free modules). The separation check uses that any fixed finite
relations among labels true at one point are locally true.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Enlarge

open Free Box Plate CategoryTheory

variable {X Y : Land} {A : Box X} {M : Type} [AddCommGroup M]

/-- Cell labeled by homogeneous component. -/
def cc (D : DG) (i : ℤ) (x : D) (e : Bool) : M →+ disks D M :=
  cell (D.deg_part i x) e

theorem cc_deg {D : DG} {i x} (h : D.Deg i x) (e) :
    cc (M := M) D i x e = cell h e := by
  unfold cc
  congr

/-- Generating sections for disk sums. -/
inductive GenSec (M : Type) [AddCommGroup M] (A : Box X) :
    (∀ x, disks (A.stalk x) M) → Prop
  | basic (i : ℤ) (a : A.sec) (e : Bool) (m : M) :
    GenSec M A (fun x => cc _ i (a x) e m)
  | add {s t} : GenSec M A s → GenSec M A t → GenSec M A (fun x => s x + t x)

namespace GenSec

variable {s t : ∀ x, disks (A.stalk x) M}

theorem congr (hs : GenSec M A s) (h : ∀ x, s x = t x) : GenSec M A t :=
  funext h ▸ hs

theorem zero : GenSec M A (fun _ => 0) :=
  (basic 0 0 false 0).congr fun _ => map_zero _

theorem neg (hs : GenSec M A s) : GenSec M A (fun x => -s x) := by
  induction hs with
  | basic i a e m =>
    exact (basic i a e (-m)).congr (fun _ => map_neg ..)
  | add _ _ h k => exact (add k h).congr fun _ => (neg_add_rev ..).symm

theorem closed_d (hs : GenSec M A s) :
    GenSec M A (fun x => (disks _ _).d (s x)) := by
  induction hs with
  | basic i a e m =>
    cases e
    · exact (basic i a true m).congr fun _ => (d_cell _ false _).symm
    · exact zero.congr fun _ => (d_cell _ true _).symm
  | add _ _ h k => exact (add h k).congr fun _ => (map_add ..).symm

theorem closed_part (hs : GenSec M A s) (j) :
    GenSec M A (fun x => (disks _ _).part j (s x)) := by
  induction hs with
  | basic i a e m =>
    by_cases h : j = weight i e
    · exact (basic i a e m).congr fun _ => ((part_cell _ _ _ _).trans (_root_.ite_eq_left h)).symm
    · exact zero.congr fun _ => ((part_cell _ _ _ _).trans (_root_.ite_eq_right h)).symm
  | add _ _ h k => exact (add h k).congr fun _ => (map_add ..).symm

theorem res (hs : GenSec M A s) (f : Y ⟶ X) :
    GenSec M (pull f A) (fun y => s (f y)) := by
  induction hs with
  | basic i a e m => exact basic i (A.res f a) e m
  | add _ _ h k => exact add h k


private theorem exists_split (A : Box X) (x : X.Pt) :
    ∃ t : A.stalk x → A.sec, t 0 = 0 ∧ ∀ s : A.sec, t (s x) x = s x := by
  classical
  have aux (a) : ∃ s : A.sec, (a = 0 → s = 0) ∧ ((∃ s : A.sec, s x = a) → s x = a) := by
    by_cases h : a = 0
    · subst a; exact ⟨0,fun _ => rfl,fun _ => rfl⟩
    by_cases e : ∃ s : A.sec, s x = a
    · exact ⟨e.choose,by simp [h],fun _ => e.choose_spec⟩
    exact ⟨0,by simp,fun p => (e p).elim⟩
  choose t ht kt using aux
  exact ⟨t,ht 0 rfl,fun s => kt _ ⟨s,rfl⟩⟩

private theorem cc_part (D : DG) (i : ℤ) (a : D) (e : Bool) :
    cc (M := M) D i (D.part i a) e = cc D i a e :=
  cc_deg (D.deg_part i a) e

/-- Vanishing at x continues wherever finitely many equalities of labels
continue. -/
theorem persists (hs : GenSec M A s) (x : X.Pt) (hx : s x = 0) :
    ∃ S : Set A.sec, S.Finite ∧ (∀ a ∈ S, a x = 0) ∧
      ∀ y, (∀ a ∈ S, a y = 0) → s y = 0 := by
  obtain ⟨t,z,ht⟩ := exists_split A x
  let l (y) : disks (A.stalk x) M →+ disks (A.stalk y) M :=
    lift fun i a _ e => cc _ i (t a y) e

  suffices ∃ S : Set A.sec, S.Finite ∧ (∀ a ∈ S, a x = 0) ∧
      ∀ y, (∀ a ∈ S, a y = 0) → l y (s x) = s y by
    obtain ⟨S,f,g,h⟩ := this
    exact ⟨S,f,g,fun y e => by rw [← h y e,hx,map_zero]⟩
  clear hx
  induction hs with
  | basic i a e m =>
    let b := A.sec.part i a
    refine ⟨{t (b x) - b},Set.finite_singleton _,?_,?_⟩
    · rintro _ rfl
      exact sub_eq_zero.mpr (ht b)
    intro y h
    have key : t (b x) y = b y := sub_eq_zero.mp (h _ rfl)
    change l y (cell ((A.stalk x).deg_part i (a x)) e m) = _
    unfold l
    erw [lift_cell]
    · change cc _ i (t (b x) y) e m = _
      rw [key]
      exact DFunLike.congr_fun (cc_part _ _ _ _) m
    · intros
      rw [z,sec.zero_apply,cc_deg (DG.deg_zero ..)]
      exact cell_zero ..
  | add _ _ h k =>
    obtain ⟨S,f,g,h⟩ := h
    obtain ⟨T,F,G,k⟩ := k
    refine ⟨S ∪ T,f.union F,fun _ e => e.elim (g _) (G _), fun y hy => ?_⟩
    rw [map_add,h y (fun _ e => hy _ (Or.inl e)),k y (fun _ e => hy _ (Or.inr e))]


theorem sep (hs : GenSec M A s) (P : X.Pt → Prop)
    (k : ∀ ⦃Y⦄ (f : Y ⟶ X), Et f → (∀ y, s (f y) = 0) → ∀ y, P (f y)) :
    ∀ x, s x = 0 → P x := by
  intro x hx
  obtain ⟨S,hS,h,p⟩ := persists hs x hx
  obtain ⟨Y,f,y,hf,rfl,z⟩ := shrink_zero S hS x h
  refine k f hf (fun y => p _ (fun a ha => ?_)) y
  exact DFunLike.congr_fun (z a ha) y

private theorem realizes :
    Realizes (stalk := fun x => disks (A.stalk x) M)
      (fun _ f => GenSec M (pull f A))
      (fun _ z => ∃ i a e m, z = cc _ i a e m) := by
  rintro Y f P k y _ ⟨i,a,e,m,rfl⟩
  refine (pull f A).realizeSec (fun y a => P y (cc _ i a e m)) ?_ y a
  exact fun _ g hg s => k g hg _ (basic i s e m)

end GenSec

variable (A M) in
theorem gen :
    Box.Gen (fun x => disks (A.stalk x) M) (fun _ f => GenSec M (pull f A)) where
  bdd := A.bdd.imp fun _ h x => disks_ge (h x)
  gl_zero _ _ := .zero
  gl_add _ _ _ _ := GenSec.add
  gl_neg _ _ _ := GenSec.neg
  gl_d _ _ _ := GenSec.closed_d
  gl_part _ _ _ := GenSec.closed_part
  gl_res _ _ _ h _ := h.res
  sep _ _ _ := GenSec.sep

  realize := by
    refine GenSec.realizes.span (fun _ _ _ _ => GenSec.add) (fun _ _ _ h _ => h.res) ?_
    intro x P b add z
    induction z using Free.induction with
    | cell i a h e m =>
      exact b _ ⟨i,a,e,m,by rw [cc_deg h]; rfl⟩
    | add _ _ h k => exact add _ _ h k

@[instance_reducible] def diskBox (A : Box X) (M : Type) [AddCommGroup M] : Box X :=
  (gen A M).box

theorem pull_diskBox (f : Y ⟶ X) :
    pull f (diskBox A M) = diskBox (pull f A) M := rfl


theorem gl_ev {s} (h : GenSec ℤ A s) :
    A.Gl (𝟙 X) (fun x => ev _ (s x)) := by
  induction h with
  | basic i a e m =>
    have g := a.gl.part i
    cases e
    · exact (g.zsmul m).congr fun _ => (ev_cell _ false _).symm
    · exact (g.d.zsmul m).congr fun _ => (ev_cell _ true _).symm
  | add _ _ h k =>
    exact (h.add k).congr fun _ => (map_add ..).symm

theorem gl_coeff {s} (h : GenSec ℤ A s) :
    GenSec ℚ A (fun x => coeff _ (s x)) := by
  induction h with
  | basic i a e m =>
    exact (GenSec.basic i a e (m : ℚ)).congr fun _ => (coeff_cell ..).symm
  | add _ _ h k =>
    exact (h.add k).congr fun _ => (map_add ..).symm

def evBox (A : Box X) : (diskBox A ℤ).raw A :=
  raw.ofHom (fun _ => ev _) ((gen A ℤ).passes fun _ _ _ => gl_ev)

theorem closed_evBox (A : Box X) : (evBox A).Closed 0 := raw.closed_ofHom ..

def coeffBox (A : Box X) : (diskBox A ℤ).raw (diskBox A ℚ) :=
  raw.ofHom (fun _ => coeff _) ((gen A ℤ).passes fun _ _ _ h =>
    (gen A ℚ).gl (gl_coeff h))

theorem closed_coeffBox (A : Box X) : (coeffBox A).Closed 0 := raw.closed_ofHom ..

def relBox (A : Box X) : (diskBox A ℚ).Sub :=
  (closed_evBox A).ker.map (closed_coeffBox A)

@[instance_reducible] def big (A : Box X) : Box X :=
  (relBox A).quot

theorem pull_big (f : Y ⟶ X) :
    pull f (big A) = big (pull f A) := rfl

theorem stalk_big (x : X.Pt) :
    (big A).stalk x = enlarged (A.stalk x) := rfl


theorem passes_big : Passes A (big A) (fun _ => enlarge _) := by
  have e : (evBox A).Epic := fun _ => ev_surjective
  refine e.passes fun _ _ _ hs => ?_
  exact ((relBox A).π.gl ((coeffBox A).gl hs)).congr fun _ => (enlarge_ev ..).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Enlarge
