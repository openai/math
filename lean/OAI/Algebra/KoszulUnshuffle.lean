import OAI.Geometry.Skein.BallGerm.LabeledBalls
import OAI.Geometry.Skein.SeparatingCut.PermutationSign

/-!
Restricting a signed permutation to two sublists introduces a relative unshuffle sign. The formula
applies to lists of labeled ball germs.
-/

/-! ## Shuffle signs for splitting a movie -/

namespace OAI

noncomputable section

open Set Function OAI.Geometry.Skein OAI.Geometry.Skein.SeparatingCut
open scoped Classical

section

variable {α β : Type*} {l m : List α} {x : α} {s t : Set α}

def Algebra.KoszulSign.restrict (l : List α) (s : Set α) := l.filter (· ∈ s)

theorem Algebra.KoszulSign.mem_restrict : x ∈ Algebra.KoszulSign.restrict l s ↔ x ∈ l ∧ x ∈ s := by
  simp [Algebra.KoszulSign.restrict]

theorem Algebra.KoszulSign.restrict_nil (s : Set α) : Algebra.KoszulSign.restrict [] s = [] := rfl

theorem Algebra.KoszulSign.restrict_cons : Algebra.KoszulSign.restrict (x::l) s =
    if x ∈ s then x::Algebra.KoszulSign.restrict l s else Algebra.KoszulSign.restrict l s := by simp [Algebra.KoszulSign.restrict,List.filter_cons]

theorem Algebra.KoszulSign.restrict_append :
    Algebra.KoszulSign.restrict (l ++ m) s = Algebra.KoszulSign.restrict l s ++
      Algebra.KoszulSign.restrict m s :=
  List.filter_append l m

theorem Algebra.KoszulSign.restrict_congr (h : ∀ x ∈ l, x ∈ s ↔ x ∈ t) :
    Algebra.KoszulSign.restrict l s = Algebra.KoszulSign.restrict l t :=
  List.filter_congr fun x m => by simp [h x m]

theorem Algebra.KoszulSign.restrict_all (h : ∀ x ∈ l, x ∈ s) :
    Algebra.KoszulSign.restrict l s = l :=
  List.filter_eq_self.mpr fun x m => by simpa using h x m

theorem Algebra.KoszulSign.restrict_none (h : ∀ x ∈ l, x ∉ s) :
    Algebra.KoszulSign.restrict l s = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun x m =>
    h x (Algebra.KoszulSign.mem_restrict.mp m).1 (Algebra.KoszulSign.mem_restrict.mp m).2

theorem Algebra.KoszulSign.restrict_perm (h : l.Perm m) :
    (Algebra.KoszulSign.restrict l s).Perm (Algebra.KoszulSign.restrict m s) := h.filter _

theorem Algebra.KoszulSign.restrict_nodup (h : l.Nodup) : (Algebra.KoszulSign.restrict l s).Nodup :=
  List.filter_sublist.nodup h

theorem Algebra.KoszulSign.restrict_map (f : α → β) (l) (t) :
    Algebra.KoszulSign.restrict (l.map f) t = (Algebra.KoszulSign.restrict l (f ⁻¹' t)).map f :=
      List.filter_map

theorem Algebra.KoszulSign.restrict_restrict :
    Algebra.KoszulSign.restrict (Algebra.KoszulSign.restrict l t) s = Algebra.KoszulSign.restrict l
      (s ∩ t) := by
  simp [Algebra.KoszulSign.restrict, List.filter_filter]

variable {d : α → ℤ}

def Algebra.KoszulSign.unshuffle (d : α → ℤ) (s : Set α) : List α → ℂ
  | [] => 1
  | x::l => Algebra.KoszulSign.unshuffle d s l * (if x ∈ s then koszulSign (d x) (weight d (Algebra.KoszulSign.restrict l sᶜ)) else 1)

theorem Algebra.KoszulSign.signedPerm_restrict (d : α → ℤ) (l) (s) :
    SignedPerm d l (Algebra.KoszulSign.restrict l sᶜ ++ Algebra.KoszulSign.restrict l s)
      (Algebra.KoszulSign.unshuffle d s l) := by
  induction l with
  | nil => exact .refl _
  | cons x l ih =>
    by_cases h : x ∈ s
    · simp only [Algebra.KoszulSign.unshuffle, Algebra.KoszulSign.restrict_cons, mem_compl_iff, h,
          not_true_eq_false,
        ↓reduceIte]
      have b :=
        (SignedPerm.block d [x] (Algebra.KoszulSign.restrict l sᶜ)).suffixWith
          (Algebra.KoszulSign.restrict l s)
      simp only [weight_cons, weight_nil, add_zero, List.append_assoc] at b
      exact (ih.prefixWith [x]).trans b
    · simpa [Algebra.KoszulSign.restrict_cons, h, Algebra.KoszulSign.unshuffle] using ih.prefixWith
        [x]

theorem Algebra.KoszulSign.unshuffle_sq :
    Algebra.KoszulSign.unshuffle d s l * Algebra.KoszulSign.unshuffle d s l = 1 :=
  (Algebra.KoszulSign.signedPerm_restrict d l s).sign

private theorem Algebra.KoszulSign.weight_map (l : List α) (f : α → β) (e : β → ℤ) :
    weight e (l.map f) = weight (e ∘ f) l := by simp [weight]

theorem Algebra.KoszulSign.unshuffle_map (e : β → ℤ) (t : Set β) (f : α → β) (l : List α) :
    Algebra.KoszulSign.unshuffle e t (l.map f) = Algebra.KoszulSign.unshuffle (e ∘ f)
      (f ⁻¹' t) l := by
  induction l <;> simp [Algebra.KoszulSign.unshuffle, *, Algebra.KoszulSign.restrict_map, Algebra.KoszulSign.weight_map]

theorem Algebra.KoszulSign.unshuffle_congr (h : ∀ x ∈ l, x ∈ s ↔ x ∈ t) :
    Algebra.KoszulSign.unshuffle d s l = Algebra.KoszulSign.unshuffle d t l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have r : ∀ y ∈ l, y ∈ s ↔ y ∈ t :=
      fun _ m => h _ (List.mem_cons_of_mem _ m)
    have c := Algebra.KoszulSign.restrict_congr (s := sᶜ) (t := tᶜ)
      (fun y m => not_congr (r y m))
    simp [Algebra.KoszulSign.unshuffle, h x (by simp), ih r, c]

theorem Algebra.KoszulSign.unshuffle_none (h : ∀ x ∈ l, x ∉ s) :
    Algebra.KoszulSign.unshuffle d s l = 1 := by
  induction l <;> simp_all [Algebra.KoszulSign.unshuffle]

theorem Algebra.KoszulSign.unshuffle_all (h : ∀ x ∈ l, x ∈ s) :
    Algebra.KoszulSign.unshuffle d s l = 1 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have t : ∀ y ∈ l, y ∈ s := fun _ m => h _ (List.mem_cons_of_mem _ m)
    simp [Algebra.KoszulSign.unshuffle, ih t, Algebra.KoszulSign.restrict_none (s := sᶜ)
        (fun y m hx => hx (t y m))]

theorem Algebra.KoszulSign.unshuffle_append :
    Algebra.KoszulSign.unshuffle d s (l ++ m) =
      Algebra.KoszulSign.unshuffle d s l * Algebra.KoszulSign.unshuffle d s m *
      koszulSign (weight d (Algebra.KoszulSign.restrict l s))
        (weight d (Algebra.KoszulSign.restrict m sᶜ)) := by
  induction l with
  | nil => simp [Algebra.KoszulSign.unshuffle,Algebra.KoszulSign.restrict_nil]
  | cons x l ih =>
    rw [List.cons_append, Algebra.KoszulSign.unshuffle, Algebra.KoszulSign.unshuffle,
        Algebra.KoszulSign.restrict_cons, Algebra.KoszulSign.restrict_append, ih]
    split
    · rw [weight_append, weight_cons, koszulSign_add, add_koszulSign]
      ring
    · simp

theorem Algebra.KoszulSign.unshuffle_append_all (h : ∀ x ∈ m, x ∈ s) :
    Algebra.KoszulSign.unshuffle d s (l ++ m) = Algebra.KoszulSign.unshuffle d s l := by
  rw [Algebra.KoszulSign.unshuffle_append, Algebra.KoszulSign.unshuffle_all h,
      Algebra.KoszulSign.restrict_none (s := sᶜ) (fun x k n => n (h x k))]
  simp

theorem Algebra.KoszulSign.unshuffle_change {a b c : ℂ} (n : l.Nodup)
    (h : SignedPerm d l m a)
    (i : SignedPerm d (Algebra.KoszulSign.restrict l sᶜ) (Algebra.KoszulSign.restrict m sᶜ) b)
    (j : SignedPerm d (Algebra.KoszulSign.restrict l s) (Algebra.KoszulSign.restrict m s) c) :
    Algebra.KoszulSign.unshuffle d s l * (b*c) = a * Algebra.KoszulSign.unshuffle d s m :=
  ((Algebra.KoszulSign.signedPerm_restrict d l s).trans (i.append j)).unique
    (h.trans (Algebra.KoszulSign.signedPerm_restrict d m s)) n

def Algebra.KoszulSign.relativeSign (d : α → ℤ) (l : List α) (s t : Set α) :=
  Algebra.KoszulSign.unshuffle d s (Algebra.KoszulSign.restrict l t)

theorem Algebra.KoszulSign.signedPerm_relativeSign (d : α → ℤ) (l) (h : s ⊆ t) :
    SignedPerm d (Algebra.KoszulSign.restrict l t) (Algebra.KoszulSign.restrict l
        (t \ s) ++ Algebra.KoszulSign.restrict l s) (Algebra.KoszulSign.relativeSign d l s t) := by
  have v := Algebra.KoszulSign.signedPerm_restrict d (Algebra.KoszulSign.restrict l t) s
  rw [Algebra.KoszulSign.restrict_restrict, Algebra.KoszulSign.restrict_restrict,
      inter_eq_self_of_subset_left h, inter_comm sᶜ] at v
  exact v

theorem Algebra.KoszulSign.relativeSign_sq :
    Algebra.KoszulSign.relativeSign d l s t * Algebra.KoszulSign.relativeSign d l s t = 1 :=
  Algebra.KoszulSign.unshuffle_sq

theorem Algebra.KoszulSign.relativeSign_congr {s' t' : Set α}
    (i : ∀ x ∈ l, x ∈ s ↔ x ∈ s')
    (j : ∀ x ∈ l, x ∈ t ↔ x ∈ t') :
    Algebra.KoszulSign.relativeSign d l s t = Algebra.KoszulSign.relativeSign d l s' t' := by
  unfold Algebra.KoszulSign.relativeSign
  rw [Algebra.KoszulSign.restrict_congr j]
  exact Algebra.KoszulSign.unshuffle_congr fun x m => i x (Algebra.KoszulSign.mem_restrict.mp m).1

theorem Algebra.KoszulSign.relativeSign_map (e : β → ℤ) (f : α → β) (s t : Set β) :
    Algebra.KoszulSign.relativeSign e (l.map f) s t =
      Algebra.KoszulSign.relativeSign (e ∘ f) l (f ⁻¹' s) (f ⁻¹' t) := by rw [Algebra.KoszulSign.relativeSign,Algebra.KoszulSign.restrict_map,Algebra.KoszulSign.unshuffle_map,Algebra.KoszulSign.relativeSign]

theorem Algebra.KoszulSign.relativeSign_change (st : s ⊆ t) {a b c : ℂ} (n : l.Nodup)
    (h : SignedPerm d (Algebra.KoszulSign.restrict l t) (Algebra.KoszulSign.restrict m t) a)
    (i : SignedPerm d (Algebra.KoszulSign.restrict l (t \ s)) (Algebra.KoszulSign.restrict m
          (t \ s)) b)
    (j : SignedPerm d (Algebra.KoszulSign.restrict l s) (Algebra.KoszulSign.restrict m s) c) :
    Algebra.KoszulSign.relativeSign d l s t * (b*c) = a * Algebra.KoszulSign.relativeSign d m s t :=
  ((Algebra.KoszulSign.signedPerm_relativeSign d l st).trans (i.append j)).unique
    (h.trans (Algebra.KoszulSign.signedPerm_relativeSign d m st))
      (Algebra.KoszulSign.restrict_nodup n)

theorem Algebra.KoszulSign.relativeSign_split {r : Set α} (n : l.Nodup) (rs : r ⊆ s) (st : s ⊆ t) :
    SignedPerm d (Algebra.KoszulSign.restrict l (t \ r)) (Algebra.KoszulSign.restrict l
        (t \ s) ++ Algebra.KoszulSign.restrict l (s \ r))
      (Algebra.KoszulSign.relativeSign d l r t * (Algebra.KoszulSign.relativeSign d l s t *
            Algebra.KoszulSign.relativeSign d l r s)) := by
  have u :=
    (Algebra.KoszulSign.signedPerm_relativeSign d l st).trans
      ((Algebra.KoszulSign.signedPerm_relativeSign d l rs).prefixWith _)
  have v :=
    Algebra.KoszulSign.signedPerm_relativeSign d l (show s \ r ⊆ t \ r from fun _ h => ⟨st h.1,
          h.2⟩)
  rw [show (t \ r) \ (s \ r) = t \ s by grind] at v
  have w := (Algebra.KoszulSign.signedPerm_relativeSign d l (rs.trans st)).trans (v.suffixWith _)
  rw [List.append_assoc] at w
  rw [u.unique w (Algebra.KoszulSign.restrict_nodup n), ← mul_assoc,
      Algebra.KoszulSign.relativeSign_sq, one_mul]
  exact v

theorem Algebra.KoszulSign.lift_signedPerm {e : β → ℤ} {f : α → β} {r} {a}
    (v : SignedPerm e (l.map f) r a) :
    ∃ m, SignedPerm (e ∘ f) l m a ∧ m.map f = r := by
  generalize h : l.map f = s at v
  induction v generalizing l with
  | refl => exact ⟨l,.refl _,h⟩
  | swap p x y q =>
    obtain ⟨p, k, rfl, rfl, hk⟩ := List.map_eq_append_iff.mp h
    obtain ⟨x, k, rfl, rfl, hk2⟩ := List.map_eq_cons_iff.mp hk
    obtain ⟨y, q, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp hk2
    exact ⟨_, .swap _ _ _ _, by simp⟩
  | trans _ _ i j =>
    obtain ⟨_, a, h⟩ := i h
    obtain ⟨_, b, h⟩ := j h
    exact ⟨_, a.trans b, h⟩

theorem Geometry.Manifold.TransverseHeight.eq_of_map {f : α → β} (e : l.map f = m.map f)
    (h : ∀ x ∈ l, ∀ y ∈ m, f x = f y → x = y) : l = m := by
  induction l generalizing m with
  | nil => simpa using e
  | cons x l ih =>
    cases m with
    | nil => simp at e
    | cons y m =>
      simp only [List.map_cons, List.cons.injEq] at e
      exact List.cons.injEq _ _ _ _ |>.mpr ⟨h x (by simp) y (by simp) e.1,
        ih e.2 (fun _ a _ b => h _ (by simp [a]) _ (by simp [b]))⟩

theorem Algebra.KoszulSign.signedPerm_of_map {e : β → ℤ} {f : α → β} {a}
    (v : SignedPerm e (l.map f) (m.map f) a)
    (h : ∀ x ∈ l, ∀ y ∈ m, f x = f y → x = y) :
    SignedPerm (e ∘ f) l m a := by
  obtain ⟨k, w, e⟩ := Algebra.KoszulSign.lift_signedPerm v
  rwa [Geometry.Manifold.TransverseHeight.eq_of_map e (fun x mx => h x
        (w.perm.mem_iff.mpr mx))] at w

end

namespace Geometry.Skein.BallGerm
open Manifold.Gluing Manifold.Cutting Filter _root_.Topology Manifold.TransverseHeight
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

set_option backward.isDefEq.respectTransparency false

variable {h : PhaseMode} {K : BallOperations} {W : Manifold.Collars.OrientedManifold 4}
variable {L : W.X → LocalPhases} {D : BoundaryCondition h W}

def LabeledGerm.gradeZ (i : LabeledGerm K W) : ℤ := i.label.g.1

def SignedPermutation (a : GermDiagram K W) (c : ℂ) (b : GermDiagram K W) :=
  a.field = b.field ∧ SignedPerm LabeledGerm.gradeZ a.labeledGerms b.labeledGerms c

variable {a b a' : GermDiagram K W} {c d : ℂ}

theorem Swap.signedPermutation (s : Swap a c b) : SignedPermutation a c b := by
  obtain ⟨e, _, _, _, _, h, h', rfl⟩ := s
  exact ⟨e, h.symm ▸ h'.symm ▸ SignedPerm.swap ..⟩

namespace SignedPermutation

theorem symm (e : SignedPermutation a c b) : SignedPermutation b c a := ⟨e.1.symm, e.2.symm⟩

theorem centers (e : SignedPermutation a c b) : a.centers = b.centers := by
  unfold GermDiagram.centers BallGerm.centers
  simp only [e.2.perm.mem_iff]

theorem admissible (e : SignedPermutation a c b) (ha : Admissible h L a) : Admissible h L b where
  fits i m := by unfold GermDiagram.w; exact e.1 ▸ ha.fits i (e.2.perm.mem_iff.mpr m)
  distinctCenters := (e.2.perm.map _).nodup ha.distinctCenters
  bare r := by unfold GermDiagram.u; exact e.1 ▸ ha.bare r
  phaseCompatible x m := e.1 ▸ ha.phaseCompatible x (e.centers.symm ▸ m)

def generator (x : BallGerm.Generator K D) (e : SignedPermutation x.val c b) :
    BallGerm.Generator K D :=
  ⟨b, e.admissible x.property.1, e.1 ▸ x.property.2⟩

theorem degree (e : SignedPermutation a c b) : a.degree = b.degree := by
  unfold GermDiagram.degree GermDiagram.w; rw [e.1, (e.2.perm.map _).sum_eq]

theorem induction_generator (R : BallGerm.Generator K D → ℂ → BallGerm.Generator K D → Prop)
    (refl : ∀ x, R x 1 x)
    (swap : ∀ {x c y}, Swap x.val c y.val → R x c y)
    (trans : ∀ {x c y d z}, R x c y → R y d z → R x (c*d) z)
    {x y : BallGerm.Generator K D} (e : SignedPermutation x.val c y.val) : R x c y := by
  obtain ⟨h, e⟩ := e
  generalize hx : x.val.labeledGerms = l, hy : y.val.labeledGerms = m at e
  induction e generalizing x y with
  | refl =>
    obtain rfl : x = y := Subtype.ext (GermDiagram.ext h (hx.trans hy.symm))
    exact refl x
  | swap l i j r => exact swap ⟨h,l,r,i,j,hx,hy,rfl⟩
  | @trans _ p c _ _ v _ i j =>
    let w : BallGerm.Generator K D :=
      generator (b := ⟨x.val.field, p⟩) (c := c) x ⟨rfl, hx.symm ▸ v⟩
    exact trans (y := w) (i rfl hx rfl) (j h rfl hy)

end SignedPermutation

theorem IsotopyAndSwapInvariant.signedPermutation {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    {f : BallGerm.Generator K D → Z} (hf : IsotopyAndSwapInvariant f)
    {x y : BallGerm.Generator K D} (e : SignedPermutation x.val c y.val) : f x = c • f y :=
  SignedPermutation.induction_generator (fun x c y => f x = c • f y)
    (fun _ => (one_smul ..).symm) (fun h => hf.swap h)
    (fun p q => by rw [p, q, smul_smul]) e

theorem Motion.signedPermutation (m : Motion h L a b) (e : SignedPermutation a c a') :
    ∃ b' : GermDiagram K W, SignedPermutation b c b' ∧ Motion h L a' b' := by
  obtain ⟨f, rfl, rfl, S, small⟩ := m
  obtain ⟨l, sl⟩ := S.chartsRepresent
  obtain ⟨l', v, e0⟩ :=
    Algebra.KoszulSign.lift_signedPerm ((sl.labeledGerms 0 (show (0 : ℝ) ∈ Icc 0 1 by simp)) ▸ e.2 :
    SignedPerm LabeledGerm.gradeZ (l.map (ChartFamily.labeledGerm 0)) a'.labeledGerms c)
  let g : ℝ → GermDiagram K W := fun p => ⟨(f p).field, l'.map (ChartFamily.labeledGerm p)⟩
  have k (p : ℝ) (m : p ∈ Icc 0 1) : SignedPermutation (f p) c (g p) :=
    ⟨rfl, (sl.labeledGerms p m).symm ▸ SignedPerm.map _ _ v⟩
  refine ⟨g 1, k 1 (by simp), g, GermDiagram.ext e.1 e0, rfl,
    ⟨fun p hp => (k p hp).admissible (S.admissible p hp),
      fun p hp x mx => S.phaseCompatible p hp x ((k p hp).centers.symm ▸ mx),
      l', fun _ _ => rfl,
      fun i mi => sl.coneFamily i (v.perm.mem_iff.mpr mi)⟩, ?_⟩
  exact small.mono fun _ h p hp => (h p hp).trans (by rw [e.1])

theorem Admissible.perm_labeledGerms (ha : Admissible h L a)
    {l} (p : a.labeledGerms.Perm l) : Admissible h L { a with labeledGerms := l } := by
  obtain ⟨c, v⟩ := SignedPerm.of_perm LabeledGerm.gradeZ p
  exact SignedPermutation.admissible (a := a) ⟨rfl, v⟩ ha

def restoreGerms (x : BallGerm.Generator K D) {l} (p : x.val.labeledGerms.Perm l) :
    BallGerm.Generator K D :=
  ⟨_, x.property.1.perm_labeledGerms p, x.property.2⟩

theorem GermDiagram.degree_fst (a : GermDiagram K W) :
    a.degree.1 = weight LabeledGerm.gradeZ a.labeledGerms := by
  simp [GermDiagram.degree, weight]
  induction a.labeledGerms <;> simp [*, LabeledGerm.gradeZ]

theorem weight_mapLabeledGerm {V : Manifold.Collars.OrientedManifold 4} (f : W.X → V.X)
    (l : List (LabeledGerm K W)) :
    weight LabeledGerm.gradeZ (l.map (LabeledGerm.map V f)) = weight LabeledGerm.gradeZ l :=
  Algebra.KoszulSign.weight_map ..

end Geometry.Skein.BallGerm

end

end OAI
