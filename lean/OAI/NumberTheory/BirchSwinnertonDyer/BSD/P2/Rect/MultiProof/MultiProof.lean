module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Multi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Lines
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Binary.Prolong
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Unary

/-!
Multiple-axis slot construction. We adjoin arcs on one axis at a time.
In the induction we keep all axes of arc type; to start, fill by zero at
any non-section. Extension on one axis uses the unary result (the
`prolong` operation; also extension of unary morphisms). It transparently
preserves laws in other directions: in a calibrated system the new arc
can be replaced by its specified representative even in arrows, if
constant and only other coordinates vary.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect.MultiProof

open Arc
variable {C : Type*} [Category* C]
variable {I : Type*}

attribute [local instance 2000] Preorder.smallCategory


variable {P W : Type*}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W]
  {o : I → W} {z : ∀ i, Zoom P (o i)}
  {V V' : Net (I → P) C} {F G : Net (I → Arc P) C}
variable [Preadditive C]

/-- Section law in one direction. -/
def Good (o : I → W) (F : Net (I → Arc P) C) (i : I) : Prop :=
  ∀ s, Binary (o i) (secs P ⋙ line F i s)

namespace Initial
open Classical
variable (z : ∀ i, Zoom P (o i)) (V : Net (I → P) C)

def pick (i : I) : Arc P → P
  | sec a => a
  | _ => ((z i).atSlot (le_refl 0)).r

def collapse (x : I → Arc P) : I → P := fun i => pick z i (x i)

def M (x y : I → Arc P) : V.obj (collapse z x) ⟶ V.obj (collapse z y) :=
  if h : collapse z x ≤ collapse z y then V.go h else 0

variable {V} (h : BoxLaw o V)

include h in
theorem collapse_le {x y t : I → Arc P} (l : x ≤ y) (u : y ≤ t)
    (w : ¬ IsZero (V.obj (collapse z t))) :
    collapse z x ≤ collapse z y := by
  intro i
  suffices g : ∃ a, t i = sec a by
    obtain ⟨a,q⟩ := g
    have u' := u i; rw [q] at u'
    change pick z i (x i) ≤ pick z i (y i)
    have l' := l i
    revert u' l'; cases y i <;> cases x i <;> simp [pick]
  cases e : t i with
  | sec => exact ⟨_,rfl⟩
  | slot | obs =>
    refine (w (h.zero _ i ?_)).elim
    rw [collapse, e]
    exact ((z i).atSlot (le_refl 0)).critical.le

def make : Net (I → Arc P) C where
  obj x := V.obj (collapse z x)
  map _ := M z V _ _
  map_id x := by simp [M]
  map_comp {x y t} f g := by
    by_cases w : IsZero (V.obj (collapse z t))
    · exact w.eq_of_tgt ..
    have a := collapse_le z h f.le g.le w
    have b := collapse_le z h g.le le_rfl w
    simp only [M,_root_.dite_eq_left a,_root_.dite_eq_left b,_root_.dite_eq_left (a.trans b),Functor.go_go]

theorem secs_make : secsNet (make z h) = V := by
  apply Same.functor_eq
  intro x y k
  exact Same.of_eq (_root_.dite_eq_left k)

theorem good_make (i : I) : Good o (make z h) i := by
  intro s
  suffices q : secs P ⋙ line (make z h) i s = line V i (collapse z s) from
    q.symm ▸ h i (collapse z s)
  have e (a) : collapse z (put i s (sec a)) = put i (collapse z s) a :=
    put_map (pick z) i s (sec a)
  apply Same.functor_eq
  intro a b l
  change Same (M z V (put i s (sec a)) (put i s (sec b))) _
  have k := put_mono i (collapse z s) l
  rw [M,_root_.dite_eq_left (by rw [e,e]; exact k)]
  exact Same.go V (e a) (e b) _ k

end Initial

variable [Flexible P]

namespace Step

variable {i : I} (h : Good o F i) (z : Zoom P (o i))

def R (s : I → Arc P) : Arc P ⥤ C := (h s).prolong z

theorem arced (s) : Arced (o i) (R h z s) := (h s).prolong_arced z

theorem cal (s) : Calibrated z (R h z s) := (h s).prolong_calibrated z

theorem R_sec (s) {a b} (g : a ≤ b) :
    (R h z s).go (secLE g) = F.go (put_mono i s (secLE g)) :=
  (h s).prolong_go z g

variable {s t u : I → Arc P} {a b c : Arc P}

def vert (g : s ≤ t) (a) : (R h z s).obj a ⟶ (R h z t).obj a :=
  F.go (put_le i g (le_refl (sec (z.rep a))))

theorem vert_refl (s a) : vert h z (le_refl s) a = 𝟙 _ := F.go_refl _

theorem vert_comp (g : s ≤ t) (k : t ≤ u) (a) :
    vert h z g a ≫ vert h z k a = vert h z (g.trans k) a := F.go_go ..

@[reassoc]
theorem square (g : s ≤ t) (l : a ≤ b) :
    (R h z s).go l ≫ vert h z g b = vert h z g a ≫ (R h z t).go l := by
  let β : secs P ⋙ R h z s ⟶ secs P ⋙ R h z t := {
    app x := vert h z g (sec x)
    naturality x y f := by
      change (R h z s).go (secLE f.le) ≫ vert h z g (sec y) =
        vert h z g (sec x) ≫ (R h z t).go (secLE f.le)
      rw [R_sec _ _ _ f.le, R_sec _ _ _ f.le]
      exact (F.go_go _ _).trans (F.go_go _ _).symm }
  let α := (arced h z s).ofSecs (arced h z t) β
  have e (x) : α.app x = vert h z g x :=
    (((cal h z s).natural (cal h z t) (arced h z t) α x).trans
      (.of_eq (Arced.ofSecs_sec ..))).eq
  rw [← e, ← e, α.go_naturality]

def mix (g : s ≤ t) (l : a ≤ b) : (R h z s).obj a ⟶ (R h z t).obj b :=
  vert h z g a ≫ (R h z t).go l

theorem mix_refl (s a) : mix h z (le_refl s) (le_refl a) = 𝟙 _ := by simp [mix,vert_refl]

theorem mix_comp (g : s ≤ t) (k : t ≤ u) (l : a ≤ b) (m : b ≤ c) :
    mix h z g l ≫ mix h z k m = mix h z (g.trans k) (l.trans m) := by
  unfold mix
  rw [Category.assoc,square_assoc,Functor.go_go,← Category.assoc,vert_comp]

def drop (i : I) (s : I → Arc P) := put i s (sec 0)

theorem drop_mono {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    (i : I) : Monotone (drop (P := P) i) :=
  fun _ _ f => put_le i f le_rfl

def make : Net (I → Arc P) C where
  obj x := (R h z (drop i x)).obj (x i)
  map f := mix h z (drop_mono i f.le) (f.le i)
  map_id _ := mix_refl ..
  map_comp _ _ := (mix_comp ..).symm

theorem go {x y} (f : x ≤ y) (g : s ≤ t) (l : a ≤ b)
    (ex : drop i x = s) (ey : drop i y = t) (ea : x i = a) (eb : y i = b) :
    Same ((make h z).go f) (mix h z g l) := by
  subst ex ey ea eb; rfl

theorem same_line (s) : line (make h z) i s = R h z (drop i s) := by
  apply Same.functor_eq
  intro a b l
  refine (go h z (put_mono i s l) (le_refl (drop i s)) l
    (put_put ..) (put_put ..) (put_self ..) (put_self ..)).trans ?_
  rw [mix,vert_refl,Category.id_comp]

theorem other_line {j} (e : i ≠ j) (s) :
    line (make h z) j s = line F j (put i s (sec (z.rep (s i)))) := by
  apply Same.functor_eq
  intro a b l
  let f := put_mono j s l
  refine (go h z f (drop_mono i f) (le_refl (s i)) rfl rfl
    (put_ne _ _ _ e) (put_ne _ _ _ e)).trans ?_
  rw [mix,Functor.go_refl,Category.comp_id]
  have k (x) : put i (drop i (put j s x)) (sec (z.rep (s i))) =
      put j (put i s (sec (z.rep (s i)))) x := by rw [drop,put_put,put_comm e]
  exact Same.go F (k a) (k b) (put_le i (drop_mono i f) le_rfl) (put_mono _ _ l)

theorem secs_make : secsNet (make h z) = secsNet F := by
  apply Same.functor_eq
  intro x y g
  let f := sections_mono g
  refine (go h z f (drop_mono i f) (secLE (g i)) rfl rfl rfl rfl).trans ?_
  rw [mix,R_sec _ _ _ (g i)]
  have k (w : I → P) : put i (drop i (sections w)) (sec (w i)) = sections w :=
    (put_put ..).trans (put_rfl i (sections w))
  exact (Same.of_eq (F.go_go (put_le i (drop_mono i f) (le_refl (sec (x i))))
    (put_mono _ _ (secLE (g i))))).trans (Same.go F (k x) (k y) _ f)

end Step

theorem partial_make (h : BoxLaw o V) (z : ∀ i, Zoom P (o i)) (L : Finset I) :
    ∃ F, secsNet F = V ∧ (∀ i, Good o F i) ∧
      ∀ i ∈ L, ∀ s, Arced (o i) (line F i s) ∧ Calibrated (z i) (line F i s) := by
  classical
  induction L using Finset.induction with
  | empty => exact ⟨_,Initial.secs_make z h, Initial.good_make z h, by simp⟩
  | @insert i L _ ih =>
    obtain ⟨F,e,w,k⟩ := ih
    refine ⟨Step.make (w i) (z i), (Step.secs_make ..).trans e, ?_, ?_⟩
    · intro j s
      by_cases g : i = j
      · subst j; rw [Step.same_line]; exact (Step.arced ..).binary
      · rw [Step.other_line _ _ g]; exact w j _
    · intro j m s
      by_cases g : i = j
      · subst j; rw [Step.same_line]; exact ⟨Step.arced ..,Step.cal ..⟩
      · rw [Step.other_line _ _ g]
        exact k j ((Finset.mem_insert.mp m).resolve_left (Ne.symm g)) _

public theorem exists_arced [Finite I] (h : BoxLaw o V) (z : ∀ i, Zoom P (o i)) :
    ∃ F, ArcLaw o F ∧ CalLaw z F ∧ secsNet F = V := by
  cases nonempty_fintype I
  obtain ⟨F,e,_,k⟩ := partial_make h z Finset.univ
  exact ⟨F, fun i s => (k i (Finset.mem_univ _) s).1,
    fun i s => (k i (Finset.mem_univ _) s).2, e⟩

end BSD.P2.Rect.MultiProof

end OAI.NumberTheory.BirchSwinnertonDyer
