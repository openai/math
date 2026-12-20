module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Descend

/-!
# Universal and joint tests

Every arrow has a covering test through which all other tests factor.
Composition and addition can be tested jointly from one input.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
open Ob Arr

variable {C D : Sheet} {I J K T S : Tile C} {a b c s : C.Arr}
variable {j : C.Map D} [j.PP]
variable {A : Window j I} {B : Window j J} {L : Window j K}
variable {f g : D.Arr} {x y z : D.El}

private lemma cut_pair (di : j.Dom I.X) (dj : j.Dom J.X)
    (hx : x ∈ j.cut I.hi) (hy : y ∈ j.cut J.hi) :
    ∃ z ∈ j.cut (I ⊞ J).hi,
      j.arr (I.X.fst J.X) z = x ∧ j.arr (I.X.snd J.X) z = y := by
  have h := zip_mem_box_of_mem (j.ob I.X) (j.ob J.X) hx hy
  rw [← j.addator_box di dj I.bound J.bound] at h
  obtain ⟨z, hz, e⟩ := mem_map.mp h
  refine ⟨z, hz, ?_, ?_⟩
  · rw [← j.fst_addator, comp_apply, e, fst_zip]
    exact id_apply (j.cut_le_full di I.bound hx)
  · rw [← j.snd_addator, comp_apply, e, snd_zip]
    exact id_apply (j.cut_le_full dj J.bound hy)

lemma Leg.pair (ha : Leg S I a) (hb : Leg S J b) :
    Leg S (I ⊞ J) (a.pair b) :=
  ⟨ha.on.pair hb.on, map_le_iff.mpr fun _ hx => by
    rw [ha.on.pair_apply hb.on]
    exact zip_mem_box_of_mem _ _ (ha.num hx) (hb.num hx)⟩

variable [j.Embeds] [D.Reg]

private lemma restrict_solution (hf : f :ₒ A.obj ⟶ B.obj) (dt : j.Dom T.X)
    (ha : Leg T I a) (hb : Leg T J b) :
    ∃ U, U ≤ T.hi ∧
      (∀ z, z ∈ j.cut U ↔ z ∈ j.cut T.hi ∧
        f (A.cls (j.arr a z)) = B.cls (j.arr b z)) ∧
      ∀ S s, Leg S T s → Test A B f S (a ⊚ s) (b ⊚ s) → s.map S.hi ≤ U := by
  obtain ⟨V, h⟩ := solution (A := A) (B := B) hf dt ha hb
  have le : V ≤ j.cut T.hi := fun z hz => ((h z).mp hz).1
  obtain ⟨U, hu, rfl⟩ := Map.CutSurj.cut_surj _ dt V (le.trans (j.cut_le_full dt T.bound))
  refine ⟨U, Map.Reflects.le_of dt hu T.bound le, h, ?_⟩
  intro S s hs t
  apply Map.Reflects.le_of dt (hs.hi.trans T.bound) hu
  rw [cut_map_on hs.on t.dom dt S.bound]
  apply map_le_iff.mpr
  intro z hz
  have e := t.eval hz
  rw [arr_comp_on hs.on ha.on t.dom dt A.dom, arr_comp_on hs.on hb.on t.dom dt B.dom] at e
  exact (h _).mpr ⟨hs.mem t.dom dt hz, e⟩

private lemma lift_test (A : Window j I) (B : Window j J)
    (hf : f :ₒ A.obj ⟶ B.obj) (ds : j.Dom S.X) (hc : Leg S I c) :
    ∃ T a b, Test A B f T (c ⊚ a) b ∧ Leg T S a ∧ a.map T.hi = S.hi ∧
    ∀ R u v, Leg R S u → Test A B f R (c ⊚ u) v →
        ∃ s, Leg R T s ∧ a ⊚ s = u ∧ b ⊚ s = v := by
  let a := S.X.fst J.X
  let b := S.X.snd J.X
  have ha : Leg (S ⊞ J) S a := (Carries.fst S J).toLeg
  have hb : Leg (S ⊞ J) J b := (Carries.snd S J).toLeg
  have d : j.Dom (S ⊞ J).X := j.dom_plus ds B.dom
  obtain ⟨U, hu, sol, factor⟩ :=
    restrict_solution (A := A) (B := B) hf d (hc.comp ha) hb
  let T := Tile.sub _ _ (hu.trans (S ⊞ J).bound)
  have ha' : Leg T S a := ⟨ha.on, (a.map_mono hu).trans ha.hi⟩
  have hb' : Leg T J b := ⟨hb.on, (b.map_mono hu).trans hb.hi⟩
  refine ⟨T, a, b, ⟨hf, d, hc.comp ha', hb', fun hz => ((sol _).mp hz).2⟩,
    ha', le_antisymm ha'.hi ?_, ?_⟩
  · apply Map.Reflects.le_of ds S.bound (ha'.hi.trans S.bound)
    rw [cut_map_on ha'.on d ds T.bound]
    intro x hx
    obtain ⟨y, hy, e⟩ := B.surj (hf.apply_mem (A.cls (j.arr c x)))
    obtain ⟨z, hz, e1, e2⟩ := cut_pair ds B.dom hx hy
    refine mem_map.mpr ⟨z, (sol z).mpr ⟨hz, ?_⟩, e1⟩
    change j.arr a z = x at e1
    change j.arr b z = y at e2
    rw [arr_comp_on ha.on hc.on d ds A.dom, comp_apply, e1, e2, e]
  · intro R u v hul t
    have hs := hul.pair t.right
    have hv := t.right.on
    have eu : a ⊚ u.pair v = u := fst_comp_pair hul.on.tgt hv.tgt
    have ev : b ⊚ u.pair v = v :=
      snd_comp_pair hul.on.tgt hv.tgt (hul.on.src.trans hv.src.symm)
    exact ⟨_, ⟨hs.on, factor _ _ hs (by rw [comp_assoc, eu, ev]; exact t)⟩, eu, ev⟩

lemma universal_test (A : Window j I) (B : Window j J) (hf : f :ₒ A.obj ⟶ B.obj) :
    ∃ T a b, Test A B f T a b ∧ a.map T.hi = I.hi ∧
    ∀ S u v, Test A B f S u v → ∃ s, Leg S T s ∧ a ⊚ s = u ∧ b ⊚ s = v := by
  obtain ⟨T, a, b, h, ha, cov, factor⟩ := lift_test A B hf A.dom (.id I)
  rw [id_comp ha.on.tgt] at h
  exact ⟨T, a, b, h, cov, fun _ _ _ t =>
    factor _ _ _ t.left (by rw [id_comp t.left.on.tgt]; exact t)⟩

lemma has_test (A : Window j I) (B : Window j J) (hf : f :ₒ A.obj ⟶ B.obj) :
    ∃ T a b, Test A B f T a b ∧ a.map T.hi = I.hi := by
  obtain ⟨T,a,b,h,cov,_⟩ := universal_test A B hf
  exact ⟨T,a,b,h,cov⟩

lemma joint_comp (A : Window j I) (B : Window j J) (L : Window j K)
    (hf : f :ₒ A.obj ⟶ B.obj) (hg : g :ₒ B.obj ⟶ L.obj) :
    ∃ T a b c, Test A B f T a b ∧ Test B L g T b c ∧ a.map T.hi = I.hi := by
  obtain ⟨S, u, v, h, cov⟩ := has_test A B hf
  obtain ⟨T, s, c, k, hs, cov', _⟩ := lift_test B L hg h.dom h.right
  exact ⟨T, u ⊚ s, v ⊚ s, c, h.pre k.dom hs, k, by rw [map_comp, cov', cov]⟩

lemma joint_add (A : Window j I) (B : Window j J)
    (hf : f :ₒ A.obj ⟶ B.obj) (hg : g :ₒ A.obj ⟶ B.obj) :
    ∃ T a b c, Test A B f T a b ∧ Test A B g T a c ∧ a.map T.hi = I.hi := by
  obtain ⟨S, u, v, h, cov⟩ := has_test A B hf
  obtain ⟨T, s, c, k, hs, cov', _⟩ := lift_test A B hg h.dom h.left
  exact ⟨T, u ⊚ s, v ⊚ s, c, h.pre k.dom hs, k, by rw [map_comp, cov', cov]⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
