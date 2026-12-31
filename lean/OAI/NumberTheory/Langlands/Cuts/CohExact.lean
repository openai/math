module

public import OAI.NumberTheory.Langlands.Cuts.Coh
public import OAI.NumberTheory.Langlands.Heart
import OAI.NumberTheory.Langlands.AFExact

/-!
# Cohomological functor
-/

public section

namespace OAI.NumberTheory.Langlands.Cuts

open CategoryTheory Limits
open scoped Ac

variable {C : TriCat.{0}} (P : Cuts C) {X Y Z : C}

lemma high_left {p : ℝ} (t : C.ext X Y Z) (y : P.High p Y) (z : P.High (p+1) Z) :
    P.High p X := by
  obtain ⟨_,s⟩ := C.exists_loop Z
  exact P.high_ext (t.rot' s) ((P.high_susp s).mp z) y

lemma low_right {p : ℝ} (t : C.ext X Y Z) (y : P.Low (p+1) Y) (x : P.Low p X) :
    P.Low (p+1) Z := by
  obtain ⟨_,s⟩ := C.exists_susp X
  exact P.low_ext (t.rot s) y ((P.low_susp s).mpr x)

variable (p : ℝ) {f : X ⟶ Y} {g : Y ⟶ Z}

/-- The core vanishing argument. To show a composite from K in
the heart is zero, we may precompose by an arrow with cone high
above that band. First do this to lift to the entire upper truncation,
then to kill the upper part of the image as well. -/
private lemma Hmap_vanish (t : C.tri f g)
    {K V : C} (k : P.High p K) (v : P.Low (p+1) V)
    {l : K ⟶ (P.H p Y).1} {r : (P.H p Y).1 ⟶ V}
    (hl : l ≫ (P.Hmap p g).unheart = 0)
    (hr : (P.Hmap p f).unheart ≫ r = 0) :
    l ≫ r = 0 := by
  have u (A : C) : C.tri (P.inc (p+1) _) (P.Hproj p A) := P.cut_tri ..
  obtain ⟨S,s⟩ := C.exists_susp (P.upper (p+1) (P.upper p Y))
  obtain ⟨i,ti⟩ := (u Y).rot s
  have hs := P.high_shift s (P.upper_high ..) (q := p+1) (by linarith)
  obtain ⟨_,a,ta⟩ := C.fiber (l ≫ i)
  obtain ⟨b,hb⟩ := ti.lift (k := a ≫ l) (by rw [Category.assoc]; exact ta.comp)
  obtain ⟨c,hc⟩ := (u Z).lift (k := b ≫ P.upperMap p g) (by
    rw [Category.assoc, ← Hproj_nat, ← Category.assoc, hb, Category.assoc, hl, comp_zero])
  obtain ⟨_,d,td⟩ := C.fiber c
  have hd := P.high_left td.ext (P.high_left ta.ext k hs) (P.upper_high ..)
  have dg : (d ≫ b) ≫ P.upperMap p g = 0 := by
    rw [Category.assoc, ← hc, ← Category.assoc, td.comp, zero_comp]
  obtain ⟨e,he⟩ := t.lift (k := (d ≫ b) ≫ P.inc p Y) (by
    rw [Category.assoc, ← P.upperMap_inc, ← Category.assoc, dg, zero_comp])
  have w : d ≫ b = P.liftInc p hd e ≫ P.upperMap p f :=
    P.inc_ext p hd (by
      rw [← he, Category.assoc (P.liftInc ..), P.upperMap_inc, P.liftInc_inc_assoc])
  apply ta.desc_zero (P.orth hs v)
  apply td.desc_zero (P.orth (P.upper_high ..) v)
  rw [← Category.assoc a, ← hb, Category.assoc b, ← Category.assoc, w, Category.assoc,
    ← Hproj_nat_assoc, hr, comp_zero, comp_zero]

/-- Cohomology is cohomological. -/
lemma Hmap_exact (t : C.tri f g) : ExactA (P.Hmap p f) (P.Hmap p g) := by
  rw [ExactA.iff_sandwich]
  refine ⟨by rw [← Hmap_comp, t.comp, Hmap_zero], ?_⟩
  intro U V l r hl hr
  exact P.Hmap_vanish p t U.2.1 V.2.2 (l := l.unheart) (r := r.unheart) hl hr

lemma Hmap_monic (t : C.tri f g) (z : P.Low (p+1) Z) : (P.Hmap p f).Monic := by
  obtain ⟨_,s⟩ := C.exists_loop Z
  obtain ⟨_,u⟩ := t.rot' s
  rw [(P.Hmap_exact p u).monic_iff, ← Mor.aid_seq (P.Hmap _ _),
    P.H_zero_low p ((P.low_susp s).mp z), Mor.zero_seq]

lemma Hmap_epic (t : C.tri f g) (x : P.High p X) : (P.Hmap p g).Epic := by
  obtain ⟨_,s⟩ := C.exists_susp X
  obtain ⟨_,u⟩ := t.rot s
  rw [(P.Hmap_exact p u).epic_iff, ← Mor.seq_aid (P.Hmap _ _),
    P.H_zero_high p ((P.high_susp s).mpr x), Mor.seq_zero]

lemma Hmap_shortExact (t : C.tri f g) (x : P.High p X) (z : P.Low (p+1) Z) :
    ShortExactA (P.Hmap p f) (P.Hmap p g) :=
  ⟨P.Hmap_monic p t z, P.Hmap_exact p t, P.Hmap_epic p t x⟩

variable {P p}

lemma heartAF_exact {D : TriCat.{0}} {F : C ⥤ D} [F.Additive]
    {Q : Cuts D} {q : ℝ} (e : TriCat.Exact F)
    (h : ∀ ⦃X⦄, P.Ioc p (p+1) X → Q.Ioc q (q+1) (F.obj X)) :
    (heartAF F h).Exact :=
  fun _ _ _ _ _ s => shortExact_iff.mpr (e (shortExact_iff.mp s))

variable {A B : P.heart p} {a : Mor A B}

lemma heart_coker (m : a.Monic) : ∃ (Q : P.heart p) (q : Mor B Q),
    C.tri a.unheart q.unheart := by
  obtain ⟨_,_,s⟩ := (P.heart_isAbelian p).normalMono (Mor.cancelRight_iff.mpr m)
  exact ⟨_,_,shortExact_iff.mp (shortA_iff.mp s)⟩

lemma heart_ker (m : a.Epic) : ∃ (K : P.heart p) (k : Mor K A),
    C.tri k.unheart a.unheart := by
  obtain ⟨_,_,s⟩ := (P.heart_isAbelian p).normalEpi (Mor.cancelLeft_iff.mpr m)
  exact ⟨_,_,shortExact_iff.mp (shortA_iff.mp s)⟩

lemma heart_monic {q : B.1 ⟶ Z} (t : C.tri a.unheart q) :
    a.Monic ↔ P.Low (p+1) Z := by
  constructor
  · intro m
    obtain ⟨Q,_,s⟩ := heart_coker m
    exact P.low_iso Q.2.2 (s.cone_iso t).choose
  · intro z
    let Q : P.heart p := ⟨Z,P.high_right t.ext B.2.1 A.2.1 (by linarith), z⟩
    exact (shortExact_iff (f := a) (g := (.heart q : Mor B Q)) |>.mpr t).monic

lemma heart_epic {k : X ⟶ A.1} (t : C.tri k a.unheart) :
    a.Epic ↔ P.High p X := by
  constructor
  · intro m
    obtain ⟨K,_,s⟩ := heart_ker m
    exact P.high_iso K.2.1 (s.fiber_iso t).choose
  · intro x
    let K : P.heart p := ⟨X,x,P.low_left t.ext A.2.2 B.2.2 (by linarith)⟩
    exact (shortExact_iff (g := a) (f := (.heart k : Mor K A)) |>.mpr t).epic

end OAI.NumberTheory.Langlands.Cuts
