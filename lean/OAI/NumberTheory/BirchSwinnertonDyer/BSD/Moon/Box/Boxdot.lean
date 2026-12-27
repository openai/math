module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.BoxPrimary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.dgCot.DGMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Lift

/-!
# Raw cotensor in boxes

Stalkwise dgCot; sections are locally obtained by applying dgCot to
sections in the factors. In particular symbols on sections give sections.
Separation: a cotensor on sections with zero image in the stalk dies after
restricting. Indeed equality of cotensors is already determined by finite
relations in the two input groups.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory

variable {X Y : Land} {p : Nat.Primes} {A B : Box X}

section Sep

/-- If eval kills a cotensor, already a restriction kills it. -/
private theorem shrink_right {M : DG} (c : dgCot p M B.sec) (x : X.Pt)
    (hx : dgCot.map p M.id (B.eval x) c = 0) :
    ∃ (Y : Land) (f : Y ⟶ X) (y : Y.Pt), Et f ∧ f y = x ∧
      dgCot.map p M.id (B.res f) c = 0 := by
  change Cot p M B.sec at c
  rw [dgCot.map_apply] at hx
  have h : ∀ b ∈ Set.range c, b x = 0 := by
    rintro _ ⟨χ,rfl⟩
    have e := congrArg (fun z : Cot p M (B.stalk x) => z χ) hx
    beta_reduce at e
    rw [Cot.map_apply,Cot.zero_apply] at e
    exact e
  obtain ⟨Y,f,y,hf,hy,h⟩ := shrink_zero _ c.finite_range x h
  refine ⟨Y,f,y,hf,hy,?_⟩
  rw [dgCot.map_apply]
  refine Cot.ext fun χ => ?_
  rw [Cot.map_apply,Cot.zero_apply]
  exact h _ ⟨_,rfl⟩

private theorem shrink_left {N : DG} (c : dgCot p A.sec N) (x : X.Pt)
    (hx : dgCot.map p (A.eval x) N.id c = 0) :
    ∃ (Y : Land) (f : Y ⟶ X) (y : Y.Pt), Et f ∧ f y = x ∧
      dgCot.map p (A.res f) N.id c = 0 := by
  have h := congrArg (dgCot.flip p _ _) hx
  rw [map_zero, dgCot.flip_map] at h
  obtain ⟨Y,f,y,hf,hy,h⟩ := shrink_right _ _ h
  have h' := congrArg (dgCot.flip p _ _) h
  rw [map_zero, dgCot.flip_map,dgCot.flip_flip] at h'
  exact ⟨Y,f,y,hf,hy,h'⟩

theorem shrink_dot (c : dgCot p A.sec B.sec) (x : X.Pt)
    (hx : dgCot.map p (A.eval x) (B.eval x) c = 0) :
    ∃ (Y : Land) (f : Y ⟶ X) (y : Y.Pt), Et f ∧ f y = x ∧
      dgCot.map p (A.res f) (B.res f) c = 0 := by
  obtain ⟨Y,f,y,hf,rfl,h⟩ := shrink_right (dgCot.map p (A.eval x) B.sec.id c) x
    (by rw [dgCot.map_map]; exact hx)
  rw [dgCot.map_map] at h
  obtain ⟨Z,g,z,hg,rfl,k⟩ := shrink_left (dgCot.map p (A.res f) (B.res f) c) y
    (by rw [dgCot.map_map]; exact h)
  refine ⟨Z,g ≫ f,z,hg.comp hf,rfl,?_⟩
  have h' := congrArg (dgCot.map p (DG.id _) ((pull f B).res g)) k
  rw [map_zero,dgCot.map_map,dgCot.map_map] at h'
  exact h'

end Sep

namespace Dot

variable (p A B) in
/-- Sections from the cotensor of sections. -/
@[expose] def Gen (s : ∀ x, dgCot p (A.stalk x) (B.stalk x)) : Prop :=
  ∃ c : dgCot p A.sec B.sec, ∀ x, dgCot.map p (A.eval x) (B.eval x) c = s x

variable (p A B) in
def Gl (s : ∀ x, dgCot p (A.stalk x) (B.stalk x)) : Prop :=
  Loc X (fun _ f => Gen p (pull f A) (pull f B) (fun y => s (f y)))

variable {s t : ∀ x, dgCot p (A.stalk x) (B.stalk x)}

theorem Gen.restrict (hs : Gen p A B s) (f : Y ⟶ X) :
    Gen p (pull f A) (pull f B) (fun y => s (f y)) := by
  obtain ⟨c,hc⟩ := hs
  exact ⟨dgCot.map p (A.res f) (B.res f) c, fun y => by
    rw [dgCot.map_map]
    exact hc (f y)⟩

theorem Gen.gl (h : Gen p A B s) : Gl p A B s :=
  Loc.pure (fun _ => h.restrict)

theorem zero : Gl p A B (fun _ => 0) :=
  Gen.gl ⟨0,fun _ => map_zero _⟩

theorem Gl.loc (h : Gl p A B s) :
    Loc X (fun _ f => Gen p (pull f A) (pull f B) (fun y => s (f y))) := h

theorem Gl.res (h : Gl p A B s) (f : Y ⟶ X) :
    Gl p (pull f A) (pull f B) (fun y => s (f y)) :=
  h.loc.res f

theorem descent (h : Loc X (fun _ f => Gl p (pull f A) (pull f B) (fun y => s (f y)))) :
    Gl p A B s :=
  Loc.join h

theorem add (hs : Gl p A B s) (ht : Gl p A B t) :
    Gl p A B (fun x => s x + t x) := by
  refine hs.loc.bind fun _ f h => (ht.loc.res f).mono ?_
  rintro _ g ⟨d,hd⟩
  obtain ⟨c,hc⟩ := h.restrict g
  exact ⟨c+d,fun z => (map_add ..).trans (congrArg₂ (·+·) (hc z) (hd z))⟩

theorem neg (h : Gl p A B s) : Gl p A B (fun x => -s x) :=
  h.loc.mono fun _ _ ⟨c,hc⟩ => ⟨-c,fun y => (map_neg ..).trans (congrArg _ (hc y))⟩

theorem d (h : Gl p A B s) : Gl p A B (fun x => (dgCot p _ _).d (s x)) := by
  refine h.loc.mono ?_
  rintro _ f ⟨c,hc⟩
  refine ⟨(dgCot p _ _).d c, fun y => ?_⟩
  exact ((dgCot.map p _ _).d_map c).symm.trans (congrArg _ (hc y))

theorem part (h : Gl p A B s) (i : ℤ) :
    Gl p A B (fun x => (dgCot p _ _).part i (s x)) := by
  refine h.loc.mono ?_
  rintro _ f ⟨c,hc⟩
  refine ⟨(dgCot p _ _).part i c, fun y => ?_⟩
  exact ((dgCot.map p _ _).graded.part i c).symm.trans (congrArg _ (hc y))

theorem sep (h : Gl p A B s) (P : X.Pt → Prop)
    (k : ∀ ⦃Y⦄ (f : Y ⟶ X), Et f → (∀ y, s (f y) = 0) → ∀ y, P (f y)) :
    ∀ x, s x = 0 → P x := by
  refine h.loc.here (fun x => s x = 0 → P x) ?_
  rintro _ f hf ⟨c,hc⟩ y hy
  obtain ⟨Z,g,z,hg,rfl,e⟩ := shrink_dot c y ((hc y).trans hy)
  refine k (g ≫ f) (hg.comp hf) (fun z => (hc (g z)).symm.trans ?_) z
  have eq := congrArg (dgCot.map p ((pull g (pull f A)).eval z)
    ((pull g (pull f B)).eval z)) e
  rw [map_zero,dgCot.map_map] at eq
  exact eq

theorem sym {n : ℕ} {a : A.sec} {b : B.sec} (ha : Killed p n a) (hb : Killed p n b) :
    Gl p A B (fun x => Cot.sym p n (a x) (b x)) :=
  Gen.gl ⟨Cot.sym p n a b, fun _ => dgCot.map_sym _ _ ha hb⟩

private theorem real :
    Realizes (stalk := fun x => dgCot p (A.stalk x) (B.stalk x))
      (fun _ f => Gl p (pull f A) (pull f B))
      (fun _ z => ∃ n a b, Killed p n a ∧ Killed p n b ∧ z = Cot.sym p n a b) := by
  rintro Y f P k y _ ⟨n,a,b,ha,hb,rfl⟩
  refine realizeKilled₂ (pull f A) (pull f B) p n
    (fun y a b => P y (Cot.sym p n a b)) ?_ y a b ha hb
  intro Z g hg a b ha hb
  exact k g hg _ (sym ha hb)

theorem realize (P : ∀ x, dgCot p (A.stalk x) (B.stalk x) → Prop)
    (k : ∀ ⦃Y⦄ (f : Y ⟶ X), Et f → ∀ s, Gl p (pull f A) (pull f B) s → ∀ y, P (f y) (s y)) :
    ∀ x c, P x c := by
  refine real.span (fun _ _ _ _ => add) (fun _ _ _ h _ => h.res) ?_ (𝟙 X) P k
  intro x Q h add c
  exact Cot.induction (motive := Q) c (fun _ _ _ ha hb => h _ ⟨_,_,_,ha,hb,rfl⟩) add

variable (p A B) in
private theorem law :
    Law (fun x => dgCot p (A.stalk x) (B.stalk x))
      (fun _ f => Gl p (pull f A) (pull f B)) where
  bdd := by
    obtain ⟨i,hi⟩ := A.bdd
    obtain ⟨j,hj⟩ := B.bdd
    exact ⟨i+j, fun x => dgCot.ge (hi x) (hj x)⟩
  gl_zero _ _ := zero
  gl_add _ _ _ _ := add
  gl_neg _ _ _ := neg
  gl_d _ _ _ := d
  gl_part _ _ _ := part
  gl_res _ _ _ h _ := h.res
  descent _ f s := descent (A := pull f A) (B := pull f B) (s := s)
  realize _ f := realize (A := pull f A) (B := pull f B)
  sep _ _ _ := sep

/-- Dot.Gl factored through just the data (excluding proof fields).
This keeps definitional equality cheap under e.g. nested boxdots and pull:
the new Gl depends only on the old stalks/Gl, not whole boxes with laws. -/
def dataGl (p : Nat.Primes) (SA SB : X.Pt → DG)
    (GA : ∀ ⦃Y⦄ (f : Y ⟶ X), (∀ y, SA (f y)) → Prop)
    (GB : ∀ ⦃Y⦄ (f : Y ⟶ X), (∀ y, SB (f y)) → Prop)
    (s : ∀ x, dgCot p (SA x) (SB x)) : Prop :=
  ∃ la lb, Gl p ⟨SA,GA,la⟩ ⟨SB,GB,lb⟩ s

private theorem dataGl_iff (s) : dataGl p A.stalk B.stalk A.Gl B.Gl s ↔ Gl p A B s :=
  ⟨fun ⟨_,_,h⟩ => h, fun h => ⟨A.law,B.law,h⟩⟩

end Dot

variable (p A B) in
/-- Raw cotensor of boxes. -/
@[instance_reducible, expose]
def boxdot : Box X where
  stalk x := dgCot p (A.stalk x) (B.stalk x)
  Gl _ f := Dot.dataGl p (fun y => A.stalk (f y)) (fun y => B.stalk (f y))
    (fun _ g => A.Gl (g ≫ f)) (fun _ g => B.Gl (g ≫ f))
  law := by
    convert! Dot.law p A B using 1
    funext Y f s
    exact propext (Dot.dataGl_iff (A := pull f A) (B := pull f B) s)

theorem gl_boxdot (f : Y ⟶ X) (s) :
    (boxdot p A B).Gl f s ↔ Dot.Gl p (pull f A) (pull f B) s :=
  Dot.dataGl_iff (A := pull f A) (B := pull f B) s

variable (p A B)

theorem pull_boxdot (f : Y ⟶ X) :
    pull f (boxdot p A B) = boxdot p (pull f A) (pull f B) := rfl

theorem stalk_boxdot (x : X.Pt) :
    (boxdot p A B).stalk x = dgCot p (A.stalk x) (B.stalk x) := rfl

@[simp] theorem rawPrimary_boxdot : RawPrimary p (boxdot p A B) :=
  fun _ => Cot.primary_cot

@[simp] theorem primary_boxdot : Primary p (boxdot p A B) :=
  (rawPrimary_boxdot p A B).primary

/-- Natural cotensor-of-sections to sections-of-cotensor. -/
def dotSec : (dgCot p A.sec B.sec).Hom (boxdot p A B).sec where
  toFun c := ⟨_, (gl_boxdot (𝟙 X) _).mpr (Dot.Gen.gl (A := A) (B := B) ⟨c,fun _ => rfl⟩)⟩
  map_zero' := sec.ext (fun x => map_zero (dgCot.map p (A.eval x) (B.eval x)))
  map_add' c d := sec.ext (fun x => map_add (dgCot.map p (A.eval x) (B.eval x)) c d)
  map_deg := DG.ofDeg_zero.mpr (fun _ _ h => sec.deg_iff.mpr (fun x =>
    (dgCot.map p (A.eval x) (B.eval x)).deg₀ h))
  d_map c := sec.ext (fun x => (dgCot.map p (A.eval x) (B.eval x)).d_map c)

theorem dotSec_apply (c) (x) :
    dotSec p A B c x = dgCot.map p (A.eval x) (B.eval x) c := by rfl

variable {A B}

theorem IsDivisible.boxdot (ha : A.IsDivisible) (hb : B.IsDivisible) :
    IsDivisible (boxdot p A B) :=
  fun x => Cot.divisible (ha x) (hb x)

theorem RawGE.boxdot {i j} (ha : A.RawGE i) (hb : B.RawGE j) :
    RawGE (boxdot p A B) (i+j) :=
  fun x => dgCot.ge (ha x) (hb x)

theorem RawSingle.boxdot {i j} (ha : A.RawSingle i) (hb : B.RawSingle j) :
    RawSingle (boxdot p A B) (i+j) := by
  intro x c
  induction c using Cot.induction with
  | sym => exact dgCot.deg_sym (ha x _) (hb x _)
  | add _ _ h k => exact h.add k

variable {p} {f : Y ⟶ X}

theorem Gl.dot_loc {s} (hs : (boxdot p A B).Gl f s) :
    Loc Y (fun _ g => ∃ c, ∀ z,
      dotSec p (pull (g ≫ f) A) (pull (g ≫ f) B) c z = s (g z)) :=
  (Dot.Gl.loc ((gl_boxdot _ _).mp hs)).mono fun _ _ ⟨c,hc⟩ =>
    ⟨c,fun z => (dotSec_apply ..).trans (hc z)⟩

theorem gl_boxdot_sym {a : (pull f A).sec} {b : (pull f B).sec} {n : ℕ}
    (ha : Killed p n a) (hb : Killed p n b) :
    (boxdot p A B).Gl f (fun y => Cot.sym p n (a y) (b y)) :=
  (gl_boxdot _ _).mpr (Dot.sym ha hb)

theorem Gl.dot_sym {a b} (ha : A.Gl f a) (hb : B.Gl f b) {n : ℕ}
    (ka : ∀ y, Killed p n (a y)) (kb : ∀ y, Killed p n (b y)) :
    (boxdot p A B).Gl f (fun y => Cot.sym p n (a y) (b y)) :=
  gl_boxdot_sym (a := ⟨a,ha⟩) (b := ⟨b,hb⟩) (sec.ext ka) (sec.ext kb)

/-- Testing that a map out of cotensor is valid on sections: suffice on
symbols in homogeneous sections. -/
theorem gl_map_dot_deg {C : Box X}
    (u : ∀ x, dgCot p (A.stalk x) (B.stalk x) → C.stalk x)
    (add : ∀ x c d, u x (c+d) = u x c + u x d)
    (sym : ∀ ⦃Z⦄ (g : Z ⟶ X) (n : ℕ) (i j : ℤ)
      (a : (pull g A).sec) (b : (pull g B).sec),
      Killed p n a → Killed p n b →
      (pull g A).sec.Deg i a → (pull g B).sec.Deg j b →
      C.Gl g (fun z => u (g z) (Cot.sym p n (a z) (b z))))
    {s} (hs : (boxdot p A B).Gl f s) :
    C.Gl f (fun y => u (f y) (s y)) := by
  refine C.descent _ (hs.dot_loc.mono ?_)
  rintro Z g ⟨c,hc⟩
  let P := pull (g ≫ f) A
  let Q := pull (g ≫ f) B
  suffices C.Gl (g ≫ f) (fun z => u ((g ≫ f) z) (dotSec p P Q c z)) from
    this.congr (fun z => congrArg _ (hc z))
  clear hc
  induction c using Cot.induction_deg with
  | sym n i j a b ka kb da db =>
    refine (sym _ _ _ _ _ _ ka kb da db).congr (fun z => congrArg _ ?_)
    rw [dotSec_apply,dgCot.map_sym _ _ ka kb]
    rfl
  | add _ _ h k =>
    exact (h.add k).congr fun z => by rw [map_add,sec.add_apply,add]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
