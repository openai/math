module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Joint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Measure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.MultiExt
import Mathlib.Tactic.Abel

/-!
Cuts and rectangle queries on a binary system.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C]
variable {I : Type*}

attribute [local instance 2000] Preorder.smallCategory

open SharedCat
open BirchSwinnertonDyer.CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject hiding inf inf_le_left inf_le_right le_inf sup sInf sInf_le le_sInf sSup sSup_le le_sSup
variable [Abelian C]


variable {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  {F : Net (I → Arc P) C} {B D E : I → P} {p q r t : P} {i j : I}

section
variable (B i)

@[simp] theorem lower_zero {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    (B : I → P) (i : I) : lower B i 0 = B := by simp [lower]

theorem lower_le_lower {B D : I → P} (h : B ≤ D) (k : p ≤ q) :
    lower B i q ≤ lower D i p := put_le i h (sub_le_sub (h i) k)

theorem lower_lower {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    (B : I → P) (i : I) (p q : P) : lower (lower B i p) i q = lower B i (p + q) := by
  simp [lower, sub_add_eq_sub_sub]

theorem lower_comm {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    (B : I → P) (i : I) {j : I} (h : i ≠ j) (p q : P) :
    lower (lower B i p) j q = lower (lower B j q) i p := by
  simp [lower,h,h.symm,put_comm h.symm]

theorem lower_loc {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    (B : I → P) (i : I) (p : P) : Loc i B (lower B i p) (B i - p) := rfl

theorem lower_eq {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    {p : P} {i} {B D : I → P} (h : Loc i B D (B i - p)) :
    lower B i p = D := h.eq.symm

end

section
variable (V : Net (I → P) C)

theorem cut_input (hp : 0 ≤ p) :
    cut V B i hp = input V B i (sub_le_self _ hp) := rfl

@[simp] theorem cut_zero (B i) : cut V B i (le_refl 0) = ⊤ := by
  rw [cut_input]; exact input_top (sub_zero _)

theorem cut_anti (h : p ≤ q) {hp hq} : cut V B i (p := q) hq ≤ cut V B i (p := p) hp := by
  rw [cut_input,cut_input]; exact input_le (sub_le_sub_left h _)

theorem cut_congr (e : p = q) {hp : 0 ≤ p} {hq : 0 ≤ q} :
    cut V B i hp = cut V B i hq := by subst e; rfl

theorem cut_go (h : B ≤ D) (i : I) (hp : 0 ≤ p) :
    MapsTo (V.go h) (cut V B i hp) (cut V D i hp) := by
  rw [cut_input,cut_input]; exact input_map h (sub_le_sub (h i) le_rfl)

theorem image_le_cut (h : D ≤ B) (k : D i ≤ B i - p) {hp : 0 ≤ p} :
    imageSubobject (V.go h) ≤ cut V B i hp :=
  image_go_le V (le_put_of h k)

theorem push_lower (B i) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    push (V.go (lower_le B i hp)) (cut V _ i hq) = cut V B i (add_nonneg hp hq) := by
  rw [cut,push_go]
  exact image_go_eq V (lower_lower ..)

/-- Kernel of a joint evaluation (at two increments). -/
def query (B : I → P) (i j : I) (hp : 0 ≤ p) (hq : 0 ≤ q) : Subobject (V.obj B) :=
  cut V B i hp ⊔ cut V B j hq

variable {hp : 0 ≤ p} {hq : 0 ≤ q} {hr : 0 ≤ r} {ht : 0 ≤ t}

theorem query_comm (B i j) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    query V B i j hp hq = query V B j i hq hp := sup_comm ..

theorem query_anti (a : p ≤ r) (b : q ≤ t) :
    query V B i j hr ht ≤ query V B i j hp hq :=
  sup_le_sup (cut_anti V a) (cut_anti V b)

theorem query_congr (a : p = r) (b : q = t) :
    query V B i j hp hq = query V B i j hr ht := by subst a b; rfl

@[simp] theorem query_zero_left :
    query V B i j (le_refl 0) hq = ⊤ := by simp [query]

@[simp] theorem query_zero_right :
    query V B i j hp (le_refl 0) = ⊤ := by simp [query]

theorem query_go (h : B ≤ D) (i j : I) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    MapsTo (V.go h) (query V B i j hp hq) (query V D i j hp hq) :=
  (cut_go V h i hp).sup (cut_go V h j hq)

variable {V} {W : Net (I → P) C} (f : V ⟶ W)

theorem cut_natural (B i) (hp : 0 ≤ p) :
    MapsTo (f.app B) (cut V B i hp) (cut W B i hp) :=
  image_go_natural f _

theorem query_natural (B i j) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    MapsTo (f.app B) (query V B i j hp hq) (query W B i j hp hq) :=
  (cut_natural f B i hp).sup (cut_natural f B j hq)

end

theorem input_secs {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    {B : I → P} {p : P} {i : I} (F : Net (I → Arc P) C) (g : p ≤ B i) :
    input (secsNet F) B i g = input F (sections B) i (secLE g) :=
  (input_eq ((lp i B p).sec)).symm

theorem cut_secs (F : Net (I → Arc P) C) (hp : 0 ≤ p) :
    cut (secsNet F) B i hp = input F (sections B) i (secLE (sub_le_self _ hp)) :=
  input_secs F (sub_le_self _ hp)

theorem cut_secs_port (F : Net (I → Arc P) C) {A : Port P}
    (e : Reads (sections B) i A) :
    cut (secsNet F) B i A.inc_nonneg = input F (sections B) i e.lo := by
  rw [cut_secs,input,input]
  have h := sec.inj e.eq
  exact image_go_eq F (by rw [h,Port.inc,sub_sub_cancel])

theorem reads_down (B : I → P) (i : I) (hp : 0 ≤ p) :
    Reads (sections B) i (.down (B i) hp) := rfl

variable {W : Type*} [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W]
  [Mass P W] [Flexible P] [Fine P] {o : I → W} {V : Net (I → P) C}

theorem ArcLaw.joint_query (hF : ArcLaw o F) (h : i ≠ j)
    {A A' : Port P} (e : Reads (sections B) i A) (f : Reads (sections B) j A') :
    kernelSubobject (F.go (e.joint f)) = query (secsNet F) B i j A.inc_nonneg A'.inc_nonneg :=
  (hF.joint h e f).trans (congrArg₂ (· ⊔ ·) (cut_secs_port F e).symm (cut_secs_port F f).symm)

theorem ArcLaw.joint_down (hF : ArcLaw o F) (h : i ≠ j) (B) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    kernelSubobject (F.go ((reads_down B i hp).joint (reads_down B j hq))) =
      query (secsNet F) B i j hp hq :=
  (hF.joint_query h (reads_down ..) (reads_down ..)).trans
    (query_congr _ (Port.inc_down ..) (Port.inc_down ..))

variable [Finite I]

theorem ArcLaw.portZero_iff (hF : ArcLaw o F)
    {o'} {G : Net (I → Arc P) C} (hG : ArcLaw o' G) (α : F ⟶ G)
    (h : i ≠ j) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    PortZero α i j p q ↔
      ∀ B, imageSubobject ((secsNat α).app B) ≤ query (secsNet G) B i j hp hq := by
  constructor
  · intro v B
    rw [query,cut_secs,cut_secs]
    have e := reads_down B i hp
    have f := reads_down B j hq
    apply PortZero.image_le hG h (α := α) _ e f
    simpa
  · intro u
    apply portZero_of_image hF hG h
    rintro A A' B e f rfl rfl
    rw [← cut_secs_port G e, ← cut_secs_port G f]
    exact u B

namespace BoxLaw

variable (hV : BoxLaw o V)
include hV

section
omit [Fine P] [Finite I] hV

theorem arced [Fine P] {o : I → W} {V : Net (I → P) C} [Finite I]
    (hV : BoxLaw o V) : ∃ F, ArcLaw o F ∧ secsNet F = V :=
  let ⟨F,a,_,e⟩ := hV.exists_arced (fun _ => Classical.ofNonempty)
  ⟨F,a,e⟩

theorem mono [Fine P] {o : I → W} {V : Net (I → P) C} [Finite I]
    (hV : BoxLaw o V) (h : B ≤ D) : Mono (V.go h) := by have := hV.split h; infer_instance

end

theorem pull_input (h : B ≤ D) (eq : B i ⊓ p = q) (hp : p ≤ D i) :
    pull (V.go h) (input V D i hp) = input V B i (eq.ge.trans inf_le_left) := by
  obtain ⟨F,a,rfl⟩ := hV.arced
  rw [input_secs,input_secs]
  exact a.pull_input (.sections h) rfl rfl eq hp

theorem pull_cut_eq (h : B ≤ D) (hp : 0 ≤ p)
    (eq : B i ⊓ (D i - p) = B i - q) {hq : 0 ≤ q} :
    pull (V.go h) (cut V D i hp) = cut V B i hq :=
  hV.pull_input h eq (sub_le_self _ hp)

theorem pull_query_eq (ne : i ≠ j) (h : B ≤ D) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (er : B i ⊓ (D i - p) = B i - r)
    (et : B j ⊓ (D j - q) = B j - t)
    {hr : 0 ≤ r} {ht : 0 ≤ t} :
    pull (V.go h) (query V D i j hp hq) = query V B i j hr ht := by
  obtain ⟨F,a,rfl⟩ := hV.arced
  rw [query,query,cut_secs,cut_secs,cut_secs,cut_secs]
  exact a.pull_joint ne (reads_down _ _ hr) (reads_down _ _ ht)
    (reads_down _ _ hp) (reads_down _ _ hq) (.sections h) er et

end BoxLaw

/-- A decrement d trims cut p to q. -/
def Trims (d p q : P) : Prop := (p - d)⁺ = q

omit [IsOrderedAddMonoid P] in
theorem Trims.nonneg [IsOrderedAddMonoid P] {p q : P}
    {d : P} (h : Trims d p q) : 0 ≤ q := h ▸ posPart_nonneg _

theorem Trims.eq {a b : P} (h : Trims (b - a) p q) : a ⊓ (b - p) = a - q := by
  subst h
  change _ = a - ((p - (b-a)) ⊔ 0)
  rw [sub_sup,sub_zero,show a - (p - (b-a)) = b-p by abel,inf_comm]

theorem Off.trims (h : Off p q) : Trims p q q := by
  change (q-p) ⊔ 0 = q
  simpa [sup_sub] using show (q ⊔ p) - p = q by rw [h.symm.sup_eq_add,add_sub_cancel_right]

theorem Trims.of_le (h : q ≤ p) : Trims p q 0 :=
  posPart_eq_zero.mpr (sub_nonpos.mpr h)

omit [IsOrderedAddMonoid P] in
theorem Trims.add [IsOrderedAddMonoid P] {p q : P}
    {d : P} (h : Trims d p q) (r : P) : Trims (d+r) (p+r) q := by
  simpa [Trims]

omit [IsOrderedAddMonoid P] in
theorem Trims.zero [IsOrderedAddMonoid P] {p : P}
    (hp : 0 ≤ p) : Trims 0 p p := by simp [Trims,hp]

namespace BoxLaw
variable (hV : BoxLaw o V)
include hV

theorem pull_cut (h : B ≤ D) (hp : 0 ≤ p) (g : Trims (D i - B i) p q) :
    pull (V.go h) (cut V D i hp) = cut V B i g.nonneg :=
  hV.pull_cut_eq h hp g.eq

theorem pull_query (ne : i ≠ j) (h : B ≤ D) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (a : Trims (D i - B i) p r) (b : Trims (D j - B j) q t) :
    pull (V.go h) (query V D i j hp hq) = query V B i j a.nonneg b.nonneg :=
  hV.pull_query_eq ne h hp hq a.eq b.eq

theorem cut_inf (B i) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    cut V B i hp ⊓ cut V B i hq = cut V B i (hp.trans (le_sup_left (b := q))) := by
  obtain ⟨F,a,rfl⟩ := hV.arced
  rw [cut_secs,cut_secs,cut_secs]
  exact a.input_inf rfl (sub_sup ..).symm (sub_le_self _ hp) (sub_le_self _ hq)

theorem query_inf_right (h : i ≠ j) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    query V B i j hp hq ⊓ query V B i j hp hr =
      query V B i j hp (hq.trans (le_sup_left (b := r))) := by
  obtain ⟨F,a,rfl⟩ := hV.arced
  simp only [query,cut_secs]
  exact a.joint_inf h (reads_down _ _ hp) (reads_down _ _ hq) (reads_down _ _ hr)
    (reads_down _ _ (hq.trans le_sup_left)) (sub_sup ..).symm

theorem query_inf_left (h : i ≠ j) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    query V B i j hp hr ⊓ query V B i j hq hr =
      query V B i j (hp.trans (le_sup_left (b := q))) hr := by
  rw [query_comm, query_comm V B i, hV.query_inf_right h.symm, query_comm]

/-- The box filtered by individual cuts. -/
theorem le_image_go (h : B ≤ D) {X : Subobject (V.obj D)} :
    X ≤ imageSubobject (V.go h) ↔ ∀ i, X ≤ input V D i (h i) := by
  refine ⟨fun k i => k.trans (image_go_le V (le_put_of h le_rfl)), fun a => ?_⟩
  suffices ∃ g : B ≤ D, X ≤ imageSubobject (V.go g) from this.choose_spec
  refine replace_all (x := D) (fun E => ∃ g : E ≤ D, X ≤ imageSubobject (V.go g))
    ⟨le_rfl, by rw [V.go_refl,image_epi (𝟙 _)]; exact le_top⟩ ?_
  rintro i s ⟨k,l⟩
  refine ⟨(put_mono i s (h i)).trans k, (le_inf l (a i)).trans ?_⟩
  have eq : put i s (D i) i ⊓ B i = B i := by rw [put_self,inf_eq_right.mpr (h i)]
  rw [← push_pull, hV.pull_input k eq (h i),input,push_go]
  exact (image_go_eq V (put_put ..)).le

theorem le_image_go_iff_cut (h : B ≤ D) {X : Subobject (V.obj D)} :
    X ≤ imageSubobject (V.go h) ↔ ∀ i, X ≤ cut V D i (sub_nonneg.mpr (h i)) := by
  rw [hV.le_image_go]
  refine forall_congr' (fun i => ?_)
  rw [cut_input,input,input]
  have e : put i D (B i) = put i D (D i - (D i - B i)) := by rw [sub_sub_cancel]
  rw [image_go_eq V e (r := put_le_self (sub_le_self _ (sub_nonneg.mpr (h i))))]

theorem le_cuts {g : I → P} (hg : 0 ≤ g) {X : Subobject (V.obj B)} :
    X ≤ cuts V B hg ↔ ∀ i, X ≤ cut V B i (hg i) :=
  (hV.le_image_go _).trans (forall_congr' fun i => by rw [cut_input])

theorem pull_image_go (h : B ≤ D) (g : E ≤ D) :
    pull (V.go h) (imageSubobject (V.go g)) =
      imageSubobject (V.go (show B ⊓ E ≤ B from inf_le_left)) := by
  apply eq_of_forall_le_iff
  intro X
  rw [← push_le_iff_le_pull,hV.le_image_go,hV.le_image_go]
  exact forall_congr' (fun i => by rw [push_le_iff_le_pull,hV.pull_input h rfl (g i)])

theorem image_go_inf (h : B ≤ D) (g : E ≤ D) :
    imageSubobject (V.go h) ⊓ imageSubobject (V.go g) =
      imageSubobject (V.go (show B ⊓ E ≤ D from inf_le_left.trans h)) := by
  rw [← push_pull,hV.pull_image_go,push_go]

end BoxLaw

section
variable {J : Type*}

/-- Off a sum. -/
theorem Off.sum_right {S : Finset J} {f : J → P} (hp : 0 ≤ p)
    (h : ∀ k ∈ S, Off p (f k)) : Off p (∑ k ∈ S, f k) := by
  classical
  induction S using Finset.induction with
  | empty => simp [Off,hp]
  | @insert k S hk ih =>
    rw [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self ..)).add_right
      (ih fun l w => h l (Finset.mem_insert_of_mem w))

/-- Disjoint sums are joins. -/
theorem sum_of_off {f : J → P} (hf : ∀ k, 0 ≤ f k)
    (off : Pairwise fun k l => Off (f k) (f l))
    (R : ∀ {p : P}, 0 ≤ p → Prop) (zero : R (le_refl 0))
    (sup : ∀ {p q} (hp : 0 ≤ p) (hq : 0 ≤ q), R hp → R hq →
      R (show 0 ≤ p ⊔ q from hp.trans le_sup_left))
    (base : ∀ k, R (hf k)) (S : Finset J) :
    R (Finset.sum_nonneg (s := S) fun k _ => hf k) := by
  classical
  have cast {p q : P} {hp hq} (e : p = q) : @R p hp → @R q hq := by subst e; exact id
  induction S using Finset.induction with
  | empty => exact cast (by simp) zero
  | @insert k S hk ih =>
    have g : Off (f k) (∑ l ∈ S, f l) :=
      Off.sum_right (hf k) fun l m => off (by rintro rfl; exact hk m)
    exact cast (by rw [Finset.sum_insert hk,g.sup_eq_add]) (sup _ _ (base k) ih)

variable [Fintype J] {X : Subobject (V.obj B)} {f : J → P}

theorem BoxLaw.le_cut_sum (hV : BoxLaw o V)
    (hf : ∀ k, 0 ≤ f k) (off : Pairwise fun k l => Off (f k) (f l))
    (h : ∀ k, X ≤ cut V B i (hf k)) :
    X ≤ cut V B i (Finset.sum_nonneg (s := Finset.univ) fun k _ => hf k) :=
  sum_of_off hf off (fun hp => X ≤ cut V B i hp) (by simp)
    (fun hp hq a b => (le_inf a b).trans (hV.cut_inf B i hp hq).le) h _

theorem BoxLaw.le_query_sum_left (hV : BoxLaw o V) (ne : i ≠ j)
    (hf : ∀ k, 0 ≤ f k) (off : Pairwise fun k l => Off (f k) (f l)) {hq : 0 ≤ q}
    (h : ∀ k, X ≤ query V B i j (hf k) hq) :
    X ≤ query V B i j (Finset.sum_nonneg (s := Finset.univ) fun k _ => hf k) hq :=
  sum_of_off hf off (fun hp => X ≤ query V B i j hp hq) (by simp)
    (fun hp hr a b => (le_inf a b).trans (hV.query_inf_left ne hp hr hq).le) h _

theorem BoxLaw.le_query_sum_right (hV : BoxLaw o V) (ne : i ≠ j)
    (hf : ∀ k, 0 ≤ f k) (off : Pairwise fun k l => Off (f k) (f l)) {hp : 0 ≤ p}
    (h : ∀ k, X ≤ query V B i j hp (hf k)) :
    X ≤ query V B i j hp (Finset.sum_nonneg (s := Finset.univ) fun k _ => hf k) := by
  rw [query_comm]
  exact hV.le_query_sum_left ne.symm hf off fun k => (h k).trans (query_comm ..).le

end

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
