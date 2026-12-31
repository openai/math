module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Energy

/-!
# Joint readiness

Actors are signals at axial positions with credits (entropy here).
Ignoring controls during drift, replace the actor records by copies
at bounded signed displacements along their axes. For readiness
we ask, jointly for **all actors**:

* behind the moved actors records are free (at each fixed displacement);
* through-scale cold price changes tend to sum of displacement
  times entropy.

For definiteness we test at arbitrary vectors of displacements
`D`, and allow also sweeping a common factor `r`. This will
avoid some reindexing of bags.

`Live` has explicit background core; `Ready` hides it. Neither
requires a height budget.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter
open scoped Topology

set_option autoImplicit false

structure Actor (L : Type) where
  b : Post
  x : Code L
  e : ℝ

abbrev Cast (L : Type) := Multiset (Actor L)
abbrev Step (L : Type) := Actor L × ℝ
abbrev Drift (L : Type) := Multiset (Step L)

namespace Drift
variable {L : Type}

def cast (D : Drift L) := D.map Prod.fst
def slope (D : Drift L) := (D.map (fun s => s.2*s.1.e)).sum

def still (R : Cast L) : Drift L := R.map (fun a => (a,0))

@[simp] lemma cast_zero : cast (0 : Drift L) = 0 := by simp [cast]
@[simp] lemma slope_zero : slope (0 : Drift L) = 0 := by simp [slope]
@[simp] lemma cast_cons (D : Drift L) (s) : cast (s ::ₘ D) = s.1 ::ₘ D.cast := by simp [cast]
@[simp] lemma slope_cons (D : Drift L) (s) :
    slope (s ::ₘ D) = s.2*s.1.e + D.slope := by simp [slope]

@[simp] lemma still_zero : still (0 : Cast L) = 0 := by simp [still]
@[simp] lemma still_cons (R : Cast L) (a) :
    still (a ::ₘ R) = (a,0) ::ₘ still R := by simp [still]
@[simp] lemma cast_still (R : Cast L) : (still R).cast = R := by
  induction R using Multiset.induction with
  | empty => simp
  | cons a R ih => simp [ih]
@[simp] lemma slope_still (R : Cast L) : (still R).slope = 0 := by
  induction R using Multiset.induction with
  | empty => simp
  | cons a R ih => simp [ih]

lemma split {D : Drift L} {a : Actor L} {R} (h : D.cast = a ::ₘ R) :
    ∃ d, ∃ D' : Drift L, D = (a,d) ::ₘ D' ∧ D'.cast = R := by
  have hm : a ∈ D.cast := h.symm ▸ Multiset.mem_cons_self ..
  obtain ⟨⟨_,d⟩,mem,e⟩ := Multiset.mem_map.mp hm
  cases e
  obtain ⟨D', rfl⟩ := Multiset.exists_cons_of_mem mem
  exact ⟨_, _, rfl, (Multiset.cons_inj_right _).mp (by simpa only [cast_cons] using h)⟩

end Drift

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L]
open Drift (cast slope still)

def mark (σ : Scale) (r : ℝ) (s : Step L) : Pad V L :=
  s.1.b.send s.1.x σ (r*s.2)

/-- Core and records after displacement. -/
def walk (C : Stack V L) (D : Drift L) (σ : Scale) (r : ℝ) :=
  C σ 0 ⊔ (D.map (mark σ r)).sup

def home (C : Stack V L) (R : Cast L) : Stack V L :=
  fun σ d => C σ d ⊔ (R.map (fun a => a.b.send a.x σ 0)).sup

section
variable (C : Stack V L) (R : Cast L) (D : Drift L)

@[simp] lemma home_zero : home C 0 = C := by funext σ d; simp [home]

lemma home_cons (a) (σ d) :
    home C (a ::ₘ R) σ d = home C R σ d ⊔ a.b.send a.x σ 0 := by
  simp only [home, Multiset.map_cons, Multiset.sup_cons]
  ac_rfl

lemma home_cons' (a) :
    home C (a ::ₘ R) = home C R ⊔ (fun σ _ => a.b.send a.x σ 0) :=
  funext fun _ => funext fun _ => home_cons C R a _ _

@[simp] lemma walk_zero (σ r) : walk C 0 σ r = C σ 0 := by simp [walk]

set_option backward.isDefEq.respectTransparency.types false in
lemma walk_cons (s) (σ r) :
    walk C (s ::ₘ D) σ r = walk C D σ r ⊔ s.1.b.send s.1.x σ (r*s.2) := by
  simp only [walk, Multiset.map_cons, Multiset.sup_cons, mark]
  ac_rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma walk_start (σ) : walk C D σ 0 = home C D.cast σ 0 := by
  simp only [walk, home, Drift.cast, Multiset.map_map]
  simp [mark]

set_option backward.isDefEq.respectTransparency.types false in
@[simp] lemma walk_still (σ r) : walk C (still R) σ r = home C R σ 0 := by
  simp only [walk, home, Drift.still, Multiset.map_map]
  simp [mark]

lemma core_le : C ≤ home C R := fun _ _ => le_sup_left
lemma core_walk (σ r) : C σ 0 ≤ walk C D σ r := le_sup_left

lemma walk_has {a d} (h : (a,d) ∈ D) (σ r) :
    a.b.send a.x σ (r*d) ≤ walk C D σ r := by
  obtain ⟨D',rfl⟩ := Multiset.exists_cons_of_mem h
  rw [walk_cons]
  exact le_sup_right

lemma arc_walk (σ) (t x y : ℝ) :
    Pad.Arc t (walk C D σ ((1-t)*x+t*y)) (walk C D σ x) (walk C D σ y) := by
  induction D using Multiset.induction with
  | empty => simpa using Pad.arc_const t (C σ 0)
  | cons s D ih =>
    simp only [walk_cons, add_mul, mul_assoc]
    exact ih.sup (s.1.b.arc _ _ _ _ _)

variable {C}

lemma Sound.home (h : Sound C) : Sound (home C R) := by
  induction R using Multiset.induction with
  | empty => simpa
  | cons a R ih =>
    rw [home_cons']
    exact ih.sup (a.b.stable ..)

lemma Sound.walk (h : Sound C) (σ r) : (walk C D σ r).Nice := by
  induction D using Multiset.induction with
  | empty => simpa using h.base σ
  | cons s D ih =>
    rw [walk_cons]
    exact ih.sup (s.1.b.ok ..)

end

structure Live (C A : Stack V L) (R : Cast L) : Prop where
  core : Sound C
  assembled : home C R = A
  tends (D : Drift L) (h : D.cast = R) (r) :
    Tendsto (fun σ => (walk C D σ r).rate - (A σ 0).rate) through (𝓝 (r*D.slope))
  behind (D : Drift L) (h : D.cast = R) (r) {a d x}
    (ha : (a,d) ∈ D) (hx : x ≤ r*d) :
    ∀ᶠ σ in through, a.b.send a.x σ x ≤ walk C D σ r

def Ready (A : Stack V L) (R : Cast L) : Prop :=
  ∃ C, Live C A R

variable {C A : Stack V L} {R : Cast L} {a : Actor L} {D : Drift L}

lemma Sound.live (h : Sound A) : Live A A 0 where
  core := h
  assembled := home_zero _
  tends D e := by
    have : D = 0 := by simpa [Drift.cast] using e
    simp [this]
  behind D e := by
    have : D = 0 := by simpa [Drift.cast] using e
    simp [this]

namespace Live

lemma ready (h : Live C A R) : Ready A R := ⟨_,h⟩
lemma sound (h : Live C A R) : Sound A := h.assembled ▸ h.core.home _
lemma le (h : Live C A R) : C ≤ A := h.assembled ▸ core_le C R

lemma start (h : Live C A R) (e : D.cast = R) (σ) : walk C D σ 0 = A σ 0 := by
  rw [walk_start, e, h.assembled]

lemma pin (h : Live C A (a ::ₘ R)) : Pin A a.b a.x := by
  rw [← h.assembled]
  intro σ t
  rw [home_cons]
  exact le_sup_right

end Live

lemma Ready.sound (h : Ready A R) : Sound A := h.choose_spec.sound

lemma Ready.pin (h : Ready A (a ::ₘ R)) : Pin A a.b a.x := h.choose_spec.pin

def single (C : Stack V L) (a : Actor L) (R : Cast L) (σ) (d) :=
  home C R σ 0 ⊔ a.b.send a.x σ d

lemma single_eq (σ d) : single C a R σ d = walk C ((a,1) ::ₘ still R) σ d := by
  rw [walk_cons,walk_still]
  simp [single]

namespace Live
variable (h : Live C A (a ::ₘ R))
include h

lemma single_start (σ) : single C a R σ 0 = A σ 0 := by
  rw [single_eq, h.start (by simp)]

lemma single_tends (d) :
    Tendsto (fun σ => (single C a R σ d).rate - (A σ 0).rate) through (𝓝 (d*a.e)) := by
  simpa [single_eq] using h.tends ((a,1) ::ₘ still R) (by simp) d

lemma single_behind {d d' : ℝ} (hd : d ≤ d') :
    ∀ᶠ σ in through, a.b.send a.x σ d ≤ single C a R σ d' := by
  simp only [single_eq]
  exact h.behind _ (by simp) _ (Multiset.mem_cons_self ..) (by simpa)

lemma single_eq_query {d : ℝ} (hd : 0 ≤ d) :
    ∀ᶠ σ in through, single C a R σ d = query A a.b a.x σ d := by
  filter_upwards [h.single_behind hd] with σ hs
  rw [query, ← h.single_start]
  unfold single at *
  rw [sup_right_comm, sup_eq_left.mpr hs]

end Live

lemma Ready.behind (h : Ready A (a ::ₘ R)) (d : ℝ) (hd : d ≤ 0) :
    ∀ᶠ σ in through, a.b.send a.x σ d ≤ A σ 0 := by
  obtain ⟨C,h⟩ := h
  simpa only [h.single_start] using h.single_behind hd

lemma Ready.energy [Nonempty L] (h : Ready A (a ::ₘ R)) : energy A a.b a.x = a.e := by
  obtain ⟨C,h⟩ := h
  apply tendsto_nhds_unique (h.pin.tends_one h.sound)
  have t := h.single_tends 1
  rw [one_mul] at t
  exact t.congr' ((h.single_eq_query zero_le_one).mono fun _ e => by simp [increment,e])

structure Dry (C : Stack V L) (R : Cast L) (n : ℕ) : Prop where
  core : Scale.Uses n C
  clock {a : Actor L} : a ∈ R → Scale.Uses n a.b.clock.read

lemma Live.dry (h : Live C A R) : ∀ᶠ n in atTop, Dry C R n := by
  classical
  have k : ∀ᶠ n in atTop, ∀ a ∈ R, Scale.Uses n a.b.clock.read :=
    (eventually_all_finite (Multiset.finite_toSet R)).mpr (fun a _ => a.b.clock.sparse)
  filter_upwards [h.core.sparse,k] with n hn hk using ⟨hn,fun m => hk _ m⟩

namespace Dry
variable {n : ℕ}

lemma tail (f : Dry C (a ::ₘ R) n) : Dry C R n :=
  ⟨f.core,fun m => f.clock (Multiset.mem_cons_of_mem m)⟩

lemma send (f : Dry C (a ::ₘ R) n) : Scale.Uses n (a.b.send (V := V) a.x) := by
  intro σ δ e; funext d
  rw [Post.send, Post.send, Post.time, Post.time,
    f.clock (Multiset.mem_cons_self ..) e]

lemma assembly (f : Dry C R n) : Scale.Uses n (home C R) := by
  induction R using Multiset.induction with
  | empty => simpa using f.core
  | cons a R ih =>
    intro σ δ k; funext t
    rw [home_cons,home_cons,ih f.tail k,f.send k]

lemma uses (f : Dry C R n) (h : Live C A R) : Scale.Uses n A :=
  h.assembled ▸ f.assembly

lemma fresh (f : Dry C R n) (h : Live C A R) (ha : a ∈ R) : Fresh A a.b n :=
  ⟨f.uses h,f.clock ha⟩

lemma walk_uses (f : Dry C R n) (e : D.cast = R) : Scale.Uses n (walk C D) := by
  subst R
  induction D using Multiset.induction with
  | empty =>
    intro σ δ k; funext t
    rw [walk_zero,walk_zero,f.core k]
  | cons s D ih =>
    rw [Drift.cast_cons] at f
    intro σ δ k; funext t
    rw [walk_cons,walk_cons,ih f.tail k,f.send k]

end Dry

lemma walk_extend (C Z : Stack V L) (D : Drift L) (σ r) :
    walk (C ⊔ Z) D σ r = walk C D σ r ⊔ Z σ 0 := sup_right_comm ..

lemma home_extend (C Z : Stack V L) (R : Cast L) :
    home (C ⊔ Z) R = home C R ⊔ Z :=
  funext fun _ => funext fun _ => sup_right_comm ..

/-- Move an actor to the core. -/
def retire (C : Stack V L) (a : Actor L) : Stack V L :=
  C ⊔ (fun σ _ => a.b.send a.x σ 0)

lemma retire_pin : Pin (retire C a) a.b a.x := fun _ _ => le_sup_right

lemma walk_retire (σ r) :
    walk (retire C a) D σ r = walk C ((a,0) ::ₘ D) σ r := by
  rw [retire, walk_extend, walk_cons]; simp

lemma Live.retire (h : Live C A (a ::ₘ R)) : Live (retire C a) A R where
  core := h.core.sup (a.b.stable ..)
  assembled := by rw [Desk.retire, home_extend, ← h.assembled, home_cons']
  tends D e r := by
    simpa [walk_retire] using h.tends ((a,0) ::ₘ D) (by simp [e]) r
  behind D e r _ _ _ ha hx := by
    simp only [walk_retire]
    exact h.behind _ (by simp [e]) r (Multiset.mem_cons_of_mem ha) hx

lemma Ready.retire (h : Ready A (a ::ₘ R)) : Ready A R :=
  h.choose_spec.retire.ready

variable {b : Post} {x y : Code L} {u v : ℝ}

lemma walk_merge (d σ r) :
    walk C ((⟨b,x ⊔ y,u+v⟩,d) ::ₘ D) σ r =
      walk C ((⟨b,x,u⟩,d) ::ₘ (⟨b,y,v⟩,d) ::ₘ D) σ r := by
  simp only [walk_cons, Post.sup]
  ac_rfl

lemma Live.merge (h : Live C A (⟨b,x,u⟩ ::ₘ ⟨b,y,v⟩ ::ₘ R)) :
    Live C A (⟨b,x ⊔ y,u+v⟩ ::ₘ R) where
  core := h.core
  assembled := by
    rw [← h.assembled]
    funext σ d
    simp only [home_cons,Post.sup]
    ac_rfl
  tends D e r := by
    obtain ⟨d,D,rfl,e'⟩ := Drift.split e
    simpa [walk_merge,mul_add,add_assoc] using
      h.tends ((⟨b,x,u⟩,d) ::ₘ (⟨b,y,v⟩,d) ::ₘ D) (by simp [e']) r
  behind D e r _ _ _ ha hx := by
    obtain ⟨d,D,rfl,e'⟩ := Drift.split e
    simp only [walk_merge]
    have eD : cast ((⟨b,x,u⟩,d) ::ₘ (⟨b,y,v⟩,d) ::ₘ D) = _ :=
      show _ = ⟨b,x,u⟩ ::ₘ ⟨b,y,v⟩ ::ₘ R by simp [e']
    rcases Multiset.mem_cons.mp ha with he|hm
    · cases he
      simp only [Post.sup,sup_le_iff]
      exact (h.behind _ eD r (a := ⟨b,x,u⟩) (by simp) hx).and
        (h.behind _ eD r (a := ⟨b,y,v⟩) (by simp) hx)
    · exact h.behind _ eD r (by simp [hm]) hx

lemma Ready.merge (h : Ready A (⟨b,x,u⟩ ::ₘ ⟨b,y,v⟩ ::ₘ R)) :
    Ready A (⟨b,x ⊔ y,u+v⟩ ::ₘ R) :=
  h.choose_spec.merge.ready

@[simp] lemma Post.send_bot (b : Post) (σ d) : b.send (V := V) (⊥ : Code L) σ d = ⊥ :=
  record_bot _

lemma Live.add_bot (h : Live C A R) (b : Post) :
    Live C A (⟨b,⊥,0⟩ ::ₘ R) where
  core := h.core
  assembled := by
    funext σ d
    rw [home_cons,h.assembled]
    simp
  tends D e r := by
    obtain ⟨d,D,rfl,e'⟩ := Drift.split e
    simpa [walk_cons] using h.tends D e' r
  behind D e r _ _ _ ha hx := by
    obtain ⟨d,D,rfl,e'⟩ := Drift.split e
    rcases Multiset.mem_cons.mp ha with he|mem
    · cases he
      simp
    · simpa [walk_cons] using h.behind D e' r mem hx

lemma Ready.add_bot (h : Ready A R) (b : Post) : Ready A (⟨b,⊥,0⟩ ::ₘ R) :=
  (h.choose_spec.add_bot b).ready

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
