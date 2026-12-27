module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark.Patterns.Syntax
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ProbeCore


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD

namespace BSDSpec.Skylark.Patterns.Pattern

variable {S : Type} {m : Stage}

@[instance_reducible]
def twice (s t : S) : Pattern S m :=
  ⟨.bit, [⟨s,.bit,id⟩, ⟨t,.bit,id⟩], fun _ _ h => h _ List.mem_cons_self⟩

variable [SemilatticeInf S]

def Full (U : Pattern S m) (s : S) : Prop :=
  ∀ ⦃x y⦄, U.agree s x y → x = y

variable {U V W : Pattern S m} {s t : S}

theorem agree.anti {x y : U.Letter} (h : U.agree s x y) (hl : t ≤ s) :
    U.agree t x y :=
  fun _ _ k => h (k.mono hl)

theorem Full.mono (hs : U.Full s) (hl : s ≤ t) : U.Full t :=
  fun _ _ h => hs (h.anti hl)

@[simp]
theorem agree_refl (U : Pattern S m) (s : S) (x) : U.agree s x x :=
  fun _ _ _ => rfl

theorem exists_full [Nonempty S] [IsDirectedOrder S] (U : Pattern S m) : ∃ s, U.Full s := by
  obtain ⟨s,hs⟩ := ((List.finite_toSet U.tests).image Test.reader).bddAbove
  exact ⟨s,fun _ _ h => U.sep _ _ fun t ht => h ((.test ht : U.Entails ..).mono (hs ⟨_,ht,rfl⟩))⟩

/-- The definition of agreement detects entailment. -/
theorem entails_iff {a : Code} {f : U.Letter → a.Ty} :
    U.Entails s a f ↔ ∀ x y, U.agree s x y → f x = f y := by
  refine ⟨fun k _ _ h => h k, fun k => ?_⟩
  let I := {z : U.Letter × U.Letter // ¬ U.agree s z.1 z.2}
  have h (i : I) := i.property
  unfold agree at h
  push Not at h
  choose b g hg hne using h
  exact .joint I b g hg (fun _ _ e => k _ _ (of_not_not fun hn =>
    hne ⟨(_, _),hn⟩ (e _)))

/-- Substitution (allowing sensor renaming). -/
theorem Entails.substitute {a : Code} {f : V.Letter → a.Ty}
    (h : V.Entails s a f) (e : S ≃o S) (p : U.Letter → V.Letter)
    (hp : ∀ t ∈ V.tests, U.Entails (e t.reader) t.out (t.f ∘ p)) :
    U.Entails (e s) a (f ∘ p) := by
  induction h with
  | test ht => exact hp _ ht
  | joint I b g _ k ih =>
    exact .joint I b (fun i => g i ∘ p) ih (fun _ _ h => k _ _ h)
  | mono _ hl ih => exact ih.mono (e.monotone hl)
  | inf h _ _ i j => rw [map_inf]; exact .inf h i j

theorem respects (a : U ⟶ V) (s : S) {x y} :
    U.agree s x y → V.agree s (a x) (a y) :=
  fun h => a.respects _ h

@[simp] theorem id_apply (x : U.Letter) : (𝟙 U) x = x := rfl
@[simp] theorem comp_apply (a : U ⟶ V) (b : V ⟶ W) (x) : (a ≫ b) x = b (a x) := rfl

@[ext]
theorem arrow_ext {a b : U ⟶ V} (h : ∀ x, a x = b x) : a = b := by
  cases a; cases b; congr; exact funext h

/-- Pullback of constraints. -/
theorem Entails.comp {a : Code} {f : V.Letter → a.Ty}
    (h : V.Entails s a f) (p : U ⟶ V) : U.Entails s a (f ∘ p) :=
  entails_iff.mpr fun _ _ k => respects p _ k h

/-- It's enough to check pullback on the given tests. -/
def arrow (p : U.Letter → V.Letter)
    (hp : ∀ t ∈ V.tests, U.Entails t.reader t.out (t.f ∘ p)) :
    U ⟶ V :=
  ⟨p, fun _ _ _ k _ _ h => k (h.substitute (OrderIso.refl S) p hp)⟩

def toSingle (hs : U.Full s) : U ⟶ single U.code s :=
  arrow id (by
    intro t ht
    simp only [single, List.mem_singleton] at ht
    subst t
    exact entails_iff.mpr fun _ _ k => hs k)

theorem agree.test {z} (hz : z ∈ U.tests) {x y} (h : U.agree z.reader x y) :
    z.f x = z.f y := h (.test hz)

theorem full_single (a : Code) (s : S) : (single (m := m) a s).Full s :=
  fun _ _ h => h.test (z := ⟨s,a,id⟩) List.mem_cons_self

theorem full_twice_left (s t : S) : (twice (m := m) s t).Full s :=
  fun _ _ h => h.test (z := ⟨s,.bit,id⟩) List.mem_cons_self

theorem full_twice_right (s t : S) : (twice (m := m) s t).Full t :=
  fun _ _ h => h.test (z := ⟨t,.bit,id⟩) (List.mem_cons_of_mem _ List.mem_cons_self)

theorem Full.inf {U : Pattern S} (h : U.Full s) (k : U.Full t) :
    U.Full (s ⊓ t) :=
  fun _ _ e => e (a := U.code) (f := id) (.inf rfl
    (entails_iff.mpr fun _ _ e => h e) (entails_iff.mpr fun _ _ e => k e))

def twiceIso (s t : S) : (twice s t : Pattern S) ≅ single .bit (s ⊓ t) where
  hom := toSingle ((full_twice_left ..).inf (full_twice_right ..))
  inv := arrow id (by
    intro z hz
    simp only [twice,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact entails_iff.mpr fun _ _ k => full_single _ _ (k.anti inf_le_left)
    · exact entails_iff.mpr fun _ _ k => full_single _ _ (k.anti inf_le_right))
  hom_inv_id := rfl
  inv_hom_id := rfl

def fst : U.prod V ⟶ U :=
  arrow Prod.fst fun t ht => .test (U := U.prod V) (t := t.comp Prod.fst)
    (List.mem_append_left _ (List.mem_map_of_mem ht))

def snd : U.prod V ⟶ V :=
  arrow Prod.snd fun t ht => .test (U := U.prod V) (t := t.comp Prod.snd)
    (List.mem_append_right _ (List.mem_map_of_mem ht))

def pair (a : W ⟶ U) (b : W ⟶ V) : W ⟶ U.prod V :=
  arrow (fun x => (a x, b x)) (by
    intro t ht
    simp only [prod, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨z,hz,rfl⟩|⟨z,hz,rfl⟩
    · exact (Entails.test hz).comp a
    · exact (Entails.test hz).comp b)

section
variable [OrderBot S]

def ι (a : U ⟶ V) : fiber a ⟶ U :=
  arrow id fun t ht => .test (U := fiber a) (t := t) (List.mem_cons_of_mem _ ht)

def lift (a : U ⟶ V) (b : W ⟶ U) (h : silent (b ≫ a)) : W ⟶ fiber a :=
  arrow b (by
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact entails_iff.mpr fun _ _ k => h k
    · exact (Entails.test ht).comp b)

theorem agree.fiber {a : U ⟶ V} {x y}
    (h : (fiber a).agree ⊥ x y) : a x = a y :=
  h.test (U := Pattern.fiber a) (z := ⟨⊥,V.code,a⟩) List.mem_cons_self

variable (S) in
/-- The pattern probe kit. -/
@[instance_reducible]
def kit (m : Stage := .full) : Probe.Kit (Pattern S m) where
  nonempty_hom _ _ := ⟨⟨fun _ => Classical.ofNonempty, fun _ _ _ _ => agree_refl _ _ _⟩⟩
  term := term S
  term_unique _ _ := arrow_ext fun _ => rfl
  prod := prod
  fst := fst
  snd := snd
  pair := pair
  pair_fst _ _ := rfl
  pair_snd _ _ := rfl
  prod_ext h k := arrow_ext fun x =>
    Prod.ext (congrArg (fun a => a x) h) (congrArg (fun a => a x) k)
  silent := silent
  silent_pre a _ h := fun _ _ k => h (respects a _ k)
  silent_post a h := fun _ _ k => congrArg a (h k)
  silent_pair h k := fun _ _ hk => Prod.ext (h hk) (k hk)
  silent_term := fun _ _ _ => rfl
  fiber := fiber
  ι := ι
  mono_ι _ := ⟨fun _ _ h => arrow_ext fun x => congrArg (fun a => a x) h⟩
  silent_fiber _ := fun _ _ h => h.fiber
  lift_exists a b h := ⟨lift a b h,rfl⟩
  quiet_unitFiber _ := fun _ _ h => h.fiber

end

section Reader

variable {U V : Pattern S .reader}

theorem agree_reader (x y) :
    U.agree s x y ↔ ∀ t ∈ U.tests, t.reader ≤ s → t.f x = t.f y := by
  refine ⟨fun h _ ht hl => (h.anti hl).test ht, ?_⟩
  intro k _ _ h
  induction h with
  | test ht => exact k _ ht le_rfl
  | joint _ _ _ _ det ih => exact det _ _ fun i => ih i k
  | mono _ hl ih => exact ih fun _ ht hl' => k _ ht (hl'.trans hl)
  | inf e => cases e

@[simp]
theorem agree_prod (s : S) (x y) :
    (prod U V).agree s x y ↔
      U.agree s (Prod.fst x) (Prod.fst y) ∧ V.agree s (Prod.snd x) (Prod.snd y) := by
  simp only [agree_reader, prod, List.forall_mem_append, List.forall_mem_map]
  rfl

@[simp]
theorem agree_twice (s t u : S) (x y) :
    (twice s t : Pattern S .reader).agree u x y ↔ (s ≤ u ∨ t ≤ u → x = y) := by
  simp [agree_reader, twice, or_imp, forall_and]

variable [OrderBot S]

@[simp]
theorem agree_fiber (a : U ⟶ V) (s : S) (x y) :
    (fiber a).agree s x y ↔ a x = a y ∧ U.agree s x y := by
  simp only [agree_reader, fiber, List.forall_mem_cons, bot_le, true_implies]

end Reader

end Pattern

open Pattern
namespace Law

variable {S : Type} [SemilatticeInf S] [OrderBot S] {U V : Pattern S}
variable {v : S → ℝ} {d : Pattern S → ℝ}

/-- Monotonicity on injective arrows. -/
theorem le (h : Law v d) (a : U ⟶ V) (hi : Function.Injective a) :
    d U ≤ d V := by
  have hq := h.quiet (U := Pattern.fiber a) fun _ _ k => hi k.fiber
  simpa [hq] using h.fiber a

theorem iso (h : Law v d) (e : U ≅ V) : d U = d V := by
  have hinj {U V : Pattern S} (i : U ≅ V) : Function.Injective i.hom :=
    Function.LeftInverse.injective (g := i.inv)
      (fun x => congrArg (fun a => a x) i.hom_inv_id)
  exact le_antisymm (h.le _ (hinj e)) (h.le _ (hinj e.symm))

theorem bound (h : Law v d) {s : S} (hs : U.Full s) :
    d U ≤ v s * Real.log (Nat.card U.Letter) :=
  (h.le (U.toSingle hs) (fun _ _ k => k)).trans (h.single _ _).le

theorem twice (h : Law v d) (s t : S) :
    d (Pattern.twice s t) = v (s ⊓ t) * Real.log 2 := by
  rw [h.iso (twiceIso ..), h.single, show Code.bit.Ty = Bool from rfl]
  simp

@[instance_reducible]
def realDim (h : Law v d) : (kit S).RealDim :=
  ⟨d, h.nonneg, h.iso, h.quiet, h.prod, h.fiber⟩

end Law
end BSDSpec.Skylark.Patterns

end OAI.NumberTheory.BirchSwinnertonDyer
