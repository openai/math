module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Word


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4.Relay
open SharedCat

/-- One operation of a relay path. Vertices `a c` refer to chambers. -/
inductive Step : Room → Room → Type
  | leaf {a c : Room} (j : ℕ) (add : Adds j a.I c.I) (same : a.r = c.r) : Step a c
  | switch {a c : Room} (add : Adds c.r a.I c.I) : Step a c
  | drop {a c : Room} (j : ℕ) (add : Adds j c.I a.I) (same : a.r = c.r) : Step a c
  | cut {a : Room} (s : Set Times) (hs : IsSector a.I s) : Step a a

abbrev Path := Word Step
variable {a c d : Room} {b : Scale} {t u : Times}

namespace Step

/-- The input constraint of a step, in addition to membership in its chamber. -/
@[simp] def guard (b : Scale) : Step a c → Set Times
  | .leaf .. | .switch .. => Set.univ
  | .drop j .. => {t | t j - t a.r ∈ Set.Icc b.lo b.hi}
  | .cut s .. => s


lemma sector_guard (b : Scale) (e : Step a c) : IsSector a.I (guard b e) := by
  cases e with
  | leaf | switch => exact .univ
  | drop _ add => exact .Icc add.mem a.mem ..
  | cut _ hs => exact hs

@[simp] def Plain : Step a c → Prop
  | .cut .. => False
  | _ => True

@[simp] def switches : Step a c → ℕ
  | .switch .. => 1
  | _ => 0

lemma retained_root (e : Step a c) : a.r ∈ c.I := by
  cases e with
  | leaf _ _ h | drop _ _ h => rw [h]; exact Room.mem _
  | switch add => exact add.subset a.mem
  | cut => exact Room.mem _

/-- Compatible times in one step, including horizon, removal support
and any cut. They literally agree on retained vertices, not just up to shift. -/
structure Fits (b : Scale) (e : Step a c) (t u : Times) : Prop where
  src : t ∈ a.region b
  dst : u ∈ c.region b
  agree : ∀ i ∈ a.I, i ∈ c.I → t i = u i
  allow : t ∈ guard b e

lemma Fits.root_eq {e : Step a c} (h : e.Fits b t u) : t a.r = u a.r :=
  h.agree a.r a.mem e.retained_root

lemma Fits.le {e : Step a c} (h : e.Fits b t u) : u c.r ≤ t a.r := by
  rw [h.root_eq]
  exact (h.dst.1.2 _ e.retained_root).le

end Step

/-- Compatible times along the path, given initial and final times. -/
inductive Fits (b : Scale) : {c : Room} → Path a c → Times → Times → Prop
  | nil {t : Times} (h : t ∈ a.region b) : Fits b .nil t t
  | snoc {c d : Room} {p : Path a c} {e : Step c d} {t u v : Times}
      (hp : Fits b p t u) (he : e.Fits b u v) :
      Fits b (p.snoc e) t v

@[simp] lemma fits_nil :
    Fits b (Word.nil : Path a a) t u ↔ t = u ∧ t ∈ a.region b := by
  constructor
  · rintro ⟨h⟩; exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact .nil h

lemma fits_snoc (p : Path a c) (e : Step c d) :
    Fits b (p.snoc e) t u ↔ ∃ v, Fits b p t v ∧ e.Fits b v u := by
  constructor
  · intro h; cases h with
    | snoc hp he => exact ⟨_, hp, he⟩
  · rintro ⟨v, hp, he⟩
    exact .snoc hp he


@[simp] lemma fits_single (e : Step a c) :
    Fits b (.single e) t u ↔ e.Fits b t u := by
  simp only [Word.single, fits_snoc, fits_nil]
  exact ⟨by rintro ⟨_, ⟨rfl, _⟩, h⟩; exact h, fun h => ⟨_, ⟨rfl, h.src⟩, h⟩⟩

namespace Fits

variable {p : Path a c}

lemma src (h : Fits b p t u) : t ∈ a.region b := by
  induction h with
  | nil h => exact h
  | snoc _ _ ih => exact ih

lemma dst (h : Fits b p t u) : u ∈ c.region b := by
  cases h with
  | nil h => exact h
  | snoc _ he => exact he.dst

lemma le (h : Fits b p t u) : u c.r ≤ t a.r := by
  induction h with
  | nil => exact le_rfl
  | snoc _ he ih => exact he.le.trans ih

lemma comp {q : Path c d} {v} (hp : Fits b p t u) (hq : Fits b q u v) :
    Fits b (p.comp q) t v := by
  induction hq with
  | nil => exact hp
  | snoc _ he ih => exact .snoc (ih hp) he

lemma persist (h : Fits b p t u) (i : ℕ) (hi : p.On fun x => i ∈ x.I) :
    t i = u i := by
  induction h with
  | nil => rfl
  | snoc _ he ih => exact (ih hi.1).trans (he.agree _ hi.1.dst hi.2)

end Fits


lemma fits_comp (p : Path a c) (q : Path c d) :
    Fits b (p.comp q) t u ↔ ∃ v, Fits b p t v ∧ Fits b q v u := by
  refine ⟨?_, fun ⟨_, hp, hq⟩ => hp.comp hq⟩
  induction q generalizing u with
  | nil =>
    intro h
    exact ⟨_, h, .nil h.dst⟩
  | snoc q e ih =>
    rw [Word.comp, fits_snoc]
    rintro ⟨x, h, he⟩
    obtain ⟨v, hp, hq⟩ := ih h
    exact ⟨v, hp, hq.snoc he⟩

/-- A compositional delay upper bound. A segment with a mandatory vertex gives
bound the horizon; a fixed-root segment gives zero. Consequently upper bounds
also hold for subpaths, even if they are timed separately. -/
inductive Budget (b : Scale) : {a c : Room} → Path a c → ℝ → Prop
  | persist {a c : Room} {p : Path a c} (i : ℕ) (hi : p.On fun x => i ∈ x.I) :
      Budget b p b.horizon
  | constant {a c : Room} {p : Path a c} (i : ℕ) (hi : p.On fun x => x.r = i) : Budget b p 0
  | comp {a c d : Room} {p : Path a c} {q : Path c d} {h k : ℝ} :
      Budget b p h → Budget b q k → Budget b (p.comp q) (h + k)
  | mono {a c : Room} {p : Path a c} {h k : ℝ} : Budget b p h → h ≤ k → Budget b p k

namespace Budget
variable {p : Path a c} {h : ℝ}

lemma nil : Budget b (.nil (a := a)) 0 := .constant _ rfl

lemma single (e : Step a c) : Budget b (.single e) b.horizon :=
  .persist a.r ⟨a.mem, e.retained_root⟩

lemma nonneg (hb : Budget b p h) : 0 ≤ h := by
  induction hb with
  | persist => exact b.horizon_pos.le
  | constant => exact le_rfl
  | comp _ _ ih kh => exact add_nonneg ih kh
  | mono _ le ih => exact ih.trans le

lemma upper (hb : Budget b p h) (hf : Fits b p t u) : t a.r - u c.r ≤ h := by
  induction hb generalizing t u with
  | @persist a c _ i hi =>
    calc t a.r - u c.r ≤ t i - u c.r := sub_le_sub_right (hf.src.1.2 i hi.src).le _
      _ = u i - u c.r := by rw [hf.persist i hi]
      _ ≤ _ := hf.dst.2 i hi.dst c.r c.mem
  | constant i hi =>
    rw [hi.src, hi.dst, hf.persist i (hi.imp fun x hx => hx ▸ x.mem), sub_self]
  | comp _ _ ih kh =>
    obtain ⟨v, hp, hq⟩ := (fits_comp ..).mp hf
    simpa only [sub_add_sub_cancel] using add_le_add (ih hp) (kh hq)
  | mono _ le ih => exact (ih hf).trans le


private theorem split_aux {m : Room} (p : Path a c) (q : Path c d)
    (r : Path a m) (s : Path m d) (eq : p.comp q = r.comp s) :
    (∃ v : Path c m, r = p.comp v ∧ q = v.comp s) ∨
    (∃ v : Path m c, p = r.comp v ∧ s = v.comp q) := by
  induction q with
  | nil => exact .inr ⟨s, eq, rfl⟩
  | snoc q e ih =>
    cases s with
    | nil => exact .inl ⟨_, eq.symm, rfl⟩
    | snoc s f =>
      rw [Word.comp, Word.comp] at eq
      obtain ⟨rfl, hw, he⟩ := Word.snoc.inj eq
      cases he
      rcases ih s (eq_of_heq hw) with ⟨v, hv, rfl⟩|⟨v, hv, rfl⟩
      · exact .inl ⟨v, hv, rfl⟩
      · exact .inr ⟨v, hv, rfl⟩

lemma split {p : Path a c} {q : Path c d} (hb : Budget b (p.comp q) h) :
    Budget b p h ∧ Budget b q h := by
  generalize hw : p.comp q = w at hb
  induction hb generalizing c with
  | persist i hi =>
    rw [← hw, Word.on_comp] at hi
    exact ⟨.persist i hi.1, .persist i hi.2⟩
  | constant i hi =>
    rw [← hw, Word.on_comp] at hi
    exact ⟨.constant i hi.1, .constant i hi.2⟩
  | comp hp hq ih kh =>
    rcases split_aux _ _ _ _ hw.symm with ⟨v,rfl,e⟩|⟨v,e,rfl⟩
    · exact ⟨hp.comp (kh e.symm).1, (kh e.symm).2.mono (le_add_of_nonneg_left hp.nonneg)⟩
    · exact ⟨(ih e.symm).1.mono (le_add_of_nonneg_right hq.nonneg), (ih e.symm).2.comp hq⟩
  | mono _ le ih => exact ⟨(ih hw).1.mono le, (ih hw).2.mono le⟩

end Budget

/-- Delay bounds, lower by geometry of an entire feasible path, upper
via a budget (so applies also to subpaths). -/
structure Delays (b : Scale) (p : Path a c) (lo hi : ℝ) : Prop where
  lower {t u : Times} : Fits b p t u → lo ≤ t a.r - u c.r
  budget : Budget b p hi

namespace Delays

variable {p : Path a c} {q : Path c d} {lo hi lo' hi' : ℝ}

lemma upper (h : Delays b p lo hi) (hf : Fits b p t u) : t a.r - u c.r ≤ hi :=
  h.budget.upper hf

lemma mono (h : Delays b p lo hi) (l : lo' ≤ lo) (u : hi ≤ hi') :
    Delays b p lo' hi' :=
  ⟨fun hf => l.trans (h.lower hf), h.budget.mono u⟩

lemma nonneg (h : Budget b p hi) : Delays b p 0 hi :=
  ⟨fun hf => sub_nonneg.mpr hf.le, h⟩

lemma comp (hp : Delays b p lo hi) (hq : Delays b q lo' hi') :
    Delays b (p.comp q) (lo + lo') (hi + hi') := by
  refine ⟨fun hf => ?_, hp.budget.comp hq.budget⟩
  obtain ⟨_, hp', hq'⟩ := (fits_comp ..).mp hf
  simpa only [sub_add_sub_cancel] using add_le_add (hp.lower hp') (hq.lower hq')

end Delays


variable {C : Type*} [Category* C] [Preadditive C]

namespace Ops
variable (R : Ops C)

@[simp] def atom : Step a c → (R.X a.I ⟶ R.X c.I)
  | .leaf _ e _ | .switch e => R.ins e
  | .drop _ e _ => R.rm e
  | .cut s _ => R.cut _ s

@[reassoc] lemma root_idem (I : Face) (r : ℕ) :
    R.root I r ≫ R.root I r = R.root I r :=
  (R.proj I).idem (sector_chamber ..)

/-- The path valuation in a relay. Each intermediate operation is a
chamber component, with the chamber idempotent for the empty word. -/
@[instance_reducible] def val : Word.Val Step C where
  X a := R.X a.I
  unit a := R.root a.I a.r
  step {a c} e := R.root a.I a.r ≫ R.atom e ≫ R.root c.I c.r
  idem _ := R.root_idem ..
  unit_step _ := by rw [R.root_idem_assoc]
  step_unit _ := by simp only [Category.assoc, R.root_idem]

lemma step_eq (e : Step a c) :
    R.val.step e = R.root a.I a.r ≫ R.atom e ≫ R.root c.I c.r := rfl

end Ops


namespace Packet.Map

variable {R R' : Packet C} (f : R.Map R')

@[reassoc] lemma root_f (I : Face) (r : ℕ) :
    R.root I r ≫ f.f I = f.f I ≫ R'.root I r :=
  f.cut_f (sector_chamber ..)

@[reassoc] lemma atom_f (e : Step a c) :
    R.atom e ≫ f.f c.I = f.f a.I ≫ R'.atom e := by
  cases e with
  | leaf | switch => exact f.ins_f _
  | drop => exact f.rm_f _
  | cut _ hs => exact f.cut_f hs

@[reassoc] lemma step_f (e : Step a c) :
    R.val.step e ≫ f.f c.I = f.f a.I ≫ R'.val.step e := by
  rw [Ops.step_eq, Ops.step_eq, Category.assoc, Category.assoc,
    f.root_f, f.atom_f_assoc, f.root_f_assoc]

@[reassoc] lemma path_f (p : Path a c) :
    p.eval R.val ≫ f.f c.I = f.f a.I ≫ p.eval R'.val := by
  induction p with
  | nil => exact f.root_f ..
  | snoc p e ih =>
    rw [Word.eval, Word.eval, Category.assoc, f.step_f, ← Category.assoc, ih, Category.assoc]

@[reassoc] lemma expr_f (p : Expr Step a c) :
    p.eval R.val ≫ f.f c.I = f.f a.I ≫ p.eval R'.val := by
  refine (Expr.collect_post p (Word.eval R.val) (f.f c.I)).trans ?_
  refine Eq.trans ?_ (Expr.collect_pre p (Word.eval R'.val) (f.f a.I)).symm
  exact Expr.collect_congr _ _ _ fun w _ => f.path_f w.2

end Packet.Map
end BSD.P4.Relay

end OAI.NumberTheory.BirchSwinnertonDyer
