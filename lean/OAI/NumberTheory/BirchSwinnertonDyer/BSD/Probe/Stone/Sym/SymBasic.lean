module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Sym
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Basic

/-! Calculus of Stone symmetries. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Probe.Stone.Sym
open Privacy

variable {P : Probe} {B : P.Stone} (s t : B.Sym) {U V : P.C}
variable {A D M : Type*}

theorem act_apply (x : B.L U A) (u) : s.act x u = x ((s.homeo U).symm u) := rfl

@[simp]
theorem act_apply_homeo (x : B.L U A) (u) : s.act x (s.homeo U u) = x u := by
  simp [act_apply]

@[simp] theorem act_symm_apply (x : B.L _ A) (u) :
    s.act.symm x u = x (s.homeo U u) := rfl

@[simp] theorem one_act (x : B.L U A) : (1 : B.Sym).act x = x := rfl
theorem mul_act (x : B.L U A) : (s * t).act x = s.act (t.act x) := rfl

@[simp] theorem act_pull (a : V ⟶ U) (x : B.L U A) :
    s.act (B.pull a x) = B.pull (s.relabel.map a) (s.act x) := by
  ext u
  obtain ⟨u,rfl⟩ := (s.homeo V).surjective u
  simp [← natural]

@[simp]
theorem act_map (f : A → D) (x : B.L U A) :
    s.act (x.map f) = (s.act x).map f := rfl

theorem act_congr {s t : B.Sym} (h : s = t) (x : B.L U A) :
    s.act x = B.pull (eqToHom (by rw [h])) (t.act x) := by
  subst h; simp

theorem forall_label {p : ∀ U, B.L U A → Prop}
    (h : ∀ U (x : B.L U A), p _ (s.act x)) : ∀ U x, p U x := by
  intro U
  obtain ⟨U,rfl⟩ := s.relabel.obj.surjective U
  intro x
  obtain ⟨x,rfl⟩ := s.act.surjective x
  exact h U x

@[simp] theorem act_zero [Zero M] : s.act (0 : B.L U M) = 0 := rfl
@[simp] theorem act_add [Add M] (x y : B.L U M) :
    s.act (x + y) = s.act x + s.act y := rfl
@[simp] theorem act_neg [Neg M] (x : B.L U M) : s.act (-x) = -s.act x := rfl
@[simp] theorem act_sub [Sub M] (x y : B.L U M) :
    s.act (x - y) = s.act x - s.act y := rfl

theorem maps_one (p : B.Privacy) : (1 : B.Sym).Maps p p := fun _ _ => .rfl

theorem maps_top : s.Maps ⊤ ⊤ := fun _ _ => by simp

variable {s t} {p q p' q' r : B.Privacy}

namespace Maps

theorem bit (h : s.Maps p q) (x : B.L U Bool) :
    q.bit (s.act x) ↔ p.bit x := by
  rw [bit_iff, bit_iff]; exact h x

theorem read (h : s.Maps p q) (x : B.L U A) :
    q.read (s.act x) ↔ p.read x := by
  simp only [read_iff_bits, ← act_map, h.bit]

theorem agree (h : s.Maps p q) (u v : B.X U) :
    q.agree (s.homeo U u) (s.homeo U v) ↔ p.agree u v := by
  rw [Privacy.agree, Privacy.agree, ← s.act.forall_congr_right]
  simp only [h.bit, act_apply_homeo]

theorem mul (h : s.Maps q r) (k : t.Maps p q) : (s*t).Maps p r :=
  fun _ _ => (h _).trans (k _)

theorem of_mul (h : s.Maps q r) (k : (s*t).Maps p r) : t.Maps p q :=
  fun _ _ => (h _).symm.trans (k _)

theorem of_mul' (h : t.Maps p q) (k : (s*t).Maps p r) : s.Maps q r :=
  t.forall_label fun _ _ => (k _).trans (h _).symm

theorem of_mul_eq_one (h : s.Maps p q) (hst : s*t = 1) : t.Maps q p :=
  h.of_mul (hst.symm ▸ maps_one q)

theorem inf (h : s.Maps p q) (k : s.Maps p' q') :
    s.Maps (p ⊓ p') (q ⊓ q') :=
  fun _ _ => by rw [read_inf, read_inf, h.read, k.read]

theorem iInf {ι : Sort*} {p q : ι → B.Privacy} (h : ∀ i, s.Maps (p i) (q i)) :
    s.Maps (⨅ i, p i) (⨅ i, q i) :=
  fun _ _ => by rw [read_iInf, read_iInf]; exact forall_congr' fun i => h i _

theorem le_iff (h : s.Maps p q) (k : s.Maps p' q') :
    q ≤ q' ↔ p ≤ p' := by
  constructor
  · intro hq U x
    rw [← h.bit, ← k.bit]
    exact fun h => hq h
  · intro hp
    refine s.forall_label (p := fun _ x => q.bit x → q'.bit x) ?_
    intro U x
    rw [h.bit, k.bit]
    exact fun h => hp h

theorem eq_iff (h : s.Maps p q) (k : s.Maps p' q') :
    q = q' ↔ p = p' := by
  rw [le_antisymm_iff, h.le_iff k, k.le_iff h, ← le_antisymm_iff]

theorem unique (h : s.Maps p q) (k : s.Maps p q') : q = q' :=
  (h.eq_iff k).mpr rfl

end Maps

end BSD.Probe.Stone.Sym

end OAI.NumberTheory.BirchSwinnertonDyer
