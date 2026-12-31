module

public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Range
import Mathlib.Tactic.Abel

/-! Butterfly interchange: the connecting relation of a commutative square of cochain complexes. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

open DC Function

variable {R : Type} [Ring R]

/-- A commutative square of complexes. -/
structure Cross (X A B Z : DC R) where
  l : X ⟶d A
  r : X ⟶d B
  u : A ⟶d Z
  v : B ⟶d Z
  comm x : u.f (l.f x) = v.f (r.f x)

namespace Cross

variable {X A B Z : DC R} (S : Cross X A B Z)

structure Pullback : Prop where
  ker x : S.l.f x = 0 → S.r.f x = 0 → x = 0
  solve a b : S.u.f a = S.v.f b → ∃ x, S.l.f x = a ∧ S.r.f x = b

structure Exact : Prop extends S.Pullback where
  span z : ∃ a b, z = S.u.f a + S.v.f b

/-- A relation from H¹ at the first corner to degree zero cycles at the last.
No exactness hypotheses needed; use for naturality. -/
structure Butterfly (h : X.H 1) (z : Z) : Prop where
  hp : Z.p 0 z = z
  witness : ∃ a b x, X.d x = 0 ∧ X.cls 1 x = h ∧
    A.d a = S.l.f x ∧ B.d b = - S.r.f x ∧
    z = S.u.f a + S.v.f b

def Floats (z : Z) : Prop :=
  ∃ a ∈ A.cycles 0, ∃ b ∈ B.cycles 0, z = S.u.f a + S.v.f b

theorem zero : S.Butterfly 0 0 := ⟨by simp, 0, 0, 0, by simp⟩

variable {S} {h h' : X.H 1} {z z' : Z}

theorem Butterfly.d (k : S.Butterfly h z) : Z.d z = 0 := by
  obtain ⟨a, b, x, _, _, e, f, rfl⟩ := k.witness
  rw [map_add, Hom.d_f, Hom.d_f, e, f, map_neg, S.comm, add_neg_cancel]

theorem Butterfly.cycle (k : S.Butterfly h z) : z ∈ Z.cycles 0 := ⟨k.hp, k.d⟩

theorem Butterfly.add (k : S.Butterfly h z) (k' : S.Butterfly h' z') :
    S.Butterfly (h+h') (z+z') := by
  refine ⟨by rw [map_add, k.hp, k'.hp], ?_⟩
  obtain ⟨a, b, x, g, rfl, e, f, rfl⟩ := k.witness
  obtain ⟨c, d, y, j, rfl, e', f', rfl⟩ := k'.witness
  refine ⟨a+c, b+d, x+y, by rw [map_add, g, j, zero_add], X.cls_add _ g j, ?_, ?_, ?_⟩
  · rw [map_add, map_add, e, e']
  · rw [map_add, map_add, f, f']; abel
  · rw [map_add, map_add]; abel

theorem Butterfly.smul (k : S.Butterfly h z) (c : R) :
    S.Butterfly (c • h) (c • z) := by
  refine ⟨by rw [map_smul, k.hp], ?_⟩
  obtain ⟨a, b, x, g, rfl, e, f, rfl⟩ := k.witness
  refine ⟨c•a, c•b, c•x, by rw [map_smul, g, smul_zero], X.cls_smul _ _ g, ?_, ?_, ?_⟩
  · rw [map_smul, map_smul, e]
  · rw [map_smul, map_smul, f, smul_neg]
  · rw [map_smul, map_smul, smul_add]

theorem Butterfly.sub (k : S.Butterfly h z) (k' : S.Butterfly h' z') :
    S.Butterfly (h-h') (z-z') := by
  simpa only [neg_one_smul, sub_eq_add_neg] using k.add (k'.smul (-1))

theorem sum {ι} (s : Finset ι) {h : ι → X.H 1} {z : ι → Z}
    (k : ∀ i ∈ s, S.Butterfly (h i) (z i)) :
    S.Butterfly (∑ i ∈ s, h i) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using S.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (k i (by simp)).add (ih fun j hj => k j (Finset.mem_insert_of_mem hj))

theorem Butterfly.map (k : S.Butterfly h z)
    {X' A' B' Z' : DC R} (T : Cross X' A' B' Z')
    (i : X ⟶d X') (j : A ⟶d A') (l : B ⟶d B') (m : Z ⟶d Z')
    (hl : ∀ x, j.f (S.l.f x) = T.l.f (i.f x))
    (hr : ∀ x, l.f (S.r.f x) = T.r.f (i.f x))
    (hu : ∀ a, m.f (S.u.f a) = T.u.f (j.f a))
    (hv : ∀ b, m.f (S.v.f b) = T.v.f (l.f b)) :
    T.Butterfly (i.H 1 h) (m.f z) := by
  obtain ⟨a, b, x, g, rfl, e, f, rfl⟩ := k.witness
  refine ⟨m.homog k.hp, j.f a, l.f b, i.f x, i.cycle g, (i.H_cls 1 g).symm, ?_, ?_, ?_⟩
  · rw [j.d_f, e, hl]
  · rw [l.d_f, f, map_neg, hr]
  · rw [map_add, hu, hv]

theorem zero_iff_floats : S.Butterfly 0 z ↔ S.Floats z := by
  constructor
  · rintro ⟨hp, a, b, x, g, h, e, f, k⟩
    obtain ⟨y, dy⟩ := (X.cls_eq_zero_p 1 g).mp h
    let t := X.p 0 y
    have pt : X.p 0 t = t := X.pp_self 0 y
    have dt : X.d t = X.p 1 x := by rw [X.dp, dy]; exact X.pp_self 1 x
    refine ⟨A.p 0 a - S.l.f t, mem_cycles.mpr ⟨?_, ?_⟩, B.p 0 b + S.r.f t, mem_cycles.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [map_sub, A.pp_self, S.l.homog pt]
    · rw [map_sub, A.dp, e, S.l.p_f, S.l.d_f, dt]
      exact sub_self _
    · rw [map_add, B.pp_self, S.r.homog pt]
    · rw [map_add, B.dp, f, map_neg, S.r.p_f, S.r.d_f, dt]
      exact neg_add_cancel _
    · rw [map_sub, map_add, ← S.u.p_f, ← S.v.p_f, S.comm]
      rw [← hp, k, map_add]
      abel
  · rintro ⟨a, ⟨ap, ad⟩, b, ⟨bp, bd⟩, rfl⟩
    exact ⟨by rw [map_add, S.u.homog ap, S.v.homog bp], a, b, 0,
      by simp [show A.d a = 0 from ad, show B.d b = 0 from bd]⟩

theorem Pullback.detect (p : S.Pullback) (k : S.Butterfly h 0) : h = 0 := by
  obtain ⟨a, b, x, _, rfl, ha, hb, e⟩ := k.witness
  obtain ⟨y, i, j⟩ := p.solve a (-b)
    (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left e.symm)
  have : x - X.d y = 0 := p.ker _
    (by rw [map_sub, ← S.l.d_f, i, ha, sub_self])
    (by rw [map_sub, ← S.r.d_f, j, map_neg, hb, neg_neg, sub_self])
  rw [sub_eq_zero.mp this, X.cls_d]

theorem Pullback.unique (p : S.Pullback) (k : S.Butterfly h z) (k' : S.Butterfly h' z) :
    h = h' :=
  sub_eq_zero.mp (p.detect (sub_self z ▸ k.sub k'))

theorem Pullback.deflection (p : S.Pullback) (k : S.Butterfly h z) :
    h = 0 ↔ S.Floats z :=
  ⟨fun e => zero_iff_floats.mp (e ▸ k), fun hz => p.unique k (zero_iff_floats.mpr hz)⟩

theorem Exact.charge (p : S.Exact) (z : Z) (hz : z ∈ Z.cycles 0) :
    ∃ h, S.Butterfly h z := by
  obtain ⟨a, b, rfl⟩ := p.span z
  have dz := (mem_cycles.mp hz).right
  rw [map_add, S.u.d_f, S.v.d_f] at dz
  obtain ⟨x, hx, kx⟩ := p.solve (A.d a) (-B.d b)
    (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left dz)
  have : X.d x = 0 := p.ker _
    (by rw [← S.l.d_f, hx, A.dd])
    (by rw [← S.r.d_f, kx, map_neg, B.dd, neg_zero])
  exact ⟨_, hz.1, a, b, x, this, rfl, hx.symm, by rw [kx, neg_neg], rfl⟩

theorem paid (S : Cross X A B Z) (ha : A.Van 1) (hb : B.Van 1)
    (h : X.H 1) : ∃ z, S.Butterfly h z := by
  obtain ⟨x, hp, hd, rfl⟩ := X.exists_cls h
  obtain ⟨a, ap, ad⟩ := A.exists_primitive 0 (j := 1) rfl
    (S.l.homog hp) (S.l.cycle hd) (ha.elim ..)
  obtain ⟨b, bp, bd⟩ := B.exists_primitive 0 (j := 1) rfl
    (S.r.homog hp) (S.r.cycle hd) (hb.elim ..)
  refine ⟨_, ?_, a, -b, x, hd, rfl, ad, by rw [map_neg, bd], rfl⟩
  rw [map_neg, map_add, map_neg, S.u.homog ap, S.v.homog bp]

end Cross
end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing
