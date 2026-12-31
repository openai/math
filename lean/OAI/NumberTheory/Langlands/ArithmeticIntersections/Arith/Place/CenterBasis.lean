module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Central
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TailUnit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LineCoherence
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Transition
public import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-! # Centralizing via unit windows

An equivalent test for existence of a central structure only uses the
tower of windows of the tensor unit. Useful for transporting to extensions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open CategoryTheory.Langlands

open scoped Ac

variable {R : Arith} (v : Place R)

/-- An action of the lines on an object. -/
structure LineFix (X : R.C) where
  act (t : ℝ) : IsoA (v.shift t X) X
  zero : act 0 = v.shiftUnit X
  mul {a b c : ℝ} (h : a+b=c) :
    (v.shiftMul h X).hom ≫ₐ (act c).hom =
      (v.shift b).map (act a).hom ≫ₐ (act b).hom

variable {v} {X Y Z : R.C}

namespace LineFix

def Intertwines (p : v.LineFix X) (q : v.LineFix Y) (f : Mor X Y) : Prop :=
  ∀ t, (p.act t).hom ≫ₐ f = (v.shift t).map f ≫ₐ (q.act t).hom

theorem Intertwines.ident (p : v.LineFix X) : p.Intertwines p (aid _) := by
  intro t
  simp

variable {p : v.LineFix X} {q : v.LineFix Y} {r : v.LineFix Z}
  {f : Mor X Y} {g : Mor Y Z}

theorem Intertwines.seq (hf : p.Intertwines q f) (hg : q.Intertwines r g) :
    p.Intertwines r (f ≫ₐ g) := by
  intro t
  rw [← Mor.seq_assoc, hf t, Mor.seq_assoc, hg t, AF.map_seq, Mor.seq_assoc]

theorem Intertwines.cancel (hg : q.Intertwines r g) (hm : g.Monic)
    (h : p.Intertwines r (f ≫ₐ g)) : p.Intertwines q f := by
  intro t
  apply hm.cancel.mp
  rw [Mor.seq_assoc,h t, AF.map_seq,Mor.seq_assoc,Mor.seq_assoc,hg t]

theorem ext {p q : v.LineFix X} (h : ∀ t, (p.act t).hom = (q.act t).hom) : p = q := by
  cases p; cases q
  congr
  exact funext fun t => IsoA.ext (h t)

theorem Intertwines.eq {p q : v.LineFix X} (h : p.Intertwines q (aid X)) : p = q :=
  ext fun t => by simpa using h t

def pull (q : v.LineFix Y) (i : IsoA X Y) : v.LineFix X where
  act t := ((v.shift t).iso i).trans ((q.act t).trans i.symm)
  zero := IsoA.ext (by
    change (v.shift 0).map i.hom ≫ₐ (q.act 0).hom ≫ₐ i.inv = _
    rw [q.zero, ← Mor.seq_assoc,v.shiftUnit_nat]
    simp)
  mul {a b c} h := by
    change _ ≫ₐ (v.shift c).map i.hom ≫ₐ (q.act c).hom ≫ₐ i.inv =
      (v.shift b).map ((v.shift a).map i.hom ≫ₐ (q.act a).hom ≫ₐ i.inv) ≫ₐ
      (v.shift b).map i.hom ≫ₐ (q.act b).hom ≫ₐ i.inv
    rw [← Mor.seq_assoc, ← v.shiftMul_nat,Mor.seq_assoc, ← Mor.seq_assoc (v.shiftMul h Y).hom,
      q.mul, ← Mor.seq_assoc _ ((v.shift b).map i.hom), ← AF.map_seq]
    simp [AF.map_seq]

theorem pull_intertwines (q : v.LineFix Y) (i : IsoA X Y) :
    (q.pull i).Intertwines q i.hom := by
  intro t
  change ((v.shift t).map i.hom ≫ₐ (q.act t).hom ≫ₐ i.inv) ≫ₐ i.hom = _
  simp

def tensor (X : R.C) (q : v.LineFix Y) : v.LineFix (X ⊗ₒ Y) where
  act t := (tAssoc X Y (v.line t)).trans ((IsoA.refl X).tensor (q.act t))
  zero := IsoA.ext (by rw [v.shiftUnit_tensor, q.zero]; rfl)
  mul {a b c} h := by
    change _ ≫ₐ (tAssoc X Y (v.line c)).hom ≫ₐ X ◁ₐ (q.act c).hom =
      (v.shift b).map ((tAssoc X Y (v.line a)).hom ≫ₐ X ◁ₐ (q.act a).hom) ≫ₐ
        (tAssoc X Y (v.line b)).hom ≫ₐ X ◁ₐ (q.act b).hom
    rw [← Mor.seq_assoc, v.shiftMul_tensor, AF.map_seq]
    simp only [Mor.seq_assoc]
    rw [← wl_seq, q.mul,wl_seq,
      ← Mor.seq_assoc ((v.shift b).map (X ◁ₐ (q.act a).hom))]
    erw [tAssoc_nat₂, Mor.seq_assoc]
    rfl

theorem tensor_act_hom (X : R.C) (q : v.LineFix Y) (t : ℝ) :
    ((q.tensor X).act t).hom = (tAssoc X Y (v.line t)).hom ≫ₐ X ◁ₐ (q.act t).hom := rfl

theorem Intertwines.tensor (hg : q.Intertwines r g) {X X' : R.C} (f : Mor X X') :
    (q.tensor X).Intertwines (r.tensor X') (f ⊗ₐ g) := by
  intro t
  rw [tensor_act_hom,tensor_act_hom,Mor.seq_assoc,tMap_seq_tMap,hg t,
    v.shift_map,v.shift_map,← Mor.seq_assoc ((f ⊗ₐ g) ▷ₐ _), tAssoc_nat,Mor.seq_assoc,tMap_seq_tMap]
  simp

theorem assoc (X Y : R.C) (r : v.LineFix Z) :
    (r.tensor (X ⊗ₒ Y)).Intertwines ((r.tensor Y).tensor X) (tAssoc X Y Z).hom := by
  intro t
  rw [tensor_act_hom,tensor_act_hom,tensor_act_hom,v.shift_map,wl_seq]
  erw [Mor.seq_assoc,tAssoc_nat₃,
    ← Mor.seq_assoc (tAssoc (X ⊗ₒ Y) Z _).hom, ← tPentagon]
  simp only [Mor.seq_assoc]

end LineFix

variable (v)

/-- A coherent trivialization on the unit tower. -/
structure CenterBasis where
  fix (d : ℝ) : v.LineFix (v.tail d (tUnit R.C))
  drop {d e : ℝ} (h : d ≤ e) : (fix e).Intertwines (fix d) (v.tailDrop h _)

def centerFix [v.Central] (hx : v.IsLocal X) : v.LineFix X where
  act t := v.triv t hx
  zero := v.triv_zero hx
  mul h := v.triv_mul h hx

def centerBasis [v.Central] : v.CenterBasis where
  fix d := v.centerFix (v.killed_tail_max d _).isLocal
  drop _ t := (v.triv_nat t _ _ _).symm

theorem tailUnit_assoc (d : ℝ) (X Y : R.C) :
    v.tailUnit d (X ⊗ₒ Y) ≫ₐ (tAssoc X Y _).hom = X ◁ₐ v.tailUnit d Y := by
  rw [tailUnit, tailUnit, wl_seq]
  apply (tRUnit (X ⊗ₒ Y)).hom_isIso.cancel_left.mp
  rw [Mor.seq_assoc, IsoA.hom_inv_seq, tAssoc_nat₃, ← tAssoc_tRUnit X Y, Mor.seq_assoc,
    ← Mor.seq_assoc (X ◁ₐ _), ← wl_seq, IsoA.hom_inv,tMap_aid,Mor.aid_seq]

namespace CenterBasis

open LineFix

variable {v} (s : v.CenterBasis) {d e : ℝ}

theorem exists_extend (hx : v.IsLocal X) :
    ∃ p : v.LineFix X, ∀ d, p.Intertwines ((s.fix d).tensor X) (v.tailUnit d X) := by
  obtain ⟨d,hx⟩ := hx
  have iso (e : ℝ) (h : d ≤ e) :=
    (v.isTail_unit e X).isIso (hx.mono (h.trans (le_max_left _ 0)))
  let p := ((s.fix d).tensor X).pull (iso d le_rfl).iso
  have k : p.Intertwines ((s.fix d).tensor X) (v.tailUnit d X) :=
    pull_intertwines _ (iso d le_rfl).iso
  refine ⟨p,fun e => ?_⟩
  rcases le_total e d with h|h
  · rw [← v.tailUnit_drop h]
    exact k.seq ((s.drop h).tensor _)
  · apply ((s.drop h).tensor (aid X)).cancel _ (by rw [v.tailUnit_drop]; exact k)
    -- epi + mono composite
    intro u v' hh
    obtain ⟨x,rfl⟩ := (iso e h).epic u
    obtain ⟨y,rfl⟩ := (iso e h).epic v'
    rw [← Mor.seq_apply, ← Mor.seq_apply, v.tailUnit_drop] at hh
    rw [(iso d le_rfl).monic hh]

def extend (hx : v.IsLocal X) : v.LineFix X := (s.exists_extend hx).choose

theorem intertwines (hx : v.IsLocal X) (d : ℝ) :
    (s.extend hx).Intertwines ((s.fix d).tensor X) (v.tailUnit d X) :=
  (s.exists_extend hx).choose_spec d

theorem natural (hx : v.IsLocal X) (hy : v.IsLocal Y) (f : Mor X Y) :
    (s.extend hx).Intertwines (s.extend hy) f := by
  obtain ⟨d,k⟩ := hy
  apply (s.intertwines ⟨_,k⟩ d).cancel ((v.isTail_unit d Y).isIso
    (k.mono (le_max_left ..))).monic
  rw [v.tailUnit_nat]
  exact (s.intertwines hx d).seq ((Intertwines.ident _).tensor f)

theorem tensor (X : R.C) (hy : v.IsLocal Y) :
    s.extend (hy.tensor_left X) = (s.extend hy).tensor X := by
  obtain ⟨d,k⟩ := hy.tensor_left X
  have l := (s.intertwines (hy.tensor_left X) d).seq (assoc X Y _)
  apply Eq.symm
  apply Intertwines.eq
  apply l.cancel
  · exact (((v.isTail_unit d _).isIso (k.mono (le_max_left ..))).monic.seq
      (tAssoc _ _ _).hom_monic)
  · rw [Mor.aid_seq,v.tailUnit_assoc]
    exact (s.intertwines hy d).tensor _

/-- Extend extendible basis data to a central structure. -/
@[instance_reducible] def central : v.Central where
  triv t _ hx := (s.extend hx).act t
  nat t _ _ hx hy f := (s.natural hx hy f t).symm
  tensor t Y _ hx _ := by rw [s.tensor Y hx]; rfl
  zero hx := (s.extend hx).zero
  mul h _ hx := (s.extend hx).mul h

end CenterBasis
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
