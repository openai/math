module

import OAI.NumberTheory.Langlands.AF.Carries.CarriesDesc

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleShift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.Reshape.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.CenterBasis

/-! # Central structures under arithmetic extension and scaling -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S : Arith}

namespace TMap.Reshape

variable {m : TMap R S} {r : ℝ → ℝ → Prop} {v : Place R} {w : Place S}
  (h : m.Reshape r v w) (k : ∀ t', ∃ t, r t t')
  {X Y : R.C} {X' Y' : S.C} {t t' d d' e e' : ℝ}

def lineFixAct (p : v.LineFix X) (i : IsoA (m.c X) X') (t' : ℝ) :
    IsoA (w.shift t' X') X' :=
  (h.shiftCmp (k t').choose_spec i).symm.trans ((m.c.iso (p.act _)).trans i)

theorem carries_lineFixAct (a : r t t') (p : v.LineFix X) (i : IsoA (m.c X) X') :
    m.c.Carries (h.shiftCmp a i) i (p.act t).hom (h.lineFixAct k p i t').hom := by
  have : t = (k t').choose :=
    le_antisymm ((h.le a (k t').choose_spec).mpr le_rfl) ((h.le (k t').choose_spec a).mpr le_rfl)
  subst t
  simp [lineFixAct, AF.Carries]

def lineFix (p : v.LineFix X) (i : IsoA (m.c X) X') : w.LineFix X' where
  act := h.lineFixAct k p i
  zero := IsoA.ext ((h.carries_lineFixAct k h.zero p i).of_eq
    (h.carries_shiftUnit i) (congrArg IsoA.hom p.zero))
  mul {a b c} e := by
    subst c
    obtain ⟨x,hx⟩ := k a
    obtain ⟨y,hy⟩ := k b
    exact ((h.carries_shiftMul hx hy (h.add hx hy) rfl rfl i).seq
      (h.carries_lineFixAct k (h.add hx hy) p i)).of_eq
      ((h.carries_shift hy (h.carries_lineFixAct k hx p i)).seq (h.carries_lineFixAct k hy p i))
      (p.mul rfl)

theorem intertwines {p : v.LineFix X} {q : v.LineFix Y}
    {i : IsoA (m.c X) X'} {j : IsoA (m.c Y) Y'}
    {f : Mor X Y} {g : Mor X' Y'} (hf : m.c.Carries i j f g) (e : p.Intertwines q f) :
    (h.lineFix k p i).Intertwines (h.lineFix k q j) g := by
  intro t'
  obtain ⟨t,a⟩ := k t'
  exact ((h.carries_lineFixAct k a p i).seq hf).of_eq
    ((h.carries_shift a hf).seq (h.carries_lineFixAct k a q j)) (e t)

theorem carries_tailCut (hd : r (-d) (-d')) (i : IsoA (m.c X) X') :
    m.c.Carries i (h.reduceCmp hd h.zero i) (v.cutTail d X) (w.cutTail d' X') :=
  (h.carries_shiftUnit i).inv.seq (h.carries_proj hd h.zero i)

theorem carries_tailDrop (hd : r (-d) (-d')) (he : r (-e) (-e'))
    (e₁ : d ≤ e) (e₂ : d' ≤ e') (i : IsoA (m.c X) X') :
    m.c.Carries (h.reduceCmp he h.zero i) (h.reduceCmp hd h.zero i)
      (v.tailDrop e₁ X) (w.tailDrop e₂ X') :=
  (h.carries_tailCut he i).desc (h.carries_tailCut hd i)
    (m.exactC.map_epic (v.cutTail_epic _ _)) (v.cut_tailDrop ..) (w.cut_tailDrop ..)

include k in
theorem center_match (d' : ℝ) : r (-(-(k (-d')).choose)) (-d') := by
  rw [neg_neg]; exact (k (-d')).choose_spec

def centerBasis (p : v.CenterBasis) : w.CenterBasis where
  fix d' := h.lineFix k (p.fix _) (h.reduceCmp (center_match k d') h.zero m.tc.unit.symm)
  drop {d' e'} hh :=
    let s := neg_le_neg hh
    let l := neg_le_neg_iff.mp ((h.le (center_match k e') (center_match k d')).mpr s)
    h.intertwines k (h.carries_tailDrop (center_match k d') (center_match k e')
      l hh m.tc.unit.symm) (p.drop l)

@[instance_reducible] def central [v.Central] : w.Central :=
  (h.centerBasis k v.centerBasis).central

end TMap.Reshape

@[instance_reducible] def Map.central (m : Map R S) {v : R.Place} {w : S.Place}
    (h : m.place v = w) [v.Central] : w.Central :=
  (m.reshape h).central (fun _ => ⟨_,rfl⟩)

@[instance_reducible] def Place.Scales.central {v : R.Place} [v.Central]
    {c d : {x : ℝ // 0 < x}} {w : (R.scale c).Place} (h : v.Scales w d) : w.Central :=
  h.reshape.central (fun _ => ⟨_,mul_div_cancel₀ _ d.property.ne'⟩)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
