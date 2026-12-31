module
public import OAI.NumberTheory.Langlands.Meter.LabelFresh
public import OAI.NumberTheory.Langlands.WireSys.Estimates

/-! A family of mutually compatible labels on a wire system, and independence
relative to such a family. No independence hypothesis on the wire system itself.
Part of slot elimination. -/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.LAND

open NumberTheory.Langlands
open scoped Ac
open _root_.MeasureTheory Set

variable {C : Ac} [Tensor C] {S : WireSys C} {X Y Z : C}
  {A B D : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace D]
  {m : S.Label X A} {n : S.Label Y B} {p : S.Label Z D}

open Meter

section
/-! ## Separation and pair law tools -/

theorem sep_of_read {n' : S.Label Y D} {f} (h : m.Sep n) (r : n.Read n' f) :
    m.Sep n' := by
  unfold Meter.Sep
  rw [lcyl, ← (r.push (S.rankLCyl X)).map_eq]
  exact Meter.Commute.map_right h _ _

theorem sep_of_iso (e : IsoA Y Z) (h : m.Sep n) : m.Sep (n.iso e) := by
  rw [Meter.Sep, ← iso_lcyl, ← m.iso_cyl_refl e]
  exact Meter.Commute.push _ h

theorem sep_of_lcyl (Z : C) (h : m.Sep n) : m.Sep (n.lcyl Z) :=
  h.sep13 Z

variable [S.Complete] [StandardBorelSpace A] [StandardBorelSpace B] [StandardBorelSpace D]

theorem pair_law_swap (h : m.Sep n) :
    (n.pair m).law = (m.pair n).law.map Prod.swap := by
  have r : (m.pair n).Read (((n.pair m).iso (tBraid Y X))) Prod.swap := by
    rw [pair, pair, iso, h.symm.joint.push_prod, ← iso, iso_braid_cyl, ← iso, iso_braid_lcyl]
    exact h.joint.right.prod h.joint.left
  exact (iso_law _ _).symm.trans r.law_eq

theorem pair_law_iso (h : m.Sep n) (e : IsoA Y Z) :
    (m.pair (n.iso e)).law = (m.pair n).law := by
  symm
  rw [← iso_law _ ((IsoA.refl X).tensor e), pair, iso, h.joint.push_prod,
    ← iso, iso_cyl_refl, ← iso, iso_lcyl]

theorem pair_law_lcyl (h : m.Sep n) (hz : 0 < S.mass Z) :
    (m.pair (n.lcyl Z)).law = (m.pair n).law := by
  have hh : 0 < (S.rankCyl13 (X := X) (Z := Y) Z).scale := by simpa
  symm
  rw [← law_push _ hh, pair, h.joint.push_prod, ← cyl13,
    cyl13_cyl, ← cyl13, cyl13_lcyl]

omit [StandardBorelSpace D] in
theorem pair_law_read {n' : S.Label Y D} {f} (h : m.Sep n) (r : n.Read n' f) :
    (m.pair n').law = (m.pair n).law.map (Prod.map id f) :=
  (h.joint.left.prod (h.joint.right.trans (r.push _))).law_eq

end

/-! ## The double commutant -/

/-- A compatible generating family of labels. Members are then defined
as the double commutant. We restrict these to positive-mass wires. -/
structure Room (S : WireSys C) where
  gen {X : C} : S.Label X ℝ → Prop
  pos {X : C} {m : S.Label X ℝ} : gen m → 0 < S.mass X
  sep {X Y : C} {m : S.Label X ℝ} {n : S.Label Y ℝ} : gen m → gen n → m.Sep n

namespace Room
variable {R : Room S}

def Comm (R : Room S) (m : S.Label X A) : Prop :=
  ∀ ⦃Y : C⦄ ⦃n : S.Label Y ℝ⦄, R.gen n → n.Sep m

structure Mem (R : Room S) (m : S.Label X A) : Prop where
  pos : 0 < S.mass X
  elim : ∀ ⦃Y : C⦄ ⦃B : Type⦄ [MeasurableSpace B] ⦃n : S.Label Y B⦄, R.Comm n → n.Sep m

theorem mem {m : S.Label X ℝ} (h : R.gen m) : R.Mem m :=
  ⟨R.pos h, fun _ _ _ _ hn ↦ (hn h).symm⟩

theorem Mem.comm (h : R.Mem m) : R.Comm m :=
  fun _ _ hn ↦ h.elim fun _ _ hp ↦ R.sep hp hn

theorem Mem.sep (h : R.Mem m) (k : R.Mem n) : m.Sep n :=
  k.elim h.comm

theorem Mem.iso (h : R.Mem m) (e : IsoA X Y) : R.Mem (m.iso e) :=
  ⟨(S.mass_iso e) ▸ h.pos, fun _ _ _ _ hn ↦ sep_of_iso e (h.elim hn)⟩

theorem Mem.read (h : R.Mem m) {m' : S.Label X B} {f} (r : m.Read m' f) : R.Mem m' :=
  ⟨h.pos, fun _ _ _ _ hn ↦ sep_of_read (h.elim hn) r⟩

theorem Mem.lcyl (h : R.Mem m) {Y : C} (hy : 0 < S.mass Y) : R.Mem (m.lcyl Y) :=
  ⟨by rw [S.mass_tensor]; exact mul_pos hy h.pos,
    fun _ _ _ _ hn ↦ sep_of_lcyl Y (h.elim hn)⟩

theorem Mem.cyl (h : R.Mem m) {Y : C} (hy : 0 < S.mass Y) : R.Mem (m.cyl Y) := by
  rw [← iso_braid_lcyl]
  exact (h.lcyl hy).iso _

theorem Mem.prod {m' : S.Label X B} (h : R.Mem m) (k : R.Mem m') (j : m.Joint m') :
    R.Mem (m.prod m') := by
  refine ⟨h.pos, ?_⟩
  intro Y D _ n hn
  rw [Meter.Sep, Meter.lcyl, j.push_prod]
  exact Meter.Commute.prod_right (h.elim hn) (k.elim hn) (j.push _)

/-- Members fresh relative to the family: nonlinear independence holds
against every member in a separate position. -/
structure Clear (R : Room S) (m : S.Label X A) : Prop extends R.Mem m where
  pair_right : ∀ ⦃Y : C⦄ ⦃B : Type⦄ [MeasurableSpace B] [StandardBorelSpace B] ⦃n : S.Label Y B⦄,
    R.Mem n → (n.pair m).law = n.law.prod m.law

variable [S.Complete] [StandardBorelSpace A] [StandardBorelSpace B]

theorem Mem.pair (h : R.Mem m) (k : R.Mem n) : R.Mem (m.pair n) :=
  (h.cyl k.pos).prod (k.lcyl h.pos) (h.sep k).joint

theorem Clear.pair_left (h : R.Clear m) (k : R.Mem n) :
    (m.pair n).law = m.law.prod n.law := by
  rw [pair_law_swap (k.sep h.toMem), h.pair_right k, Measure.prod_swap]

theorem Clear.iso (h : R.Clear m) (e : IsoA X Y) : R.Clear (m.iso e) := by
  refine ⟨h.toMem.iso e, ?_⟩
  intro Z D _ _ n k
  rw [pair_law_iso (k.sep h.toMem), h.pair_right k, iso_law]

omit [StandardBorelSpace B] in
theorem Clear.read (h : R.Clear m) {m' : S.Label X B} {f} (r : m.Read m' f) : R.Clear m' := by
  refine ⟨h.toMem.read r, ?_⟩
  intro Z D _ _ n k
  rw [pair_law_read (k.sep h.toMem) r, h.pair_right k, r.law_eq,
    ← Measure.map_prod_map _ _ measurable_id r.measurable, Measure.map_id]

theorem Clear.lcyl (h : R.Clear m) {Y : C} (hy : 0 < S.mass Y) : R.Clear (m.lcyl Y) := by
  refine ⟨h.toMem.lcyl hy, ?_⟩
  intro Z D _ _ n k
  rw [pair_law_lcyl (k.sep h.toMem) hy, h.pair_right k, lcyl_law _ hy]

theorem Clear.cyl (h : R.Clear m) {Y : C} (hy : 0 < S.mass Y) : R.Clear (m.cyl Y) := by
  rw [← iso_braid_lcyl]
  exact (h.lcyl hy).iso _

theorem Clear.pair (h : R.Clear m) (k : R.Clear n) : R.Clear (m.pair n) := by
  refine ⟨h.toMem.pair k.toMem, ?_⟩
  intro Z D _ _ p hp
  have e : ((m.pair n).pair p).law = (m.pair n).law.prod p.law := by
    rw [law_assoc (h.sep k.toMem) (h.sep hp) (k.sep hp),
      h.pair_left (k.toMem.pair hp), k.pair_left hp, h.pair_left k.toMem,
      ← Measure.prodAssoc_prod]
    exact MeasurableEquiv.prodAssoc.map_symm_map
  rw [pair_law_swap ((h.toMem.pair k.toMem).sep hp), e, Measure.prod_swap]

theorem Clear.rk_rect (h : R.Clear m) (k : R.Mem n)
    {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    rk (S.ten.rect (m.cell s) (n.cell t)) = rk (m.cell s) * rk (n.cell t) := by
  rw [← cell_pair_of_joint (h.sep k).joint hs ht, fresh_label_rank (hs.prod ht),
    fresh_label_rank hs, fresh_label_rank ht, h.pair_left k, S.mass_tensor]
  simp only [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  exact mul_mul_mul_comm ..


/-- It's enough to test against real-valued members. -/
theorem clear_of_real (hm : R.Mem m)
    (h : ∀ ⦃Y : C⦄ ⦃n : S.Label Y ℝ⦄, R.Mem n → (m.pair n).law = m.law.prod n.law) :
    R.Clear m := by
  refine ⟨hm, ?_⟩
  intro Z D _ _ p hp
  suffices (m.pair p).law = m.law.prod p.law by
    rw [pair_law_swap (hm.sep hp), this, Measure.prod_swap]
  refine (Measure.prod_eq ?_).symm
  intro s t hs ht
  let f : D → ℝ := t.indicator fun _ ↦ 1
  have hf : Measurable f := (measurable_indicator_const_iff _).mpr ht
  have e : f ⁻¹' {1} = t := by ext; simp [f]
  have e' : (Prod.map id f) ⁻¹' (s ×ˢ {1}) = s ×ˢ t :=
    show s ×ˢ (f ⁻¹' {1}) = _ by rw [e]
  have r := p.read_map f hf
  rw [← e', ← Measure.map_apply (by fun_prop) (hs.prod (measurableSet_singleton _)),
    ← pair_law_read (hm.sep hp) r, h (hp.read r), Measure.prod_prod, r.law_eq,
    Measure.map_apply hf (measurableSet_singleton _), e]

end Room
end OAI.ArithmeticGeometry.Langlands.LAND
