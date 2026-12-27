module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Unfold
public import OAI.NumberTheory.BirchSwinnertonDyer.RelativeTorsion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.HaarDet
import OAI.NumberTheory.BirchSwinnertonDyer.Augment
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.OriginAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Parity
open Probe SharedCat P3 Vol

local notation:max "F" p:max => Frac.functor (some p)
local notation:max "Q" p:max => Frac.obj (some p)

variable {P : Probe.{0}} [P.Saturated] {p : ℕ}

section
variable {L M N : P.RAb} {f : L ⟶ M} {g : M ⟶ N}

lemma admit_cycles (e : IsSES f g)
    (hm : Adm p M) {T : P.RAb} (ht : Adm p T) (i : N ⟶ T) [Mono i] :
    Adm p L := by
  have := e.mono
  exact Adm.of_exact hm ht ((exactPair_comp_mono_iff i).mpr e.toExactPair)

lemma black (e : IsSES f g) (hm : Adm p M) (hn : Adm p N) :
    LC.SES ((F p).map f) ((F p).map g) :=
  hm.rational.ses hn.rational (e.map _)

lemma ses_cost (e : IsSES f g) (hl : Adm p L) (hm : Adm p M) (hn : Adm p N) :
    (haarDet P).ses ((F p).map f) ((F p).map g) =
      generator p L + generator p N - generator p M := by
  rw [haarDet_ses, generator_exact hl hm hn e]
  abel

end

/-! ## Totalized cycles -/

open CategoryTheory.Category

local notation:max "Z" V:max => tot (HomologicalComplex.cycles V ·)
local notation:max "cz" V:max => tot.map (HomologicalComplex.iCycles V ·)
local notation:max "cq" V:max => tot.map (HomologicalComplex.homologyπ V ·)

lemma columns (V : CochainComplex P.RAb ℤ) {i j : ZMod 2} (h : i + 1 = j) :
    IsSES (kernel.ι (cq V j)) (cq V j) ∧
    ∃ b : tot V.X i ⟶ kernel (cq V j),
      IsSES (cz V i) b ∧ b ≫ kernel.ι (cq V j) ≫ cz V j = dt V i j h := by
  have : Epi (cq V j) := tot.epi_map _ (fun n => inferInstance)
  have mz k : Mono (cz V k) := tot.mono_map _ (fun n => inferInstance) _
  let t : tot V.X i ⟶ Z V j := tot.shift (fun n m _ => V.toCycles n m) i j h
  have e : ExactPair t (cq V j) :=
    tot.exact_shift_left (fun n => .of_isCokernel _ (V.homologyIsCokernel _ _ (by simp)))
  let b := kernel.lift _ _ e.zero
  have v : b ≫ kernel.ι (cq V j) ≫ cz V j = dt V i j h := by
    rw [← assoc, kernel.lift_ι]
    apply tot.ext
    intro m hm
    simp [t, dt]
  have ep : Epi b := (ShortComplex.exact_iff_epi_kernel_lift _).mp e.exact
  refine ⟨.kernel _, b, ⟨?_, mz _, ep⟩, v⟩
  rw [← exactPair_comp_mono_iff (kernel.ι (cq V j) ≫ cz V j), v]
  exact tot.exact_shift_right (fun n => .of_isKernel _ (V.cyclesIsKernel _ _ (by simp)))

omit [P.Saturated] in
lemma frame_ses {L M N : P.RAb} (w : SumFrame L N M) : IsSES w.inl w.snd :=
  let s : (ShortComplex.mk _ _ w.inl_snd).Splitting :=
    ⟨w.fst, w.inr, w.inl_fst, w.inr_snd, w.total⟩
  s.shortExact.ses

public section

local notation:max "cj" V:max i:max => kernel.ι (cq V i)
local notation:max "K" V:max i:max => kernel (cq V i)
local notation:max "Y" V:max => tot (HomologicalComplex.X V ·)
local notation:max "𝒬" f:max => CategoryTheory.Functor.map (F p) f
local notation:max "𝒳" X:max => (Paired.Pair.complex X)
local notation:max "cl" V:max => Parity.odd (HomologicalComplex.homology V ·)

variable {V : CochainComplex P.RAb ℤ}

def cb (V : CochainComplex P.RAb ℤ) (i : ZMod 2) : Y V i ⟶ K V (i+1) :=
  (columns V (show i+1 = i+1 from rfl)).2.choose

lemma cb_eq (i : ZMod 2) :
    cb V i ≫ cj V _ ≫ cz V _ = dt V i (i+1) rfl :=
  (columns V rfl).2.choose_spec.2

lemma cb_ses (i : ZMod 2) : IsSES (cz V i) (cb V i) :=
  (columns V rfl).2.choose_spec.1

lemma cq_ses (i : ZMod 2) : IsSES (cj V i) (cq V i) :=
  (columns V (show i-1+1=i by simp)).1

@[expose] section

variable {W : P.RAb}

structure Peg (V : CochainComplex P.RAb ℤ)
    (b : Q p W ⟶ Q p (V.homology 1)) (X : Paired.Pair P.RAb (ZMod 2)) where
  terms : Sums p (V.X ·)
  wire : Adm p W
  tooth (i : ZMod 2) : Q p (Y V i) ⟶ (𝒳 X).X i
  tip : (𝒳 X).X 0 ⟶ Q p W
  even : LC.SES (tooth 0) tip
  odd : LC.GoodIso (tooth 1)
  comm (i) : 𝒬 (dt V i (i+1) rfl) ≫ tooth (i+1) = tooth i ≫ X.complex.d i (i+1)
  lift : ∃ l : (𝒳 X).X 0 ⟶ Q p (Z V 1),
    l ≫ 𝒬 (cz V 1) ≫ tooth 1 = X.complex.d 0 1 ∧
    tip ≫ cl V b = l ≫ 𝒬 (cq V 1)

variable {X : Paired.Pair P.RAb (ZMod 2)}
  {b : Frac.obj (some p) W ⟶ Frac.obj (some p) (V.homology 1)}

/-- A generator on an alternating product. -/
def alternating (p : ℕ) (A : ℤ → P.RAb) : ℝ :=
  generator p (tot A 0) - generator p (tot A 1)

namespace Peg

variable (t : Peg V b X)

/-- Canonical point on alternating term volumes times the W line, via
the swap of padded slots. -/
def origin : ℝ :=
  (haarDet P).iso (Paired.slotSwap (Paired.std X.R)) +
  (haarDet P).ses (t.tooth 0) t.tip - (haarDet P).iso (t.tooth 1)

/-- Difference from canonical to term-and-wire generators. -/
def rate : ℝ :=
  alternating p V.X + generator p W - t.origin

variable (V p) in
/-- SES costs for passing to cycles, then cohomology. -/
def fee (i : ZMod 2) : ℝ :=
  (haarDet P).ses (𝒬 (cz V i)) (𝒬 (cb V i)) +
  (haarDet P).ses (𝒬 (cj V i)) (𝒬 (cq V i))

/-- Orientation map, from minus W volume to alternating cohomology volume. -/
def orient (u : ℝ) : ℝ :=
  t.origin + u + fee p V 0 - fee p V 1

include t

lemma cycles (i) : Adm p (Z V i) := by
  have := (cb_ses (V := V) (i+1)).mono
  exact admit_cycles (cb_ses _) (t.terms i) (t.terms (i+1)) (cj V (i+1) ≫ cz V (i+1))

lemma sq (i) :
    𝒬 (cb V i) ≫ 𝒬 (cj V _) ≫ 𝒬 (cz V _) ≫ t.tooth (i+1) =
      t.tooth i ≫ X.complex.d i (i+1) := by
  rw [← t.comm, ← cb_eq]
  simp

private def both {M : ZMod 2 → Sort*} (e : M 0) (o : M 1) : ∀ i, M i :=
  Fin.cases e (Fin.lastCases o (fun i => Fin.elim0 i))

lemma boundaries (h : Sums p (V.homology ·)) (i) : Adm p (K V i) :=
  have := (cq_ses (V:=V) i).mono
  Adm.of_exact (t.cycles _) (h _) (cq_ses _).toExactPair

/-- Formula prior to fullness. -/
lemma orientation (h : Sums p (V.homology ·)) :
    t.orient (t.rate - generator p W) = alternating p (V.homology ·) := by
  have a := t.boundaries h
  rw [orient, fee, fee, rate, alternating, alternating,
    ses_cost (cb_ses _) (t.cycles _) (t.terms _) (a _),
    ses_cost (cb_ses _) (t.cycles _) (t.terms _) (a _),
    ses_cost (cq_ses _) (a _) (t.cycles _) (h _),
    ses_cost (cq_ses _) (a _) (t.cycles _) (h _),
    zero_add, show (1:ZMod 2) + 1 = 0 from rfl]
  abel

lemma priced (h : Based (V.homology ·) b) :
    X.complex.Acyclic ∧ t.rate = nu (V.homology ·) b - (haarDet P).rel X := by
  have := h.iso
  obtain ⟨l, hl, el⟩ := t.lift
  have s i := black (cb_ses i) (t.terms _) (t.boundaries h.sums _)
  have u i := black (cq_ses i) (t.cycles _) (h.sums _)
  obtain ⟨hx, eq⟩ := (haarDet P).torsion_augment _ t.even t.odd
    (s 0) (s 1) (u 0) (u 1) (t.sq 0) (t.sq 1) h.even (cl V b) l hl el
  refine ⟨hx.acyclic, ?_⟩
  have v := t.orientation h.sums
  rw [orient, origin, alternating, (h.sums _).generator_of_zero h.even] at v
  rw [haarDet_zero h.even, haarDet_iso (cl V b)] at eq
  change _ = _ + fee p V 0 - fee p V 1 + 0 - _ at eq
  rw [nu, index, Det.rel, eq]
  linear_combination v

end Peg

section

variable {G G' : P.RAb} (t : Pulse V b G G')

-- The degree-one column, lifted to cycles.
section
omit [P.Saturated]
private lemma pulse_column :
    ∃ y : Q p W ⟶ Q p (Z V 1),
      y ≫ (F p).map (cz V 1) =
        t.x ≫ (F p).map (tot.ι V.X 1 (by simp)) ∧
      y ≫ (F p).map (cq V 1) = cl V b := by
  obtain ⟨a, hx, hb⟩ := t.rep.factors
  refine ⟨a ≫ (F p).map (tot.ι (i := 1) (V.cycles ·) 1 (by simp)), ?_, ?_⟩
  · rw [assoc, ← Functor.map_comp, tot.ι_map, Functor.map_comp, ← assoc, hx]
  · rw [assoc, ← Functor.map_comp, tot.ι_map, Functor.map_comp, ← assoc, hb]
    rfl

private lemma pulse_lift {k : tot V.X 0 ⟶ Z V 1}
    (hk : k ≫ cz V 1 = dt V 0 1 (by decide)) (kq : k ≫ cq V 1 = 0) :
    ∃ l : Q p G ⟶ Q p (Z V 1),
      l ≫ (F p).map (cz V 1) ≫ (F p).map t.odd.hom = t.d0 ∧
      (F p).map t.even.snd ≫ cl V b = l ≫ (F p).map (cq V 1) := by
  obtain ⟨y, yz, yq⟩ := pulse_column t
  let e := t.even.image (F p)
  let l := e.bin.desc ((F p).map k) y
  have left : (F p).map t.even.inl ≫ l = (F p).map k := e.inl_desc ..
  have right : (F p).map t.even.inr ≫ l = y := e.inr_desc ..
  refine ⟨l, t.ext0 ?_ ?_, t.ext0 ?_ ?_⟩
  · rw [← assoc, left, ← assoc, ← Functor.map_comp, hk, t.base_d0, Functor.map_comp]
  · rw [← assoc, right, ← assoc, yz, assoc, t.wire_d0, Functor.map_comp]
  · rw [← assoc, ← Functor.map_comp, t.even.inl_snd, Functor.map_zero, zero_comp,
      ← assoc, left, ← Functor.map_comp, kq, Functor.map_zero]
  · rw [← assoc, ← Functor.map_comp, t.even.inr_snd, (F p).map_id, id_comp,
      ← assoc, right, yq]
end

open Peg

lemma Pulse.peg (hw : Adm p W) (hg : Adm p G) (hh : Adm p G')
    {r : Q p G ⟶ (𝒳 X).X 0} {s : Q p G' ⟶ (𝒳 X).X 1}
    [IsIso r] [IsIso s]
    (w₀ : t.d0 ≫ s = r ≫ X.complex.d 0 1)
    (w₁ : t.d1 ≫ r = s ≫ X.complex.d 1 0)
    {σ : Q p G ⟶ Q p G'} [IsIso σ]
    (v : σ ≫ s = r ≫ Paired.slotSwap (Paired.std X.R)) :
    ∃ m : Peg V b X, m.rate = index σ ∧
      m.tooth 0 = 𝒬 t.even.inl ≫ r ∧
      m.tooth 1 = 𝒬 t.odd.hom ≫ s ∧
      m.tip = inv r ≫ 𝒬 t.even.snd := by
  have se := frame_ses t.even
  have := se.mono
  have ay₀ := Adm.of_exact hg hw se.toExactPair
  have ay₁ := hh.iso t.odd.symm
  have a := black se hg hw
  have ir := LC.goodIso_of_left r hg.rational
  let tooth (i : ZMod 2) : Q p (Y V i) ⟶ (𝒳 X).X i :=
    both (M := fun i => Q p (Y V i) ⟶ (𝒳 X).X i)
      (𝒬 t.even.inl ≫ r) (𝒬 t.odd.hom ≫ s) i
  have l : tooth 0 = 𝒬 t.even.inl ≫ r := rfl
  have g : tooth 1 = 𝒬 t.odd.hom ≫ s := rfl
  let m : Peg V b X := {
    terms := both ay₀ ay₁
    wire := hw
    tooth := tooth
    tip := inv r ≫ 𝒬 t.even.snd
    even := a.change_mid ir
    odd := LC.goodIso_of_left (𝒬 t.odd.hom ≫ s) ay₁.rational
    comm := by
      refine both ?_ ?_
      · erw [l, g, assoc, ← w₀, t.base_d0_assoc, Functor.map_comp, assoc]; rfl
      · erw [g, l, assoc, ← w₁, t.base_d1_assoc, Functor.map_comp, assoc]; rfl
    lift := by
      obtain ⟨u, el, el'⟩ := pulse_lift t ((assoc _ _ _).trans (cb_eq _))
        (by erw [assoc, kernel.condition, comp_zero])
      refine ⟨inv r ≫ u, ?_, by rw [assoc, el', assoc]⟩
      rw [g, assoc, ← assoc (𝒬 (cz V 1)), ← assoc u, el, w₀, IsIso.inv_hom_id_assoc] }
  have l' : m.tooth 0 = _ := l
  have g' : m.tooth 1 = _ := g
  have tip : m.tip = inv r ≫ 𝒬 t.even.snd := rfl
  refine ⟨m, ?_, l, g, tip⟩
  rw [rate, alternating, origin, l', g', tip, (haarDet P).ses_change_mid a ir, index,
    haarDet_iso, haarDet_iso, haarDet_iso, ay₁.rational.logDet_comp, ses_cost se ay₀ hg hw]
  have cost := sub_eq_zero.mp (ay₁.index_iso t.odd.hom)
  have slope := congrArg logDet v
  rw [hg.rational.logDet_comp, hg.rational.logDet_comp] at slope
  linear_combination slope - cost

end
end
end

end BSD.P4.Parity

end OAI.NumberTheory.BirchSwinnertonDyer
