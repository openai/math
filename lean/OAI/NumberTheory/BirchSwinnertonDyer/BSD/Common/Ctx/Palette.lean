module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CodeEffective

/-! fpqc scalar rules. Homogeneous elements = sections of lines. -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.Ctx

variable {R S : Type} [CommRing R] [CommRing S] {X Y : Sch R}
variable {C D : Ctx X} {p : X.Arg}

variable (C)

/-- All natural scalar rules on context points. -/
def paletteRing : Subring (∀ p : X.Arg, C p → p) where
  carrier := {v | ∀ {p q : X.Arg} (i : p ⟶ q) (s : C p), i.φ (v p s) = v q (C.map i s)}
  zero_mem' _ _ := map_zero _
  one_mem' _ _ := map_one _
  add_mem' ha hb _ _ i s := (map_add _ _ _).trans (congrArg₂ _ (ha i s) (hb i s))
  mul_mem' ha hb _ _ i s := (map_mul _ _ _).trans (congrArg₂ _ (ha i s) (hb i s))
  neg_mem' ha _ _ i s := (map_neg _ _).trans (congrArg _ (ha i s))

/-- The palette. -/
def Palette := ↥C.paletteRing

instance : CommRing C.Palette := inferInstanceAs (CommRing ↥C.paletteRing)

variable {C}

def read (s : C p) : C.Palette →+* p where
  toFun v := v.1 p s
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma Palette.natural (v : C.Palette) {q : X.Arg} (i : p ⟶ q) (s : C p) :
    i.φ (read s v) = read (C.map i s) v := v.2 i s

@[ext] lemma Palette.ext {v w : C.Palette}
    (h : ∀ (p : X.Arg) (s : C p), read s v = read s w) : v = w :=
  Subtype.ext (funext fun p => funext (h p))

variable (C)

def oilRing : X.Func →+* C.Palette where
  toFun f := ⟨fun p _ => p.eval f, fun i _ => (Sch.Arg.eval_map i f).symm⟩
  map_one' := Palette.ext fun p _ => map_one p.eval
  map_zero' := Palette.ext fun p _ => map_zero p.eval
  map_add' _ _ := Palette.ext fun p _ => map_add p.eval _ _
  map_mul' _ _ := Palette.ext fun p _ => map_mul p.eval _ _

instance : Algebra R C.Palette := (C.oilRing.comp (algebraMap R _)).toAlgebra

def oil : X.Func →ₐ[R] C.Palette where
  __ := C.oilRing
  commutes' _ := rfl

@[simp] lemma read_oil (s : C p) (f : X.Func) : read s (C.oil f) = p.eval f := rfl

@[simp] lemma read_algebraMap (s : C p) (r : R) : read s (algebraMap R _ r) = p.ι r :=
  X.eval_algebraMap _ _

@[simp] lemma read_smul (s : C p) (r : R) (v : C.Palette) :
    read s (r • v) = p.ι r * read s v := by rw [Algebra.smul_def, map_mul, read_algebraMap]

lemma oil_injective : Function.Injective C.oil :=
  fun _ _ h => C.func_ext fun _ s => congrArg (read s) h

def rinse (u : Y ⟶ X) : C.Palette →ₐ[R] (C.pull u).Palette where
  toFun v := ⟨fun p s => read (p := p.push u) (C := C) s v, fun i s => v.natural (i.push u) s⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' r := Palette.ext fun _ s =>
    (read_algebraMap C s r).trans (read_algebraMap (C.pull u) s r).symm

def steep (f : R →+* S) : C.Palette →+* (C.bc f).Palette where
  toFun v := ⟨fun p s => read (p := p.unbc f) (C := C) s v, fun i s => v.natural i.unbc s⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] lemma steep_algebraMap (f : R →+* S) (r : R) :
    C.steep f (algebraMap R _ r) = algebraMap S _ (f r) :=
  Palette.ext fun p s =>
    (read_algebraMap C (p := p.unbc f) s r).trans (read_algebraMap (C.bc f) s (f r)).symm

@[simp] lemma steep_smul (f : R →+* S) (r : R) (v : C.Palette) :
    C.steep f (r • v) = f r • C.steep f v := by simp [Algebra.smul_def]

variable {C}

def retouch (u : D ⟶ C) : C.Palette →ₐ[R] D.Palette where
  toFun v := ⟨fun _ s => read (u.app s) v, fun i s => by rw [v.natural, ← u.naturality]⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' r := Palette.ext fun _ s =>
    (read_algebraMap C (u.app s) r).trans (read_algebraMap D s r).symm

@[simp] lemma rinse_oil (u : Y ⟶ X) (v : X.Func) :
    C.rinse u (C.oil v) = (C.pull u).oil (u.pullFun v) :=
  Palette.ext fun _ _ => (Sch.eval_pullFun _ _ _).symm

@[simp] lemma steep_oil (f : R →+* S) (v : X.Func) :
    C.steep f (C.oil v) = (C.bc f).oil (X.funcBc f v) :=
  Palette.ext fun _ _ => (Sch.eval_funcBc _ _ _).symm

@[simp] lemma retouch_oil (u : D ⟶ C) (v : X.Func) :
    retouch u (C.oil v) = D.oil v := rfl

/-- Transformation law. -/
def Tone (w : C.Code) (x : C.Palette) : Prop :=
  ∀ ⦃p : X.Arg⦄ (s t : C p), read t x = (w.app s t : p) * read s x

variable {w z : C.Code} {x y : C.Palette}

lemma Tone.paint (h : Tone w x) (s t : C p) : read t x = (w.app s t : p) * read s x := h s t

def wt (w : C.Code) : Submodule R C.Palette where
  carrier := {x | Tone w x}
  zero_mem' _ _ _ := by simp
  add_mem' hx hy := fun _ s t => by rw [map_add, map_add, hx s t, hy s t, mul_add]
  smul_mem' _ _ hx := fun _ s t => by rw [read_smul, read_smul, hx s t, mul_left_comm]

lemma tone_of (x : wt w) : Tone w x := x.2
lemma Tone.mem (h : Tone w x) : x ∈ wt w := h

namespace Tone

lemma change (h : Tone w x) (e : w = z) : Tone z x := e ▸ h

lemma zero (w : C.Code) : Tone w 0 := (wt w).zero_mem
lemma add (h : Tone w x) (k : Tone w y) : Tone w (x + y) := (wt w).add_mem h k
lemma neg (h : Tone w x) : Tone w (-x) := (wt w).neg_mem h

lemma sub (h : Tone w x) (k : Tone w y) : Tone w (x - y) := (wt w).sub_mem h k
lemma smul (h : Tone w x) (r : R) : Tone w (r • x) := (wt w).smul_mem r h

lemma sum {ι : Type*} {s : Finset ι} {v : ι → C.Palette} (h : ∀ i ∈ s, Tone w (v i)) :
    Tone w (∑ i ∈ s, v i) := (wt w).sum_mem h

lemma oil (C : Ctx X) (f : X.Func) : Tone 1 (C.oil f) := fun _ s t => by simp

lemma of_one (h : Tone 1 x) : ∃ f, C.oil f = x := by
  obtain ⟨f,hf⟩ := C.func_desc (fun _ s => read s x) x.natural
    (fun _ s t => by simpa using h t s)
  exact ⟨f, Palette.ext hf⟩

lemma one (C : Ctx X) : Tone 1 (1 : C.Palette) := fun _ s t => by simp
lemma natCast (C : Ctx X) (n : ℕ) : Tone 1 (n : C.Palette) := fun _ s t => by simp

lemma mul (h : Tone w x) (k : Tone z y) : Tone (w*z) (x*y) :=
  fun _ s t => by rw [map_mul, map_mul, h s t, k s t, Code.mul_app, Units.val_mul, mul_mul_mul_comm]

lemma scale (h : Tone 1 x) (k : Tone w y) : Tone w (x*y) := (h.mul k).change (one_mul _)

lemma pow (h : Tone w x) (n : ℕ) : Tone (w^n) (x^n) :=
  fun _ s t => by rw [map_pow, map_pow, h s t, Code.pow_app, Units.val_pow_eq_pow_val, mul_pow]

lemma rinse (h : Tone w x) (u : Y ⟶ X) :
    Tone (Code.pull u w) (C.rinse u x) := fun {p} s t => @h (p.push u) s t

lemma steep (h : Tone w x) (f : R →+* S) :
    Tone (Code.bc f w) (C.steep f x) := fun {p} s t => @h (p.unbc f) s t

lemma retouch (h : Tone w x) (u : D ⟶ C) :
    Tone (Code.restrict u w) (retouch u x) := fun _ s t => h (u.app s) (u.app t)

lemma reciprocal (h : Tone w x) (e : x*y=1) : Tone w⁻¹ y := by
  intro p s t
  have E (s : C p) : read s x * read s y = 1 := by rw [← map_mul, e, map_one]
  apply (IsUnit.of_mul_eq_one _ (E t)).mul_left_cancel
  rw [E, h s t, Code.inv_app, mul_mul_mul_comm, E, mul_one,
    ← Units.val_mul, mul_inv_cancel, Units.val_one]

end Tone

def oilEquiv (C : Ctx X) : X.Func ≃ₗ[R] wt (C := C) 1 :=
  LinearEquiv.ofBijective (C.oil.toLinearMap.codRestrict _ (Tone.oil C))
    ⟨fun _ _ h => C.oil_injective (congrArg Subtype.val h), fun x =>
      (tone_of x).of_one.imp fun _ h => Subtype.ext h⟩

lemma isUnit_of_read (x : C.Palette)
    (h : ∀ {p : X.Arg} (s : C p), IsUnit (read s x)) : IsUnit x := by
  refine IsUnit.of_mul_eq_one ⟨fun _ s => ↑(h s).unit⁻¹, fun i s => ?_⟩ ?_
  · change i.φ ↑(h s).unit⁻¹ = _
    apply (h (C.map i s)).mul_left_cancel
    dsimp only
    rw [(h (C.map i s)).mul_val_inv, ← x.natural, ← map_mul, (h s).mul_val_inv, map_one]
  · exact Palette.ext fun _ s => (h s).unit.mul_inv

namespace Recipe

variable {L : LineBundle X} (u : C.Recipe L)

def ink (a : L.Section) : C.Palette :=
  ⟨fun p s => (u.app s).coord (a.atArg p), fun i s => by
    dsimp only
    rw [(L.transport i).coord, a.transport, u.naturality]⟩

lemma read_ink (s : C p) (a : L.Section) :
    read s (u.ink a) = (u.app s).coord (a.atArg p) := rfl

lemma ink_injective : Function.Injective u.ink :=
  fun _ _ e => C.section_ext fun _ s => (u.app s).coord.injective (congrArg (read s) e)

lemma tone (a : L.Section) : Tone u.weight (u.ink a) := by
  intro p s t
  rw [read_ink, read_ink]
  symm
  rw [LineMod.Frame.eq_coord_iff, mul_comm, mul_smul, ← LineMod.Frame.val_smul, u.weight_smul,
    LineMod.Frame.coord_smul_val]

lemma ink_surj (h : Tone u.weight x) : ∃ a, u.ink a = x := by
  obtain ⟨a,ha⟩ := C.section_desc (fun _ s => read s x • (u.app s).val)
    (fun i s => by
      rw [(L.transport i).map_smul, x.natural, ← u.naturality]
      rfl)
    (fun _ s t => by
      rw [h t s, mul_comm, mul_smul, ← LineMod.Frame.val_smul, u.weight_smul])
  refine ⟨a, Palette.ext fun p s => ?_⟩
  symm
  rw [read_ink, LineMod.Frame.eq_coord_iff, ha p s]

end Recipe

/-- Harmless to refine context on a weight space. -/
lemma retouch_bijective (u : D ⟶ C) (w : C.Code) :
    Set.BijOn (retouch u) (wt w) (wt (Code.restrict u w)) := by
  obtain ⟨L,v,rfl⟩ := w.effective
  refine ⟨fun _ h => Tone.retouch h u, ?_, ?_⟩
  · intro a ha b hb e
    obtain ⟨i,rfl⟩ := v.ink_surj ha
    obtain ⟨j,rfl⟩ := v.ink_surj hb
    exact congrArg _ ((v.restrict u).ink_injective e)
  · intro a ha
    obtain ⟨i,rfl⟩ := (v.restrict u).ink_surj ha
    exact ⟨v.ink i,v.tone i,rfl⟩

/-- A field sample of the context. -/
structure Sample (C : Ctx X) where
  K : Type
  [field : Field K]
  ι : R →+* K
  pt : X.pt ι
  label : C (.of pt)

namespace Sample

attribute [instance] Sample.field

abbrev arg (a : C.Sample) : X.Arg := .of a.pt
abbrev probe (a : C.Sample) : C.Palette →+* a.K := read a.label
abbrev spot (a : C.Sample) := X.support a.pt

lemma exists_hom (C : Ctx X) (p : X.Arg) [Nontrivial p] :
    ∃ a : C.Sample, Nonempty (p ⟶ a.arg) := by
  obtain ⟨q,i,hi,⟨s⟩⟩ := C.cover p
  have : Nontrivial q := ⟨_,_,hi.injective.ne zero_ne_one⟩
  obtain ⟨M,hM⟩ := Ideal.exists_maximal q
  let := Ideal.Quotient.field M
  let j := q.to (.of (Ideal.Quotient.mk M))
  exact ⟨⟨q ⧸ M, _, _, C.map j s⟩, ⟨i ≫ j⟩⟩

lemma surjective (C : Ctx X) : Function.Surjective (spot (C := C)) := by
  intro z
  obtain ⟨K,_,f,r,rfl⟩ := Sch.exists_support_field z
  obtain ⟨a,⟨i⟩⟩ := exists_hom C (.of r)
  have e : X.map i.φ i.base.w r = a.pt := i.comm
  refine ⟨a, ?_⟩
  rw [spot, ← e, Sch.support_map]

abbrev refine (a : D.Sample) (u : D ⟶ C) : C.Sample :=
  ⟨a.K, a.ι, a.pt, u.app a.label⟩

abbrev unbc {f : R →+* S} (a : (C.bc f).Sample) : C.Sample :=
  ⟨a.K, a.ι.comp f, a.pt, a.label⟩

abbrev push {u : Y ⟶ X} (a : (C.pull u).Sample) : C.Sample :=
  ⟨a.K, a.ι, u.app _ a.pt, a.label⟩

@[simp] lemma probe_oil (a : C.Sample) (x : X.Func) :
    a.probe (C.oil x) = a.arg.eval x := rfl

end Sample

lemma recipe_spot {L : LineBundle X} (u : C.Recipe L) (s : L.Section) (a : C.Sample) :
    a.spot ∈ s.basicOpen.opens ↔ a.probe (u.ink s) ≠ 0 := by
  rw [Sample.spot, ← Sch.OpenSub.contains_local, s.mem_basicOpen_field, Sample.probe,
    u.read_ink, EmbeddingLike.map_ne_zero_iff]

lemma Tone.open (h : Tone w x) :
    ∃ U : X.scheme.left.Opens, ∀ a : C.Sample, a.spot ∈ U ↔ a.probe x ≠ 0 := by
  obtain ⟨L,u,rfl⟩ := w.effective
  obtain ⟨s,rfl⟩ := u.ink_surj h
  exact ⟨_, recipe_spot u s⟩

def Generated (w : C.Code) : Prop := ∀ a : C.Sample, ∃ x, Tone w x ∧ a.probe x ≠ 0

def Cuts (x y : C.Palette) : Prop := ∀ a : C.Sample, a.probe x ≠ 0 ∨ a.probe y ≠ 0

namespace Cuts

lemma rinse (h : Cuts x y) (u : Y ⟶ X) : Cuts (C.rinse u x) (C.rinse u y) :=
  fun a => h a.push

lemma steep (h : Cuts x y) (f : R →+* S) : Cuts (C.steep f x) (C.steep f y) :=
  fun a => h a.unbc

lemma of_refinement (u : D ⟶ C) (hx : Tone w x) (hy : Tone z y)
    (h : Cuts (retouch u x) (retouch u y)) : Cuts x y := by
  obtain ⟨U,hU⟩ := hx.open
  obtain ⟨V,hV⟩ := hy.open
  intro a
  obtain ⟨b,hb⟩ := Sample.surjective D a.spot
  change (b.refine u).spot = _ at hb
  rw [← hU, ← hV, ← hb, hU, hV]
  exact h b

lemma coprime (h : Cuts x y) (s : C p) : IsCoprime (read s x) (read s y) := by
  rw [IsCoprime, ← Ideal.mem_span_pair, ← Ideal.eq_top_iff_one]
  by_contra e
  obtain ⟨M,hM,hs⟩ := Ideal.exists_le_maximal _ e
  let := Ideal.Quotient.field M
  let i := p.to (.of (Ideal.Quotient.mk M))
  apply (h ⟨p ⧸ M, _, _, C.map i s⟩).elim <;> intro ne <;> apply ne <;>
    rw [Sample.probe, ← Palette.natural] <;> apply (Ideal.Quotient.eq_zero_iff_mem).mpr <;>
    apply hs <;> apply Ideal.subset_span <;> simp

end Cuts

end BSD.Common.Ctx

end OAI.NumberTheory.BirchSwinnertonDyer
