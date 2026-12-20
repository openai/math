module

public import OAI.NumberTheory.BSD.C10.Sec.Palette
public import OAI.NumberTheory.BSD.C09.Mask.Portion

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10

open scoped NNReal

namespace Pack
variable (p : Pack palette)

/-- Effective width plus ordinary background costs.
Ordinary exits up to here have guaranteed portion quotient ranks;
exiting up to here suffices for injectivity. -/
def fullLen (a : ℕ) (v : p.Vert) : ℝ := a * p.ordDiag v + p.bg.mass v

theorem fullLen_nonneg (a : ℕ) (v : p.Vert) : 0 ≤ p.fullLen a v :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg a) (p.ordDiag_pos v).le) (p.bg.mass_nonneg v)

theorem fullLen_pos {a : ℕ} (ha : 0 < a) (v : p.Vert) : 0 < p.fullLen a v :=
  add_pos_of_pos_of_nonneg
    (mul_pos (Nat.cast_pos.mpr ha) (p.ordDiag_pos v)) (p.bg.mass_nonneg v)

theorem le_fullLen (a : ℕ) (v : p.Vert) : a * p.ordDiag v ≤ p.fullLen a v :=
  le_add_of_nonneg_right (p.bg.mass_nonneg v)

variable {p}

@[simp] theorem Hom.fullLen_vert {q : Pack palette} (f : p.Hom q) (a : ℕ) (v : p.Vert) :
    q.fullLen a (f.vert v) = p.fullLen a v := by simp [fullLen]

end Pack

@[ext]
structure Exit (p : Pack palette) where
  ord : p.Vert → Portion
  aux : p.aux.ix → ℝ
  mem : ∀ i, aux i ∈ Set.Ioc 0 (p.auxDiag i)

namespace Exit
variable {p q r : Pack palette}

theorem aux_pos (x : Exit p) (i : p.aux.ix) : 0 < x.aux i := (x.mem i).1

theorem aux_le (x : Exit p) (i : p.aux.ix) : x.aux i ≤ p.auxDiag i := (x.mem i).2

instance : PartialOrder (Exit p) where
  le x y := (∀ v, (x.ord v).Inside (y.ord v)) ∧ ∀ i, x.aux i ≤ y.aux i
  le_refl _ := ⟨fun _ => Portion.Inside.refl _, fun _ => le_rfl⟩
  le_trans _ _ _ h g := ⟨fun v => (h.1 v).trans (g.1 v), fun i => (h.2 i).trans (g.2 i)⟩
  le_antisymm _ _ h g := Exit.ext
    (funext fun v => Portion.ext ((g.1 v).1.antisymm (h.1 v).1)
      ((h.1 v).len_le.antisymm (g.1 v).len_le))
    (funext fun i => (h.2 i).antisymm (g.2 i))

theorem le_iff {x y : Exit p} :
    x ≤ y ↔ (∀ v, (x.ord v).Inside (y.ord v)) ∧ ∀ i, x.aux i ≤ y.aux i := .rfl

/-- Restrict along a group embedding. -/
def res (x : Exit q) (f : p.Hom q) : Exit p where
  ord v := x.ord (f.vert v)
  aux i := x.aux (f.aux.emb i)
  mem i := by simpa using x.mem (f.aux.emb i)

@[simp] theorem res_ord (x : Exit q) (f : p.Hom q) (v : p.Vert) :
    (x.res f).ord v = x.ord (f.vert v) := rfl
@[simp] theorem res_aux (x : Exit q) (f : p.Hom q) (i : p.aux.ix) :
    (x.res f).aux i = x.aux (f.aux.emb i) := rfl

@[simp] theorem res_id (x : Exit p) : x.res p.id = x := rfl

theorem res_trans (x : Exit r) (f : p.Hom q) (g : q.Hom r) :
    x.res (f.trans g) = (x.res g).res f :=
  Exit.ext (funext fun v => by simp) rfl

theorem res_le {x y : Exit q} (h : x ≤ y) (f : p.Hom q) : x.res f ≤ y.res f :=
  ⟨fun _ => h.1 _, fun _ => h.2 _⟩

/-- Nominal rank. -/
def weight (x : Exit p) (a : ℕ) : ℝ :=
  (∏ v, ((x.ord v).len : ℝ)) * ∏ i, (x.aux i) ^ a

theorem weight_nonneg (x : Exit p) (a : ℕ) : 0 ≤ x.weight a :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => NNReal.coe_nonneg _)
    (Finset.prod_nonneg fun _ _ => pow_nonneg (x.aux_pos _).le _)

theorem weight_pos (x : Exit p) (a : ℕ) (h : ∀ v, 0 < (x.ord v).len) : 0 < x.weight a :=
  mul_pos (Finset.prod_pos fun v _ => NNReal.coe_pos.mpr (h v))
    (Finset.prod_pos fun i _ => pow_pos (x.aux_pos i) _)

/-- Sufficient condition for actual exit rank to be the nominal rank
(in the limit). There is no restriction on the starting point. -/
def Fits (x : Exit p) (a : ℕ) : Prop :=
  ∀ v, ((x.ord v).len : ℝ) ≤ p.fullLen a v

theorem Fits.res {x : Exit q} {a : ℕ} (h : x.Fits a) (f : p.Hom q) :
    (x.res f).Fits a := fun v => by simpa using h (f.vert v)

theorem Fits.of_le {x y : Exit p} {a : ℕ} (h : y.Fits a) (hxy : x ≤ y) : x.Fits a :=
  fun v => le_trans (NNReal.coe_le_coe.mpr (hxy.1 v).len_le) (h v)

/-- The canonical full exit. -/
def full (a : ℕ) (p : Pack palette) : Exit p where
  ord v := .front ⟨_, p.fullLen_nonneg a v⟩
  aux := p.auxDiag
  mem i := ⟨p.auxDiag_pos i, le_rfl⟩

instance : Inhabited (Exit p) := ⟨full 1 p⟩

@[simp] theorem full_ord_start (a : ℕ) (v : p.Vert) :
    ((full a p).ord v).start = 0 := rfl
@[simp] theorem full_ord_len (a : ℕ) (v : p.Vert) :
    (((full a p).ord v).len : ℝ) = p.fullLen a v := rfl
@[simp] theorem full_aux (a : ℕ) (p : Pack palette) :
    (full a p).aux = p.auxDiag := rfl

@[simp] theorem full_res (a : ℕ) (f : p.Hom q) : (full a q).res f = full a p := by
  apply Exit.ext
  · funext v
    exact Portion.ext rfl (NNReal.eq (f.fullLen_vert a v))
  · funext i
    exact f.auxDiag_aux i

theorem full_fits (a : ℕ) (p : Pack palette) : (full a p).Fits a := fun _ => le_rfl

theorem full_weight_pos {a : ℕ} (ha : 0 < a) (p : Pack palette) :
    0 < (full a p).weight a :=
  weight_pos _ _ fun v => NNReal.coe_pos.mp (p.fullLen_pos ha v)

section ofOrd
variable (s : Listd OrdGroup) (l : (Pack.ofOrd palette s).Vert → Portion)

def ofOrd : Exit (.ofOrd palette s) where
  ord := l
  aux := Empty.elim
  mem i := Empty.elim i

@[simp] theorem ofOrd_ord : (ofOrd s l).ord = l := rfl

@[simp] theorem ofOrd_weight (a : ℕ) :
    (ofOrd s l).weight a = ∏ v, ((l v).len : ℝ) := by
  let : IsEmpty (Pack.ofOrd palette s).aux.ix := inferInstanceAs (IsEmpty Empty)
  simp [weight]

end ofOrd

section ofAux
variable (s : Listd AuxGroup) (t : s.ix → ℝ)
  (h : ∀ i, t i ∈ Set.Ioc 0 (s.g i).diag)

def ofAux (h : ∀ i, t i ∈ Set.Ioc 0 (s.g i).diag) : Exit (.ofAux palette s) where
  ord v := Empty.elim v.1
  aux := t
  mem := h

@[simp] theorem ofAux_aux : (ofAux s t h).aux = t := rfl

@[simp] theorem ofAux_fits (a : ℕ) : (ofAux s t h).Fits a :=
  fun v => Empty.elim v.1

@[simp] theorem ofAux_weight (a : ℕ) : (ofAux s t h).weight a = ∏ i, t i ^ a := by
  let : IsEmpty (Pack.ofAux palette s).Vert := ⟨fun v => Empty.elim v.1⟩
  unfold weight
  rw [Fintype.prod_empty, one_mul]
  rfl

end ofAux

end Exit

end OAI.NumberTheory.BSD.C10
