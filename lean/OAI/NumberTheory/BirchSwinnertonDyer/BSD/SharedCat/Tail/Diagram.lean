module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TailBasic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Finite.Lattice

/-!
# Pointwise and diagonal filtrations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits

namespace BSD.SharedCat.Tail

variable {C : Type*} [Category* C] [Abelian C]

section

variable {X Y : C} (T : Tail X)

lemma ses_adj (m n : ℤ) (h : m+1=n) :
    IsSES (T.weak (show m ≤ n by omega)) (T.proj m) := by
  cases h; exact T.ses _

/-- Add d to filtration indices. -/
def offset (d : ℤ) : Tail X where
  F n := T.F (n-d)
  G n := T.G (n-d)
  R n := T.R (n-d)
  inc n := T.inc _
  π n := T.π _
  proj n := T.proj _
  weak h := T.weak (by omega)
  weak_inc _ := T.weak_inc _
  ses _ := T.ses_adj _ _ (by omega)
  row _ := T.row _

lemma Finite.offset {T : Tail X} (h : T.Finite) (d) : (T.offset d).Finite where
  low := by obtain ⟨n, hn⟩ := h.low; exact ⟨n+d, fun i hi => hn (i-d) (by omega)⟩
  high := by obtain ⟨n, hn⟩ := h.high; exact ⟨n+d, fun i hi => hn (i-d) (by omega)⟩

variable {T} {U : Tail Y} {f : X ⟶ Y} (m : T.Map U f)

def Map.offset (d e : ℤ) (h : d ≤ e) : (T.offset d).Map (U.offset e) f where
  level n := m.level (n-d) ≫ U.weak (by omega)
  level_inc n := (assoc ..).trans ((congrArg (fun x => _ ≫ x) (U.weak_inc _)).trans (m.level_inc _))

lemma Map.gr_offset_zero (d e) (h : d < e) (n) :
    (m.offset d e h.le).gr n = 0 := by
  rw [← cancel_epi ((T.offset d).proj n), proj_gr, comp_zero]
  change (_ ≫ U.weak _) ≫ U.proj _ = 0
  rw [assoc, U.weak_proj (by omega), comp_zero]

end

variable {I : Type*} [Category* I] {X : I ⥤ C}

abbrev atObj (T : Tail X) (i : I) : Tail (X.obj i) := T.map ((evaluation I C).obj i)

def atMap (T : Tail X) {i j} (f : i ⟶ j) :
    (T.atObj i).Map (T.atObj j) (X.map f) where
  level n := (T.F n).map f
  level_inc n := (T.inc n).naturality f

lemma finite_of_at [_root_.Finite I] (T : Tail X) (h : ∀ i, (T.atObj i).Finite) :
    T.Finite := by
  constructor
  · choose n hn using fun i => (h i).low
    obtain ⟨m, hm⟩ := (Set.finite_range n).bddBelow
    refine ⟨m, fun k hk => ?_⟩
    have : ∀ i, IsIso ((T.inc k).app i) :=
      fun i => hn i k (hk.trans (hm ⟨i,rfl⟩))
    exact NatIso.isIso_of_isIso_app _
  · choose n hn using fun i => (h i).high
    obtain ⟨m, hm⟩ := (Set.finite_range n).bddAbove
    exact ⟨m, fun k hk => (Functor.isZero_iff _).mpr (fun i => hn i k
      ((hm ⟨i,rfl⟩).trans hk))⟩

variable (t : ∀ i, Tail (X.obj i))
  (m : ∀ {i j} (f : i ⟶ j), (t i).Map (t j) (X.map f))

namespace Diagram

lemma level_id (n) (i) : (m (𝟙 i)).level n = 𝟙 _ := by
  rw [← cancel_mono ((t i).inc n), Map.level_inc, X.map_id, comp_id, id_comp]

@[reassoc]
lemma level_comp (n) {i j k} (f : i ⟶ j) (g : j ⟶ k) :
    (m (f ≫ g)).level n = (m f).level n ≫ (m g).level n := by
  rw [← cancel_mono ((t k).inc n), Map.level_inc, X.map_comp, assoc,
    Map.level_inc, Map.level_inc_assoc]

def F (n : ℤ) : I ⥤ C where
  obj i := (t i).F n
  map f := (m f).level n
  map_id := level_id t m n
  map_comp := level_comp t m n

def G (n : ℤ) : I ⥤ C where
  obj i := (t i).G n
  map f := (m f).gr n
  map_id i := by
    rw [← cancel_epi ((t i).proj n), Map.proj_gr, level_id, comp_id, id_comp]
  map_comp {i j k} f g := by
    rw [← cancel_epi ((t i).proj n), Map.proj_gr, level_comp_assoc,
      Map.proj_gr_assoc, Map.proj_gr]

def R (n : ℤ) : I ⥤ C where
  obj i := (t i).R n
  map f := (m f).rem n
  map_id i := by
    rw [← cancel_epi ((t i).π n), Map.π_rem, X.map_id, comp_id, id_comp]
  map_comp {i j k} f g := by
    rw [← cancel_epi ((t i).π n), Map.π_rem, X.map_comp, assoc,
      Map.π_rem_assoc, Map.π_rem]

end Diagram

/-- Build a filtration on a diagram termwise. -/
def diagram : Tail X where
  F := Diagram.F t m
  G := Diagram.G t m
  R := Diagram.R t m
  inc n :=
    { app := fun i => (t i).inc n
      naturality := fun _ _ f => (m f).level_inc n }
  π n :=
    { app := fun i => (t i).π n
      naturality := fun _ _ f => ((m f).π_rem n).symm }
  proj n :=
    { app := fun i => (t i).proj n
      naturality := fun _ _ f => ((m f).proj_gr n).symm }
  weak h :=
    { app := fun i => (t i).weak h
      naturality := fun _ _ f => ((m f).weak h).symm }
  weak_inc h := by ext i; exact (t i).weak_inc h
  ses n := .of_app (fun i => (t i).ses n)
  row n := .of_app (fun i => (t i).row n)

variable (T : Tail X) (d : I → ℤ) (hd : ∀ {i j}, (i ⟶ j) → d i ≤ d j)

/-- Offset filtration indices monotonically across diagram. -/
def diagonal : Tail X :=
  diagram (fun i => (T.atObj i).offset (d i))
    (fun f => (T.atMap f).offset _ _ (hd f))

lemma diagonal_zero (n) {i j} (f : i ⟶ j) (h : d i < d j) :
    ((T.diagonal d hd).G n).map f = 0 :=
  (T.atMap f).gr_offset_zero _ _ h n

lemma Finite.diagonal [_root_.Finite I] (t : T.Finite) :
    (T.diagonal d hd).Finite :=
  finite_of_at _ (fun i => ((t.map ((evaluation I C).obj i)).offset (d i)))

namespace Spike

open ZeroObject
variable (W : C) (p : ℤ)

def obj (i : ℤ) := if i ≤ p then W else 0

def inc (i : ℤ) : obj W p i ⟶ W :=
  if h : i ≤ p then eqToHom (_root_.ite_eq_left h) else 0

lemma top (i) (h : i ≤ p) : IsIso (inc W p i) := by
  rw [inc, _root_.dite_eq_left h]
  infer_instance

lemma bot (i) (h : p < i) : IsZero (obj W p i) := by
  rw [obj, _root_.ite_eq_right (by omega)]
  exact isZero_zero C

instance (i) : Mono (inc W p i) := by
  by_cases h : i ≤ p
  · have := top W p i h; infer_instance
  · exact ⟨fun _ _ _ => (bot W p i (by omega)).eq_of_tgt ..⟩

def weak {i j : ℤ} : obj W p j ⟶ obj W p i :=
  if h : i ≤ p then have := top W p i h; inc W p j ≫ inv (inc W p i) else 0

lemma weak_inc {i j} (h : i ≤ j) :
    weak W p ≫ inc W p i = inc W p j := by
  by_cases hi : i ≤ p
  · have := top W p i hi
    simp [weak, hi]
  exact (bot W p j (by omega)).eq_of_src _ _

lemma mono_weak {i j} (h : i ≤ j) :
    Mono (weak W p (i := i) (j := j)) :=
  mono_of_mono_fac (weak_inc W p h)

end Spike

open Spike

/-- Single-step filtration. -/
def spike (W : C) (p : ℤ) : Tail W where
  F := obj W p
  inc := Spike.inc W p
  weak _ := Spike.weak W p
  weak_inc h := Spike.weak_inc W p h
  G i := cokernel (Spike.weak W p (i := i) (j := i+1))
  proj _ := cokernel.π _
  ses i := by have := mono_weak W p (show i ≤ i+1 by omega); exact .cokernel _
  R i := cokernel (Spike.inc W p i)
  π _ := cokernel.π _
  row _ := .cokernel _

variable {W : C} {S : Tail W} {p : ℤ}

/-- Single-step property. -/
structure Jump (S : Tail W) (p : ℤ) : Prop where
  top (i) : i ≤ p → IsIso (S.inc i)
  bot (i) : p < i → IsZero (S.F i)

lemma spike_jump (W : C) (p : ℤ) : (spike W p).Jump p :=
  ⟨Spike.top W p, Spike.bot W p⟩

namespace Jump

lemma finite (h : S.Jump p) : S.Finite :=
  ⟨⟨p, h.top⟩, ⟨p+1, fun i hi => h.bot i (by omega)⟩⟩

lemma proj_iso (h : S.Jump p) (i) (hi : p ≤ i) : IsIso (S.proj i) :=
  (S.ses i).isIso_g_iff.mpr (h.bot _ (by omega))

lemma zero (h : S.Jump p) (i) (hi : i ≠ p) : IsZero (S.G i) := by
  rcases lt_or_gt_of_ne hi with hi | hi
  · exact S.isZero_G_low i (h.top _ (by omega))
  exact S.isZero_G i (h.bot _ hi)

/-- Identification at the jump. -/
def iso (h : S.Jump p) (i) (hi : i = p) : W ≅ S.G i :=
  have := h.top i hi.le
  have := h.proj_iso i hi.ge
  (asIso (S.inc i)).symm ≪≫ asIso (S.proj i)

@[reassoc]
lemma inc_iso (h : S.Jump p) (i hi) :
    S.inc i ≫ (h.iso i hi).hom = S.proj i :=
  have := h.top i hi.le
  IsIso.hom_inv_id_assoc _ _

lemma offset (h : S.Jump p) (q) : (S.offset q).Jump (q+p) :=
  ⟨fun i hi => h.top (i-q) (by omega), fun i hi => h.bot (i-q) (by omega)⟩

lemma map {D : Type*} [Category* D] [Abelian D]
    (h : S.Jump p) (H : C ⥤ D) [PreservesFiniteLimits H] [PreservesFiniteColimits H] :
    (S.map H).Jump p := by
  constructor
  · intro i hi; have := h.top i hi
    change IsIso (H.map (S.inc i))
    infer_instance
  · exact fun i hi => H.map_isZero (h.bot i hi)

end Jump
end BSD.SharedCat.Tail

end OAI.NumberTheory.BirchSwinnertonDyer
