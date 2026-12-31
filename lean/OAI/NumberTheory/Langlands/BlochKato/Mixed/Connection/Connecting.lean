module

public import OAI.NumberTheory.Langlands.FRep.Strict
public import OAI.NumberTheory.Langlands.WD.Exact
import OAI.NumberTheory.Langlands.BlochKato.Mixed.Invariant
import Mathlib.Algebra.Module.SnakeLemma
import OAI.NumberTheory.Langlands.FRep.FRepSimple

/-!
# The two-term complex on a WD representation

Connecting map on the kernel of N on invariants,
defined for SES with semisimple Weil action.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Mixed.Connection

open Function Module

variable {k W : Type} [Field k] [CharZero k] [Group W] [TopologicalSpace W] [WeilDegree W]
  {A B D : WD k W}

@[expose] public section

variable (D)

abbrev S := D.r.ρ.invariants
abbrev T := (D.tate (-1)).r.ρ.invariants

/-- N on invariants, targeting the ν eigenspace. -/
def n : S D →ₗ[k] T D :=
  D.N.restrict fun x hx => by
    rw [← pow_one D.N]
    exact ((D.monodromy' 1).r.pushH0 ⟨x,hx⟩).prop

abbrev K := ↥(n D).ker
abbrev C := T D ⧸ (n D).range

variable {D}

def sMap (f : A.Hom B) : S A →ₗ[k] S B := f.r.pushH0
def tMap (f : A.Hom B) : T A →ₗ[k] T B := (f.tate _).r.pushH0

/-- `q` is the class of N on a lift of `z`: lifts exist and all give this class. -/
def Boundary (i : A.Hom B) (p : B.Hom D) (z : K D) (q : C A) : Prop :=
  (∃ y x, sMap p y = z.val ∧ tMap i x = n B y) ∧
  (∀ y x, sMap p y = z.val → tMap i x = n B y → q = (n A).range.mkQ x)

end

private theorem comm (f : A.Hom B) (x : S A) :
    tMap f (n A x) = n B (sMap f x) :=
  Subtype.ext (f.map_N' x.val)

private def kMap (f : A.Hom B) : K A →ₗ[k] K B :=
  (sMap f).restrict fun x hx => by
    rw [LinearMap.mem_ker, ← comm, LinearMap.mem_ker.mp hx, map_zero]

variable {i : A.Hom B} {p : B.Hom D} (h : WD.ShortExact i p)

include h

private theorem seq : Exact (sMap i) (sMap p) := h.r.exact_pushH0

private theorem inj : Injective (sMap i) := i.r.pushH0_injective h.injective

private theorem surj (ss : B.r.Semisimple) : Surjective (sMap p) := by
  rintro ⟨z,hz⟩
  obtain ⟨y,rfl⟩ := h.surjective z
  obtain ⟨y',hy',e⟩ := lift_inv ss p.r y hz
  exact ⟨⟨y',hy'⟩,Subtype.ext e⟩

private theorem inj' : Injective (tMap i) := inj (h.tate _)

private theorem seq' : Exact (tMap i) (tMap p) := seq (h.tate _)

private theorem seqK : Exact (kMap i) (kMap p) := by
  intro y
  constructor
  · intro hy
    obtain ⟨x,hx⟩ := (seq h y.val).mp (congrArg Subtype.val hy)
    refine ⟨⟨x,LinearMap.mem_ker.mpr (inj' h ?_)⟩,Subtype.ext hx⟩
    rw [comm,hx,map_zero]
    exact y.prop
  · rintro ⟨x,rfl⟩
    exact Subtype.ext ((seq h).apply_apply_eq_zero x.val)

public def connect (ss : B.r.Semisimple) (h : WD.ShortExact i p) : K D →ₗ[k] C A :=
  SnakeLemma.δ' _ _ _ _ _ (seq h) _ _ (seq' h)
    (LinearMap.ext (comm i)) (LinearMap.ext (comm p))
    _ (n D).exact_subtype_ker_map _ (n A).exact_map_mkQ_range
    (surj h ss) (inj' h)

public theorem boundary (ss : B.r.Semisimple) (z : K D) :
    Boundary i p z (connect ss h z) := by
  constructor
  · obtain ⟨y,hy⟩ := surj h ss z.val
    obtain ⟨x,hx⟩ := (seq' h (n B y)).mp (by rw [comm,hy]; exact z.prop)
    exact ⟨y,x,hy,hx⟩
  · intro y x hy hx
    exact SnakeLemma.δ'_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z y hy x hx

private theorem exact_connect (ss : B.r.Semisimple) :
    Exact (kMap p) (connect ss h) :=
  SnakeLemma.exact_δ'_right _ _ _ _ _ _ _ _ _ _ _ _ (n B).exact_subtype_ker_map
    _ _ _ _ _ _ _ rfl Subtype.val_injective

public theorem dim_connect (ss : B.r.Semisimple) :
    finrank k (K B) + finrank k (connect ss h).range =
      finrank k (K A) + finrank k (K D) := by
  have injK : Injective (kMap i) :=
    fun _ _ e => Subtype.ext (inj h (congrArg Subtype.val e))
  rw [← (kMap p).finrank_range_add_finrank_ker, (seqK h).linearMap_ker_eq,
    LinearMap.finrank_range_of_inj injK,
    ← (connect ss h).finrank_range_add_finrank_ker, (exact_connect h ss).linearMap_ker_eq]
  ac_rfl

omit h in
@[expose] public def cMap (f : A.Hom B) : C A →ₗ[k] C B :=
  Submodule.mapQ _ _ (tMap f) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨_, (comm f x).symm⟩)

private theorem seqC (ss : B.r.Semisimple) : Exact (cMap i) (cMap p) := by
  unfold cMap
  rw [(seq' h).exact_mapQ_iff]
  rintro _ ⟨_,x,rfl⟩
  obtain ⟨y,rfl⟩ := surj h ss x
  exact ⟨_, ⟨y,rfl⟩, comm p y⟩

public theorem connect_exact (ss : B.r.Semisimple) :
    Exact (connect ss h) (cMap i) :=
  SnakeLemma.exact_δ'_left _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (n B).exact_map_mkQ_range _ _ _ rfl (Submodule.mkQ_surjective _)

public theorem dim_coker (ss : B.r.Semisimple) :
    finrank k (C B) + finrank k (connect ss h).range =
      finrank k (C A) + finrank k (C D) := by
  have s : Surjective (tMap p) := surj (h.tate _) (ss.twist _)
  have sc : Surjective (cMap p) := by
    intro x
    obtain ⟨z,rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨y,rfl⟩ := s z
    exact ⟨(n B).range.mkQ y,rfl⟩
  rw [← (cMap i).finrank_range_add_finrank_ker, ← (cMap p).finrank_range_add_finrank_ker,
    (seqC h ss).linearMap_ker_eq, (connect_exact h ss).linearMap_ker_eq,
    LinearMap.range_eq_top.mpr sc, finrank_top]
  ac_rfl

public theorem connect_zero (ss : B.r.Semisimple) (hN : B.N = 0) : connect ss h = 0 := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨y,x,hy,_⟩ := (boundary h ss z).1
  rw [(boundary h ss z).2 y 0 hy ?_, map_zero]
  · rfl
  rw [map_zero]
  exact Subtype.ext (show _ = B.N y.val by rw [hN]; rfl)

omit h

public theorem cMap_mkQ (f : A.Hom B) (x) :
    cMap f ((n _).range.mkQ x) = (n _).range.mkQ (tMap f x) :=
  rfl

public theorem via {z : K D} {w : C A} (hw : Boundary i p z w)
    {A' B' : WD k W} {i' : A'.Hom B'} {p' : B'.Hom D}
    (f : A.Hom A') (g : B.Hom B')
    (h₁ : g.comp i = i'.comp f) (h₂ : p'.comp g = p)
    {q : C A'} (hq : Boundary i' p' z q) :
    q = cMap f w := by
  obtain ⟨y,x,hy,hx⟩ := hw.1
  rw [hw.2 y x hy hx, cMap_mkQ]
  refine hq.2 (sMap g y) _ ?_ ?_
  · rw [← hy, ← h₂]
    rfl
  · rw [← comm, ← hx]
    change tMap (i'.comp f) x = _
    rw [← h₁]
    rfl

end OAI.NumberTheory.Langlands.BlochKato.Mixed.Connection
