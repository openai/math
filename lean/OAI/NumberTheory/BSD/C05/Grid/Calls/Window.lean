module

public import OAI.NumberTheory.BSD.Cat.Arrow.Rank
public import OAI.NumberTheory.BSD.Cat.Compose
import OAI.NumberTheory.RankCircuits.Cash.Field

/-!
# Pencil windows at a pair of raised widths

Besides elementary Euler calculus this file proves `transfer`: controlling
the realization deficit h⁰ − Euler(competitor) on an interval B/A via
a presentation on a subquotient W/J of a bigger object V, with competitor P
in V. The errors are the length lost by passage from V to W, and h¹ of a
cover of J.

All calculations are on cuts in fixed ambient presentations.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.C05.Calls

/-- Two positions in one pencil window, with the pencil differential. -/
structure Window (C : Stage) where
  lo : C.Obj
  hi : C.Obj
  d : lo ×ₒ lo ⟶ₒ hi

namespace Window

variable {C : Stage} (X : Window C)

structure Map (Y : Window C) where
  lo : X.lo ⟶ₒ Y.lo
  hi : X.hi ⟶ₒ Y.hi
  comm : hi ∘ₒ X.d = Y.d ∘ₒ lo.prodMap lo

abbrev Pair := X.lo.Cut × X.hi.Cut

def dm (U : X.Pair) : X.hi.Cut := X.d.map (U.1.prod U.1)
def Closed (U : X.Pair) : Prop := X.dm U ≤ U.2

/-- Euler of a pair modulo another pair. -/
def e (U D : X.Pair) : ℝ := 2 * gap U.1 D.1 - gap U.2 D.2

def h0 (U D : X.Pair) : ℝ := 2 * gap U.1 D.1 - gap (X.dm U) D.2

def h1 (U D : X.Pair) : ℝ := gap U.2 D.2 - gap (X.dm U) D.2

theorem e_eq (U D : X.Pair) : X.e U D = X.h0 U D - X.h1 U D := by
  cash unfold [e, h0, h1]

theorem e_bot (U : X.Pair) : X.e U ⊥ = 2 * len U.1 - len U.2 := by simp [e, gap]
theorem h0_bot (U : X.Pair) : X.h0 U ⊥ = 2 * len U.1 - len (X.dm U) := by simp [h0, gap]

theorem e_sup (U D : X.Pair) : X.e U D + X.e D ⊥ = X.e (U ⊔ D) ⊥ := by
  rw [e_bot, e_bot, e, gap_eq_sup, gap_eq_sup, Prod.fst_sup, Prod.snd_sup]
  cash

variable {X}

theorem e_of_le {U D : X.Pair} (h : D ≤ U) :
    X.e U D = X.e U ⊥ - X.e D ⊥ := by
  rw [eq_sub_iff_add_eq, X.e_sup, sup_eq_left.mpr h]

private theorem sq_gap {A : C.Obj} (u v : A.Cut) :
    gap (u.prod u) (v.prod v) = 2 * gap u v := by
  have t : u.prod u ⊓ v.prod v = (u ⊓ v).prod (u ⊓ v) := by
    ext
    exact and_and_and_comm
  rw [gap, t, Cut.len_prod, Cut.len_prod, gap]
  cash

namespace Closed
variable {U D : X.Pair}

theorem h0_eq (h : X.Closed D) (U : X.Pair) :
    X.h0 U D = gap (U.1.prod U.1 ⊓ X.d.comap D.2) (D.1.prod D.1) := by
  rw [h0, dm, Hom.gap_map, ← sq_gap, gap, gap, gap, inf_assoc,
    inf_eq_right.mpr ((X.d.gc _ _).mp h)]
  cash

theorem h0_nonneg (h : X.Closed D) (U : X.Pair) : 0 ≤ X.h0 U D := by
  rw [h.h0_eq]; exact gap_nonneg ..

theorem h0_mono (h : X.Closed D) {V : X.Pair} (le : U ≤ V) : X.h0 U D ≤ X.h0 V D := by
  rw [h.h0_eq, h.h0_eq]
  refine gap_mono_left (inf_le_inf ?_ le_rfl) _
  intro _ hx
  exact ⟨le.1 hx.1, le.1 hx.2⟩

theorem h1_eq (h : X.Closed U) (D : X.Pair) :
    X.h1 U D = gap U.2 (X.dm U ⊔ D.2) := by
  rw [h1, gap_eq_sup, gap_eq_sup, gap_eq_sup, ← sup_assoc, sup_eq_left.mpr h]
  cash

theorem h1_nonneg (h : X.Closed U) (D : X.Pair) : 0 ≤ X.h1 U D := by
  rw [h.h1_eq]; exact gap_nonneg ..

theorem h1_le_bot (h : X.Closed U) (D : X.Pair) : X.h1 U D ≤ X.h1 U ⊥ := by
  rw [h.h1_eq, h.h1_eq]
  exact gap_anti_right _ (sup_le_sup le_rfl bot_le)

end Closed

theorem e_bound {U B D : X.Pair} (hD : X.Closed D) (hU : X.Closed U) (le : U ≤ B) :
    X.e U D ≤ X.h0 B D := by
  rw [X.e_eq]
  exact (sub_le_self _ (hU.h1_nonneg D)).trans (hD.h0_mono le)

variable {Y : Window C}

namespace Map
variable (f : X.Map Y)

def map (U : X.Pair) : Y.Pair := (f.lo.map U.1, f.hi.map U.2)

def comap (D : Y.Pair) : X.Pair := (f.lo.comap D.1, f.hi.comap D.2)

theorem dm_map (U : X.Pair) : Y.dm (f.map U) = f.hi.map (X.dm U) := by
  have t : (f.lo.prodMap f.lo).map (U.1.prod U.1) =
      (f.lo.map U.1).prod (f.lo.map U.1) := by
    ext ⟨a,b⟩
    rw [Hom.mem_map, Cut.mem_prod, Hom.mem_map, Hom.mem_map]
    constructor
    · rintro ⟨⟨c,d⟩,⟨hc,hd⟩,e⟩
      exact ⟨⟨c,hc,congrArg Prod.fst e⟩, ⟨d,hd,congrArg Prod.snd e⟩⟩
    · rintro ⟨⟨c,hc,ec⟩,⟨d,hd,ed⟩⟩
      exact ⟨(c,d),⟨hc,hd⟩,Prod.ext ec ed⟩
  rw [dm, dm, ← Hom.comp_map, f.comm, Hom.comp_map, t]; rfl

theorem map_inf_comap (U : X.Pair) (D : Y.Pair) :
    f.map (U ⊓ f.comap D) = f.map U ⊓ D :=
  Prod.ext (Hom.map_inf_comap ..) (Hom.map_inf_comap ..)

theorem e_map (U : X.Pair) (D : Y.Pair) : Y.e (f.map U) D = X.e U (f.comap D) := by
  simp only [e, map, Hom.gap_map, comap]

theorem h0_map (U : X.Pair) (D : Y.Pair) : Y.h0 (f.map U) D = X.h0 U (f.comap D) := by
  rw [h0, f.dm_map]
  simp only [map, Hom.gap_map, h0, comap]

theorem h1_map (U : X.Pair) (D : Y.Pair) : Y.h1 (f.map U) D = X.h1 U (f.comap D) := by
  rw [h1, f.dm_map]
  simp only [map, Hom.gap_map, h1, comap]

end Map

theorem Closed.map {U : X.Pair} (h : X.Closed U) (f : X.Map Y) :
    Y.Closed (f.map U) := by
  rw [Closed, f.dm_map]
  exact f.hi.map_mono h

private theorem gap_congr {A : C.Obj} {u k d d' : A.Cut}
    (huk : u ≤ k) (eq : k ⊓ d = k ⊓ d') :
    gap u d = gap u d' := by
  rw [gap, gap, ← inf_eq_left.mpr huk, inf_assoc, eq, inf_assoc]

theorem e_congr {U K D D' : X.Pair} (le : U ≤ K) (eq : K ⊓ D = K ⊓ D') :
    X.e U D = X.e U D' := by
  rw [e, gap_congr le.1 (congrArg Prod.fst eq), gap_congr le.2 (congrArg Prod.snd eq)]
  rfl

theorem Closed.h0_congr {K D D' : X.Pair} (h : X.Closed K) (eq : K ⊓ D = K ⊓ D') :
    X.h0 K D = X.h0 K D' := by
  rw [h0, gap_congr le_rfl (congrArg Prod.fst eq), gap_congr h (congrArg Prod.snd eq)]
  rfl

private theorem gap_slice {A : C.Obj} (u j p : A.Cut) :
    gap (u ⊓ (p ⊔ j)) j =
      len p + gap j p - len j - gap p (u ⊔ j) := by
  have a : gap (u ⊓ (p ⊔ j)) j = gap u j - gap u (p ⊔ j) := by
    rw [gap, inf_assoc, inf_eq_right.mpr (show j ≤ p ⊔ j from le_sup_right), gap, gap]
    cash
  rw [a, gap_eq_sup, gap_eq_sup, gap_eq_sup, gap_eq_sup,
    sup_left_comm u p j, sup_comm j p]
  cash

theorem e_slice (U J P : X.Pair) :
    X.e (U ⊓ (P ⊔ J)) J =
      X.e P ⊥ + X.e J P - X.e J ⊥ - X.e P (U ⊔ J) := by
  rw [e_bot, e_bot]
  simp only [e, Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf, gap_slice]
  cash

theorem e_sup_left (U D : X.Pair) : X.e (U ⊔ D) D = X.e U D := by
  simp only [e, Prod.fst_sup, Prod.snd_sup, gap_sup]

theorem h0_add_e_le {U J V : X.Pair} (hj : X.Closed J) (hv : X.Closed V)
    (huv : U ≤ V) (hjv : J ≤ V) :
    X.h0 U J + X.e J ⊥ ≤ X.h0 V ⊥ := by
  cash only [hj.h0_mono huv, hv.h1_le_bot J, e_of_le hjv, X.e_eq V J, X.e_eq V ⊥]

theorem Map.neg_e_le_h1 {L : X.Pair} {P : Y.Pair} (f : X.Map Y) (hl : X.Closed L)
    (hp : Y.Closed P) :
    -Y.e (f.map L) P ≤ X.h1 L ⊥ := by
  rw [e_eq, f.h1_map]
  cash only [hp.h0_nonneg (f.map L), hl.h1_le_bot (f.comap P)]

variable {Z S : Window C}

/-- Approximation gap transfer.

Bundle K in X gives a presentation of B/A in S, and embeds modulo
denominators into V/J in Z; L in Y covers J. A competitor P in V
maps back to a competitor `Q` in B/A. The deficit h⁰ − Euler(competitor)
is at most the analogous deficit in V plus two error terms.
-/
theorem transfer {K : X.Pair} {L : Y.Pair} {V J P : Z.Pair} {A B Q : S.Pair}
    (i : X.Map Z) (j : Y.Map Z) (p : X.Map S)
    (hk : X.Closed K) (hl : Y.Closed L) (hv : Z.Closed V)
    (hp : Z.Closed P) (hpv : P ≤ V)
    (hi : i.map K ≤ V) (hj : J ≤ V)
    (hj_eq : J = j.map L) (hb : B = p.map K)
    (match_ : K ⊓ p.comap A = K ⊓ i.comap J)
    (hq : Q = p.map (K ⊓ i.comap (P ⊔ J)) ⊔ A) :
    S.h0 B A - S.e Q A ≤
      Z.h0 V ⊥ - Z.e P ⊥ + Y.h1 L ⊥ + 2 * gap V.1 (i.map K ⊔ J).1 := by
  have c : Z.Closed J := hj_eq.symm ▸ hl.map j
  have v : Z.e P (i.map K ⊔ J) ≤ 2 * gap V.1 (i.map K ⊔ J).1 := by
    rw [e]
    cash only [gap_mono_left hpv.1 (i.map K ⊔ J).1, gap_nonneg P.2 (i.map K ⊔ J).2]
  have w : -Z.e J P ≤ Y.h1 L ⊥ := hj_eq.symm ▸ j.neg_e_le_h1 hl hp
  rw [hb, p.h0_map, hk.h0_congr match_, ← i.h0_map,
    hq, e_sup_left, p.e_map, e_congr inf_le_left match_, ← i.e_map, i.map_inf_comap, e_slice]
  cash only [v, w, h0_add_e_le c hv hi hj]

variable {B A : X.Pair}

/-- Comparing with the actual kernel length for the induced window on an interval. -/
theorem h0_eq_len_ker
    (d : (A.1.interval B.1 ×ₒ A.1.interval B.1) ⟶ₒ A.2.interval B.2)
    (comm :
      (A.2.proj.map B.2).incl ∘ₒ d ∘ₒ (A.1.cls B.1).prodMap (A.1.cls B.1) =
        A.2.proj ∘ₒ X.d ∘ₒ B.1.incl.prodMap B.1.incl) :
    X.h0 B A = len d.ker := by
  have surj : Function.Surjective ((A.1.cls B.1).prodMap (A.1.cls B.1)) := by
    rintro ⟨x,y⟩
    obtain ⟨a,rfl⟩ := A.1.cls_surjective B.1 x
    obtain ⟨b,rfl⟩ := A.1.cls_surjective B.1 y
    exact ⟨(a,b), rfl⟩
  have ran : (B.1.incl.prodMap B.1.incl).range = B.1.prod B.1 := by
    ext ⟨x,y⟩
    rw [Hom.mem_range, Cut.mem_prod]
    constructor
    · rintro ⟨⟨a,b⟩,e⟩
      cases e
      exact ⟨a.2,b.2⟩
    · rintro ⟨hx,hy⟩
      exact ⟨(⟨x,hx⟩,⟨y,hy⟩),rfl⟩
  rw [h0, two_mul, Hom.len_ker_eq_sub, vol_prod, Cut.vol_interval,
    ← Hom.rk_comp_of_surjective d surj,
    ← Hom.rk_comp_of_injective (A.2.proj.map B.2).incl_injective,
    comm, ← Hom.assoc, Hom.rk_comp, ran, Hom.comp_map, Cut.len_proj_map]
  rfl

end Window
end OAI.NumberTheory.BSD.C05.Calls
