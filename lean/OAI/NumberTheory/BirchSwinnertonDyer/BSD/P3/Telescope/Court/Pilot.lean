module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Deck


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Court

open Stars SharedCat CategoryTheory Real

variable {ι : Type} {K : Court ι}

lemma aboard {A : K.Star} {x : Box ι Unit} (hx : x ∈ A.val.mask)
    {i} (hi : A.val.Leaf i) :
    0 < A.val.wind i () (x.t i - x.t A.val.root) ∧
      x.a i < A.val.wind i () (x.t i - x.t A.val.root) := by
  refine ⟨Aster.wind_pos_of_mem hx hi, lt_of_le_of_lt ?_ (hx.2 i hi)⟩
  exact le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (hx.1 _ A.val.root_mem).le)

structure Leg (K : Court ι) where
  i : K.Vert
  j : K.Vert
  ne : i.val ≠ j.val

variable {p : K.Plan} {d : ℝ} [LinearOrder ι]

namespace Leg
variable (L : Leg K)

/-- A two-point star. -/
def node (w : p.Shape) : K.Star :=
  ⟨⟨{L.i.val, L.j.val}, L.j, by simp, fun _ _ => w.win⟩,
    ⟨fun _ hi => by
      rcases Finset.mem_insert.mp hi with rfl|h
      · exact L.i.2
      · exact (Finset.mem_singleton.mp h).symm ▸ L.j.2,
      fun _ => mono _⟩,
    fun _ _ => w.short⟩

lemma leaf (w : p.Shape) : (L.node w).val.Leaf L.i :=
  ⟨Finset.mem_insert_self .., L.ne⟩

lemma leaf_eq {w : p.Shape} {v} (h : (L.node w).val.Leaf v) : v = L.i :=
  (Finset.mem_insert.mp h.1).resolve_right fun m => h.2 (Finset.mem_singleton.mp m)

lemma sub {w : p.Shape} {A : K.Star} (hi : L.i.val ∈ A.val.face)
    (hj : L.j.val ∈ A.val.face) : (L.node w).val.face ⊆ A.val.face :=
  Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)

lemma le {w : p.Shape} {A : K.Star} (hi : L.i.val ∈ A.val.face) (hj : A.val.root = L.j)
    (hh : A.val.wind L.i () ≤ w.win) : L.node w ≤ A :=
  Aster.le_root (L.sub hi (hj ▸ A.val.root_mem)) hj.symm (fun v hv => by
    rw [L.leaf_eq hv]; exact fun _ => hh)

def lift (w : p.Shape) : single L.i ⟶ L.node w := homOfLE (single_le (L.leaf w).1)

lemma ctrl {w : p.Shape} {c} (h : Window.Ctrl c d w.win) :
    Aster.Ctrl c d (L.node w).val :=
  fun _ _ _ => h

lemma light (t) : Light (L.node (p.pair t)) := by
  intro i hi
  rw [L.leaf_eq hi]
  exact p.pair_mass t L.i.2

lemma aux_delay (right) :
    (single L.i).val.Delay 1 (L.node (p.aux right)).val :=
  fun _ hx => (p.aux_time (aboard hx (L.leaf _)).1).1.le

end Leg

/-! ### The hop triangle -/

structure Triangle (K : Court ι) where
  L : Leg K
  h : K.Vert
  ih : L.i.val ≠ h
  hj : h.val ≠ L.j

namespace Triangle
variable (T : Triangle K)

def prev : Leg K := ⟨T.L.i,T.h,T.ih⟩
def side : Leg K := ⟨T.h,T.L.j,T.hj⟩
def swap : Triangle K := ⟨T.prev,T.L.j,T.L.ne,T.hj.symm⟩

lemma exists_triangle (L : Leg K) : ∃ T : Triangle K, T.L = L := by
  obtain ⟨h,v,m⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {L.i.val,L.j.val}) (lt_of_lt_of_le (by simp [L.ne]) K.size)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at m
  exact ⟨⟨L, ⟨h,v⟩, Ne.symm m.1, m.2⟩,rfl⟩

end Triangle

abbrev Plan.ball (p : K.Plan) (d : ℝ) := Set.Icc (-p.H) (d+p.H)

/-- One beat of length 3/2 inside the large recursive zone. -/
structure Beat (p : K.Plan) (d : ℝ) where
  hd : 0 ≤ d
  s : ℝ
  t : ℝ
  add : t = s + 3/2
  bot : p.B ≤ s
  top : t ≤ d+p.H

omit [LinearOrder ι] in
lemma habitat (K : Court ι) : Habitat K.base K.short :=
  (Domain.short _ K.pos).habitat

namespace Beat
variable (b : Beat p d)

omit [LinearOrder ι] in
lemma hs : b.s ∈ p.ball d :=
  ⟨by linarith [p.large,p.inside,b.bot], by linarith [b.top,b.add]⟩

omit [LinearOrder ι] in
lemma ht : b.t ∈ p.ball d :=
  ⟨by linarith [b.hs.1,b.add], b.top⟩

variable (T : Triangle K)

def scan : Scan K.base K.short p.c d :=
  ⟨K.habitat, T.L.node (p.pair b.t), T.L.i, T.L.leaf _,
    T.L.ctrl (p.pair_ctrl b.hd b.ht), p.u, p.cut b.hd le_rfl⟩

def cut : Cut K.short (p.c+1) d :=
  (b.scan T).cutAux b.hd (b.t+p.u) b.t le_rfl

variable (r : Bool)

def lo := if r then b.t else -p.c
def hi := if r then d+p.c else b.t+p.u
def kid := (b.scan T).sub (b.lo r) (b.hi r)

def toKid : T.L.node (p.pair b.t) ⟶ b.kid T r := homOfLE ((b.scan T).trim ..).le

lemma kid_ctrl : Aster.Ctrl (p.c+1) d (b.kid T r).val :=
  (b.scan T).ctrl b.hd _ _

lemma iLeaf : (b.kid T r).val.Leaf T.L.i := T.L.leaf (p.pair b.t)

lemma narrow {x} (hx : x ∈ (b.kid T r).val.mask) :
    |x.t T.L.i - x.t T.L.j - (b.t + p.offset r)| ≤ 13*p.u ∧ x.a T.L.i < (p.pair b.t).h := by
  obtain ⟨w,a⟩ := aboard ((leOfHom (b.toKid T r)).2 hx) (T.L.leaf (p.pair b.t))
  let y := x.t T.L.i - x.t T.L.j
  refine ⟨?_, a.trans_le ((p.pair b.t).bound y)⟩
  have span : |y-b.t| ≤ 24*p.u :=
    ((p.pair b.t).supp w).trans (by dsimp [Plan.pair]; linarith)
  have z := (aboard hx (b.iLeaf T r)).1
  have eq : (b.kid T r).val.wind T.L.i = _ := (b.scan T).sub_wind _ _
  rw [eq] at z
  have rg : y ∈ Set.Ioo (b.lo r - p.u) (b.hi r + p.u) := ((b.scan T).pane_pos z).2
  change |y - _| ≤ _
  rcases abs_le.mp span with ⟨e,g⟩
  rcases rg with ⟨f,h⟩
  apply abs_le.mpr
  cases r <;> simp only [lo,hi,Plan.offset,Bool.false_eq_true,↓reduceIte] at f h ⊢ <;>
    constructor <;> linarith [p.pos]

/-- Insert the auxiliary leaf. -/
def wire : Insertion K.short {T.h.val} where
  base := (b.kid T r).val
  w _ _ := (p.aux r).win
  disjoint := Finset.disjoint_singleton_right.mpr (by
    change T.h.val ∉ ({T.L.i.val,T.L.j.val} : Finset _)
    simpa using And.intro T.ih.symm T.hj)
  good s hs := by
    refine ⟨⟨fun i hi => ?_, fun _ => mono _⟩, fun i hi => ?_⟩
    · rcases (Aster.mem_put ..).mp hi with e|e
      · exact (b.kid T r).property.1.1 e
      rw [Finset.mem_singleton.mp (hs e)]
      exact T.h.2
    rw [Aster.put_wind]
    split
    · exact (p.aux r).short
    next h =>
      exact (b.kid T r).property.2 i ⟨((Aster.mem_put ..).mp hi.1).resolve_right h,hi.2⟩

lemma paid : Excess K.b (p.c+1) d (b.wire T r) where
  ctrl s := by
    intro i hi g
    change Window.Ctrl _ _ (((b.wire T r).base.put _ _).wind i g)
    rw [Aster.put_wind]
    split
    · exact (p.aux_ctrl b.hd r).mono (by linarith) (by linarith)
    next h => exact b.kid_ctrl T r i ⟨((Aster.mem_put ..).mp hi.1).resolve_right h,hi.2⟩ _
  const _ _ _ := rfl
  mass _ h := p.aux_mass b.hd (by linarith) r (by rw [Finset.mem_singleton.mp h]; exact T.h.2)

def triple : K.Star := (b.wire T r).stars.obj ⟨_,le_rfl⟩

lemma triple_ctrl : Aster.Ctrl (p.c+1) d (b.triple T r).val :=
  (b.paid T r).ctrl ⟨_,le_rfl⟩

omit [LinearOrder ι] in
lemma pin : AddsFr T.h.val (J := {T.h.val}) ⟨∅,Finset.empty_subset _⟩ ⟨_,le_rfl⟩ :=
  ⟨Finset.notMem_empty _, fun {x} => by simp⟩

def insert : b.kid T r ⟶ b.triple T r :=
  (b.wire T r).stars.map (pin T).hom

lemma has_h : T.h.val ∈ (b.triple T r).val.face :=
  (Aster.mem_put ..).mpr (.inr (Finset.mem_singleton_self _))

lemma outer : T.side.node (p.aux r) ≤ b.triple T r := by
  refine T.side.le (b.has_h T r) rfl ?_
  change ((b.wire T r).base.put _ {T.h.val}).wind T.h () ≤ _
  rw [Aster.put_wind,_root_.ite_eq_left (Finset.mem_singleton_self _)]
  exact le_rfl

/-- The bottom arrow of the hop. -/
lemma bottom : T.prev.node (p.pair b.s) ≤ b.triple T r := by
  have sub := T.prev.sub (w := p.pair b.s)
    ((leOfHom (b.insert T r)).1 (b.iLeaf T r).1) (b.has_h T r)
  refine ⟨sub, fun x hx => ⟨fun _ hi => hx.1 _ (sub hi), fun i hi => ?_⟩⟩
  rw [T.prev.leaf_eq hi]
  obtain ⟨n,ai⟩ := b.narrow T r ((leOfHom (b.insert T r)).2 hx)
  obtain ⟨pos,ah⟩ := aboard ((b.outer T r).2 hx) (T.side.leaf (p.aux r))
  have m : |x.t T.h - x.t T.L.j - (3/2 + p.offset r)| ≤ 2*p.u := p.aux_supp pos
  have h : x.a T.h ≤ p.A := ah.le.trans ((p.aux r).bound _)
  have ok : |x.t T.L.i - x.t T.h - b.s| ≤ 20*p.u := by
    rw [abs_le] at m n ⊢
    constructor <;> linarith [b.add,p.pos]
  change x.a T.L.i + exp (x.t T.h - x.t T.L.i) * x.a T.h <
    (p.pair b.s).win (x.t T.L.i - x.t T.h)
  rw [(p.pair b.s).full ok,← neg_sub]
  exact lt_of_lt_of_le (add_lt_add_of_lt_of_le ai (mul_le_mul_of_nonneg_left h (exp_pos _).le))
    (p.slack b.add b.bot (by linarith [(abs_le.mp ok).1,p.tiny]))

end Beat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Court
