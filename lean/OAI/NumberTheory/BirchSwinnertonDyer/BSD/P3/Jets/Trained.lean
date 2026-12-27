module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Comparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Fit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CanvasModel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Pin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sheet.SheetBasic

/-!
# Global comparison contract

We call a theatre `Trained u` if its geometric jets are regular and if it
matches the literal model along the factorial-scale ultrafilter `u` for any
finite family of distinct geometric pencil slots. Matching means a
`Correspondence` between cuts on two wires of equal width that pairs

* the ramps of depth at places (pins)
* jets

and therefore pairs derived cuts using the operations of that API.
Lengths scale by the profile-independent `factor` of the theatre.
The two profiles themselves need not agree.

In fact regularity follows from matching and the literal estimates.
Local comparison is a consequence; it is not part of this hypothesis.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets

open BSD.P2 BSD.SharedCat
open Count _root_.CategoryTheory CategoryTheory

structure Program (ι : Type) where
  s : ι → PencilSlot
  inj : Function.Injective s
  fit : ∀ i, (s i).P.Fit

variable {ι : Type}

namespace Program
variable (A : Program ι)

abbrev P (i : ι) := (A.s i).P
abbrev a (i : ι) := (A.s i).a
abbrev index (i : ι) (b : (A.P i).Point) : JetIndex := ⟨A.s i,b⟩

theorem pos (i : ι) : 0 < A.a i := (A.s i).pos

def emb : ι ↪ PencilSlot := ⟨A.s,A.inj⟩

/-- Canvas normalized for this program. -/
abbrev canvas [Finite ι] (u : Factorial) (F : Level) : Canvas :=
  ⟨u,F,Canvas.volume A.a,Canvas.volume_pos A.pos⟩

/-- One-slot program. -/
abbrev single (s : PencilSlot) (h : s.P.Fit) : Program Unit where
  s _ := s
  inj := Function.injective_of_subsingleton _
  fit _ := h

variable [Fintype ι] [DecidableEq ι] (u : Factorial) (F : Level)

abbrev coords := (A.canvas u F).coords A.P A.a
abbrev obj (p : Pole) := (A.canvas u F).obj A.P A.a p
abbrev jet (p : Pole) (i : ι) (b : (A.P i).Point) :=
  ((A.canvas u F).jetScore A.P A.a p i b).level

theorem volume_coords : (A.coords u F).volume = 1 / F.degree := by
  have ha : 0 ≤ A.a := fun i => (A.pos i).le
  rw [coords, Canvas.volume_coords, posPart_of_nonneg ha,
    mul_comm, ← div_div, div_self (A.canvas u F).c_pos.ne']

theorem len_obj (p) : len (A.obj u F p) = p.width⁺ := by
  have ha : 0 ≤ A.a := fun i => (A.pos i).le
  rw [obj, Canvas.len_obj, posPart_of_nonneg ha,
    div_self (A.canvas u F).c_pos.ne', one_mul]

end Program

universe v w
variable [Fintype ι] [DecidableEq ι]
variable {C : Type w} [Category.{v} C] [Abelian C] [Length C]
variable {K : ProCompletion C}

namespace Theatre

theorem rebate (q : Pole) {d : Pole} (hd : 0 ≤ d) (t : ℝ) : q - t⁺ • d ≤ q :=
  sub_le_self _ (smul_nonneg (posPart_nonneg _) hd)

variable [Length.Complete C] (T : Theatre K)

structure GlobalComparison (u : Factorial) (A : Program ι) (F : Level) (p q : Pole)
    extends Correspondence (Subobject (A.obj u F p)) (Subobject (T.W.obj q)) where
  valid : p.Valid F
  jet (i : ι) (b : (A.P i).Point) (hb : (A.P i).GoodPoint b F) :
    flags (A.jet u F p i b) (T.jet q (A.index i b))
  pin (d : Pole) (hd : d.Valid F) (pos : 0 < d) :
    flags (fun t => roomCut (A.coords u F) F p (p - t⁺ • d))
      (fun t => T.W.cut (rebate q pos.le t))
  size_eq {X Y} (h : pair X Y) : size Y = T.factor * size X

structure Trained (u : Factorial) : Prop where
  regular (j : JetIndex) (h : j.1.P.Fit) : T.Regular j
  exists_global {ι : Type} [Fintype ι] [DecidableEq ι]
      (A : Program ι) {F : Level} {p q : Pole} (hp : p.Valid F) (e : p.width = q.width) :
    Nonempty (T.GlobalComparison u A F p q)

variable {T} {u : Factorial} {A : Program ι} {F : Level} {p q : Pole}

def Trained.global (h : T.Trained u) (A : Program ι) (hp : p.Valid F)
    (e : p.width = q.width) : T.GlobalComparison u A F p q :=
  (h.exists_global A hp e).some

namespace GlobalComparison

variable (W : T.GlobalComparison u A F p q)

theorem jet_pair (i : ι) (b : (A.P i).Point) (hb : (A.P i).GoodPoint b F) (t) :
    W.pair (A.jet u F p i b t) (T.jet q (A.index i b) t) :=
  W.level (W.jet i b hb) t

variable {J : Type*} [Finite J]

theorem family_cut {X : J → Subobject (A.obj u F p)} {j : J → JetIndex}
    {s : J → ℝ} (hx : ∀ i, W.pair (X i) (T.jet q (j i) (s i))) :
    W.pair (⨅ i, X i) (T.cut q (.family j s)) := by
  have e : T.cut q (.family j s) = ⨅ i, T.jet q (j i) (s i) := by
    apply eq_of_forall_le_iff
    simp only [Stage.le_cut_iff, Job.mem_family, forall_exists_index, forall_comm (α := JetIndex × ℝ)]
    simp
  rw [e]; exact W.iInf hx

theorem family_pair (i : J → ι) (b : ∀ k, (A.P (i k)).Point)
    (hb : ∀ k, (A.P (i k)).GoodPoint (b k) F) (s : J → ℝ) :
    W.pair (⨅ k, A.jet u F p (i k) (b k) (s k))
      (T.cut q (.family (fun k => A.index (i k) (b k)) s)) :=
  W.family_cut (fun k => W.jet_pair _ _ (hb k) _)

theorem pin_pair (d : Pole) (hd : d.Valid F) (pos : 0 ≤ d) :
    W.pair (roomCut (A.coords u F) F p (p-d)) (T.W.cut (sub_le_self q pos)) := by
  rcases pos.eq_or_lt with e|h
  · subst d
    rw [sub_zero p, roomCut_self W.valid, T.W.cut_congr _ le_rfl (sub_zero q), T.W.cut_refl]
    exact W.top
  · rw [T.W.cut_congr _ (rebate q pos 1) (by simp),
      show p-d = p-(1:ℝ)⁺ • d by simp]
    exact W.level (W.pin d hd h) 1

include W in
theorem len_eq : len (T.W.obj q) = T.factor * len (A.obj u F p) := by
  rw [← size_top, W.size_eq W.top, size_top]

variable {X Y Z : Subobject (A.obj u F p)} {X' Y' Z' : Subobject (T.W.obj q)}

theorem gap (hx : W.pair X X') (hy : W.pair Y Y') :
    dirDist X' Y' = T.factor * dirDist X Y := by
  rw [dirDist, dirDist, W.size_eq hx, W.size_eq (W.inf hx hy), mul_sub]

theorem size_sup (hx : W.pair X X') (hy : W.pair Y Y') :
    size (X' ⊔ Y') = T.factor * size (X ⊔ Y) := by
  have h := W.gap hx hy
  rw [dirDist_eq_size_sup_sub, dirDist_eq_size_sup_sub, W.size_eq hy, mul_sub] at h
  exact sub_left_inj.mp h

theorem of_sup (hx : W.pair X X') (hy : W.pair Y Y') (hz : W.pair Z Z')
    (e : Z = X ⊔ Y) :
    Z' = X' ⊔ Y' := by
  subst Z
  exact (eq_of_le_of_size_eq
    (sup_le (W.transfer hx hz le_sup_left) (W.transfer hy hz le_sup_right))
    ((W.size_sup hx hy).trans (W.size_eq hz).symm)).symm

end GlobalComparison
end Theatre
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets
