module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Origin
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Tight

/-!
# Unary width laws

Key dictionary for the unary variants of SW S, X.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam

open Filter Topology
open scoped ENNReal
open ENNReal (ofReal)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} (F : Fam B.D)

open Model

/-- Unary theory. The family lattice has a second width as a spectator;
the unary length uses the post pair with second width fixed at 1.
Denominators are nonnegative pure-axis divisors (or off-axis degree zero,
which yields exactly the same system). -/
structure UnaryLaws (i : Bool) : Prop where
  pole_of_axis {a} : 0 ≤ a → Pole i (B.ax i a)
  pole_to_axis {p} : Pole i p → ∃ a, 0 ≤ a ∧
    B.D.deg p = B.D.deg (B.axis i a) ∧ F.cut p = F.cut (B.ax i a) ∧
    F.line p.val = F.line (B.axis i a)
  cut {p u} : Pole i p → F.Straight i u →
    F.Straight i (F.cut p u) ∧ F.Straight i (F.cut (-p) u)
  bounded {u} : F.Straight i u → F.Small u
  sup {u v} : F.Straight i u → F.Straight i v → F.Straight i (u ⊔ v)
  joins {α : Type} {u : α → F} : (∀ k, F.Straight i (u k)) →
    F.Narrow i (⨆ k, u k) → F.Straight i (⨆ k, u k)
  meets {α : Type} [Nonempty α] {u : α → F} :
    (∀ k, F.Straight i (u k)) → F.Straight i (⨅ k, u k)
  bot : F.Straight i ⊥

  reflect {u v} : F.Straight i u → F.Straight i v → (∀ a, F.len i a u v = 0) → u ≤ v
  rank {u v} : F.Straight i u → F.Straight i v →
    Tendsto (fun a => (F.len i a u v).toReal / a) atTop (𝓝 (gap (F.gen u) (F.gen v)))
  quotient {u v} : F.Straight i u → F.Straight i v → F.Broad i v →
    (u ≤ F.bd v ↔ Tendsto (fun a => (F.len i a u v).toReal) atTop (𝓝 0))
  model_of {u} (h : F.Straight i u) (k : F.Broad i u) :
    (Model.of u h.narrow.small k.large).OneDim i
  largest {M : F.Model} : M.OneDim i → F.Straight i M.val ∧ F.Broad i M.val
  free : F.free.OneDim i
  line {p} : Pole i p → (F.line p.val).OneDim i ∧ (F.line (-p : B.D)).OneDim i
  directed {p q} {M : F.Model} : Pole i p → Pole i q → M.OneDim i → ∀ t : ℝ,
    ∃ r, Pole i r ∧ p ≤ r ∧ q ≤ r ∧ M ≤ F.line r.val ∧ t ≤ B.D.deg r i

  completion : closure {x | F.Single i x} = {x | F.Thin i x}
  single (x) : F.Single i x ↔ F.Thin i x ∧ F.Actual x
  saturation {u x} : F.Straight i u → F.Thin i x →
    F.Straight i (F.singleRep i u x) ∧ F.singleRep i u x = u ⊓ F.rep x
  intercept {x} {M : F.Model} : F.Single i x → M.OneDim i →
    Tendsto (fun a => (F.len i a (F.singleRep i M.val x) ⊥ : EReal) - ↑(rk x * a))
      atTop (𝓝 (M.axis i x))
  finite (x) (M : F.Model) : F.ClearCut i x ↔ F.Thin i x ∧ M.axis i x ≠ ⊥
  actual {x} : F.ClearCut i x → F.Single i x ∧ F.Good x
  charge {x} {M : F.Model} : F.ClearCut i x → M.charge i x = M.axis i x

  piece {M T : F.Model} {x y} : M.OneDim i → T.OneDim i → M ≤ T →
    F.Thin i x → F.Thin i y →
    (M.inflate T x).OneDim i ∧ ∀ a, M.unaryPiece i T x y a = M.piece T x y (wp i a 1)
  hilbert {M : F.Model} {x y} (hm : M.OneDim i) (hx : F.ClearCut i x)
    (hy : F.ClearCut i y) (h : x ≤ y) (a) :
    let d := (M.axis i).slice' h
    F.ClearCut i (d.hn.ge (-a)).val ∧
    M.unaryHilb i x y a = ofReal (d.profit (-a)) ∧
     ∀ b, M.hilb x y (wp i a b) = ofReal b * M.unaryHilb i x y a

  clean {M : F.Model} : M.OneDim i → M.Clean i
  intercept_zero {M : F.Model} : M.OneDim i → M.chi = 0
  admissible {M : F.Model} : M.OneDim i → M.Admissible

variable [F.Sound] [BasicAPI] [AxisAPI] [RRAPI]
variable [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]

theorem unaryLaws (n : F.NullityFacts) (k : F.AdmFacts) (i) : F.UnaryLaws i where
  pole_of_axis := axis_pole _
  pole_to_axis h := by
    obtain ⟨a,v,e,f⟩ := h.side F
    refine ⟨a,v,e,f,?_⟩
    have g := congrArg OrderIso.symm f
    rw [cut_symm,cut_symm] at g
    simpa using line_neg_eq_of_cut F g
  cut p h := ⟨h.cut p,h.cut_neg p⟩
  bounded h := h.narrow.small
  sup := Straight.sup
  joins := Straight.iSup
  meets := Straight.iInf
  bot := F.straight_bot i
  reflect := Straight.reflect
  rank := Straight.tendsto_gen
  quotient := Straight.le_bd_iff
  model_of := Straight.oneDim
  largest h := ⟨h.straight,h.broad⟩
  free := F.free_oneDim i
  line h := ⟨h.oneDim, Straight.oneDim_val (by simpa using h.straight_scalar (F := F))
    (by simpa using h.broad (F := F))⟩
  directed p q m t := by
    obtain ⟨a,g,-,u⟩ := m.bounds
    obtain ⟨_,h,hp,hq⟩ := p.directed q
    obtain ⟨_,j,b,c⟩ := g.directed h
    obtain ⟨r,v,l,s⟩ := j.large t
    exact ⟨r,v,(hp.trans c).trans l,(hq.trans c).trans l,u.trans (F.line_mono (b.trans l)),s⟩
  completion := single_closure n
  single _ := ⟨fun h => ⟨h.thin,h.actual⟩,fun h => single_of_thin n h.1 h.2⟩
  saturation h t := ⟨h.narrow.singleRep _, le_antisymm
    (le_inf (F.singleRep_le ..) (F.singleRep_le_rep ..))
    (le_singleRep (h.inf_thin n t) inf_le_left ((F.gen_gc ..).mpr inf_le_right))⟩
  intercept h := h.intercept n
  finite x M := ⟨fun h => ⟨h.thin,h.finite_at M⟩, fun h => ⟨h.1,(M.axis_finite_iff_free ..).mp h.2⟩⟩
  actual h := ⟨h.single n,h.good n⟩
  charge h := h.charge n _ _
  piece {M T _ _} m t h x y := by
    constructor
    · exact (m.straight.sup (t.straight.inf_thin n x)).oneDim (m.broad.mono le_sup_left)
    · intro a
      unfold unaryPiece
      rw [t.tight n x, t.tight n y]
      dsimp only
      rw [← val_inflate,piece,inf_comm (T.val ⊓ _), ← inf_assoc,
        inf_eq_left.mpr ((Model.le_def ..).mp (inflate_le h _))]
  hilbert m x y h a := ⟨(m.winner n x y h a).1,
    m.unaryHilb_eq n x y h a,m.hilb_eq n x y h a⟩
  clean := OneDim.clean
  intercept_zero := OneDim.chi
  admissible := OneDim.admissible k

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam
