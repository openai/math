module

public import OAI.NumberTheory.BSD.C05.Grid.Raise.Diagram
public import OAI.NumberTheory.BSD.C05.Grid.Raise.Cols
public import OAI.NumberTheory.BSD.C05.Grid.Pad.Concrete
public import OAI.NumberTheory.BSD.C05.Grid.Diag.Lift
import OAI.NumberTheory.BSD.C05.Grid.Pad.Ops
import OAI.NumberTheory.BSD.C05.Grid.Pad.JoinLift
import OAI.NumberTheory.BSD.C04.Herm.Basic

/-!
# Raising families

We may raise a family using a brush on primary axes and its padded versions on all tiers.
The tier diagrams are exactly the diagram raises.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05

open ShaFiniteness Stage

/-! ## Label actions on families -/

variable {C : Stage} [C.Tensor]

section

variable {Λ : PadShape} {F : FamShape Λ} {G : FamShape Λ} {Y : Padding Λ C}

/-- The map on a family induced tierwise by a label from one reindexing to another,
given coherence of the labels across tiers. -/
def Family.preMap (D : Family F Y) (p q : G.Hom F)
    (hl : ∀ t, (p.tier t).lbl = (q.tier t).lbl) (a : ∀ t, (F.shape t).Lbl)
    (hs : ∀ e, F.LSplit e (a e.src) 1 (a e.dst))
    (h : ∀ t i, (F.shape t).Has ((p.tier t).vtx i) (a t) ((q.tier t).vtx i)) :
    (D.pre p).Hom (D.pre q) where
  tier t := (D.tier t).preMap _ _ (hl t) (a t) (h t)
  comm e {x y z} s := by
    rw [← Rep.map_one]
    exact D.pads.naturality e (p.vsplit e s) (q.vsplit e s) (hs e) (h _ x)
      ((Λ.shape _).has_one y) (h _ z)

end

variable {M : MarkAlg} {b α β : Type} [Finite b] [Finite α] [Finite β]
  {ok : TierPred b α β} {Y : Pad b C}

lemma WidthFam.split_pad (T : DWidth (DPair α β)) :
    Split (fun t => T.pad (t.left b α β)) :=
  fun e => by rw [DWidth.lift_pad, DWidth.pad_pad, e.trans_left]

namespace FLbl

def Split (a : (t : Tier) → FLbl M (t.axes b α β)) : Prop :=
  ∀ e : Edge, (e.pad b α β).LSplit (a e.src) 1 (a e.dst)

lemma split_pad (a : FLbl M (DPair α β)) :
    Split (fun t => a.pad (t.left b α β)) := by
  intro e
  unfold PadEdge.LSplit
  rw [PadEdge.joinLbl_one, lift_pad, pad_pad, e.trans_left]

end FLbl

namespace Family

variable (D : Fam M α β ok Y) (a : (t : Tier) → FLbl M (t.axes b α β))
    (hs : FLbl.Split a) {T U : WidthFam b α β} (ht : T.Split) (hu : U.Split)

include hs

/-- Label action as morphism between shifts. -/
def shiftMap (h : ∀ t, T t + (a t).deg = U t) :
    (D.shift T ht).Hom (D.shift U hu) :=
  D.preMap (FamShape.shift M ok T ht) (FamShape.shift M ok U hu)
    (fun _ => rfl) a hs fun t i =>
      ⟨le_rfl, show i.width + T t + (a t).deg = i.width + U t by rw [add_assoc, h]⟩

def selfShiftMap (h : ∀ t, (a t).deg = T t) : D.Hom (D.shift T ht) :=
  D.preMap (FamShape.id _) (FamShape.shift M ok T ht)
    (fun _ => rfl) a hs fun t i =>
      ⟨le_rfl, show i.width + (a t).deg = i.width + T t by rw [h]⟩

end Family

/-! ## Padding brushes -/

namespace Brush

variable {ι κ ν : Bool → Type}

section

variable [∀ c, Finite (ι c)] [∀ c, Finite (ν c)]

@[implicit_reducible] def pad (s : Brush M ι) (i : DInc ι ν) : Brush M ν where
  a := s.a.pad i
  b := s.b.pad i
  pencil := s.pencil.pad _
  P := s.P.pad i
  Q := s.Q.pad i
  deg_a := by rw [FLbl.deg_pad, s.deg_a]
  deg_b := by rw [FLbl.deg_pad, s.deg_b]
  add := by rw [← DWidth.pad_add, s.add]

end

lemma quad_pad {γ δ : Type} [Finite γ] [Finite δ]
    (A : Herm γ ℝ) (i : γ ↪ δ) (u : δ → ℝ) :
    (A.pad i).quad u = A.quad (u ∘ i) := by
  classical
  let := Fintype.ofFinite δ
  rw [← Herm.lift_pad, Herm.lift, Herm.quad_push]
  congr 1
  ext
  simp [Matrix.mulVec, dotProduct, QEmb.M_pad_apply]

open Filter

variable [∀ c, Fintype (ι c)] [∀ c, Fintype (ν c)] {J : Type*} {l : Filter J}

lemma Growth.pad {s : J → Bool → Brush M ι} {Z : DCols κ ι}
    (h : Growth s l Z) (i : DInc ι ν) :
    Growth (fun j c => (s j c).pad i) l (Z.pad i) where
  off j c := by
    change ((s _ _).P.pad _ _) = 0
    rw [DWidth.pad_apply, h.off, Herm.pad_zero]
  growth c u := by
    simp only [DCols.pad_mulVec, Brush.pad, DWidth.pad_apply, quad_pad]
    exact h.growth ..

lemma exists_growth (M : MarkAlg) [∀ c, Nonempty (ι c)]
    {r : J → ℕ} (hr : Tendsto r l atTop) (Z : DCols κ ι) :
    ∃ s : J → Bool → Brush M ι, Growth s l Z := by
  choose s off growth using Brush.exists_diverging M ι
  refine ⟨fun j c => s c (r j), fun _ _ => off _ _ _ (by simp), fun c u => ?_⟩
  by_cases h : u = 0
  · exact .inl (by rw [h, Matrix.mulVec_zero])
  · exact .inr ((growth _ _ h).comp hr)

end Brush

/-! ## Raising families -/

namespace Family

variable (D : Fam M α β ok Y)

@[implicit_reducible] def padShift (T : DWidth (DPair α β)) : Fam M α β ok Y :=
  D.shift _ (WidthFam.split_pad T)

def padShiftMap (a : FLbl M (DPair α β)) {T U : DWidth (DPair α β)}
    (h : T + a.deg = U) :
    (D.padShift T).Hom (D.padShift U) :=
  D.shiftMap _ a.split_pad _ _ fun t => by rw [FLbl.deg_pad, ← DWidth.pad_add, h]

section

variable (s : Brush M (DPair α β))

@[no_expose] private def brushEnd :
    ((D.padShift s.P).prod (D.padShift s.P)).Hom (D.padShift s.Q) :=
  (D.padShiftMap s.b (T := s.P) (by rw [s.deg_b, s.add])).comp (fst _ _) -
  (D.padShiftMap s.a (T := s.P) (by rw [s.deg_a, s.add])).comp (snd _ _)

@[no_expose] def raise [C.TensorFlat] : Fam M α β ok Y :=
  (D.brushEnd s).ker.sub

lemma raise_tier [C.TensorFlat] (t) :
    (D.raise s).tier t = (D.tier t).raise (s.pad (t.left b α β)) := by unfold raise; rfl

end

variable [C.TensorFlat] (s : Bool → Brush M (DPair α β))

def raiseBoth : Fam M α β ok Y :=
  (D.raise (s true)).raise (s false)

lemma raiseBoth_tier (t) :
    (D.raiseBoth s).tier t =
      (D.tier t).raiseBoth (fun c => (s c).pad (t.left b α β)) := by
  rw [raiseBoth, raise_tier, raise_tier]; rfl

end Family
end OAI.NumberTheory.BSD.C05
