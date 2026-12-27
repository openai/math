module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Presentation
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

/-!
# Regions for frequency and shift bounds
-/

open Ops
open scoped Pointwise

/-- A compact convex set, possibly empty. -/
structure Foot (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] where
  pts : Set E
  compact : IsCompact pts
  convex : Convex ℝ pts

namespace Foot

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

@[ext] theorem ext {b c : Foot E} (h : b.pts = c.pts) : b = c := by cases b; cases c; congr

instance : PartialOrder (Foot E) := .lift pts (fun _ _ => ext)

instance : OrderBot (Foot E) where
  bot := ⟨∅, isCompact_empty, convex_empty⟩
  bot_le _ := Set.empty_subset _

instance [T2Space E] : SemilatticeInf (Foot E) where
  inf b c := ⟨b.pts ∩ c.pts, b.compact.inter c.compact, b.convex.inter c.convex⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter

instance [ContinuousAdd E] : Add (Foot E) where
  add b c := ⟨b.pts + c.pts, b.compact.add c.compact, b.convex.add c.convex⟩

@[simp] theorem pts_bot : (⊥ : Foot E).pts = ∅ := rfl

@[simp] theorem pts_inf [T2Space E] (b c : Foot E) : (b ⊓ c).pts = b.pts ∩ c.pts := rfl

@[simp] theorem pts_add [ContinuousAdd E] (b c : Foot E) :
    (b+c).pts = b.pts+c.pts := rfl

theorem mono {b c : Foot E} (h : b ≤ c) : b.pts ⊆ c.pts := h

def prod (b : Foot E) (c : Foot F) : Foot (E × F) :=
  ⟨b.pts ×ˢ c.pts, b.compact.prod c.compact, b.convex.prod c.convex⟩

def interval (a b : ℝ) : Foot ℝ :=
  ⟨Set.Icc a b, isCompact_Icc, convex_Icc ..⟩

variable {d : Type*}

def ofBox (b : Box d) : Foot (d → ℝ) :=
  ⟨Set.Icc b.lo b.hi, isCompact_Icc, convex_Icc ..⟩

end Foot

/-- Letters with shift bounds and relations. -/
structure Shifts (d : Type) where
  Letter : Type
  shape : Letter → Foot (d → ℝ)
  EqIdx : Type
  uses : EqIdx → Finset Letter
  rel : EqIdx → MvPolynomial Letter ℚ
  vars (e : EqIdx) : (rel e).vars ⊆ uses e

abbrev Shifts.Poly {d : Type} (P : Shifts d) := MvPolynomial P.Letter ℚ

/-- Box special case. -/
abbrev _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Presentation.shifts {d : Type} (P : Presentation d) : Shifts d where
  shape l := .ofBox (P.shift l)
  Letter := P.Letter
  EqIdx := P.EqIdx
  uses := P.uses
  rel := P.rel
  vars := P.vars

/-- Coordinates for the packets: radial first. -/
abbrev PacketSpace (d : Type) := ℝ × (d → ℝ)

/-- Shift viewed in the radial-zero hyperplane. -/
def Foot.horiz {d : Type} (s : Foot (d → ℝ)) : Foot (PacketSpace d) :=
  (Foot.interval 0 0).prod s

/-- Region for a packet. -/
structure Band (d : Type) extends Foot (PacketSpace d) where
  pos : ∀ x ∈ pts, 0 < x.1

namespace Band

variable {d : Type}

theorem inj : Function.Injective (@Band.toFoot d) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ h; congr

@[ext] theorem ext {b c : Band d} (h : b.pts = c.pts) : b = c := inj (Foot.ext h)

instance : PartialOrder (Band d) := .lift toFoot inj

instance : OrderBot (Band d) where
  bot := ⟨⊥, by simp⟩
  bot_le b := bot_le (a := b.toFoot)

instance : SemilatticeInf (Band d) where
  inf b c := ⟨b.toFoot ⊓ c.toFoot, fun x h => b.pos x h.1⟩
  inf_le_left b c := inf_le_left (a := b.toFoot) (b := c.toFoot)
  inf_le_right b c := inf_le_right (a := b.toFoot) (b := c.toFoot)
  le_inf _ _ _ := fun h k _ hx => ⟨h hx,k hx⟩

instance : Inhabited (Band d) := ⟨⊥⟩

instance : Add (Band d) where
  add b c := ⟨b.toFoot + c.toFoot, by
    rintro _ ⟨x,hx,y,hy,rfl⟩; exact add_pos (b.pos x hx) (c.pos y hy)⟩

@[simp] theorem bot_toFoot : (⊥ : Band d).toFoot = ⊥ := rfl
@[simp] theorem inf_toFoot (b c : Band d) : (b ⊓ c).toFoot = b.toFoot ⊓ c.toFoot := rfl
@[simp] theorem add_toFoot (b c : Band d) : (b+c).toFoot = b.toFoot + c.toFoot := rfl
theorem mono {b c : Band d} (h : b ≤ c) : b.pts ⊆ c.pts := h

def shift (b : Band d) (s : Foot (d → ℝ)) : Band d :=
  ⟨b.toFoot + s.horiz, by
    rintro _ ⟨x,hx,y,hy,rfl⟩; exact add_pos_of_pos_of_nonneg (b.pos x hx) hy.1.1⟩

@[simp] theorem shift_toFoot (b : Band d) (s : Foot (d → ℝ)) :
    (b.shift s).toFoot = b.toFoot + s.horiz := rfl

def make (I : NonemptyInterval ℝ) (hi : 0 < I.fst) (A : Box d) : Band d :=
  ⟨(Foot.interval I.fst I.snd).prod (.ofBox A), fun _ h => hi.trans_le h.1.1⟩

variable {I J : NonemptyInterval ℝ} {A B : Box d}
variable {hi : 0 < I.fst} {hj : 0 < J.fst}

theorem pts_make :
    (make I hi A).pts = Set.Icc I.fst I.snd ×ˢ Set.Icc A.lo A.hi := rfl

theorem make_mono (h : I ≤ J) (k : A ≤ B) :
    make I hi A ≤ make J hj B :=
  Set.prod_mono (Set.Icc_subset_Icc h.1 h.2)
    (Set.Icc_subset_Icc (Box.le_iff.mp k).1 (Box.le_iff.mp k).2)

theorem make_add : make I hi A + make J hj B ≤ make (I+J) (add_pos hi hj) (A+B) := by
  rintro _ ⟨x,⟨⟨a,b⟩,c,e⟩,y,⟨⟨f,g⟩,i,k⟩,rfl⟩
  exact ⟨⟨add_le_add a f, add_le_add b g⟩,add_le_add c i, add_le_add e k⟩

theorem make_shift : (make I hi A).shift (.ofBox B) ≤ make I hi (A+B) := by
  rintro _ ⟨x,⟨ab,c,e⟩,y,⟨⟨f,g⟩,i,k⟩,rfl⟩
  refine ⟨?_,add_le_add c i, add_le_add e k⟩
  rwa [Prod.fst_add, le_antisymm g f, add_zero]

theorem compact_subset_make {s : Set (PacketSpace d)} (hs : IsCompact s)
    (hp : ∀ x ∈ s, 0 < x.1) :
    ∃ (I : NonemptyInterval ℝ) (hi : 0 < I.fst) (A : Box d),
      s ⊆ (make I hi A).pts := by
  rcases s.eq_empty_or_nonempty with rfl | h
  · exact ⟨.pure 1,zero_lt_one,0,Set.empty_subset _⟩
  have box (f : PacketSpace d → ℝ) (hf : Continuous f) :
      ∃ I : NonemptyInterval ℝ, (∀ x ∈ s, I.fst ≤ f x ∧ f x ≤ I.snd) ∧ I.fst ∈ f '' s := by
    obtain ⟨x,hx,m⟩ := hs.exists_isMinOn h hf.continuousOn
    obtain ⟨y,hy,M⟩ := hs.exists_isMaxOn h hf.continuousOn
    exact ⟨⟨(f x,f y),m hy⟩, fun _ h => ⟨m h,M h⟩, ⟨x,hx,rfl⟩⟩
  obtain ⟨I,i,x,hx,e⟩ := box _ continuous_fst
  choose A b k using fun j => box (fun x => x.2 j) ((continuous_apply j).comp continuous_snd)
  exact ⟨I, e ▸ hp x hx, A,
    fun _ h => ⟨i _ h,fun j => (b j _ h).1, fun j => (b j _ h).2⟩⟩

theorem exists_le_make (b : Band d) :
    ∃ (I : NonemptyInterval ℝ) (hi : 0 < I.fst) (A : Box d), b ≤ make I hi A :=
  compact_subset_make b.compact b.pos

theorem directed (b c : Band d) : ∃ w : Band d, b ≤ w ∧ c ≤ w :=
  let ⟨_,_,_,h⟩ := compact_subset_make (b.compact.union c.compact)
    (fun _ hx => hx.elim (b.pos _) (c.pos _))
  ⟨_,Set.union_subset_iff.mp h⟩

end Band

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
