module

public import OAI.NumberTheory.Langlands.LatticeModifications.CoatMat

/-!
# Split pads

Display a mounted packet intrinsically as an ambient projector and
an arrow back. These data can be chosen before evaluation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista
open LatticeModifications
open scoped Ac

section

variable {C D : Ac.{0}}

/-- Two arrows exhibiting a mount. A pad fitting q gives a projector onto
q.hi (`pad`) and an extension of q to the ambient object (`read`). -/
structure Pad (X Y : C) where
  pad : Mor X X
  read : Mor X Y

namespace Pad

variable {X Y : C}

abbrev map (p : Pad X Y) (F : AF C D) : Pad (F X) (F Y) :=
  ⟨F.map p.pad, F.map p.read⟩

variable [Abel C]

def lift (p : Pad X Y) (s : Sb Y) := p.pad.range ⊓ p.read.pull s

structure Fits (p : Pad X Y) (q : Sq X Y) : Prop where
  fix {x y} : q.has x y → p.pad x = x
  reads (x) : q.has (p.pad x) (p.read (p.pad x))

theorem Fits.pull {p : Pad X Y} {q : Sq X Y} (h : p.Fits q) (s) :
    q.pull s = p.lift s := by
  ext x
  simp only [lift, Sq.mem_pull, Sb.mem_inf, Mor.mem_range, Mor.mem_pull]
  constructor
  · rintro ⟨y, hy, e⟩
    refine ⟨⟨x,h.fix e⟩, ?_⟩
    have r := h.reads x
    rw [h.fix e] at r
    rw [q.uniq r e]
    exact hy
  · rintro ⟨⟨x,rfl⟩,hy⟩
    exact ⟨_,hy,h.reads x⟩

end Pad

variable {ι : Type*} [Finite ι] {X Y : ι → C}
variable (a : BiproData X) (b : BiproData Y)

def diagonal (f : ∀ i, Mor (X i) (Y i)) :=
  a.iso.hom ≫ₐ bipro.map f ≫ₐ b.iso.inv

theorem diagonal_proj (f i) :
    diagonal a b f ≫ₐ b.proj i = a.proj i ≫ₐ f i := by
  rw [diagonal, Mor.seq_assoc, Mor.seq_assoc, b.iso_inv_proj, bipro.map_proj, ← Mor.seq_assoc,
    a.iso_hom_proj]

/-- Sum pads in any chosen biproduct coordinates. -/
def stack (p : ∀ i, Pad (X i) (Y i)) : Pad a.obj b.obj :=
  ⟨diagonal a a (fun i => (p i).pad), diagonal a b (fun i => (p i).read)⟩

variable [Abel D]

private theorem project (F : AF C D) (f i) (x) :
    (F.mapBipro b).proj i (F.map (diagonal a b f) x) =
      F.map (f i) ((F.mapBipro a).proj i x) := by
  unfold AF.mapBipro
  dsimp
  rw [← Mor.seq_apply, ← Mor.seq_apply, ← AF.map_seq, diagonal_proj, AF.map_seq]

theorem stack_fits (F : AF C D)
    {p : ∀ i, Pad (X i) (Y i)} {q : ∀ i, Sq (F (X i)) (F (Y i))}
    (h : ∀ i, ((p i).map F).Fits (q i)) :
    ((stack a b p).map F).Fits (bundle (F.mapBipro a) (F.mapBipro b) q) := by
  constructor
  · intro x y he
    erw [bundle_has (F.mapBipro a) (F.mapBipro b) q] at he
    apply bundle_ext (F.mapBipro a)
    intro i
    exact (project a a F (fun i => (p i).pad) i x).trans ((h i).fix (he i))

  · intro x
    erw [bundle_has (F.mapBipro a) (F.mapBipro b) q]
    intro i
    dsimp only [Pad.map, stack]
    erw [project a b, project]
    exact (h i).reads _

end

section

variable {C D : Ac.{0}} [Abel D] {X Y Z : C}
  (p : Mor X Z) (i : Mor Y Z)
  (s : Mor Z X) (r : Mor Z Y)
  (hp : s ≫ₐ p = aid _) (hi : i ≫ₐ r = aid _)

def identityPad : Pad X X := ⟨aid _, aid _⟩

/-- The split-cospan formula. Pad by subtracting the excursion outside
the gear summand, lifted back along s. -/
def splitPad : Pad X Y :=
  ⟨aid X + (p ≫ₐ r ≫ₐ i - p) ≫ₐ s, p ≫ₐ r⟩

include hp hi in
theorem splitPad_fits (F : AF C D) (e m) :
    ((splitPad p i s r).map F).Fits (Coat.cospan (F.map p) (F.map i) e m) := by
  have ep (z) : F.map p (F.map s z) = z := by
    rw [← Mor.seq_apply, ← AF.map_seq, hp, AF.map_aid, Mor.aid_apply]
  have ei (y) : F.map r (F.map i y) = y := by
    rw [← Mor.seq_apply, ← AF.map_seq, hi, AF.map_aid, Mor.aid_apply]
  constructor
  · intro x y h
    rw [Coat.cospan_has] at h
    simp [splitPad, ← h, ei]
  · intro x
    rw [Coat.cospan_has]
    simp [splitPad, ep, ei]

end

section

variable {N : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
  {R : Graded N G} (c : Coat R)

def panelPad (X g) :=
  splitPad (X ◁ₐ c.π.app g) (X ◁ₐ c.i.app g) (X ◁ₐ c.σ g) (X ◁ₐ c.ρ g)

theorem panelPad_fits {C : Ac.{0}} [Abel C] (F : AF N C) (X g) :
    ((panelPad c X g).map F).Fits (c.chart F X g) := by
  apply splitPad_fits
  · rw [← wl_seq, c.σπ, tMap_aid]
  · rw [← wl_seq, c.iρ, tMap_aid]

/-- Pad for the packet. Takes a choice of ambient sum, such as the one
used by an Adder. -/
def packetPad (p : Pkt N G)
    (a : BiproData (fun i => (p.term i).aux ⊗ₒ c.B.v (p.term i).g)) :
    Pad a.obj (p.val R) :=
  stack a (biproData _) (fun i => panelPad c (p.term i).aux (p.term i).g)

end

variable {b : Bench} {G : Type} [AddCommGroup G] {R : Graded b.N G}
  {c : Coat R} {d : c.Ink b.A} (v : d.Adder) {H : Heart} (e : b.Eye H)

theorem packetPad_fits (p : Pkt b.N G) :
    ((packetPad c p (v.sum _ _)).map e.eval).Fits (v.packet e p).q :=
  stack_fits (v.sum _ _) (biproData _) e.eval fun _ => panelPad_fits ..

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista
