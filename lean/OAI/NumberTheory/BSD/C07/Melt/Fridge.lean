module
public import OAI.NumberTheory.BSD.C07.Trial.Dial
public import OAI.NumberTheory.BSD.C07.Melt.RightComm
public import OAI.NumberTheory.BSD.C04.BDiag.Tensor
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Coupled
public import OAI.NumberTheory.BSD.C14.Box.PointDefs

/-!
# Thawing one or two trials

`Fridge` exposes a countable supply of trials in one restriction
family. All we need from the symmetry/limit construction is the
ability to expose a new axis (and a tensor factor, `fuel`) for one
trial or two trials. Coherence imposed only for a pair.

We only require these thawing isomorphisms at **diagonal widths**,
and compatibility there with the basic axial structure. In
particular, our main system can be axial.

`Thermos` is just a packet system with marker actions on the axes.
`Plug` tracks an inclusion of sets of axes with one distinguished
complementary axis, with an explicit padding function (to have a
definitional commuting square).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial

open RankCircuits.EC (Geo)

structure Plug (ι κ : Type) where
  emb : ι ↪ κ
  peg : κ
  ne (i) : emb i ≠ peg
  cover (j : κ) : j ∈ Set.range emb ∨ j = peg
  pad : ℚ → (ι → ℚ) → (κ → ℚ)
  pad_emb (x a i) : pad x a (emb i) = a i
  pad_peg (x a) : pad x a peg = x

variable {ι κ : Type}

namespace Plug

attribute [simp] pad_emb pad_peg

theorem pos (p : Plug ι κ) {x : ℚ} (hx : 0 < x)
    {a : ι → ℚ} (ha : ∀ i, 0 < a i) : ∀ j, 0 < p.pad x a j := by
  intro j
  rcases p.cover j with ⟨i,rfl⟩ | rfl
  · simpa using ha i
  · simpa

def single : Plug ι (ι ⊕ Unit) where
  emb := ⟨Sum.inl, Sum.inl_injective⟩
  peg := .inr ()
  ne := by simp
  cover := by
    rintro (i | ⟨⟩)
    · exact .inl ⟨_,rfl⟩
    · exact .inr rfl
  pad x a := Sum.elim a (fun _ => x)
  pad_emb _ _ _ := rfl
  pad_peg _ _ := rfl

/-- Insert over the left singleton (false). -/
def left : Plug (ι ⊕ Unit) (ι ⊕ Bool) where
  emb := ⟨Sum.elim Sum.inl (fun _ => .inr false), by
    rintro (i | i) (j | j) <;> simp⟩
  peg := .inr true
  ne := by rintro (i | i) <;> simp
  cover := by
    rintro (i | (_ | _))
    · exact .inl ⟨.inl i, rfl⟩
    · exact .inl ⟨.inr (), rfl⟩
    · exact .inr rfl
  pad y a := Sum.elim (fun i => a (.inl i))
    (fun b => cond b y (a (.inr ())))
  pad_emb _ _ := by rintro (i | ⟨⟩) <;> rfl
  pad_peg _ _ := rfl

/-- Insert over the right singleton (true). -/
def right : Plug (ι ⊕ Unit) (ι ⊕ Bool) where
  emb := ⟨Sum.elim Sum.inl (fun _ => .inr true), by
    rintro (i | i) (j | j) <;> simp⟩
  peg := .inr false
  ne := by rintro (i | i) <;> simp
  cover := by
    rintro (i | (_ | _))
    · exact .inl ⟨.inl i, rfl⟩
    · exact .inr rfl
    · exact .inl ⟨.inr (), rfl⟩
  pad y a := Sum.elim (fun i => a (.inl i))
    (fun b => cond b (a (.inr ())) y)
  pad_emb _ _ := by rintro (i | ⟨⟩) <;> rfl
  pad_peg _ _ := rfl

/-- Definitional square (two orders of thawing). -/
theorem square (x y : ℚ) (a : ι → ℚ) :
    left.pad y (single.pad x a) = right.pad x (single.pad y a) := rfl

end Plug

open ShaFiniteness Stage Obj

variable [RFClosed]

structure Thermos (S : ArithSys) (E : Geo) (ι : Type) [Finite ι] where
  pkt : PacketSys S E ι
  marks : Marks pkt E .E

variable {S : ArithSys} {E : Geo} [Finite ι] [Finite κ]

namespace Thermos

variable (T : Thermos S E ι)

abbrev X (a : ι → ℚ) := (T.pkt.W (.diag a)).rf

abbrev Y (a : ι → ℚ) (B : Box) (w : ℝ) := (T.X a).slot B w

abbrev pktCut (a : ι → ℚ) (B : Box) (w : ℝ) (i : ι) (g : Dyad) (r : ℝ) :
    (T.Y a B w).DCut :=
  T.pkt.Y (.diag a) B w (.axis i) g r

abbrev mark (i : ι) (s : (geoMarkAlg E .E).Lbl Unit) (a b : ι → ℚ) :
    T.X a ⟶ᴰ T.X b :=
  ((T.marks i s).run (.diag a) (.diag b)).rf

abbrev wall (q : WallPos ι ℚ) (a b : ι → ℚ) :
    T.X a ⟶ᴰ T.X b :=
  ((T.pkt.D q).run (.diag a) (.diag b)).rf

structure Valid (m : PktMode) (c K : ℝ) : Prop where
  pkt : T.pkt.Valid m c K
  marks : T.marks.Valid
  full : m = .full → T.marks.IsFull

end Thermos

structure Ice (T : Thermos S E ι) (U : Thermos S E κ)
    (p : Plug ι κ) (x : ℚ) (N : S.A.Bundle) where
  iso (a : ι → ℚ) : T.X a ≅ᴰ (U.X (p.pad x a)).rten N

namespace Ice

variable {T : Thermos S E ι} {U : Thermos S E κ}
    {p : Plug ι κ} {x : ℚ} {N : S.A.Bundle}
    (e : Ice T U p x N)

structure Valid : Prop where
  pkt {a} (ha : ∀ i, 0 < a i) (B w i g r) :
      ((e.iso a).slot B w).hom.fiber.dmap
        (U.pktCut (p.pad x a) B w (p.emb i) g r ⊗ᵈ ⊤) =
      T.pktCut a B w i g r
  mark {a b} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (i s) :
      (e.iso b).hom ∘ᴰ T.mark i s a b =
        (U.mark (p.emb i) s (p.pad x a) (p.pad x b)).rten N.id ∘ᴰ (e.iso a).hom
  wall {a b} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
      (q) (hq : PktMode.axial.Active q) :
      (e.iso b).hom ∘ᴰ T.wall q a b =
        (U.wall (WallPos.pad p.emb q) (p.pad x a) (p.pad x b)).rten N.id ∘ᴰ (e.iso a).hom

end Ice

structure Fridge (S : ArithSys) (E : Geo) (ι : Type) [Finite ι]
    (fuel : Index → S.A.Bundle) where
  root : Thermos S E ι
  one : Index → Thermos S E (ι ⊕ Unit)
  pair {i j : Index} (hne : i ≠ j) : Thermos S E (ι ⊕ Bool)
  ice (i) : Ice root (one i) .single i.1.1.aq (fuel i)
  left {i j : Index} (hne : i ≠ j) :
    Ice (one i) (pair hne) .left j.1.1.aq (fuel j)
  right {i j : Index} (hne : i ≠ j) :
    Ice (one j) (pair hne) .right i.1.1.aq (fuel i)

namespace Fridge

variable {fuel : Index → S.A.Bundle} (F : Fridge S E ι fuel)

structure Valid (K : ℝ) : Prop where
  root : F.root.Valid .axial 1 K
  one (i) : ∃ c, (F.one i).Valid .full c K
  pair {i j} (hne : i ≠ j) : ∃ c, (F.pair hne).Valid .full c K
  ice (i) : (F.ice i).Valid
  left {i j} (hne : i ≠ j) : (F.left hne).Valid
  right {i j} (hne : i ≠ j) : (F.right hne).Valid
  square {i j : Index} (hne : i ≠ j) {a} (ha : ∀ k, 0 < a k) (v : RV) :
    (((F.left hne).iso (Plug.single.pad i.1.1.aq a)).app v).hom ⊗ₕᵦ (fuel i).id ∘ᵦ
        (((F.ice i).iso a).app v).hom =
      (AC.Bundle.rightComm _ _ _).hom ∘ᵦ
      (((F.right hne).iso (Plug.single.pad j.1.1.aq a)).app v).hom ⊗ₕᵦ (fuel j).id ∘ᵦ
        (((F.ice j).iso a).app v).hom

end Fridge
end OAI.NumberTheory.BSD.C07.Trial
