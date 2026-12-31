module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Layout

/-!
# Full PP preservation

Upgrade a blockwise link to the full layout provided wires satisfy
the meet law and predicates in the source are pulled back along
wire inclusions. Recipient columns need only be monotone and lie in
their wires. Without full recipient meets, still get the meet law
on the sublattice of unary wires.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Layout

open ED Script

variable {P V X Y : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
variable [AddCommGroup X] [Module K0 X] [AddCommGroup Y] [Module K0 Y]
  [Division] [TorsionData]

variable {F : Layout P V X} {G : Layout P V Y} {a : Carpet K0 X} {d : Carpet K0 Y}
  {h : V → ℝ} {r : ℝ} {b : Bridge a d r}

/-- Further recipient hypotheses (after upgrading). -/
structure Proper (F : Layout P V X) (a : Carpet K0 X) (h : V → ℝ) (r : ℝ) : Prop
    extends F.Sound a h r where
  inf (p q) : F.W (p ⊓ q) = F.W p ⊓ F.W q
  mono (i) {l : Lens V} (hl : l.Valid) : Monotone (F.Γ i l)
  bound {i l p x} : l.Valid → x ∈ F.Γ i l p → ∀ j, x j ∈ F.W p

/-- Source columns clip to smaller wires. -/
structure Native (F : Layout P V X) (a : Carpet K0 X) (h : V → ℝ) : Prop
    extends F.Proper a h 1 where
  clip {i l p q x} : l.Valid → p ≤ q → x ∈ F.Γ i l q → (∀ j, x j ∈ F.W p) → x ∈ F.Γ i l p

theorem Full.block (hb : F.Full G b) (s : ℝ) {c : Block P V} (hc : c.Valid) :
    b.Rel (F.token s c) (G.token s c) := by
  rcases c with ⟨_, _, _, _ | l⟩
  · exact hb.wire _
  · exact hb.col _ (hc _ rfl) _

theorem Full.trigger (hb : F.Full G b) (hr : r ≠ 0) {c : Champ P V}
    (hc : F.Triggered c) : G.Triggered c :=
  ⟨hc.valid, fun s hs => c.transfer
    (fun i => hb.block s (hc.valid.block i)) hr (hc.exists_sol s hs)⟩

omit [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P] in
theorem Full.flip (hb : F.Full G b) (hr : r ≠ 0) :
    G.Full F (b.flip hr) :=
  ⟨hb.wire, hb.col⟩

theorem Full.links (hb : F.Full G b) : F.Links G b :=
  fun c => hb.block 0 c.2

/-- A pole pair, box on opposite axis. -/
def Unary (i : Bool) (p : Bool → P) :=
  ∃ t, p (!i) = Poles.box t

omit [Division] [TorsionData] in
theorem Unary.inf {i : Bool} {p q : Bool → P} (hp : Unary i p) (hq : Unary i q) :
    Unary i (p ⊓ q) := by
  rcases hp with ⟨x, hx⟩
  rcases hq with ⟨y, hy⟩
  exact ⟨x ⊓ y, by rw [Pi.inf_apply, hx, hy]; exact (Poles.box_inf ..).symm⟩

omit [Division] [TorsionData] in
private lemma unary_pad {i : Bool} {p : Bool → P} {t} (ht : p (!i) = Poles.box t)
    (col : Option (Lens V)) : (Block.mk i (p i) t col).pad 0 = p := by
  rw [Block.pad_zero]
  funext j
  cases i <;> cases j <;> first | rfl | exact ht.symm

namespace Links
variable (hb : F.Links G b)
include hb

theorem unary {i : Bool} {p} (hp : Unary i p) :
    b.Pair (F.W p) (G.W p) := by
  obtain ⟨t, ht⟩ := hp
  rw [←unary_pad ht (none : Option (Lens V))]
  exact hb ⟨⟨i, p i, t, none⟩, by rintro _ ⟨⟩⟩

theorem column {i : Bool} {p} (hp : Unary i p) {l : Lens V} (hl : l.Valid) :
    b.Rel (F.Γ i l p) (G.Γ i l p) := by
  obtain ⟨t, ht⟩ := hp
  rw [←unary_pad ht (some l)]
  exact hb ⟨⟨i, p i, t, some l⟩, by rintro _ ⟨⟩; exact hl⟩

variable (hf : F.Native a h)
include hf

theorem inf {i : Bool} {p q} (hp : Unary i p) (hq : Unary i q) :
    G.W (p ⊓ q) = G.W p ⊓ G.W q :=
  (hb.unary (hp.inf hq)).eq ((hb.unary hp).inf (hb.unary hq)) (hf.inf ..)

variable (hg : G.Proper d h r)
include hg

theorem wire (p : Bool → P) : b.Pair (F.W p) (G.W p) := by
  let w (i j : Bool) := if j = i then p j else Poles.box (Poles.cover (p j))
  have hw i : Unary i (w i) := ⟨Poles.cover (p (!i)), by simp [w]⟩
  have e : w false ⊓ w true = p := by
    funext i
    cases i <;> simp [w, Poles.le_box_cover]
  rw [←e, hf.inf, hg.inf]
  exact (hb.unary (hw false)).inf (hb.unary (hw true))

omit hb hf hg [Division] [TorsionData] in
private lemma power (S : AddSubgroup X) (I : Type) [Finite I] :
    (Pen.select K0 (fun i : I => (⟨i, ()⟩ : Σ _ : I, Unit))).write ''
        bundleSet (fun _ : I => solo (S : Set X)) =
      {x | ∀ i, x i ∈ S} := by
  ext x
  constructor
  · rintro ⟨y, h, rfl⟩
    exact h
  · intro h
    exact ⟨fun i => x i.1, h, rfl⟩

theorem full : F.Full G b := by
  refine ⟨hb.wire hf hg, ?_⟩
  intro i l hl p
  let q : Bool → P := embed (Poles.cover ∘ p)
  have le : p ≤ q := fun _ => Poles.le_box_cover _
  have cover := hb.column (show Unary i q from ⟨_, rfl⟩) hl
  have bw : b.Rel {x : l.Index → X | ∀ j, x j ∈ F.W p} {x | ∀ j, x j ∈ G.W p} := by
    rw [←power, ←power]
    exact (b.bund fun _ => hb.wire hf hg p).image _
  have he : F.Γ i l q ∩ {x | ∀ j, x j ∈ F.W p} = F.Γ i l p := by
    ext x
    exact ⟨fun h => hf.clip hl le h.1 h.2,
      fun h => ⟨hf.mono _ hl le h, hf.bound hl h⟩⟩
  have hc := cover.inter bw
  rw [he] at hc
  have he' := (hg.good i hl p).eq_of_rank hc.right
    (fun _ h => ⟨hg.mono _ hl le h, hg.bound hl h⟩)
    (by rw [hc.rank, hf.rank i hl, hg.rank i hl, mul_one])
  rwa [he']

end Links
end OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Layout
