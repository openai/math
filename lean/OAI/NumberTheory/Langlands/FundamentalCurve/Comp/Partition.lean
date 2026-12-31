module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Frozen

/-!
# Elementary band partition tools
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open Shutter ArithmeticIntersections.Toric

/-- Adjacent subdivision. -/
structure SplitStrip (i j k : Strip) : Prop where
  left : j.lo = i.lo
  joint : j.hi = k.lo
  right : k.hi = i.hi

namespace SplitStrip
variable {i j k : Strip}

lemma half (i : Strip) : SplitStrip i i.left i.right := ⟨rfl,rfl,rfl⟩

lemma fst (h : SplitStrip i j k) : j ≤ i :=
  ⟨h.left.ge,h.joint.le.trans (k.ok.trans h.right.le)⟩

lemma snd (h : SplitStrip i j k) : k ≤ i :=
  ⟨h.left.ge.trans (j.ok.trans h.joint.le),h.right.le⟩

end SplitStrip

/-- No interior crossing. -/
def Uncut (i : Strip) (x : ℝ) := i.hi ≤ x ∨ x ≤ i.lo

lemma Uncut.mono {i j} {x} (h : Uncut i x) (le : j ≤ i) : Uncut j x :=
  h.imp (le.2.trans ·) (·.trans le.1)

/-- Induct down to strips which avoid finitely many marks. -/
lemma mark_induction (P : Strip → Prop) (i : Strip)
    (step : ∀ {j u v}, j ≤ i → SplitStrip j u v → P u → P v → P j)
    (s : Finset ℝ)
    (sm : ∀ j, j ≤ i → (∀ x ∈ s, Uncut j x) → P j) :
    P i := by
  induction s using Finset.induction_on with
  | empty => exact sm _ le_rfl (by simp)
  | @insert x s _ ih =>
    refine ih (fun j le clean => ?_)
    have part (k) (l : k ≤ j) (h : Uncut k x) : P k :=
      sm _ (l.trans le) (fun y m => (Finset.mem_insert.mp m).elim
        (fun e => e.symm ▸ h) (fun n => (clean y n).mono l))
    rcases le_total x j.lo with l|l
    · exact part _ le_rfl (Or.inr l)
    rcases le_total j.hi x with r|r
    · exact part _ le_rfl (Or.inl r)
    have sub : SplitStrip j ⟨_,_,l⟩ ⟨_,_,r⟩ := ⟨rfl,rfl,rfl⟩
    exact step le sub (part _ sub.fst (Or.inl le_rfl)) (part _ sub.snd (Or.inr le_rfl))

namespace BaseGeo
variable {C : Ac} [Abel C] {X : C}
  (b : BaseGeo X) {i j k : Strip} {U V : Sb X}

/-- Band piece. -/
def part (i) (U) := (b.band.bin i).lit ⊓ U

lemma part_full (U) : b.part b.freq U = U := by simp [part]

lemma part_gap [Ranked (Sb X)] (i U V) :
    gap (b.part i U) (b.part i V) = gap (b.part i U) V := by
  unfold gap part
  rw [inf_inf_inf_comm,inf_idem,inf_assoc]


attribute [local instance] Ranked.completeLattice
variable [Ranked (Sb X)] [RankCC (Sb X)] [CutOK (Sb X)]

lemma part_add (s : SplitStrip i j k) (h : ∀ x, (b.band.pre x).Keeps U) :
    rk (b.part i U) = rk (b.part j U) + rk (b.part k U) := by
  let p := b.band.pre j.hi
  have l : p.lit ⊓ (b.band.bin i).lit = (b.band.bin j).lit := by
    rw [Line.bin_lit,←inf_assoc,inf_of_le_left (b.band.mono s.fst.2).1,←s.left]
    rfl
  have r : p.dim ⊓ (b.band.bin i).lit = (b.band.bin k).lit := by
    dsimp [p]
    rw [s.joint,Line.bin_lit,inf_left_comm,inf_of_le_left (b.band.mono s.snd.1).2,←s.right]
    rfl
  let Z := (b.band.bin i).lit ⊓ U
  have keeps : p.Keeps Z := (b.band.bin_compat_pre ..).symm.1.inf (h _)
  unfold part
  rw [←l,←r,inf_assoc p.lit,inf_assoc p.dim,←rk_sup_add_rk_inf,keeps.split,
    inf_inf_inf_comm p.lit,lit_inf_dim,bot_inf_eq,rk_bot,add_zero]

lemma part_gap_add (s : SplitStrip i j k) (h : ∀ x, (b.band.pre x).Keeps U)
    (g : ∀ x, (b.band.pre x).Keeps V) :
    gap (b.part i U) V = gap (b.part j U) V + gap (b.part k U) V := by
  have eq (l) : gap (b.part l U) V = rk (b.part l U) - rk (b.part l (U ⊓ V)) := by
    simp [gap,part,inf_assoc]
  rw [eq,eq,eq,b.part_add s h,b.part_add s (fun x => (h x).inf (g x))]
  ring

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.BaseGeo
