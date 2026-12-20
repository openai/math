module
public import OAI.NumberTheory.EllipticRank.Oscillator.Sampling
public import OAI.NumberTheory.EllipticRank.Oscillator.Layer
public import OAI.NumberTheory.EllipticRank.Oscillator.Pier

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Butterfly
open Square Station.Scope NSA Growth HX HX.Obj HX.Swatch Dice
set_option synthInstance.maxSize 4096

open scoped Classical
variable {z : Station} {p : z.Scope} {n : ℕˢ}

abbrev Inkpot (p : z.Scope) (A : NSA.Obj.{0}) :=
  {F : Swatch A p.tape // ∀ x, p.Tight (F.val x)}

def Inkpot.flat (A : NSA.Obj.{0}) (U : p.tape.Sub) (h : p.Tight U) : Inkpot p A :=
  ⟨Swatch.flat A U,fun _ => h⟩

namespace Pier
variable {A B : NSA.Obj.{0}} (r : Pier z n A B)

/-- Input rows on occupied address cube. -/
def castOff (F : Inkpot p A) : Wing.Seed p n :=
  ⟨⟨fun x => F.val.val (r.send x),by legal⟩,fun _ => F.property _⟩

@[legal] theorem legal_castOff : Legal (r.castOff (p:=p)) := by unfold castOff; legal

variable [HFinite A] [HFinite B]

abbrev Loom (p : z.Scope) := Wing.Press (r.wing p)

/-- Paving via the cube. -/
def pave (P : r.Loom p) (F : Inkpot p A) : p.tape.Sub := P.cut (r.castOff F)

@[legal] theorem legal_pave (P : r.Loom p) : Legal (r.pave P) := by unfold pave; legal

variable [Testable (Dice n)] (P : r.Loom p)

theorem pave_flat (U) (h : p.Tight U) :
    r.pave P (Inkpot.flat A U h) = U :=
  Rig.Impression.unique (P.win _)
    (Rig.Impression.of_flat (fun _ => h.shade_le _) (fun _ => h.tint_fix _ (fun _ => rfl)))

section
variable [Nonempty A] [Testable A]

theorem pave_dim (F : Inkpot p A) : (r.pave P F).dim = F.val.vol := by
  rw [pave,Rig.Impression.dim (P.win _)]
  simp only [vol,castOff]
  exact ravg_sample r.send r.send_inj r.dense (f:=fun x => (F.val.val x).dim) (by legal)

theorem pave_leak (F H : Inkpot p A) :
    (r.pave P F).leak (r.pave P H) = F.val.loss H.val := by
  unfold pave
  rw [Rig.Impression.leak (P.win _) (P.win _)]
  simp only [loss,castOff]
  exact ravg_sample r.send r.send_inj r.dense
    (f:=fun x => (F.val.val x).leak (H.val.val x)) (by legal)

end

theorem pave_addr (F : Inkpot p A) : p.Buttoned r.addr (r.pave P F) :=
  ((r.wing p).button (P.win (r.castOff F))).refineKey fun i j q => by
    change r.code i = r.code j
    rw [code_read,code_read,q]

private theorem overlap {F H : Wing.Seed p n}
    {s} (g : p.Solid s) (e : ∀ i, i ∈ s → F.val.val (r.code i) = H.val.val (r.code i)) :
    P.cut F = P.cut H := by
  have a := (r.wing p).shade_rel (P.win F) (P.win H) s (fun i u _ => (e i u).le)
  have b := (r.wing p).shade_rel (P.win H) (P.win F) s (fun i u _ => (e i u).ge)
  unfold Solid at g
  rw [g,← Iso.hom_one,Iso.image_one] at a b
  exact le_antisymm a b

/-- Permutation transport for paving. -/
theorem pave_boost {F H : Inkpot p A} (α : HPerm A)
    (c : ∀ x, F.val.val x = H.val.val (α x)) :
    (p.tint (r.boost α)).image (r.pave P F) = r.pave P H := by
  obtain ⟨β,b⟩ := r.patch α
  let t : IPred z.coords := ★[s := r.quay, g := r.boost α](fun i => s (g i))
  have mt (i) : i ∈ t ↔ r.boost α i ∈ r.quay := by standardize; rfl
  let u : IPred z.coords := ★[s := r.quay](fun i => s i ∧ t i)
  have mu (i) : i ∈ u ↔ i ∈ r.quay ∧ i ∈ t := by standardize; rfl
  have qu := (r.solid p).inter ((r.solid p).pull (r.boost α) mt) mu
  have hit (i) (h : i ∈ u) : α (r.send (r.code i)) = r.send (β (r.code i)) := by
    obtain ⟨a,e⟩ := (mu i).mp h
    have g := ((r.quay_mem _).mp ((mt i).mp e)).symm
    rw [addr_boost, ← (r.quay_mem i).mp a] at g
    rw [b _ _ g]; exact g
  have tintEq : p.tint (r.boost α) = (r.wing p).belt β := by
    change _ = p.tint (r.board β)
    refine qu.tint_eq fun i h => r.ext_coord ?_ ?_
    · have a := ((mu i).mp h).1
      rw [addr_boost,r.board_addr β a, ← hit i h,(r.quay_mem i).mp a]
    · rw [board_eq,guest_boost,guest_boost]
  let K := Wing.arrange (r.castOff H) β⁻¹
  have reads (x) : K.val.val x = H.val.val (r.send (β x)) := by
    change H.val.val (r.send (β⁻¹⁻¹ x)) = _; rw [inv_inv]
  have e : r.pave P F = P.cut K :=
    r.overlap P qu (F:=r.castOff F) (fun i h => by
      rw [reads, ← hit i h, ← c]; rfl)
  rw [tintEq,e]
  exact Wing.Press.transport P (B:=r.castOff H) β reads

end Pier
end OAI.NumberTheory.RankCircuits.Butterfly
