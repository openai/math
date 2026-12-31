module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Drum.Fife
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Show.Undercut
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.VenueHall

/-! Horizontal motif for a comparison scene. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith ArithmeticIntersections.Toric
open scoped Ac

section
open Motif
variable {B : Base} [Coherent B.R]
  {A C : B.R.Bundle} {ι : Type} [Fintype ι] {r : Rack A.gen ι}

lemma Roll.blend_le (h : Roll A r) {J : Type} (a : J → ι → DyadRoot) (k : J → C.Cut)
    (p q : ι → DyadRoot) (t : ℝ) :
    rk ((Blend.bud r C a k).span (root p) t) ≤ rk ((Blend.bud r C a k).span (root q) t) := by
  obtain ⟨f,-,g⟩ := h (p/q)
  have eq : (f ⊗ₐ aid C.gen).push ((Blend.bud r C a k).span (root q) t) =
      (Blend.bud r C a k).span (root p) t := by
    simp only [Blend.formula,push_iSup,Sb.push_tensor,Mor.aid_push]
    refine iSup_congr fun j => iSup_congr fun z => iSup_congr fun _ => iSup_congr fun _ =>
      congrArg (Sb.tensor · (k j)) ?_
    change f.push (r.shape (root (a j * q)) z) = r.shape (root (a j * p)) z
    rw [g,mul_left_comm,div_mul_cancel]
  rw [←eq]
  exact (len _).sb_push_le ..

end

namespace Cable.Program
open FundamentalCurve.Toric

variable {B : Base} [Venue B] {G : Type} [Fintype G] {s : Spin}

variable (P : Program s B G)

abbrev page := P.D.page P.H

def pct (e) := nrk (P.D.tide P.H e)

lemma page_rank : P.page.rank = P.U.rank := rfl

lemma small (e) (l : e ≤ 3/s.u^10) : P.pct e ≤ P.θ + 1/s.u^8 :=
  P.good.small _ l

variable {P} {p : Nat.Primes}

namespace Proper
variable (h : P.Proper p)

def motif : Motif P.page (Fin s.d) := P.D.motif P.apos h.law

def active : Motif P.U (Fin s.d) :=
  ⟨h.motif.toRack,h.motif.span,h.motif.mono_span⟩

lemma width (i) : h.active.width i = s.A :=
  P.D.width P.apos h.law i

lemma cheap (e) (l : e ≤ 3/s.u^10) :
    Comp.Bill P.page (h.motif.span (Motif.root 1) e) (P.page.rank * 3) := by
  rw [motif,P.D.span_one, mul_comm,Comp.Bill,←neg_mul]
  exact P.good.cheap _ l

lemma share (pos : 0 < P.U.rank) (a) (e) :
    Tile.Part P.U (h.active.span (Motif.root a) e) (P.pct e) := by
  have le (x y) : rk (h.motif.span (Motif.root x) e) ≤ rk (h.motif.span (Motif.root y) e) :=
    (HB.stack_roll P.apos h.law s.d).blend_le _ _ _ _ _
  change rk (h.motif.span _ _) = _
  rw [le_antisymm (le _ 1) (le 1 _),motif,P.D.span_one,pct,nrk,Sb.rk_top]
  exact (div_mul_cancel₀ _ pos.ne').symm

variable {L : ℝ} {t : Cable B L} {ι : Type} [Fintype ι] {k : Keys t ι}

lemma thick (r : Show P k) (a) {b : ℝ} (l : s.d * ((s.A:ℝ)/2^s.k) < b) :
    r.paint a ≤ h.active.span (Show.node a) b := by
  change _ ≤ (P.D.motif P.apos h.law).span (Toric.Drum.root a) b
  rw [P.D.span]
  refine iSup_le (fun z => le_iSup_of_le (z/a) (le_iSup_of_le (fun _ => (s.A:ℝ)/2^s.k)
    (le_iSup_of_le (fun _ => (div_nonneg P.apos.le (by positivity)))
      (le_iSup_of_le (by simpa using l) ?_))))
  rw [div_mul_cancel,r.stamp]
  exact le_rfl

lemma woven {A : B.R.Bundle} {w : Loom A.gen (Fin s.d)} (k : h.motif.Woven w) :
    h.active.Woven w :=
  ⟨k.lower,k.upper,k.generate,k.stripe⟩

lemma on [B.Regular] {A : B.R.Bundle} {w : Loom A.gen (Fin s.d)} (k : Armed A w) :
    h.motif.Woven w := P.D.woven P.apos h.law h.at_places h.twist k

end Proper

lemma pct_mem (P : Program s B G) (e) : P.pct e ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (rk_nonneg _) (rk_nonneg _),div_le_one_of_le₀ (rk_mono le_top) (rk_nonneg _)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Program
