module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Drive.TotalDrive
public import OAI.NumberTheory.Langlands.LatticeModifications.Flywheel
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.PlugFire
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.PlugReach

/-! Amplification carries any portion natural in tape, up to inclusion. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open LatticeModifications PIT Supply

open scoped Ac

namespace Boost

open Cuisine Filter

variable {I : Type} {M : Machine I} {s : Station I} {v : Viewer M}
  {E : Battery M} {r : ℝ} (p : Slipstream s v E r)
  {a b : Batch M.N} {k : Slipstream.Via M E a b}

def drive : Drive s.U (fun i => (v.lamp i).H) r where
  arrow := p.AFy
  rate i := (M.bench i).rank (E i)
  scales i := (p.power i).scales _
  tends := p.tends

private theorem lift (cut : Slipstream.Recut k)
    (rich : ∀ i, (v.lamp i).eye.Rich) (i) {n : ℕ} (h : (M.bench i).rank (E i) ≤ n)
    (J : Sb (v.obj a i)) :
    ∃ f : Fin n → Mat (M.R i) (M.bench i).A (a i) (b i),
      (p.pulse k i).hom.push ((p.AFy i).sub J) ≤
        Finset.univ.sup fun j => ((v.lamp i).eye.map (M.fire i (f j))).push J := by
  obtain ⟨q,hq⟩ := plug_cover (p.power i) (rich i) h J
  choose f hf using fun j => plug_fire (cut i) (q j)
  refine ⟨f,?_⟩
  rw [Slipstream.pulse, IsoA.trans_hom, Mor.seq_push]
  apply (Mor.push_mono _ hq).trans
  rw [Mor.push_le_iff, Finset.sup_le_iff]
  intro j _
  rw [← Mor.push_le_iff]
  apply le_trans _ (Finset.le_sup (Finset.mem_univ j))
  rw [hf, Bench.Eye.map_seq, Mor.seq_push]
  exact le_rfl

variable [Serre.Available.{0}]

def align
    (k : Slipstream.Via M E a b)
    (ha : (plank s.U v.lamp).ok (v.obj a)) (hb : (plank s.U v.lamp).ok (v.obj b)) :
    IsoA ((drive p).send (meal s.U v.lamp a)) (meal s.U v.lamp b) :=
  (drive p).align ha hb (p.pulse k)

theorem le (cut : Slipstream.Recut k) (rich : ∀ i, (v.lamp i).eye.Rich)
    {K : Sb (meal s.U v.lamp a)} {L : Sb (meal s.U v.lamp b)}
    (h : ∀ f : Tape M a b, (mealMap s.U v.lamp f).push K ≤ L) (ha hb) :
    (align p k ha hb).hom.push ((drive p).send.sub K) ≤ L := by
  apply (drive p).reach
  intro J
  obtain ⟨n,hn⟩ := exists_nat_gt r
  choose! f hf using fun i => fun z : (M.bench i).rank (E i) ≤ n => lift p cut rich i z (J i)
  exact ⟨n, fun j => Tape.map v.lamp (fun i => f i j), fun j => h (fun i => f i j),
    (p.tends.eventually (ge_mem_nhds hn)).mono hf⟩

end Boost
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
