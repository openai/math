module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Sail.BoilPrice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Office.Hull

/-!
# MGF on a cable
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Entropy.Comparison _root_.Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

variable [Full B.R] {d : Press B}

open Press
variable {p : Nat.Primes}



namespace Office

variable {o : Office d}

open Conservatory
variable {t : o.Side} {u : o.Orchestra}

abbrev Pan (o : Office d) (p : Nat.Primes) := Crate (B.prime p) o.bundle

open Sail

variable {s : ℕ}
variable (j : d.c.space p s)

abbrev wind (H : ℝ) (f : o.Word s → ℝ) :=
  (D j).score (0,-H) id f

def boil (H : ℝ) (f : o.Word s → ℝ) (i k : o.Pan p) (m : o.Auto) : EReal :=
  (wave (D j) H (o.unwound (s := s) m i.g.hom k.g.inv) ((wind j H f).pull (o.jack s))
    (top (D j) _)).price

private lemma patched_top :
    (top (D j) _).pull (o.jack s) = top (D j) _ := by
  erw [top, ← State.val_pull, Scene.pull_record, top]
  apply congrArg State.val (le_antisymm ((D j).record_le _ ?_) ((D j).record_le _ ?_))
  · intro x y h
    cases (show x = y from h)
    rfl
  · exact fun _ _ h => (o.jack s).injective h

variable {i k r : o.Pan p} {H : ℝ}

lemma boil_wave (hi : i.Good) (hk : k.Good) (hH : 0 ≤ H) (f : o.Word s → ℝ) (m : o.Auto) :
    boil j H f i k m =
      (wave (D j) H (o.patching m i.g.hom k.g.inv) (wind j H f) (top (D j) _)).price := by
  rw [boil, ← patched_top, o.hull _ _ _ _ hi hk hH]

lemma boil_silent (hi : i.Good) (hk : k.Good) (hH : 0 < H) (f : o.Word s → ℝ) :
    boil j H f i k (aid _) =
      ↑(mgf H f) + (D j).through H (i.g.hom ≫ₐ k.g.inv) := by
  classical
  have e : o.unwound (s := s) (aid _) i.g.hom k.g.inv =
      fun x y => if x = y then i.g.hom ≫ₐ k.g.inv else 0 := by
    funext x y
    rw [unwound,o.silent,Patchwork.Mat.jump]
    split <;> simp_all
  have law := (d.c.X s).law.loc (PF.post B p) j
  erw [boil, e, Sail.diag (D j) hi hk hH.le, ← patched_top, ← Probe.pull_mul,
    Probe.price_pull_equiv, wind, boiled _ law hH]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma boil_post (hi : i.Good) (hk : k.Good) (hr : r.Good) (hH : 0 ≤ H)
    {a b : ℝ} (ha : (B.prime p).HasBound k.g.hom a) (hb : (B.prime p).HasBound r.g.inv b)
    (f : o.Word s → ℝ) (m n : o.Auto) (wire : o.Wired p s m n) :
    boil j H f i r (m ≫ₐ n) ≤ boil j H f i k m + ↑(scale s * (a+b)) := by
  unfold boil
  refine gust (D j) hi hk hr hH _ (o.unwound n k.g.hom r.g.inv) _ (fun x y => ?_) _ (fun x y => ?_) _
  · rw [unwound, ← o.chain _ _ _ _ wire _ k.g.symm, finsum_eq_sum_of_fintype]
    rfl
  · rw [unwound, o.entry, ← d.c.tuned]
    refine (d.c.X s).law.size_le (PF.post B p) j hk hr ?_ _ _
    simpa using ha.seq (((B.prime p).hasBound_atL _).seq hb)

end Office
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
