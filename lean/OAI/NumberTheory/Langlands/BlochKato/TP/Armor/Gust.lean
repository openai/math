module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Fan
import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Spark

/-!
# Detections along wind windows
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio

open Fabric

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
variable {F : Fabric R (Paint K)} {x y : ℕ} {e : Seam K}

variable {C : Set (Paint K)} {q : FinPlace ℚ} {L : GField} {r : Paint K}

structure Cycler (F : Fabric R (Paint K)) : Prop where
  echo : Echo F
  fan : Fan F
  cast : Cast F

structure Clean (q : FinPlace ℚ) (L : GField) (P : AbsGal ℚ → Prop) : Prop where
  pitch : 2 < logPrime q.p
  unram : q.Unram L
  rep (v : FinPlace L) : v.restrict (algebraMap ℚ L) = q →
    ∃ g, P g ∧ L.proj g = v.arFrob ℚ

def Wave (F : Fabric R (Paint K)) (x y : ℕ) (L : GField) (D : Set (Paint K)) (e : Seam K) (γ : AbsGal ℚ) : Prop :=
  F.Covers {seam x y (e.piece L (L.proj γ))} D

variable {P : AbsGal ℚ → Prop} {a b : F.Op F C r}

lemma Cycler.detect (h : Cycler F) (hq : Clean q L P) (hn : Nailed F C x q)
    (hxy : x ≠ y) (he : Neat e) (ce : F.Covers {seam x y e} C)
    {ι : Type} [Finite ι] {d : ι → Seam K} (j : ι → ℕ) (hd : ∀ i, Neat (d i))
    (cd : ∀ i, F.Covers {seam x y (d i)} C)
    (off : ∀ i, Offset (d i) e (j i * logPrime q.p))
    (test : ∀ D (c : F.Covers C D) g, P g → ∀ γ,
      Wave F x y L D e γ → (∀ i, Wave F x y L D (d i) (g ^ j i * γ)) →
        a.restrict c = b.restrict c) : a = b := by
  have hm := hn.mask_monic h.cast hq.unram
  apply ((h.echo.listen hxy he ce L hm).and
    (Sonar.all fun i => h.echo.listen hxy (hd i) (cd i) L hm)).detect
  rintro D c ⟨⟨τ, ht⟩, hz⟩
  by_cases h0 : F.Guard D 0
  · exact op_eq_of_zero_guard h0 _ _
  obtain ⟨v,hv,hear⟩ := (hn.mono c).heard h.cast h0 L
  obtain ⟨g,hg,eg⟩ := hq.rep v hv
  obtain ⟨γ,rfl⟩ := L.surjective_proj τ
  apply test D c g hg γ ht
  intro i
  obtain ⟨σ,hs⟩ := hz i
  have hp : q.p = v.p := by rw [← hv, v.p_restrict]
  have heq := hear.offset h.fan hxy (hd i) he hs ht
    (by rw [← hp]; exact hq.pitch) (hq.unram v hv)
    (j := j i) (by rw [← hp]; exact off i)
  rwa [Wave,map_mul,map_pow,eg,← heq]

lemma Cycler.two (h : Cycler F) (hq : Clean q L P) (hn : Nailed F C x q)
    (hxy : x ≠ y) (he : Neat e) (ce : F.Covers {seam x y e} C)
    {d : Seam K} (hd : Neat d) (cd : F.Covers {seam x y d} C)
    (j : ℕ) (off : Offset d e (j * logPrime q.p))
    (test : ∀ D (c : F.Covers C D) g, P g → ∀ γ,
      Wave F x y L D e γ → Wave F x y L D d (g ^ j * γ) →
        a.restrict c = b.restrict c) : a = b :=
  h.detect hq hn hxy he ce (fun _ : Unit => j)
    (fun _ => hd) (fun _ => cd) (fun _ => off)
    fun D c g hg γ w w' => test D c g hg γ w (w' ())
