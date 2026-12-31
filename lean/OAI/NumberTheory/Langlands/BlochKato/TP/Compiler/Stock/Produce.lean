module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Fund
public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Rush
public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Vat

import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Bench.Book
import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Bench.Cook

/-!
# Paying for fixed requests

The binomial method yields funded payments for principal actors.
It also produces a solution to each split equation with funded residuals
(we do *not* demand payment for the input residuals).
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock
open Binomial MPoly Filter

variable {ι : Type}

public lemma pad_large [Finite ι] (b : Box ι) :
    ∀ᶠ g in rush, b ≤ pad g.H := by
  change ∀ᶠ g in rush, ∀ i, (b i).1 ≤ g.H ∧ (b i).2 ≤ g.H
  rw [eventually_all]
  exact fun i => (large _).and (large _)

variable {D : ℝ} {a : ℚ} {f l : Film}

public theorem principal [Finite ι] (hD : 0 ≤ D) (read : ι → Axis ℕ)
    (hf : Integral f) (ha : 0 ≤ a) :
    ∀ᶠ g in rush, ∀ {R : Type} [CommRing R] (r : Reactor ι R g.N) (v : Vat r D read),
      Funded g r (v.write f a) (env read ((a:ℝ) • cost f)) := by
  obtain ⟨u,h⟩ := Recipe.exists_rate hf
  filter_upwards [Bench.reserve hD ha 0,pad_large (env read (cost f)),large u,large a]
  rintro g ⟨M,hframe,hM,hm⟩ hb hu ha' R _ r v
  let B : Bench g ι R := ⟨D,M,hframe,read,r,v⟩
  obtain ⟨k,hk⟩ := (hm B rfl).1
  have earn := B.cook (h.mono le_rfl hu) hb
  have hd : g.H*g.spend ≤ g.drive :=
    mul_le_mul_of_nonneg_right (by linarith only [g.H_one]) g.spend_pos.le
  obtain ⟨W,m,p⟩ := practice_once hM earn hd
  obtain ⟨c,_,hc,_,_,eq⟩ := hk.twin hf
  refine ⟨W,m,_,c,(a:ℝ)*0, W.mono (hk.paid p) ?_,hc,eq⟩
  rw [map_smul]
  exact ⟨le_rfl, mul_le_mul ha' (le_add_of_nonneg_right g.degree_pos.le)
    (mul_nonneg g.H_pos.le g.degree_pos.le) g.H_pos.le, le_rfl⟩

lemma residual_label {d : ℕ} (ha : 0 < a) :
    (a:ℝ) • ((gap d:ℝ) • (cost f ⊔ cost l) + arch 1)
      ≤ (tailRate f l a, tailWidth f l a d) := by
  have he : (gap d:ℝ) ≤ 1 := by
    unfold gap
    push_cast
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg _))
  refine ⟨mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_of_le_one_left ((rate_nonneg f).trans (le_max_left _ (rate l))) he) le_rfl)
      (Rat.cast_nonneg.mpr ha.le), ?_⟩
  change (a:ℝ) • ((gap d:ℝ) • (width f ⊔ width l) + 0) ≤ tailWidth f l a d
  rw [add_zero,tailWidth,mul_smul]

public theorem residual [Finite ι] (hD : 0 ≤ D) (read : ι → Axis ℕ)
    (hf : Integral f) (hl : Integral l) (ha : 0 < a) (d : ℕ) :
    ∀ᶠ g in rush, ∀ {R : Type} [CommRing R] (r : Reactor ι R g.N) (v : Vat r D read),
      ∃ y : Fin (d+1) → R,
        v.write (f+l) a =
          ∑ i, v.write f (a*front i) * v.write l (a*back i) * y i ∧
        ∀ i, Funded g r (y i) (env read (tailRate f l a, tailWidth f l a d)) := by
  obtain ⟨u,h⟩ := Recipe.exists_rate hf
  obtain ⟨u',h'⟩ := Recipe.exists_rate hl
  let x := cost f ⊔ cost l
  filter_upwards [Bench.reserve hD ha.le d,pad_large (env read x),large u,large u',large a,
    Bench.room ha d]
  rintro g ⟨M,hframe,hM,hm⟩ hb hu hu' ha' hr R _ r v
  let B : Bench g ι R := ⟨D,M,hframe,read,r,v⟩
  obtain ⟨-,⟨j,hj⟩,⟨k,hk⟩⟩ := hm B rfl
  have hx : Recipe f x g.H := h.mono le_sup_left hu
  have hx' : Recipe l x g.H := h'.mono le_sup_right hu'
  let p : Plant B :=
    ⟨f,l,hf,hl,x,hx.raw,hx'.raw,hb,g.H*g.degree,mul_nonneg g.H_pos.le g.degree_pos.le⟩
  have hp : B.shop.Earn (g.H*g.spend + g.H*g.spend) ⊤ p.feeds.plain :=
    ((B.cook hx hb).combine (B.cook hx' hb)).imp
      (fun b _ _ h => ⟨(Bench.row_plain (b := b)).mpr h.1,
        (Bench.row_plain (b := b)).mpr h.2⟩)
  have hv : g.H*g.spend + g.H*g.spend + g.spend/2 ≤ g.drive := by
    unfold Speed.drive
    linarith only [g.spend_pos]
  obtain ⟨y,eq,hy⟩ := p.harvest hM hp hv le_rfl ha ha' hj hk hr
  exact ⟨y,eq,fun i => (hy i).mono (env_mono _ (residual_label ha))⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock
