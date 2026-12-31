module

public import OAI.NumberTheory.Langlands.BlochKato.World.Bellows.Award
public import OAI.NumberTheory.Langlands.BlochKato.World.Bellows.Whistle
public import OAI.NumberTheory.Langlands.BlochKato.World.Bellows.Escrow
import OAI.NumberTheory.Langlands.Sb.SbPairTensor

/-!
# Lighting and paying a single flame
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World.Bellows

open ArithmeticGeometry.Langlands

open ArithmeticIntersections Packet EN Lab GaloisReciprocity Winding

open Meters Mixed Price Passive

section
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable {C : Reel K} {ℓ : Nat.Primes} {k : ℕ}

theorem mono {f T} (h : C.Quality ℓ) (hf : Kindling C k T f) : Air.Mono f where
  age := hf.regular
  label := hf.label _ _
  short := by
    obtain ⟨a,b,hd,hz⟩ := hf.pitch
    intro _ _ _ _ h1 h2
    linarith only [(hz _ _ h1).2,(hz _ _ h2).1,hd,Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  hue := ⟨C.hue,h.hue,C.hue_le_F k,fun g i z x => hf.hue g z i x⟩

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable {C : Reel K} {ℓ : Nat.Primes} {k : ℕ}
variable {B E : Base} {r : Arith.Reversal B.R E.R}
variable [Arith.HaveSun] [E.R.Full] {s : Mixed.Spindle E.R} {N : Sky finiteKit E.R}
variable (g : GLift N) (W : World C k B E r ⟨s,g.regs 1⟩) [HaveMarker]
variable {Y Z : ALab finiteKit}

attribute [local instance] World.good

open Meters
variable (H : Heat W.Ext) {T : PlaceTower} (M : Sky.Screen E N (Physical.script T))
variable [E.R.Ambient] [g.Good]

def Bright : Prop :=
  ∀ (Y Z : ALab finiteKit), 1 < Nat.card Z →
    ∀ r : Piece (Y.prod Z).lab Z.lab, Gaussed (sheet g Y Z) ((markers g).mark r)

abbrev latch (P : Pack) (m : C.A k → Score2 (sheet g Y Z).Cut)
    (f : Recipe (C.F k)) (c : ℝ → ℝ) :
    ((s.X P.size).tensor (sheet g Y Z)).Cut :=
  ⨆ i, coatCut _ _ (s.slot P.size (C.F k)) m f (fun t => c (speed Z * t)) i

variable {g W H M} {y : Mark.Place Y.lab} {z : Mark.Place Z.lab}
variable {f : Recipe (C.F k)} {a : C.A k → (Y →+ Z)}

theorem catches (d : Disjoint y.wires z.wires) (hl : W.Lit g H)
    (hne : 1 < Nat.card Z) (P : Pack) (c : ℝ → ℝ) :
    Rects (A := (Y.prod Z).lab) g W P (y.prod z d)
      (W.flareSlot P f c (fun i => W.maskLine H y z d (a i)))
      (latch (C := C) (s := s) g P (trail g a) f c) ∧
    Rects (A := (Y.prod Z).lab) g W P (y.prod z d)
      (W.flareSlot P f c (fun _ => H.line z.wires 1))
      (latch (C := C) (s := s) g P (fun _ => level g Y Z) f c) := by
  have : N.Blue := g.blue
  unfold latch coatCut Air.rows
  simp_rw [IndepPair.wound,Sb.rect_eq_tensor]
  exact ⟨flare_rects g W hne P f c _ _ (fun i => graph Y Z (a i))
      (fun i => mask_trace g W hl y z d (a i)),
    flare_rects g W hne P f c _ _ (fun _ => .snd ..)
      (fun _ => bare_trace g W hl y z d)⟩


variable [E.Regular] [E.R.GroupingKit] [Digit.API] [Air.API]
variable [Arith.ReadKit] [SlotLossAPI] [GraphZeroAPI] [SensorAPI]
variable [LMS.JTheory.{0}] [Port.Observe] [StabilizeAPI]

theorem light (h : C.Quality ℓ) (ram : ramPrimes (C.F k) ⊆ C.goodᶜ)
    (ha : W.Aligned) (hs : s.Valid E.pal Set.univ 1)
    (hm : M.Valid Set.univ Physical.rate 1) (bright : Bright g) (hl : W.Lit g H)
    (d : Disjoint y.wires z.wires) (hne : 1 < Nat.card Z)
    {r L} (hf : Kindling C k (r * L) f) {D b} (hD : 0 < D) (hb : FlameLaw D b)
    {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : ZpMatRep ℓ.val (AbsGal ℚ) ι} {c}
    (pay : PaymentLaw ρ c s g M)
    (safe : ∀ p ∉ C.good,
      Safe ρ c p (C.F k) k (dial C p L) (r * L * speed Z) Y Z (fun i => a (i⁻¹)))
    (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (P : Pack), D * (∑ i, (f i).mass) < P.size →
      ∀ c, Flare D δ b c →
      W.WindPayment H (squad g W H M ℓ L) Y y P ε
        (W.flareSlot P f c (fun i => W.maskLine H y z d (a i)))
        (W.flareSlot P f c (fun _ => H.line z.wires 1)) := by
  let u := h.cofinite.toFinset
  obtain ⟨δ,hδ,t⟩ := tune hD (speed_pos hne) hb (∑ p ∈ u, Air.cost E p f) he
  refine ⟨δ,hδ,fun P fit c flare => ?_⟩
  obtain ⟨hot,hd⟩ := t c flare
  obtain ⟨rect,bare⟩ := catches (f := f) (a := a) d hl hne P c
  refine to_wind ha hs.shaft hl rect bare h.cofinite ?_
  have act := (hs.holds P.size_pos.le).active (Set.mem_univ (C.F k))
  let X := Stock.packRow ⟨s,g.regs 1⟩ hs.shaft P
  refine award act (Y := sheet g Y Z) (g.neutral ..) (g.dim ..)
    (m := trail g a) (fun i => bright Y Z hne (graph Y Z (a i)))
    (bare := level g Y Z) (bright Y Z hne (.snd ..))
    (mono h hf) hf.thickness fit
    (fun _ hp => h.cofinite.mem_toFinset.mpr (ram hp)) hot hd
    (j := fun p => chime g M X ℓ k Y Z p (dial C p L)) ?_
  exact fun p hp => funding_wind hs hm P.size_pos
    ((mul_pos one_pos P.size_pos).trans_eq act.rank.symm)
    pay (safe p (h.cofinite.mem_toFinset.mp hp))

end OAI.NumberTheory.Langlands.BlochKato.World.Bellows
