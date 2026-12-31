module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Festival.Hyp.March
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Net
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald.Upper
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald.Flows

/-! Actual Net. Re-index the place sum. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN
open Studio CMP Local ENV BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Stabilizers K] [SecondCountableTopology K] [HasContact K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]
  {F : Festival A p I}

open scoped NNReal
namespace Festival.Hyp
variable (h : F.Hyp)
  {b : Board} {D : ℝ≥0} (g : (F.bench b D).Cool (F.pass b))

local notation "Q" => F.bench b D

open Wald Function
open scoped Tower

lemma signal (h : F.Hyp) : Signal F.B F.ink F.S F.h F.v :=
  ⟨h.checked.toOperates,h.scene,h.ink⟩

-- Wald supplied.
structure Office (F : Festival A p I) where
  H : River p F.B F.tier
  U : Upper F.B F.kit
  flows : H.Flows F.coat F.ρ F.S
  wing : WingFin F.coat F.wing F.g F.ρ H U

open Classical in
def net (h : F.Hyp) (j : Office F) (b : Board) (D : ℝ≥0) :
    (F.bench b D).Net h.signal where
  into X x r L d u := if s : Base X x L then
    { f := j.H.ins X x L r b.C d u.u.v u.u
      down_f i z := (j.flows.down s r b.C d rfl i z).symm } else 0

variable (j : Office F)
local notation "N" => h.net j b D
local notation "H" => j.H

variable (b D) {X : Fan} {x : ℕ} {L : Set (Paint K)}

set_option backward.isDefEq.respectTransparency.types false in
lemma into_f (s : Base X x L) (r d u m) :
    ((N).into X x r L d u).f m = j.H.ins X x L r b.C d u.u.v u.u m := by
  classical
  simp only [net,dite_eq_left s]


lemma rope_f (s : Base X x L) (r d) (u : (F.bench b D).Places) (m)
    (v : ↥F.S) (e : u.u.v = v.val) (z) :
    ((N).rope X x r L d u).f m z =
      (h.signal.shine X v).f m (j.H.ins X x L r b.C d v u.u m z) := by
  have eq : (Mode.places p F.S) u = v := Subtype.ext e
  subst v
  change (h.signal.shine X (Mode.places p F.S u)).f m (((N).into X x r L d u).f m z) = _
  rw [into_f h b D j s]
  rfl



private lemma transpose {X Y Y' Z : Type} [Zero Z] {f : X → Y} {g : Y → Z}
    {f' : X → Y'} {g' : Y' → Z} {P : Prop}
    (s : Injective f' ∧ Exact f' g' ∧ (P → Surjective g'))
    (e : Y ≃ Y') (a : ∀ x, e (f x) = f' x) (b : ∀ y, g y = g' (e y)) :
    Injective f ∧ Exact f g ∧ (P → Surjective g) := by
  refine ⟨fun x y h => s.1 ?_,fun y => ?_, fun p z => ?_⟩
  · rw [←a,←a,h]
  · rw [b,s.2.1]
    simp only [Set.mem_range, ←a, e.injective.eq_iff]
  · obtain ⟨y,rfl⟩ := s.2.2 p z
    exact ⟨e.symm y,by rw [b,e.apply_symm_apply]⟩




lemma stronger (s : Base X x L) (r : ℝ) {d} (hd : Here F.S d) (m) :
    let t := (N).stack X x r L d
    Injective (t.showAll.f m) ∧ Exact (t.showAll.f m) (t.stack.f m) ∧
      (((((Q).socket x r L).slot d).X m |>.Van 1) → Surjective (t.stack.f m)) := by
  intro t
  let e := Mode.places p F.S
  have ev (v : ↥F.S) : (e.symm v).u.v = v.val :=
    congrArg Subtype.val (e.apply_symm_apply v)
  have hp : (rat p).toPlace ∈ F.S := by rw [← h.v_p]; exact F.v.2
  have st := j.flows.strong s r b.C hd hp (u := fun v => (e.symm v).u) ev m
  refine transpose st (Equiv.piCongrLeft' (fun u => (t.C u).X m) e) (fun _ => rfl) ?_
  intro z
  rw [Tide.stack_f]
  calc
    _ = ∑ v : ↥F.S, (h.signal.shine X v).f m
        (j.H.ins X x L r b.C d v (e.symm v).u m (z (e.symm v))) := by
      symm
      apply Fintype.sum_equiv e.symm
      exact fun v => (h.rope_f b D j s r d _ m v (ev v) _).symm
    _ = _ := h.signal.shine_all X m _


open Bench
variable {b D}
local notation "P" => Bench.Net.wire (h.net j b D)

lemma same (s : Base X x L) (r)
    {d d'} (i : d' ≤ d) (u z) :
    (P).ins X x r L d' u ((((Q).socket x r L).rise i u.u).L p z) =
      (P).ins X x r L d u z :=
  (N).stay _ (fun m w => by
    rw [into_f h b D j s, into_f h b D j s]
    exact j.flows.up s r b.C i rfl m w) z

lemma lift (s : Base X x L) {r r'} (i : r ≤ r') (d u z) :
    (P).ins X x r' L d u (((((Q).jump x r r' L d).tail u.u x).L p) z) =
      (P).ins X x r L d u z := by
  have step : (Shader.ofKit F.kit).Step r b.C r' b.C := ⟨fun _ => i,fun _ => le_rfl⟩
  exact (N).stay _ (fun m w => by
    rw [into_f h b D j s, into_f h b D j s]
    exact j.flows.raise s step d rfl m w) z

include h in
lemma switch_same (X Y : Fan) (le : X ≤ Y) (eq : X.root = Y.root) (m) :
    (F.B.switch (F.ink.a m) (Fan.test_mono le)) =
      F.B.plain _ (Fan.test_mono le) :=
  h.checked.toBasic.switch_same (h.ink.a m).toAction _ eq


variable {Y : Fan} {L' : Set (Paint K)} {y : ℕ}
lemma clip {r} (s : Base Y x L) (t : Base X x L')
    (le : X ≤ Y) (short : X.Short F.h)
    (c : ((Q).socket x r L).Crop L')
    (d u z) :
    (P).ins X x r L' d u (c.shear p d u.u z) =
      (P).see X Y ((P).ins Y x r L d u z) := by
  apply (N).across le short ((c.beam d).tail u.u x)
  intro m w
  rw [into_f h b D j t, into_f h b D j s,
    h.switch_same X Y le (t.1.trans s.1.symm)]
  exact j.flows.face le t s r b.C d rfl m (c m) ((c m).capTo _ _) _


private lemma lane {r s d d'} (u : (Q).Places) (le : X ≤ Y) (sh : X.Short F.h)
    {W : Tower A.E.R}
    (i : ((Q).socket y s L).root d u.u ⟶t W)
    (k : W ⟶t ((Q).socket x r L').root d' u.u)
    (a : ∀ m w,
      ((N).into X x r L' d' u).f m (k.f m (i.f m w)) =
      (F.B.switch (F.ink.a m) (Fan.test_mono le)).loc _
        (((N).into Y y s L d u).f m w)) (w) :
    (P).ins X x r L' d' u (k.L p (i.L p w)) =
      (P).see X Y ((P).ins Y y s L d u w) := by
  rw [← LinearMap.comp_apply (k.L p), ← Tower.Hom.comp_L]
  exact (N).across le sh (k.comp i) a w

lemma drift
    {E : Seam K} {l h₀ b₀ : ℝ} {d d' : Holes}
    (s : Base Y y L) (t : Base X x L') (le : X ≤ Y) (short : X.Short F.h)
    (he : turn ((X.win y).run K) = E)
    (mem : {seam x y E} ⊆ L')
    (pr : F.coat.Price F.S x y E b.B b.C b.C b.C l h₀ b₀
      (fare K x y d d'))
    (c : ((Q).socket y b.C L).Crop L') (u : (Q).Places)
    (τ : ((Q).socket y b.C L').Turn u.u y x)
    (a : Beam ((Q).socket y b.C L') d ((Q).socket x b.B L') d')
    (k : (((Q).socket y b.C L).root d u.u).L p →ₗ[A.E.R]
      (((Q).socket y b.C L').root d u.u).L p)
    (hk : k = c.shear p d u.u)
    (ha : a = (show Beam ((Q).socket y b.C L') d ((Q).socket x b.B L') d' from
      .op ((F.tier.move x y E b.B b.C b.C b.C (fare K x y d d')).cut mem)
        (fare_le ..))) (z) :
    (P).ins X x b.B L' d' u
        ((a.across τ).L p (k z)) =
      (P).see X Y ((P).ins Y y b.C L d u z) := by
  subst k
  let i := (c.beam d).tail u.u y
  refine lane h j u le short i (a.across τ) (fun m w => ?_) z
  rw [into_f h b D j t, into_f h b D j s]
  let q := (τ m).capTo (-drip K y d)
  let r := (c m).capTo [u.u.trig K y] (-drip K y d)
  have k : (τ.tail d).f m (i.f m w) = (r.trans q).map.cycles 0 w := by
    exact Subtype.ext (r.map_trans q _)
  change j.H.ins X x L' b.B b.C d' _ _ _
    ((a.tail u.u x).f m ((τ.tail d).f m (i.f m w))) = _
  rw [k,ha]
  exact j.flows.move le t s he mem pr rfl m (c m) (r.trans q) _
end Festival.Hyp

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
