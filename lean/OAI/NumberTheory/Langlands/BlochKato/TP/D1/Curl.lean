module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Veer
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Prism.Swirl
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.CorkPass

/-!
# Detector reading expressed through contact
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Scale Studio Function Filter
open scoped ENNReal Tower

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {E : Point}

variable {T : Zoom E} {L : Fabric T.target.R (Paint K)} {S : Finset (Place ℚ)}
  {k : ℝ} {x y : ℕ} {a c : ℝ} {d : Paint K}

  {D D' : Day K E} {M : Mallet T L D.scalar} {M' : Mallet T L D'.scalar}
  {J N : Set (Paint K)} {δ : ℝ} {j : ℤ}

lemma spike_head (m : M.Aligned)
    {a e : Paint K} (h : Hits J a) (l : Pierce L J a d e)
    (p : ∀ i, Pierce (D.scalar i) J a d e) (w) :
    spike T p (M.head (insert a J) d 0 w) = M.head J e 1 (l.δ w) := by
  obtain rfl := eq_sub_iff_add_eq.mpr l.eqn
  exact m.delta h l.monic (fun i => (p i).monic) d w

lemma spike_shine (m : M.Aligned)
    {a e : Paint K} (h : Hits J a) (l : Pierce L J a d e)
    (p : ∀ i, Pierce (D.scalar i) J a d e)
    (q : ∀ i, Pierce (D.lit y δ i) J a d e) (w) :
    spike T q (shine M y δ (insert a J) d 0 w) = shine M y δ J e 1 (l.δ w) := by
  rw [shine_run,shine_run,← spike_head m h l p]
  rw [← spike_run T p q _ (add_zero d).le]
  simp only [Day.cut_beam]

namespace Curl

variable (f : Flint K) (g : Gauge K) (S k x y)

abbrev tgt := g.cuts x y ∅
abbrev cuts := insert (f.mark x y) (g.cuts x y ∅)

lemma inc : f.cuts x y ⊆ cuts x y f g :=
  Set.insert_subset_insert (Set.empty_subset _)

abbrev fee := f.fee S k x + g.fee S y
abbrev endD (d : Paint K) := g.outD S y d + f.mark x y

lemma pay (d) : f.inputD S k x y d + fee S k x y f g ≤ endD S x y f g d :=
  (add_assoc ..).ge.trans ((add_le_add_left (f.pay S k x y d) _).trans (add_right_comm ..).le)

abbrev op (D : Day K E) (c : ℝ) (m) :
    (D.base.F m).Op ((D.bulb y g.δ).F m) (cuts x y f g) (fee S k x y f g) :=
  (((g.arrow S x y D c ∅).op m).cut (Set.subset_insert ..)).comp
    (((f.ignite S k x y D c).op m).cut (inc x y f g))

abbrev seed (w : f.Seed S k x y T L d) :=
  ((L.res (inc x y f g) _).H 0) w

lemma gen_eq (w : f.Seed S k x y T L d) :
    f.gen S k x y M c d w =
      spike T (fun i => f.pierce x y (D.lit x c i) d)
        (run T (fun _ => (f.ignite S k x y D c).op _) (f.pay S k x y d) 0
          (M.head _ _ _ w)) := by
  symm
  rw [Flint.gen,LinearMap.comp_apply]
  apply twice_tri
  intro; exact fun _ => rfl

lemma read_gen (m : M.Aligned) (b : Bits (cuts x y f g))
    (p : ∀ i, Pierce (D.lit x c i) (tgt x y g) (f.mark x y) (d+f.mark x y) d)
    (q : ∀ i, Pierce (D.lit y g.δ i) (tgt x y g) (f.mark x y)
      (endD S x y f g d) (g.outD S y d)) (w) :
    g.read S x y D c ∅ d (f.gen S k x y M c d w) =
      spike T q (run T (fun i => op S k x y f g D c (height D.p i)) (pay S k x y f g d) 0
        (M.head _ _ _ (seed S k x y f g w))) := by
  rw [g.read_eq,gen_eq]
  let sub := Set.empty_subset (tgt x y g)
  rw [← spike_pass T _ p _
      (fun _ => Fabric.to_res _ sub _)
      (fun _ => Fabric.to_res _ (inc x y f g) _)]
  unfold Day.move
  rw [← spike_run T p q _ (add_right_comm ..).le,
    inlay_run, run_comp,m.inlay _ b]

end Curl

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
