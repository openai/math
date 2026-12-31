module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Surf
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.PaySrc

/-!
# Extending through a mask calculation

Suppose we have:

* an action F from R on X filling X scripts;
* k, a mask row on K with src = j(q), whose target
  together with R generates K;
* expected action l of k filling X scripts.

Then to extend F to a script-running action of K (with k acting as l),
it suffices to do it at raw X inputs. In particular, the critical
mask calculation needs only be handled at raw inputs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

open _root_.CategoryTheory DG Carousel DG.Brand LatticeModifications.Cache

set_option backward.isDefEq.lazyProjDelta false

variable {R K X Y Z : DGCat.{0}} {M : Type}

/-- Mapping claims by an action. -/
abbrev charge (H : Act K X Y) (k : Row M K.Obj) : Nick M X Y :=
  k.map H.h

lemma charge_pull (H : Act K X Y) (k : Row M K.Obj) (i : Enh Z X) :
    charge (pull i H) k = (charge H k).pre i := by
  rw [charge,pull,row_h, Strict.enh_h, charge, Nick.pre_eq]

lemma charge_col (H : Act K X Y) (k : Row M K.Obj) (x) :
    k.map (col H x).h = (charge H k).eval x := by
  rw [col,row_h, Strict.enh_h, charge, Nick.eval_eq]

/-- Stable generation by the image of j plus one more. -/
def Board [Stable K] (j : Enh R K) (a : K.Obj) : Prop :=
  ∀ P : K.Obj → Prop, K.triCat.Stable P → (∀ r, P (j.ob r)) → P a → ∀ k, P k

variable {B : DGCat.{0}} [Stable Y] {P : Price Y.triCat}
    {S : Diag seq R → Prop} {j : Enh R K}
    {T : Diag seq B → Prop} {i : Enh B X}
    {F : Act R X Y}

lemma pay_lift {l m : Nick M X Y} {u}
    (t : Route T i) (c : P.DirectComplete)
    (a : Row.Both (Fill P T i) l) (b : Row.Both (Fill P T i) m)
    (e : Fits u l.src m.src)
    (h : PaySrc (l.pre i) (m.pre i) (pre i u)) :
    PaySrc l m u :=
  PaySrc.reflect (i.pre Y).h (Fill P T i)
    (fun hx hy => (t.up Y).bijective _ _ (hx.realizes c) (hy.realizes c))
    a b e h

private lemma hoist [Stable K] [Stable X]
    {H : Act K B Y} (act : FullRun P S j H)
    (p : ∀ a, ReadyRaw P T i (H.ob a))
    (t : Route T i) (a : Arrive T i) (c : P.DirectComplete)
    (f : FullInc P T i F)
    {v} (cmp : Fits v (H.comp j) (pull i F)) :
    ∃ G w z, FullRun P S j G ∧ FullInc P T i G ∧
      Fits w (G.comp j) F ∧ Fits z (pull i G) H ∧
      pulled i w = pre j z * v := by
  obtain ⟨G,z,g,d⟩ := play_inc t c p
  obtain ⟨w,e,m⟩ := FullInc.compare (H := G.comp j) (fun r => g (j.ob r))
    f t c (w := pre j z * v) (by rw [pull_comp]; exact (d.pre j).trans cmp)
  exact ⟨G,w,z,g.surf a (fun b => (stable_fill ..).via_iso
    (fits_column d b).symm.iso (act b)),g,e,d,m⟩

theorem board [Stable K] [Stable X]
    {k : Row M K.Obj} {l : Nick M X Y} {q : R.Obj} {u}
    (source : k.src = j.ob q)
    (gen : Board j k.tgt)
    (t : Route T i) (a : Arrive T i) (c : P.DirectComplete)
    (f : FullInc P T i F)
    (b : Row.Both (Fill P T i) l)
    (latch : Fits u (F.ob q) l.src)
    {H : Act K B Y} (act : FullRun P S j H)
    {v} (cmp : Fits v (H.comp j) (pull i F))
    (cover : PaySrc (charge H k) (l.pre i) (vertex q v * pre i u)) :
    ∃ G w, FullRun P S j G ∧ FullInc P T i G ∧
      Fits w (G.comp j) F ∧ PaySrc (charge G k) l (vertex q w * u) := by
  have p : ∀ x, ReadyRaw P T i (H.ob x) := by
    refine gen _ ((stable_readyRaw ..).comap H.exact)
      (fun r => (stable_readyRaw ..).via_iso (cmp.vertex r).symm.iso
        ((f r).ready t.admits c))
      ((stable_readyRaw ..).via_iso (Row.tgtIso cover.choose).symm
        (b.2.ready t.admits c))
  obtain ⟨G,w,z,h,g,e,d,m⟩ := hoist act p t a c f cmp
  refine ⟨G,w,h,g,e,pay_lift t c ⟨g k.src,g k.tgt⟩ b ?_ ?_⟩
  · change Fits _ (G.ob k.src) _
    rw [source]
    exact (e.vertex q).trans latch
  · have o := PaySrc.move k d
    rw [source] at o
    rw [← charge_pull, map_mul, ← vertex_pulled, m, map_mul, vertex_pre, mul_assoc]
    exact o.trans cover

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
