module

public import OAI.NumberTheory.Langlands.DG.Discrete
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.DG.StableDiag
public import OAI.NumberTheory.Langlands.PriceDefs
import OAI.NumberTheory.Langlands.DG.Control
import OAI.NumberTheory.Langlands.Cuts.Trunc

/-!
# Pointwise cuts for a nonpositive indexing category

The top unit band can be peeled off. Enhance the band and lift
its inclusion because all relevant negative Ext vanish.
-/

namespace OAI.NumberTheory.Langlands.Cuts

open DG CategoryTheory

variable {D : DGCat.{0}} [Stable D] (P : Cuts D.triCat)
    {K : DGCat.{0}} (k : K.Nonpos) {p : ℝ}

public lemma noNeg {X Y} (a : P.High p X) (b : P.Low (p+1) Y) :
    D.NoNeg X Y := by
  rw [D.noNeg_shift]
  intro n hn
  have c : P.Low p (D.triCat.shift Y n) := by
    have h : n ≤ -1 := by omega
    clear hn
    induction n, h using Int.leInductionDown with
    | base => exact P.low_shift (D.triCat.shift_neg_one Y) b le_rfl
    | pred n _ ih => exact P.low_shift (D.triCat.susp_shift' Y n) ih (by linarith)
  exact ⟨fun f g => (P.orth a c f).trans (P.orth a c g).symm⟩

include k

public lemma diagram_orth {X Y : Enh K D}
    (a : ∀ i, P.High p (X.ob i)) (b : ∀ i, P.Low p (Y.ob i)) (f : X ⟶ Y) : f = 0 :=
  (k.bijective X Y (fun i j => P.noNeg (a i) (P.low_mono (b j) (by linarith)))).injective
    (NatTrans.ext (funext fun i =>
      (P.orth (a i) (b i) _).trans (P.orth (a i) (b i) _).symm))

private def Parts (p : ℝ) (X : Enh K D) : Prop :=
  ∃ A B : Enh K D, (∀ i, P.High p (A.ob i)) ∧ (∀ i, P.Low p (B.ob i)) ∧
    (K ⇉ D).triCat.ext A X B

private lemma peel {X : Enh K D} (b : ∀ i, P.Low (p+1) (X.ob i)) :
    Parts P p X := by
  let H : D.Obj ⥤ D.Obj := P.upperF p
  have : H.Additive := ⟨P.upperMap_add p _ _⟩
  obtain ⟨A,h⟩ := k.enhance (X.h ⋙ H) (fun i j =>
    P.noNeg (P.upper_high p (X.ob i)) (P.low_left (P.cut p _).ext (b j)
      (P.lower_low p _) (by linarith)))
  have a : ∀ i, P.High p (A.h.obj i) := by
    rw [h]
    exact fun i => P.upper_high p (X.ob i)
  obtain ⟨f,bf⟩ : ∃ f : A.h ⟶ X.h, ∀ i {Y} (g : X.ob i ⟶ Y),
      D.triCat.tri (f.app i) g → P.Low p Y := by
    rw [h]
    refine ⟨⟨fun i => P.inc p (X.ob i), fun _ _ _ => P.upperMap_inc _ _⟩,
      fun i Y g t => ?_⟩
    exact P.low_iso (P.lower_low p _) ((P.cut_tri p _).cone_iso t).choose
  obtain ⟨r,rfl⟩ := (k.bijective A X (fun i j => P.noNeg (a i) (b j))).surjective f
  obtain ⟨B,g,t⟩ := (K ⇉ D).triCat.cone r
  exact ⟨A,B,a,fun i => bf i _ ((vert D i).exact t), t.ext⟩

private lemma peel_many (n : ℕ) (X : Enh K D) (b : ∀ i, P.Low (p+n+1) (X.ob i)) :
    Parts P p X := by
  induction n generalizing X with
  | zero => exact P.peel k (by simpa using b)
  | succ n ih =>
    obtain ⟨A,Y,a,l,t⟩ := P.peel k b
    obtain ⟨B,U,b,u,s⟩ := ih Y (fun i => P.low_mono (l i) (by push_cast; linarith))
    obtain ⟨E,r,e⟩ := t.assoc' s
    exact ⟨E, U, fun i => P.high_ext (e.map (vert D i).exact)
      (P.high_mono (a i) (by linarith [Nat.cast_nonneg (α := ℝ) (n+1)]))
      (b i), u,r⟩

public theorem diagram_cut [Finite K.Obj] (p : ℝ) (X : Enh K D) :
    ∃ A B : Enh K D, (∀ i, P.High p (A.ob i)) ∧ (∀ i, P.Low p (B.ob i)) ∧
      (K ⇉ D).triCat.ext A X B := by
  choose _ b _ l using fun i : K.Obj => P.bounded (X.ob i)
  obtain ⟨u,m⟩ := (Set.finite_range b).bddAbove
  obtain ⟨n,r⟩ := exists_nat_gt (u-p)
  exact P.peel_many k n X fun i => P.low_mono (l i)
    ((m ⟨i,rfl⟩).trans (by linarith))

end OAI.NumberTheory.Langlands.Cuts
