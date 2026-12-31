module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Select

/-!
# Intertwiners of row scalars

Scale algebra for the TP lower bound.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Studio DC Function

variable {R T : Type} [Ring R] [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
  {F : Fabric R T} {a : Dust F} {K : Set T} {t : T}

namespace Dust

namespace Select

variable {I : ℕ → Type} {g : a.Good K} {φ : Zrows I →+* F.Op F K 0}
    (h : Select g φ)

include h

section

variable {J : ℕ → Type} {G : Fabric R T} {b : Dust G} {L : Set T} {u : T}
    {g' : b.Good L} {φ' : Zrows J →+* G.Op G L 0} (h' : Select g' φ')

/-- Intertwining even without an operator or array map. Match only one rounding.
Vectors here are total cochains in the two slots. -/
lemma inter
    (p : F.slot K t → G.slot L u) (q : a.X.slot K t → b.X.slot L u)
    {d : HZ} (hd : Den d)
    (prom : ∀ e v y, Den e → (g.win t).Rep e v y →
      (g'.win u).Rep (d*e) (p v) (q y))
    {c : HZ} {z : Zrows I} {z' : Zrows J} {x : Aqp I} {x' : Aqp J}
    (r : Round c z x) (r' : Round c z' x')
    (comm : ∀ v, p (((φ z).diag t).f v) = ((φ' z').diag u).f (p v))
    (y) : q (((h.act x).diag t).f y) = ((h'.act x').diag u).f (q y) := by
  obtain ⟨v,hv⟩ := (g.win t).exists_rep 1 y
  have i := prom _ _ _ (r.den.mul Den.one) ((h.promotes r).diag _ Den.one hv)
  rw [comm, mul_left_comm] at i
  exact i.unique ((h'.promotes r').diag _ (hd.mul Den.one) (prom _ _ _ Den.one hv))
    (r.den.mul (hd.mul Den.one))

end

open Filter in
lemma act_ae {x x' : Aqp I} (e : ∀ᶠ n in uf.f, x.val n = x'.val n) :
    h.act x = h.act x' := by
  have k (p : Selector I) : p.eval x.val = p.eval x'.val := by
    rw [p.eval_def, p.eval_def, UFrame.cls_eq]
    filter_upwards [p.large,e] with n hn eq
    rw [p.fn_eq hn, p.fn_eq hn, eq]
  have r := Round.floor_round x
  exact (h.promotes r).unique (h.promotes ⟨r.den, fun p => by rw [← k]; exact r.error p⟩)

lemma act_restrict {L} {g' : a.Good L} {φ' : Zrows I →+* F.Op F L 0}
    (h' : Select g' φ') (c : F.Covers K L) (w : a.X.Covers K L)
    (e : ∀ z, (φ z).restrict c = φ' z) (x) :
    (h.act x).restrict w = h'.act x := by
  have r := Round.floor_round x
  have i := (h.promotes r).restrict g' g' c w
  rw [e] at i
  exact i.unique (h'.promotes r)

end Select

end Dust
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
