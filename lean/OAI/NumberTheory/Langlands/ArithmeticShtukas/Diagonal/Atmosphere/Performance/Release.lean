module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Performance.Landing
import OAI.NumberTheory.Langlands.StorageLiberate
import OAI.NumberTheory.Langlands.StorageCountable

/-!
# Liberation of any finite set of images
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere

open scoped Ac

namespace Performance

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}}
  {G H : Stock K S} {t : Tie G H} {P : Desk t}
  {X Y Z : K}
  [Wires.ExtensionKit.{0,0}] {B : Cloud} {F : TFun K B.N}
  {w : Weather G H B F} (π : Performance P w)

private theorem range_open (d : ℝ) (e : IsoA (P.ob (tUnit K)) (P.ob Z))
    (f : P.arr X Y) :
    (π.eval d (P.A.openR e f)).range =
      (π.eval d (P.A.addIso e Y).hom).push (π.eval d f).range := by
  have h : (π.eval d (P.A.addIso e X).inv).Epic :=
    (π.evalIso d _).inv_epic
  rw [Active.openR, eval_seq, eval_seq, h.range_seq, Mor.range_seq]

variable [H.Sound]

open Filter in
theorem release (d : ℕ → ℝ) (p : ∀ i, Sb (B.W.eval (d i) (F X)))
    (n : ℕ) (hp : ∀ i, π.Image (p i)) :
    ∃ (U : K) (c : IsoA (P.ob X) (P.ob U)),
      ∀ i < n, π.Unbound ((π.eval (d i) c.hom).push (p i)) := by
  choose V f hf using hp
  have ev : ∀ᶠ r in S.tails, ∀ i : Fin n, P.stored.Supports r (f i) :=
    eventually_all.mpr (fun _ => P.stored.eventually_supports _)
  obtain ⟨r,hr,h⟩ := (S.eventually_tiny.and ev).exists
  obtain ⟨E,hE,s,hs⟩ := P.exists_handle r hr
  obtain ⟨u⟩ := P.iso (G.port.rank_unit.trans hE.symm)
  obtain ⟨e,-,he⟩ := hs.liberate u hr S.bank_top
  refine ⟨_, P.A.addIso e X, fun i hi => ?_⟩
  rw [← hf, ← range_open]
  exact ⟨_, _, he (h ⟨i,hi⟩), rfl⟩

theorem landing_unbound (X : K) (h : G.rank Z = 1) :
    ∃ e : IsoA (P.ob X) (P.ob (X ⊗ₒ Z)),
      ∀ {d : ℝ} {p : Sb (B.W.eval d (F X))}, π.Unbound p →
        (π.landing d e).hom.push p = B.R.cyl (F Z) p := by
  obtain ⟨u⟩ := P.iso (G.port.rank_unit.trans h.symm)
  refine ⟨P.A.addIso u X, ?_⟩
  rintro d _ ⟨Y,f,hf,rfl⟩
  refine π.landing_cyl _ _ _ (P.A.addIso u Y) ?_
  rw [← P.A.openR_of_commute u (hf.commute_all _), Active.openR, ← Mor.seq_assoc,
    IsoA.hom_inv, Mor.aid_seq]

end Performance

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere
