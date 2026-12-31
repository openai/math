module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Ward
public import OAI.NumberTheory.Langlands.BiproductWidth
public import OAI.NumberTheory.Langlands.Recording.Wire
import OAI.NumberTheory.Langlands.AbelBipro

/-!
Score invariants transfer via all cuts related in a Link (`Rel`).
Can even transfer biproduct-sector invariants involving flags after
repetition: the wire between repeats comes from passive matrices
respecting the mounts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open scoped Ac


open Recording

variable {N C D : Ac.{0}} {F : AF N C}

namespace Mount.Fits

variable {X : C} {P : N} {e : Mor X (F P)} {σ : Type} [Finite σ]
variable {Y : σ → C} {E : σ → N} {m : ∀ i, Mor (Y i) (F (E i))}

theorem to_heap {f : Mor X (bipro Y)} {u : Mor P (bipro E)}
    (h : ∀ i, Fits F e (m i) (f ≫ₐ bipro.proj Y i) (u ≫ₐ bipro.proj E i)) :
    Fits F e (heap F m) f u := by
  apply (F.mapBipro (biproData E)).ext_in
  intro i
  have g := proj F m i
  unfold Fits at g h
  change _ ≫ₐ F.map (bipro.proj E i) = _ ≫ₐ F.map (bipro.proj E i)
  rw [Mor.seq_assoc, ← g, ← Mor.seq_assoc, h, F.map_seq, Mor.seq_assoc]

variable (F) (m : ∀ i, Mor (Y i) (F (E i)))

theorem event {I : Type} (p : σ → Equiv.Perm I) (i j : I) :
    Fits F (heap F m) (heap F m) (event Y p i j) (event E p i j) := by
  unfold Recording.event
  refine map (fun s => ?_)
  split
  · exact refl _
  · exact zero _ _

theorem wire [Abel N] [Abel C] {J : Type} [Finite J]
    (g : σ → Equiv.Perm J) :
    Fits F (heap F (fun _ : J => heap F m)) (heap F (fun _ : J => heap F m))
      (wire Y g).hom (wire E g).hom := by
  apply to_heap
  intro j
  apply to_heap
  intro s
  rw [Mor.seq_assoc, Mor.seq_assoc, wire_hom_proj, wire_hom_proj]
  exact (proj ..).seq (proj ..)

end Mount.Fits

namespace Ward.Link

private theorem prodPi [Abel C] {I : Type} [Fintype I] {X : I → C}
    (U : ∀ i, Sb (X i)) :
    Sb.prodPi U = Finset.univ.sup fun i => (bipro.incl X i).push (U i) :=
  eq_of_forall_ge_iff (fun _ => by simp [Sb.prodPi_le_iff, Mor.push_le_iff])

variable [Abel C] [Abel D] [Measured C] [Measured D] {G : AF N D}
variable {W : Ward F G}
variable {I : Type} [Finite I] {X : I → C} {Y : I → D} {L : ∀ i, W.Link (X i) (Y i)}

theorem Like.prod {U : ∀ i, Sb (X i)} {V : ∀ i, Sb (Y i)}
    (h : ∀ i, (L i).Like (U i) (V i)) :
    (family L).Like (Sb.prodPi U) (Sb.prodPi V) := by
  let := Fintype.ofFinite I
  rw [prodPi, prodPi]
  exact .finite (fun i => (h i).incl) _

variable [LengthComplete C] [LengthComplete D]

/-- Flags with synchronized cuts. -/
def Rel {A : C} {B : D} (M : W.Link A B) (p : Score (Sb A)) (q : Score (Sb B)) : Prop :=
  ∀ t, M.Like (p.ge t) (q.ge t)

namespace Rel

variable {A : C} {B : D} {M : W.Link A B}
variable {p p' : Score (Sb A)} {q q' : Score (Sb B)}

theorem constant (M : W.Link A B) (r : ℝ) :
    M.Rel (.constant r) (.constant r) := by
  intro t
  simp
  split
  · exact .top M
  · exact .bot M

theorem le_iff (h : M.Rel p q) (h' : M.Rel p' q') : p ≤ p' ↔ q ≤ q' :=
  forall_congr' fun t => (h t).le_iff (h' t)

theorem inRange (h : M.Rel p q) (a b : ℝ) : p.InRange a b ↔ q.InRange a b :=
  and_congr ((constant M a).le_iff h) (h.le_iff (constant M b))

theorem pairLaw (h : M.Rel p q) (h' : M.Rel p' q') :
    p.pairLaw p' = q.pairLaw q' := by
  have e : p.IsPairLaw p' = q.IsPairLaw q' := by
    unfold Score.IsPairLaw
    congr! 5 with μ s t
    exact ((h s).inf (h' t)).rank
  unfold Score.pairLaw
  rw [e]

theorem npair (h : M.Rel p q) (h' : M.Rel p' q') :
    p.npair p' = q.npair q' :=
  congrArg₂ (· / ·) (by rw [Score.pair, Score.pair, h.pairLaw h']) (Like.top M).rank

theorem nd2 (h : M.Rel p q) (h' : M.Rel p' q') :
    p.nd2 p' = q.nd2 q' :=
  congrArg₂ (· / ·) (by rw [Score.d2, Score.d2, h.pairLaw h'])
    (congrArg Real.sqrt (Like.top M).rank)

theorem diag (h : M.Rel p q) :
    (family (fun _ : I => M)).Rel (p.diag I) (q.diag I) :=
  fun t => Like.prod (fun _ => h t)

theorem charge (L : ∀ i, W.Link (X i) (Y i)) (v : I → ℝ) :
    (family L).Rel (.charge X v) (.charge Y v) := by
  intro t
  rw [Score.charge, Score.charge, Score.ge_direct, Score.ge_direct]
  exact Like.prod fun i => constant (L i) _ t

variable {r : Score (Sb (bipro X))} {s : Score (Sb (bipro Y))}

theorem width (h : (family L).Rel r s) (v : I → ℝ) :
    r.width v = s.width v := by
  unfold Score.width
  rw [h.npair (charge L v), h.npair (charge L (-v))]

theorem eventLoss (h : (family L).Rel r s) {J : Type} (π : I → Equiv.Perm J) (b : ℝ) :
    EventLoss r π b ↔ EventLoss s π b := by
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun t => ?_
  have e := (h (t+b)).push (L' := family L)
    (Mount.Fits.event F (fun i => (L i).enter) π i j)
    (Mount.Fits.event G (fun i => (L i).exit) π i j)
  rw [Mor.sends_iff_push, Mor.sends_iff_push]
  exact e.le_iff (h t)

theorem wireCost [Abel N] (h : (family L).Rel r s)
    {J : Type} [Finite J] (g : I → Equiv.Perm J) :
    wireCost r g = wireCost s g := by
  unfold Recording.wireCost
  refine h.diag.nd2 (fun t => ?_)
  exact (h.diag t).push
    (Mount.Fits.wire F (fun i => (L i).enter) g)
    (Mount.Fits.wire G (fun i => (L i).exit) g)

theorem bitCost [Abel N] (h : (family L).Rel r s)
    {J : Type} [Finite J] (π : I → Equiv.Perm J) :
    bitCost r π = bitCost s π :=
  h.wireCost _

end Rel
end Ward.Link
end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
