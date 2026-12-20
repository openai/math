module

public import OAI.NumberTheory.BSD.C07.Melt.Event
import OAI.NumberTheory.BSD.C07.Pair.Rooting.API
import OAI.NumberTheory.BSD.C04.Herm.Basic

/-!
# Transporting hits: two criteria and naturality of the pencil rows

* `Motion`: between two slots, carrying packet, subbox, and pencil structure.
* `Slip`: identifying such slot structure after peeling a tensor factor.

Here we address the pencil part, working with bundle arrows (no cuts yet).
The reason split sections are so convenient is that one can do a calculation
for one such arrow (e.g., threading an extra wire) and upgrade additively.

`Lens` is just the parameters of a trial, to name the input and output slots,
their vertical marker arrows, etc.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

set_option autoImplicit false

namespace OAI.NumberTheory.BSD

theorem GOp.comm_square {C : Stage} {I : Type*} [AddCommGroup I]
    {X : I → C.Obj} {f g : GOp X X}
    (h : Commute g f) {a b c d : I}
    (rect : b + c = a + d) :
    g.run b d ∘ₒ f.run a b = f.run c d ∘ₒ g.run a c := by
  have iff : a + f.deg = b ↔ c + f.deg = d := by
    rw [← add_right_cancel_iff (a := c), rect, add_assoc, add_right_inj, add_comm f.deg]
  by_cases hb : a + f.deg = b
  · rw [← GOp.run_mul_right _ _ hb, h.eq, GOp.run_mul_left _ _ _ (iff.mp hb)]
  · rw [f.off hb, f.off (mt iff.mpr hb)]
    simp

end OAI.NumberTheory.BSD

namespace OAI.NumberTheory.BSD.C07.Trial
open AC

section Thread
variable {A : AC} [A.Tensor] {Y Y' N : A.Bundle}

/-- Extra wire emerges. -/
def thread (j : Y ≅ᵦ Y' ⊗ᵦ N) (Z : A.Bundle) :
    Y ⊗ᵦ Z ≅ᵦ (Y' ⊗ᵦ Z) ⊗ᵦ N :=
  (j.tens (.refl _)).trans (Y'.rightComm N Z)

theorem thread_nat {W W' Z Z' : A.Bundle}
    {j : Y ≅ᵦ Y' ⊗ᵦ N} {k : W ≅ᵦ W' ⊗ᵦ N}
    {f : Y ⟶ᵦ W} {f' : Y' ⟶ᵦ W'}
    (h : k.hom ∘ᵦ f = f' ⊗ₕᵦ N.id ∘ᵦ j.hom)
    (g : Z ⟶ᵦ Z') :
    (thread k Z').hom ∘ᵦ f ⊗ₕᵦ g =
      (f' ⊗ₕᵦ g) ⊗ₕᵦ N.id ∘ᵦ (thread j Z).hom := by
  simp only [thread, Bundle.Iso.trans_hom, Bundle.Iso.tens_hom, Bundle.Iso.refl_hom]
  rw [← Bundle.rightComm_nat_assoc, Bundle.Hom.comp_assoc]
  simp [h]

end Thread

variable [RFClosed]
variable {S : ArithSys} {E : Geo} {ι κ : Type} [Finite ι] [Finite κ]

structure Lens (T : Thermos S E ι) (d : Dial) where
  i : ι
  a : ι → ℚ
  B : Box
  w : ℝ

namespace Lens
variable {T : Thermos S E ι} {d : Dial} (l : Lens T d)

abbrev Y := T.Y l.a l.B l.w
abbrev hot := T.Y (d.hot l.i l.a) l.B l.w
abbrev pkt := T.pktCut l.a l.B l.w l.i
abbrev box := (T.X l.a).slotCut l.B l.w
abbrev mark (s) := (T.mark l.i s l.a (d.hot l.i l.a)).slot l.B l.w

variable (R : Recipe S E d)

abbrev X := l.Y ⊗ᵦ R.fuel
abbrev hotX (k) := l.hot ⊗ᵦ R.flask k
abbrev burst (k) (α : Colr) : l.X R ⟶ᵦ l.hotX R k :=
  R.burst T l.i l.a l.B l.w k α

abbrev spark := R.sparkAt T l.i l.a l.B l.w S.A.genPoint
abbrev fog (τ) := R.fogAt T l.i τ l.a l.B l.w S.A.genPoint
abbrev hit (τ) := R.hit T l.i τ l.a l.B l.w

variable {T' : Thermos S E κ} (l' : Lens T' d)

structure Motion (f : l.Y ⟶ᵦ l'.Y) : Prop where
  sub : l'.B ≤ l.B
  box : ∀ b ≤ l'.B, f.fiber.dmap (l'.box b) ≤ l.box b
  pkt (g r) : f.fiber.dmap (l'.pkt g r) ≤ l.pkt g r
  mark : ∃ u : l.hot ⟶ᵦ l'.hot, ∀ s, l'.mark s ∘ᵦ f = u ∘ᵦ l.mark s

structure Slip {N : S.A.Bundle} (j : l.Y ≅ᵦ l'.Y ⊗ᵦ N) : Prop where
  eq : l'.B = l.B
  box : ∀ b ≤ l'.B, S.A.genPoint.hoist j (l'.box b) = l.box b
  pkt (g r) : S.A.genPoint.hoist j (l'.pkt g r) = l.pkt g r
  mark : ∃ u : l.hot ≅ᵦ l'.hot ⊗ᵦ N, ∀ s,
    u.hom ∘ᵦ l.mark s = l'.mark s ⊗ₕᵦ N.id ∘ᵦ j.hom

theorem burst_induction₂ (k : Sig)
    (P : (l.X R ⟶ᵦ l.hotX R k) → (l'.X R ⟶ᵦ l'.hotX R k) → Prop)
    (zero : P 0 0)
    (add : ∀ ⦃x y x' y'⦄, P x x' → P y y' → P (x+y) (x'+y'))
    (step : ∀ s f, P (l.mark s ⊗ₕᵦ f) (l'.mark s ⊗ₕᵦ f))
    (α) : P (l.burst R k α) (l'.burst R k α) := by
  unfold burst
  rw [Recipe.burst_expand, Recipe.burst_expand]
  classical
  induction (Finset.univ : Finset Colr) using Finset.induction_on with
  | empty => simpa
  | insert β t h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    refine add ?_ ih
    rw [Recipe.flash_expand, Recipe.flash_expand]
    induction (R.card k α β) with
    | nil => simpa
    | cons x xs ih' =>
      simp only [List.map_cons, List.sum_cons, Bundle.Hom.add_comp,
        Bundle.Hom.tens_comp_tens, Bundle.Hom.comp_id]
      exact add (step _ _) ih'

theorem burst_induction (k : Sig)
    (P : (l.X R ⟶ᵦ l.hotX R k) → Prop)
    (zero : P 0)
    (add : ∀ ⦃x y⦄, P x → P y → P (x+y))
    (step : ∀ s f, P (l.mark s ⊗ₕᵦ f))
    (α) : P (l.burst R k α) :=
  burst_induction₂ l R l k (fun x _ => P x) zero
    (fun _ _ _ _ h => add h) step α

variable {l l'}

theorem burst_nat {f : l.Y ⟶ᵦ l'.Y} {u : l.hot ⟶ᵦ l'.hot}
    (h : ∀ s, l'.mark s ∘ᵦ f = u ∘ᵦ l.mark s) (k α) :
    l'.burst R k α ∘ᵦ f ⊗ₕᵦ R.fuel.id =
      u ⊗ₕᵦ (R.flask k).id ∘ᵦ l.burst R k α := by
  refine burst_induction₂ l R l' k
    (fun x y => y ∘ᵦ f ⊗ₕᵦ R.fuel.id = u ⊗ₕᵦ (R.flask k).id ∘ᵦ x) ?_ ?_ ?_ α
  · simp
  · intro _ _ _ _ h₁ h₂
    rw [Bundle.Hom.add_comp, Bundle.Hom.comp_add, h₁, h₂]
  · simp [h]

theorem burst_thread {N : S.A.Bundle} {j : l.Y ≅ᵦ l'.Y ⊗ᵦ N}
    {u : l.hot ≅ᵦ l'.hot ⊗ᵦ N}
    (h : ∀ s, u.hom ∘ᵦ l.mark s = l'.mark s ⊗ₕᵦ N.id ∘ᵦ j.hom) (k α) :
    (thread u (R.flask k)).hom ∘ᵦ l.burst R k α =
      (l'.burst R k α) ⊗ₕᵦ N.id ∘ᵦ (thread j R.fuel).hom := by
  refine burst_induction₂ l R l' k
    (fun x y => (thread u (R.flask k)).hom ∘ᵦ x = y ⊗ₕᵦ N.id ∘ᵦ (thread j R.fuel).hom)
    ?_ ?_ (fun s => thread_nat (h s)) α
  · simp
  · intro _ _ _ _ h₁ h₂
    rw [Bundle.Hom.comp_add, Bundle.Hom.add_tens, Bundle.Hom.add_comp, h₁, h₂]

end Lens

variable {d : Dial} {T : Thermos S E ι} {R : Recipe S E d}
  {X : RDiag S.A (goodPrimes E)}

def Nook.lens (n : Nook T R X) (B : Box) (w : ℝ) : Lens T d :=
  ⟨n.i, n.a, B, w⟩

abbrev Thermos.lens (T : Thermos S E ι) (d : Dial)
    (i : ι) (a : ι → ℚ) (B : Box) (w : ℝ) : Lens T d :=
  ⟨i,a,B,w⟩

namespace Thermos.Valid
variable (d : Dial) {i : ι} {a b : ι → ℚ}
variable {m : PktMode} {c K : ℝ}

theorem motion_op (hi : a i = b i) (B : Box) (w : ℝ)
    (f : GOp T.pkt.W T.pkt.W)
    (hr : ∀ A A', T.pkt.Respects (f.run A A'))
    (hc : ∀ t, Commute (T.marks i t) f) :
    (T.lens d i a B w).Motion (T.lens d i b B w)
      ((f.run (.diag a) (.diag b)).rf.slot B w) where
  sub := le_rfl
  box _ h := BDiag.Hom.dmap_slotCut_le _ h _
  pkt g r := Hom.dmap_le_iff_le_dcomap.mpr (hr _ _ B w (.axis i) g r)
  mark := by
    refine ⟨(f.run (.diag (d.hot i a)) (.diag (d.hot i b))).rf.slot B w, fun s => ?_⟩
    have rect : Herm.diag b + .diag (d.hot i a) =
        Herm.diag a + .diag (d.hot i b) := by
      rw [← Herm.diag_add, ← Herm.diag_add]
      congr 1
      funext j
      rw [Pi.add_apply, Pi.add_apply]
      by_cases h : j = i
      · rw [h, hi, Dial.hot_self, Dial.hot_self]
      · rw [d.hot_of_ne h, d.hot_of_ne h, add_comm]
    have h := congrArg Hom.rf (GOp.comm_square (hc s) rect)
    rw [Hom.rf_comp, Hom.rf_comp] at h
    exact congrArg (fun u => BDiag.Hom.slot u B w) h

theorem motion_wall (h : T.Valid m c K) (hi : a i = b i) (q B w) :
    (T.lens d i a B w).Motion (T.lens d i b B w)
      ((T.wall q a b).slot B w) :=
  motion_op d hi B w _ (h.pkt.respects q) (fun _ => (h.marks.mark i).commutes ..)

theorem motion_mark (h : T.Valid m c K) (hi : a i = b i) (j s B w) :
    (T.lens d i a B w).Motion (T.lens d i b B w)
      ((T.mark j s a b).slot B w) :=
  motion_op d hi B w _ ((h.marks.mark j).respects s) (fun _ => h.marks.commuting ..)

end Thermos.Valid
end OAI.NumberTheory.BSD.C07.Trial
