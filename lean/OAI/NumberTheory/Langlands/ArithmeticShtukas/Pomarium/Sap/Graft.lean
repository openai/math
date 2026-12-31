module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Threads
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap.Fan
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.PowerRetract

/-! # Columns splitting a unit of cargo in an open hedge

`Graft` gives raw up/down maps (not supported in the hedge in general).
The columns constituting the splitter **commute** with arrows supported
in the hedge, hence give naturality there. Also a twist on two units of
cargo, which **is** supported in the hedge (it's passive).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap
open LatticeModifications PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

structure Graft (H : Hedge M) (d : ∀ i, M.N i) where
  open_ : H.Open
  n : ℕ
  push i : Fin n → (M.bench i).Arr (d i) (tUnit _)
  pull i : Fin n → (M.bench i).Arr (tUnit _) (d i)
  good : ∀ᶠ i in H.st.U.f, (∑ k, push i k ≫ₐ pull i k) = aid _ ∧
    (∀ k, (M.bench i).s.Supports (H.region i)ᶜ (push i k)) ∧
    (∀ k, (M.bench i).s.Supports (H.region i)ᶜ (pull i k))

namespace Graft

variable {H : Hedge M} {d : ∀ i, M.N i}

theorem exists_graft (o : H.Open)
    (bank : ∀ᶠ i in H.st.U.f, (M.bench i).S.Bank (H.region i)ᶜ)
    (hd : ∃ c, ∀ᶠ i in H.st.U.f, (M.bench i).rank (d i) ≤ c) :
    Nonempty (Graft H d) := by
  obtain ⟨c, e⟩ := hd
  obtain ⟨n, hn⟩ := exists_nat_gt c
  have h := (bank.and e).mono (fun i hi =>
    (M.bench i).power_retract hi.1 (hi.2.trans hn.le))
  obtain ⟨p, hp⟩ := H.st.U.eventually_exists.mp h
  obtain ⟨q, hq⟩ := H.st.U.eventually_exists.mp hp
  exact ⟨⟨o, n, p, q, hq⟩⟩

variable (P : Graft H d) {d' : ∀ i, M.N i} (Q : Graft H d')

def up (v : Grain M.N) (k : Fin P.n) : Shoot M (v.wr d) v :=
  fun i => eject _ (P.push i k) _ _

def down (v : Grain M.N) (k : Fin P.n) : Shoot M v (v.wr d) :=
  fun i => Column.into _ (P.pull i k) _ _

def spin (_ : Graft H d') (v : Grain M.N) : H.Arrow ((v.wr d').wr d) ((v.wr d).wr d') :=
  ⟨.fromWire _ _ _ rfl (fun i => (M.bench i).F.map (twist (v.aux i) (d' i) (d i))),
    by
      refine P.open_.fromWire ?_ ?_
      exact .of_forall fun _ => Stored.supports_passive ..⟩

private lemma val_sum {ι : Type} [Fintype ι] {v w : Grain M.N}
    (f : ι → Shoot M v w) (i) :
    (∑ k, f k).val i = ∑ k, (f k).val i :=
  map_sum (AddMonoidHom.mk' (fun g : Shoot M v w => g.val i) (fun _ _ => rfl)) f Finset.univ

theorem total (v : Grain M.N) :
    Shoot.Same H.st.U (∑ k, (P.up v k).seq (P.down v k)) (.id _ _) := by
  refine P.good.mono (fun i h => ?_)
  rw [val_sum]
  exact eject_into (M.bench i).A (M.R i) (x := v.atom i) _ _ h.1

theorem spin_twice (v) :
    (P.spin Q v).shoot.seq (Q.spin P v).shoot = .id _ _ :=
  funext fun i => turn_turn (M.bench i).A (R := M.R i) (x := v.atom i) (Y := d' i) (Z := d i)

theorem spin_up (v : Grain M.N) (k) :
    (Q.spin P v).shoot.seq (P.up (v.wr d') k) = (P.up v k).spectate d' :=
  funext fun i => turn_eject (M.bench i).A (R := M.R i) (x := v.atom i) (Z := d' i) (P.push i k)

theorem spin_down (v : Grain M.N) (k) :
    (P.down (v.wr d') k).seq (P.spin Q v).shoot = (P.down v k).spectate d' :=
  funext fun i => into_turn (M.bench i).A (R := M.R i) (x := v.atom i) (Z := d' i) (P.pull i k)

variable {v w : Grain M.N}

theorem up_natural (f : H.Arrow v w) (k) :
    Shoot.Same H.st.U ((f.shoot.spectate d).seq (P.up w k))
      ((P.up v k).seq f.shoot) :=
  (f.legal.supports.and P.good).mono fun i h =>
    seq_eject _ _ (f.shoot.val i) (h.1.commute (h.2.2.1 k) disjoint_compl_right)

theorem down_natural (f : H.Arrow v w) (k) :
    Shoot.Same H.st.U (f.shoot.seq (P.down w k))
      ((P.down v k).seq (f.shoot.spectate d)) :=
  (f.legal.supports.and P.good).mono fun i h =>
    (Column.into_seq _ _ (f.shoot.val i) (h.1.commute (h.2.2.2 k) disjoint_compl_right)).symm

abbrev drag (f : H.Arrow v w) : H.Arrow (v.wr d) (w.wr d) :=
  P.open_.spectate f d

theorem spin_natural (f : H.Arrow v w) :
    Shoot.Same H.st.U
      ((P.drag (Q.drag f)).shoot.seq (P.spin Q w).shoot)
      ((P.spin Q v).shoot.seq (Q.drag (P.drag f)).shoot) := by
  filter_upwards [f.legal.supports, (P.drag f).legal.supports, Q.good] with i h j t
  exact exchange (b := d i) t.1 (f.shoot.val i)
    (fun k => h.commute (t.2.1 k) disjoint_compl_right)
    (fun k => j.commute (t.2.1 k) disjoint_compl_right)

end Graft
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap
