module
public import OAI.Geometry.Langlands.EF.TCGrid.All
public import OAI.Geometry.Langlands.EF.Assembly.Balance.Multi

import OAI.Geometry.Langlands.EF.DSLOps

/-!
# Trivalent-volume bound for the multi-stage assignment

One round by feedback tensor (unique fixed point by triangularity).
Many rounds by sharing. Costs as TCGrid steps.
-/

noncomputable section
namespace OAI.Geometry.Langlands.EF.Assembly.Balance

open TCGrid

variable {g : TCGrid} {X Y : Type} [Bits X] [Bits Y] {k : ℕ}

private lemma feedback {f : X × Y → Y} (h : g.Has id k f) (s : X → Y)
    (eq : ∀ x y, s x = y ↔ f (x,y) = y)
    (cost : width Y + width Y ≤ g.cost 1) :
    g.Has id (k+1) s := by
  have v := h.tc.graph.rewire (Rewire.id.pair .snd)
  have p : TV (g.cost k + width Y) (fun x : X × Y => iv (s x.1 = x.2)) :=
    v.congr (fun x => congrArg iv (propext (eq x.1 x.2)).symm)
  refine ⟨_, (TC.ofGraph p).mono ?_, fun _ => rfl⟩
  rw [add_assoc]
  exact (Nat.add_le_add_left cost _).trans (g.cost_add ..)

variable {I γ : Type} {n : ℕ}

public structure Arena (g : TCGrid) (I : Type) (n : ℕ) where
  rank : I → Fin n
  M : ℕ
  events : Nat.card I ≤ g.N
  size : n ≤ g.N
  bound_cap : cap I + 1 < 2 ^ g.w
  bound_M : M < 2 ^ g.w

private abbrev Sheet (g : TCGrid) (I : Type) :=
  Bool → (I → BitVec g.w) × (I → BitVec g.w)

private def pack (g : TCGrid) (m : Moves I) : Sheet g I :=
  fun s => (fun i => BitVec.ofNat _ (m i s).1, fun i => BitVec.ofNat _ (m i s).2)

private def read (y : Sheet g I) : Moves I :=
  fun i s => (((y s).1 i).toNat, ((y s).2 i).toNat)

namespace Arena

variable (a : Arena g I n) {enc : γ → X}

/-- Settings produce a balance problem for any keys. -/
@[expose] public def run (q : I → ℕ) : Balance I :=
  ⟨fun i => a.rank i, q, a.M⟩

private lemma read_rule (q : I → ℕ) (m : Moves I) :
    read (pack g ((a.run q).rule m)) = (a.run q).rule m := by
  funext i s
  obtain ⟨l,r⟩ := (a.run q).rule_bound m i s
  simp only [read, pack, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (lt_of_le_of_lt l a.bound_cap),
    Nat.mod_eq_of_lt (lt_of_le_of_lt r a.bound_cap)]

private lemma read_solve (q : I → ℕ) : read (pack g (a.run q).solve) = (a.run q).solve := by
  rw [(a.run q).solve_eq, a.read_rule]

private lemma feedback_eq (q : I → ℕ) (y : Sheet g I) :
    pack g (a.run q).solve = y ↔ pack g ((a.run q).rule (read y)) = y := by
  constructor
  · rintro rfl
    rw [a.read_solve, ← (a.run q).solve_eq]
  intro h
  have e : read y = (a.run q).solve := by
    apply ((a.run q).eq_solve_iff _).mpr
    exact (congrArg read h).symm.trans (a.read_rule ..)
  rwa [e, ← (a.run q).solve_eq] at h

include a in
private lemma small [Finite I] : width (Sheet g I) + width (Sheet g I) ≤ g.cost 1 := by
  simp only [Sheet, width_fun, width_prod, width_bitVec, TCGrid.cost, mul_one,
    show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card]]
  have eight : 8 ≤ g.w^9 :=
    (le_trans (by decide) g.large).trans (Nat.le_self_pow (by decide) _)
  calc
    _ = Nat.card I * (8 * g.w) := by rw [mul_left_comm _ 8]; omega
    _ ≤ _ := Nat.mul_le_mul a.events (by rw [pow_succ]; exact Nat.mul_le_mul_right _ eight)

include a in
private lemma lt (j : Fin n) : j.val < 2 ^ g.w :=
  j.isLt.trans (lt_of_le_of_lt a.size g.fits)

private lemma one (g : TCGrid) : 1 < 2 ^ g.w :=
  Nat.one_lt_two_pow (by have := g.large; omega)

include a in
private lemma pages : Nat.card (Fin n) ≤ g.N := (Nat.card_fin n).trans_le a.size

variable [Finite I] {q : γ → I → ℕ} {y : γ → Sheet g I}

private lemma ranks :
    g.Col enc 1 (fun _ i => (a.rank i).val) :=
  g.col_const _ _ a.events (fun _ => a.lt _)

private lemma fee_col (hq : g.Col enc k q) (hy : g.Has enc 0 y) (s : Bool) :
    g.Col enc (4*k+20)
      (fun t i => (a.run (q t)).fee (read (y t)) (a.rank i) (q t i) s) := by
  have hs := hy.rewire (.eval s)
  have p := hq.sumEqLT a.ranks hq a.ranks
    ((hs.rewire .fst).toNat a.events (by simp))
  have r := hq.sumEqLT a.ranks hq a.ranks
    ((hs.rewire .snd).toNat a.events (by simp))
  have w := ((g.col_const enc (fun _ => 1) a.events (fun _ => one _)).add p).sub r
  have d := w.div (g.col_const enc (fun _ => a.M) a.events (fun _ => a.bound_M))
  exact (d.min (g.col_const enc (fun _ => cap I) a.events
    (fun _ => lt_trans (Nat.lt_succ_self _) a.bound_cap))).mono (by omega)

private lemma charge_col (hq : g.Col enc k q) (hy : g.Has enc 0 y) (s : Bool) :
    g.Col enc (4*k+23) (fun t (r : Fin n) => (a.run (q t)).charge (read (y t)) r s) :=
  ((g.col_const enc Fin.val a.pages a.lt).sumEq a.ranks (a.fee_col hq hy s)).mono (by omega)

private lemma prefer_col (hq : g.Col enc k q) (hy : g.Has enc 0 y) :
    g.Col enc (8*k+50) (fun t (r : Fin n) => ((a.run (q t)).prefer (read (y t)) r).toNat) := by
  have h := (a.charge_col hq hy true).iteLE (a.charge_col hq hy false)
    (g.col_const enc (fun _ => 1) a.pages (fun _ => one _)) (Col.zero _ _ a.pages)
  apply (h.mono (by omega : _ ≤ 8*k+50)).congr
  intro t r
  simp [prefer, Bool.toNat]

set_option backward.isDefEq.respectTransparency.types false in
private lemma write_side (hq : g.Col enc k q) (hy : g.Has enc 0 y) (s : Bool) :
    g.Has enc (30*k+200)
      (fun t => pack g ((a.run (q t)).rule (read (y t))) s) := by
  have p := (a.prefer_col hq hy).reindex a.rank a.events
  have c := g.col_const enc (fun _ => s.toNat) a.events
    (fun _ => lt_of_le_of_lt (Bool.toNat_le s) (one g))
  have z := Col.zero g enc a.events
  have f := a.fee_col hq hy s
  have u := p.iteEq c (f.add (g.col_const enc (fun _ => 1) a.events (fun _ => one _))) z
  have v := p.iteEq c z f
  apply (((u.toBitVec g.w).pair (v.toBitVec g.w)).mono (by omega : _ ≤ 30*k+200)).congr
  intro t
  have eq : ∀ r s : Bool, r.toNat = s.toNat ↔ r = s := by decide
  simp [pack, rule, run, eq, apply_ite Prod.fst, apply_ite Prod.snd]

private lemma write (hq : g.Col enc k q) (hy : g.Has enc 0 y) :
    g.Has enc (60*k+400)
      (fun t => pack g ((a.run (q t)).rule (read (y t)))) := by
  refine (Has.pi (a.write_side hq hy)).mono ?_
  simp [finsum_eq_sum_of_fintype]
  omega

private abbrev Codes (g : TCGrid) (I : Type) (k : ℕ) := I → BitVec (g.w*k)

private lemma solve_id (a : Arena g I n) (k : ℕ) :
    g.Has id (60*k+400+1)
      (fun x : Codes g I k => pack g (a.run (fun i => (x i).toNat)).solve) := by
  have u := g.has_id (id : Codes g I k × Sheet g I → _)
  have q := ((u.rewire .fst).mono (Nat.zero_le k)).toNat' a.events le_rfl
  exact feedback (a.write q (u.rewire .snd)) _ (fun _ y => a.feedback_eq _ y) a.small

private lemma solves (hq : g.Col enc k q) :
    g.Has enc (k+(60*k+400+1)) (fun t => pack g (a.run (q t)).solve) := by
  apply (hq.has.trans ((a.solve_id k).changeFamily _)).congr
  intro t
  exact congrArg (fun p => pack g (a.run p).solve) (funext (hq.recover le_rfl t))

private lemma more {enc' : γ → Y} (hq : g.Col enc k q)
    (h : g.Has enc' 0 enc) : g.Col enc' k q := by
  simpa using h.transCol hq

private lemma favors (hq : g.Col enc k q) :
    g.Col enc (70*k+500) (fun t (r : Fin n) => ((a.run (q t)).favor r).toNat) := by
  let y t := pack g (a.run (q t)).solve
  have u := g.has_id (fun t => (enc t, y t))
  have p := a.prefer_col (more hq (u.rewire .fst)) (u.rewire .snd)
  have v := ((g.has_id enc).pair (a.solves hq)).transCol p
  refine (v.mono (by omega : _ ≤ 70*k+500)).congr ?_
  intro t r
  unfold y favor
  rw [a.read_solve]

private lemma rounds (hq : g.Col enc k q)
    {f : γ → ℕ → ℕ} (hf : g.Col enc 1 (fun t (r : Fin n) => f t r)) :
    g.Col enc (500*k+2000) (fun t (r : Fin n) => (a.run (q t)).round (f t) r) := by
  have two := g.col_const enc (fun _ => 2) a.pages
    (fun _ => by
      have : 2 ≤ g.w := (by decide : 2 ≤ 1000).trans g.large
      exact lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) this))
  exact ((two.mul hf).add (a.favors (hq.pair (hf.reindex a.rank a.events)))).mono (by omega)

/-- Trivalent budget for the assignment column (all queried ranks). -/
public lemma assigns (hq : g.Col enc k q) (d : ℕ) (h : d ≤ g.w) :
    g.Col enc ((500*k+2000)*d)
      (fun t (r : Fin n) => (a.run (q t)).assign d r) := by
  induction d with
  | zero => exact Col.zero _ _ a.pages
  | succ d ih =>
    have h' : d ≤ g.w := by omega
    let f t := (a.run (q t)).assign d
    let enc' t := (enc t, fun r : Fin n => BitVec.ofNat g.w (f t r))
    have u := g.has_id enc'
    have p : g.Col enc' 1 (fun t (r : Fin n) => f t r) := by
      apply ((u.rewire .snd).toNat a.pages (by simp)).congr
      intro t r
      dsimp only [enc', f]
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (((a.run _).assign_lt ..).trans_le
        (Nat.pow_le_pow_right (by decide) h'))
    have v := a.rounds (more hq (u.rewire .fst)) p
    rw [Nat.mul_succ]
    exact (((g.has_id enc).pair ((ih h').toBitVec g.w)).transCol v).mono (by omega)

end Arena
end OAI.Geometry.Langlands.EF.Assembly.Balance
