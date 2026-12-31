module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Budding
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.SignalCell
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Glow

/-! Splice with sensor leaves. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications Probe _root_.Filter

open scoped Ac

variable {σ : Type} {d : σ → ℕ} {G : Graph}

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] {J : Heart} {H : I → Heart}
  {E : AF J.C (Heart.step U H).C}
  {S : I → Graph} {h : ∀ i, G.Dap (S i)}
  {R : Roll G (Line ℚ d) J.C}
  {r : ∀ i, Roll (S i) (Line ℚ d) (H i).C}
  {W : ∀ i, Roll G (Line ℚ d) (H i).C}

variable {C : I → DGCat.{0}}
  {v : G.Obj} {ok : Line ℚ d → Prop} {k : ∀ t, Sb (R.obj v t)}
  {Y : ∀ i, Mint (H i)} {L : Mint.Pile U Y}
  {j : ∀ i, Light (C i) (Y i).metal d}

def Petals
    (E : AF J.C (Heart.step U H).C)
    (R : Roll G (Line ℚ d) J.C)
    (v : G.Obj) (ok : Line ℚ d → Prop) (k : ∀ t, Sb (R.obj v t))
    (L : Mint.Pile U Y) (j : ∀ i, Light (C i) (Y i).metal d)
    (x : ∀ i, G.Rep (C i).Obj)
    {Z : ∀ i, (C i).Obj} (u : ∀ i, (x i).obj v ⟶ Z i) :=
  (Mint.pileBup U Y).Issues
    (fun i => litGarden R.live v ok (j i) (x i) (u i))
    ((cutGarden (H := J) R R.live v ok k).post (L.mint.pull E).up)

-- Cheaper on lighted cells
set_option backward.isDefEq.lazyProjDelta false


variable {w : Fenestration U E h R r W}
  {a : ∀ i, (h i).ok v}
  {good : I → Line ℚ d → Prop}
  {kr : ∀ i t, Sb ((r i).obj ((h i).obj v (a i)) t)}
  {y : ∀ i, (S i).Rep (C i).Obj}
  {Z' : ∀ i, (C i).Obj} {u' : ∀ i, (y i).obj ((h i).obj v (a i)) ⟶ Z' i}

theorem Budding.petals [BUP.Law] [U.CI]
    {x : ∀ i, G.Rep (C i).Obj}
    {Z : ∀ i, (C i).Obj} {u : ∀ i, (x i).obj v ⟶ Z i}
    (bud : Budding w v ok k a good kr) (val : L.Valid)
    (g : ∀ i, (h i).Gloss (x i) (y i))
    (peg : ∀ i, Align (u i) (u' i) ((g i).iso v (a i)))
    (rows : ∀ᶠ i in U.f, Receives (Y := Y i) (j i) (r i) (y i) _ (u' i) (good i) (kr i)) :
    Petals E R v ok k L j x u := by
  obtain ⟨ks,ge,hk⟩ := bud
  obtain ⟨cl⟩ := cutGarden_clusters w v ok k ge
  refine (val.record.some.issues cl).change (Metal.matchesNow ..).lenient
    (Glimmers.symm ?_)
  refine grow_glimmers (k := fun i t => (ks i t).proj)
    w.total w.lit w.window (fun i => (g i).post (testView (j i)))
    rows (fun _ e => e.choose) ?_
  exact fun t l e => (hk t l e).mono fun i q f _ c =>
    pane_cell _ _ (peg i) _ f.choose_spec c q.1 q.2

theorem Petals.receives [BUP.Law] [U.CI] [∀ i, Stable (C i)]
    {K : BUP U C} {f : Light K.cat (Mint.pileMetal U Y) d}
    (spin : Light.Spin K j f)
    (x : G.Rep K.pre.Obj) {Z} (u : x.obj v ⟶ Z)
    (pet : Petals E R v ok k L j (fun i => x.post (K.eval i).h) (fun i => (K.eval i).h.map u)) :
    Receives (Y := L.mint.pull E) f R (x.post K.q.h) v (K.q.h.map u) ok k :=
  frameOfGarden
    ((garden_issues x u R.live ok spin).unique pet
      (Metal.matchesNow ..).lenient).some

theorem Petals.bulk [Fintype σ] [PackLaw] [U.CI]
    {x : ∀ i, G.Rep (C i).Obj} {Z : ∀ i, (C i).Obj} {u : ∀ i, (x i).obj v ⟶ Z i}
    (pet : Petals E R v ok k L j x u)
    (high : ∀ᶠ t in probeHigh d, R.live v t ∧ ok t) :
    (Metal.panel U (fun i => (Y i).metal) d).Bulk (fun i => (j i).obj (Z i)) :=
  PackLaw.bulk _ _ _ _ ((eventually_map.mp high).mono fun t ht =>
    BUP.Issues.repBulk pet (Metal.matchesNow ..).lenient (.inr ⟨bundle d t,ht⟩))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
