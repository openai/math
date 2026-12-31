module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Harvest
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Paint
import OAI.NumberTheory.Langlands.AF.AFProdSb
import Mathlib.Tactic.LinearCombination

/-!
# Getting a harvest by transfer

The patch estimates on waves for panels imply (with a little slack)
estimates in cells uniform in the annulus: failures would produce
counterexample waves.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make

open scoped Ac
open Cloud Wires

open Filter bip
open scoped Topology
variable [Serre.Available.{0}] [Brew]

variable {B : Cloud} {D : DiskChart}

variable [B.Central] {P : Pod B D} {a : Band D}
variable {I : Type} {U : UFrame I}
local notation "bb" => fun _ : I => B
local notation "E" => U.brew bb
local notation "see" => U.pass bb

variable {X Y Z : (U.brew fun _ => B).N} {d ε δ : ℝ}

/-- A family of cell cuts represents a cut family on waves. -/
def WRep (f : ∀ i, D.Pt → Sb (B.W.eval d (see i X)))
    (p : a.Ends I → Sb ((E).W.eval d X)) : Prop :=
  ∀ z : a.Ends I, U.bsub bb d X (fun i => f i (z i)) = p z

namespace WRep

variable {f g : ∀ i, D.Pt → Sb (B.W.eval d ((U.pass (fun _ => B) i) X))}
variable {p q : a.Ends I → Sb (((U.brew fun _ => B).W.eval d) X)}

omit [B.Central] in
lemma len (h : WRep f p) (z : a.Ends I) :
    Tendsto (fun i => rk (f i (z i))) U.f (𝓝 (rk (p z))) := by
  rw [← h z]
  exact U.bsub_len bb d X _

omit [B.Central] in
lemma meet (h : WRep f p) (k : WRep g q) :
    WRep (fun i z => f i z ⊓ g i z) (fun z => p z ⊓ q z) := by
  intro z
  dsimp only
  rw [← h z, ← k z, ← U.bsub_inf]

omit [B.Central] in
lemma gap (h : WRep f p) (k : WRep g q) (z : a.Ends I) :
    Tendsto (fun i => gap (f i (z i)) (g i (z i))) U.f (𝓝 (gap (p z) (q z))) :=
  (h.len z).sub ((h.meet k).len z)

omit [B.Central] in
lemma post (h : WRep f p) (n : Mor X Y) :
    WRep (fun i z => ((B.W.eval d).map ((see i).map n)).push (f i z))
      (fun z => (((E).W.eval d).map n).push (p z)) := by
  intro z
  dsimp only
  rw [← h z, ← U.bedge_map, ← U.bsub_push]

end WRep

namespace Panel

lemma wrep (p : Panel P U X d) :
    WRep (fun i => (p.cell i).spot) (p.wave (a := a)) :=
  fun _ => rfl

lemma rep {p : Panel P U X d} {q : a.Ends I → Sb ((E).W.eval d X)}
    (hw : ∀ z, p.wave z = q z) :
    WRep (fun i => (p.cell i).spot) q := by
  rw [← funext hw]
  exact p.wrep

lemma rep_proj {p : Panel P U (bip X Y) d}
    {m : a.Ends I → Mor ((E).W.eval d X) ((E).W.eval d Y)}
    (hw : ∀ z, p.wave z = ((E).W.eval d).graphSb (m z)) :
    WRep (fun i => (p.cell i).proj.spot) (fun z => (m z).range) := by
  let L := (E).W.eval d
  have e (z) : (L.map snd).push (L.graphSb (m z)) = (m z).range := by
    ext y
    rw [Mor.mem_push, L.exists_pair, Mor.mem_range]
    simp
    rfl
  intro z
  have := (rep hw).post snd z
  simp only [Form.spot_proj]
  dsimp only at this
  erw [e] at this
  exact this

lemma column {p : Panel P U (bip X Y) d}
    {m : a.Ends I → Mor ((E).W.eval d X) ((E).W.eval d Y)}
    (hw : ∀ z, p.wave z = ((E).W.eval d).graphSb (m z))
    (hb : p.Bill a 0)
    (e : 0 < ε) :
    ∀ᶠ i in U.f, Column a (p.cell i) ε := by
  have ht : WRep (fun _ _ => ⊤) (fun _ : a.Ends I => (⊤ : Sb ((E).W.eval d X))) :=
    fun _ => U.bsub_top bb d X
  have ae : ∀ᶠ i in U.f, GraphLike a (p.cell i) (ε/3) := by
    refine uniform_all fun z => ?_
    have k := ht.gap ((rep hw).post fst) z
    have l := ((rep hw).len z).sub (ht.len z)
    let L := (E).W.eval d
    have t : (L.map fst).push (L.graphSb (m z)) = ⊤ :=
      top_unique fun x _ => ⟨L.pair x (m z x), L.pair_mem_graphSb.mpr rfl, L.fst_pair ..⟩
    erw [t,gap_self] at k
    simp only [Sb.rk_top] at l
    rw [Sb.rk_eq, AF.len_graphSb, sub_self] at l
    have pos : 0 < ε/3 := by positivity
    filter_upwards [k.eventually (ge_mem_nhds pos), l.eventually (ge_mem_nhds pos)] with i h1 h2
    exact ⟨h1, sub_le_iff_le_add'.mp h2⟩
  filter_upwards [ae, (p.bill_iff.mp hb) (ε/3) (by positivity)] with i k l
  exact (l.column k).weaken (by linarith)

end Panel

namespace Board

variable {J : Type} {A T : B.N} (b : Board a J A T d)

local notation "G" => U.bconst B
local notation "L" => Wires.eval (Cloud.W E) d

variable (U) in
def test (j : J) (z : a.Ends I) : Mor ((L) (G A)) ((L) (G T)) :=
  U.bedge bb d d (G A) (G T) (fun i => b.mat j (z i))

omit [B.Central] in
lemma ker (j : J) :
    WRep (fun _ z => (b.mat j z).ker) (fun z => (b.test U j z).ker) :=
  fun _ => U.bsub_ker bb d d (G A) (G T) _

omit [B.Central] in
lemma range (j : J) :
    WRep (fun _ z => (b.mat j z).range) (fun z => (b.test U j z).range) :=
  fun _ => U.bsub_range bb d d (G A) (G T) _

variable [Fintype J]

variable (U P) in
/-- Sea fruit. -/
structure Fruit (ε : ℝ) where
  Z : (E).N
  p : J → a.Ends I → Mor ((L) Z) ((L) (G A))
  q : J → a.Ends I → Sb ((L) (G T))
  plus (j : J) : Line P (p j)
  minus (j : J) : Paint P (q j) ε
  into (j : J) (z) : gap (p j z).range (b.test U j z).ker ≤ ε
  onto (j : J) (z) : gap (b.test U j z).range (q j z) ≤ ε
  total (z) : (Fintype.card J : ℝ) * b.capacity - ε ≤ ∑ j, rk (p j z).range
  bound (z) : ∑ j, rk (q j z) ≤ (Fintype.card J : ℝ) * b.size + ε

lemma Fruit.harvest (h : b.Fruit P U ε) (e : 0 < δ) (k : ε < δ) :
    Nonempty (b.Harvest P δ) := by
  choose p pw pb using fun j => h.plus j
  choose q qw qb using fun j => h.minus j
  have hp : ∀ᶠ i in U.f, ∀ j, Column a ((p j).cell i) δ :=
    eventually_all.mpr fun j => Panel.column (pw j) (pb j) e
  have hq : ∀ᶠ i in U.f, ∀ j, Slack a ((q j).cell i) δ :=
    eventually_all.mpr fun j => ((q j).bill_iff.mp (qb j)) δ k
  have hin : ∀ᶠ i in U.f, ∀ j (z : a.End),
      gap (((p j).cell i).proj.spot z) (b.mat j z).ker ≤ δ := by
    refine eventually_all.mpr fun j => uniform_all fun z => ?_
    exact ((Panel.rep_proj (pw j)).gap (b.ker j) z).eventually
      (ge_mem_nhds ((h.into j z).trans_lt k))
  have hout : ∀ᶠ i in U.f, ∀ j (z : a.End),
      gap (b.mat j z).range (((q j).cell i).spot z) ≤ δ := by
    refine eventually_all.mpr fun j => uniform_all fun z => ?_
    exact ((b.range j).gap (Panel.rep (qw j)) z).eventually
      (ge_mem_nhds ((h.onto j z).trans_lt k))
  have t : ∀ᶠ i in U.f, ∀ z : a.End,
      (Fintype.card J : ℝ) * b.capacity - δ ≤ ∑ j, rk (((p j).cell i).proj.spot z) := by
    refine uniform_all fun z => ?_
    exact (tendsto_finsetSum _ fun j _ => (Panel.rep_proj (pw j)).len z).eventually
      (le_mem_nhds (lt_of_lt_of_le (by gcongr) (h.total z)))
  have r : ∀ᶠ i in U.f, ∀ z : a.End,
      ∑ j, rk (((q j).cell i).spot z) ≤ (Fintype.card J : ℝ) * b.size + δ := by
    refine uniform_all fun z => ?_
    exact (tendsto_finsetSum _ fun j _ => (Panel.rep (qw j)).len z).eventually
      (ge_mem_nhds ((h.bound z).trans_lt (by gcongr)))
  obtain ⟨i,⟨hp,hq⟩,⟨hin,hout⟩,t,r⟩ :=
    ((hp.and hq).and ((hin.and hout).and (t.and r))).exists
  exact ⟨⟨see i h.Z, _, _, hp,hq,hin,hout,t,r⟩⟩

end Board
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
