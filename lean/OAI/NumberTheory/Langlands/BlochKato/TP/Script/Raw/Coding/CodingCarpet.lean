module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.Coding.CodingCol
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridCarpet
import OAI.NumberTheory.Langlands.ULPlan.ColumnsBasic
import OAI.NumberTheory.Langlands.ULPlan.ConsoleTransfer
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.ViewBridge

/-!
# Transfer along a coding

PP operations commute with passing to the grid. Each set under consideration
is represented already in some cell. Use console calculus on each cell.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.Coding

open Spike Filter Topology
open scoped Ac Pointwise

variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
variable [Serre.Available.{0}] {U : UFrame I}
variable {P : Type} [SemilatticeSup P] [Nonempty P]
variable {a : (i : I) → Raw (C i) P} {g : Grid (U.ranked C).cat P}
variable (c : Coding a g)
variable {J L : Type} [Finite J] [Finite L]
variable {K : Type} [CommRing K] [Module K g.Space] {d : Carpet K g.Space}

/-- Tuple sets (at all stages, respectively in the grid) represented on both
sides by common plots on sufficiently large cells. -/
def Rel (s : (i : I) → Set (J → El (a i).Y)) (S : Set (J → g.Space)) : Prop :=
  ∀ᶠ p in atTop, ∃ t : (i : I) → Dot J ((g.obj p).rep i),
    (∀ᶠ i in U.f, s i = plot (c.out p i).addHom (t i)) ∧
    S = plot (g.incl p) ((U.ranked C).columns (g.obj p) t)

variable {c} {s t : (i : I) → Set (J → El (a i).Y)} {S T : Set (J → g.Space)}

lemma rel {p : P} (t : (i : I) → Dot J ((g.obj p).rep i))
    (h : ∀ᶠ i in U.f, s i = plot (c.out p i).addHom (t i)) :
    c.Rel s (plot (g.incl p) ((U.ranked C).columns (g.obj p) t)) := by
  filter_upwards [eventually_ge_atTop p] with q hq
  obtain ⟨f, e, hf⟩ := c.map hq
  refine ⟨fun i => (bipro.map fun _ => f i).push (t i), ?_, ?_⟩
  · filter_upwards [h, hf] with i hi he
    rw [hi, ←he]
    exact (plot.map _ (fun _ => (Mor.seq_apply ..).symm) _).symm
  · rw [ULPlan.columns_push, e]
    exact (plot.map _ (g.incl_inc hq) _).symm

lemma Rel.good (h : c.Rel s S) (hd : g.Physical d) : d.Good S := by
  obtain ⟨p, _, _, rfl⟩ := h.exists
  exact hd.good _

lemma Rel.rank (h : c.Rel s S) (hd : g.Physical d) :
    Tendsto (fun i => sbSize (s i)) U.f (𝓝 (d.rank S)) := by
  obtain ⟨p, x, hx, rfl⟩ := h.exists
  rw [hd.rank, Sb.rk_eq]
  apply (U.ranked_transfers C |>.take _ x).congr'
  filter_upwards [hx, c.onto p] with i hi ho
  rw [hi, ←plot.map (c.out p i) (k := .id _) (j := (c.out p i).addHom)
       (fun _ => rfl), sbSize_eq _ plot.id_mem, Sb.rk_eq,
    Length.sb_push_monic _ (dotMap_monic ho.1)]

lemma Rel.le (h : c.Rel s S) (k : c.Rel t T) (e : ∀ᶠ i in U.f, s i ⊆ t i) : S ⊆ T := by
  obtain ⟨p, ⟨x, hx, rfl⟩, y, hy, rfl⟩ := (h.and k).exists
  rw [plot.le (g.incl_injective _)]
  apply ULPlan.Console.take_mono_ae
  filter_upwards [e, hx, hy, c.onto p] with i hi h₁ h₂ ho
  rw [h₁, h₂] at hi
  exact (plot.le ho.1).mp hi

lemma Rel.inter (h : c.Rel s S) (k : c.Rel t T) :
    c.Rel (fun i => s i ∩ t i) (S ∩ T) := by
  filter_upwards [h, k]
  rintro p ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  refine ⟨fun i => x i ⊓ y i, ?_, ?_⟩
  · filter_upwards [hx, hy, c.onto p] with i h₁ h₂ ho
    rw [h₁, h₂, plot.inf]
    exact ho.1
  · unfold ULPlan.columns
    rw [ULPlan.Console.take_inf, plot.inf (g.incl_injective _)]

omit [Serre.Available] in
private lemma plot_sup {A : Ac.{0}} [Abel A] {X : A}
    {Y : Type} [AddCommGroup Y] (j : El X →+ Y) (s t : Dot J X) :
    plot j (s ⊔ t) = plot j s + plot j t := by
  have e (a b : El (Tape J X)) : showAt j (a+b) = showAt j a + showAt j b :=
    by funext i; simp [showAt]
  ext y
  constructor
  · rintro ⟨_, h, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Sb.mem_sup.mp h
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, (e a b).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨_, Sb.mem_sup.mpr ⟨a, ha, b, hb, rfl⟩, e _ _⟩

lemma Rel.add (h : c.Rel s S) (k : c.Rel t T) :
    c.Rel (fun i => s i + t i) (S + T) := by
  filter_upwards [h, k]
  rintro p ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  refine ⟨fun i => x i ⊔ y i, ?_, ?_⟩
  · filter_upwards [hx, hy] with i h₁ h₂
    rw [h₁, h₂, plot_sup]
  · unfold ULPlan.columns
    rw [ULPlan.Console.take_sup, plot_sup]

private lemma sends (X : (U.ranked C).cat) (u : Pen ℤ J L) :
    ((U.ranked C).rowConsole J X).Sends ((U.ranked C).rowConsole L X)
      (fun i => u.dot (fun a => a • aid (X.rep i))) (u.dot (fun a => a • aid X)) := by
  apply ULPlan.Console.sends_matrix
  intro k j
  let r := (U.ranked C).unitConsole X
  change r.Sends r (fun i => u.coeff k j • aid (X.rep i)) _
  induction u.coeff k j using Int.induction_on with
  | zero => simp only [zero_smul]; exact r.sends_zero r
  | succ n ih => simp only [add_smul, one_smul]; exact ih.add r.sends_aid
  | pred n ih =>
    simp only [sub_smul, one_smul]
    simp only [sub_eq_add_neg]
    exact ih.add r.sends_aid.neg

lemma Rel.image (h : c.Rel s S) (u : Pen ℤ J L) :
    c.Rel (fun i => u.write '' s i) (u.write '' S) := by
  filter_upwards [h]
  rintro p ⟨x, hx, rfl⟩
  refine ⟨fun i => (u.dot (fun a => a • aid _)).push (x i), ?_, ?_⟩
  · filter_upwards [hx] with i hi
    rw [hi, hands_int.push]
  · unfold ULPlan.columns
    rw [(sends _ u).push, hands_int.push]

lemma Rel.kernel (h : c.Rel s S) (u : Pen ℤ J L) :
    c.Rel (fun i => u.kernel (s i)) (u.kernel S) := by
  filter_upwards [h]
  rintro p ⟨x, hx, rfl⟩
  refine ⟨fun i => x i ⊓ (u.dot (fun a => a • aid _)).ker, ?_, ?_⟩
  · filter_upwards [hx, c.onto p] with i hi ho
    rw [hi, hands_int.kernel]; exact ho.1
  · unfold ULPlan.columns
    rw [ULPlan.Console.take_inf, (sends _ u).ker, hands_int.kernel (g.incl_injective _)]

section
variable {A : J → Type} [∀ j, Finite (A j)]

private lemma columns_bundle (X : (U.ranked C).cat)
    (z : (j : J) → (i : I) → Dot (A j) (X.rep i)) :
    (U.ranked C).columns X (fun i => dotBundle (fun j => z j i)) =
      dotBundle (fun j => (U.ranked C).columns X (z j)) := by
  classical
  let := Fintype.ofFinite J
  simp_rw [Grid.dotBundle_inf]
  generalize (Finset.univ : Finset J) = u
  unfold ULPlan.columns
  induction u using Finset.induction_on with
  | empty => simp
  | @insert j u _ ih =>
    simp_rw [Finset.inf_insert]
    rw [ULPlan.Console.take_inf, ih]
    congr 1
    apply ULPlan.Console.Sends.pull
    apply (ULPlan.Console.sends_into_array_iff ..).mpr
    intro k
    simp_rw [Grid.dotPart_seq]
    exact ULPlan.Console.sends_proj _ _

lemma bundle
    {x : (j : J) → (i : I) → Set (A j → El (a i).Y)}
    {y : (j : J) → Set (A j → g.Space)} (h : ∀ j, c.Rel (x j) (y j)) :
    c.Rel (fun i => bundleSet (fun j => x j i)) (bundleSet y) := by
  filter_upwards [eventually_all.mpr h] with p hp
  choose z h₁ h₂ using hp
  refine ⟨fun i => dotBundle (fun j => z j i), ?_, ?_⟩
  · filter_upwards [eventually_all.mpr h₁] with i hi
    rw [funext hi, plot.bundle]
  · rw [columns_bundle, plot.bundle, funext h₂]
end

lemma cols_rel (c : Coding a g) (p : P) (x : (i : I) → Dot J (a i).Y) :
    c.Rel (fun i => {z | bipro.tuple z ∈ x i ⊓ Sb.prodPi (fun _ => (a i).w p)})
      (plot (g.incl p) (c.cols p x)) := by
  apply rel
  filter_upwards [c.onto p] with i ho
  rw [←plot.map (c.out p i) (k := .id _) (j := (c.out p i).addHom) (fun _ => rfl),
    dotMap, Mor.push_pull, bipro.range_map, ho.2]
  ext
  exact plot.id_mem _ |>.symm

/-- Unary correspondence. -/
def Pair (c : Coding a g) (x : (i : I) → Sb (a i).Y) (y : AddSubgroup g.Space) : Prop :=
  c.Rel (fun i => solo {z | z ∈ x i}) (solo (y : Set g.Space))

namespace Pair
variable {x x' : (i : I) → Sb (a i).Y} {y y' : AddSubgroup g.Space}

lemma rel (h : c.Pair x y) :
    c.Rel (fun i => solo {z | z ∈ x i}) (solo (y : Set g.Space)) := h

lemma nice (h : c.Pair x y) (hd : g.Physical d) : d.Nice y := h.rel.good hd

lemma size (h : c.Pair x y) (hd : g.Physical d) :
    Tendsto (fun i => rk (x i)) U.f (𝓝 (d.size y)) := by
  apply (h.rel.rank hd).congr
  intro i
  rw [sbSize_eq (dotSolo (x i)), rk_dotSolo]
  intro z
  rw [dotSolo, Sb.tuple_mem_prodPi]
  exact ⟨fun hz _ => hz, fun hz => hz ()⟩

lemma inf (h : c.Pair x y) (k : c.Pair x' y') : c.Pair (fun i => x i ⊓ x' i) (y ⊓ y') :=
  h.rel.inter k.rel

lemma sup (h : c.Pair x y) (k : c.Pair x' y') : c.Pair (fun i => x i ⊔ x' i) (y ⊔ y') := by
  have e i : {z | z ∈ x i ⊔ x' i} = ({z | z ∈ x i} : Set _) + ({z | z ∈ x' i} : Set _) :=
    Set.ext fun _ => Sb.mem_sup
  simp_rw [Pair, e, solo_add, Carpet.solo_sup]
  exact h.rel.add k.rel

lemma le (h : c.Pair x y) (k : c.Pair x' y') (e : ∀ᶠ i in U.f, x i ≤ x' i) : y ≤ y' :=
  solo_le.mp (h.rel.le k.rel (e.mono fun _ hi => solo_le.mpr hi))

lemma eq (h : c.Pair x y) (k : c.Pair x' y') (e : ∀ᶠ i in U.f, x i = x' i) : y = y' :=
  le_antisymm (h.le k (e.mono fun _ => Eq.le)) (k.le h (e.mono fun _ => Eq.ge))

end Pair

variable (c)

include c in
lemma wire_mono_ae {p q : P} (h : p ≤ q) :
    ∀ᶠ i in U.f, (a i).w p ≤ (a i).w q := by
  obtain ⟨_, _, hf⟩ := c.map h
  filter_upwards [c.onto p, c.onto q, hf] with i hp hq he
  rw [←hp.2, ←hq.2, ←he, Mor.range_seq]
  exact Mor.push_le_range ..

private lemma unary_rel (p : P) (x : (i : I) → Sb (a i).Y) :
    c.Rel (fun i => solo {z | z ∈ x i ⊓ (a i).w p})
      (plot (g.incl p) (c.cols p (fun i => dotSolo (x i)))) := by
  have h := c.cols_rel p (fun i => dotSolo (x i))
  convert h using 1
  funext i
  ext z
  simp [solo, dotSolo]
  exact ⟨fun h => ⟨fun _ => h.1, fun _ => h.2⟩, fun h => ⟨h.1 (), h.2 ()⟩⟩

lemma wire_pair (p : P) : c.Pair (fun i => (a i).w p) (g.wire p) := by
  rw [Pair, ←Grid.Physical.solo_top, ←plot.solo_eq]
  simpa [dotSolo, cols, ULPlan.columns] using c.unary_rel p (fun _ => ⊤)

lemma exists_pair (p : P) (x : (i : I) → Sb (a i).Y) (hd : g.Physical d) :
    ∃ y, c.Pair (fun i => x i ⊓ (a i).w p) y := by
  obtain ⟨S, h⟩ : ∃ S, c.Rel (fun i => solo {z | z ∈ x i ⊓ (a i).w p}) S :=
    ⟨_, c.unary_rel p x⟩
  have hg := h.good hd
  let y : AddSubgroup g.Space := {
    carrier := {z | (fun _ => z) ∈ S}
    zero_mem' := hg.zero_mem
    add_mem' := fun h k => hg.add_mem h k
    neg_mem' := fun h => hg.neg_mem h }
  exact ⟨y, h⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.Coding
