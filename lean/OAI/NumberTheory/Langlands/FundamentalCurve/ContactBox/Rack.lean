module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.ContactEngineEngine
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Chip
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Circuit

/-!
# Loading a stage

Tray: widths and deck of instructions. Rack: stage with tray.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Finset

structure Tray (K : Type) [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K] (I : Type) where
  C : Type
  D : Type
  [finC : Fintype C]
  [finD : Fintype D]
  v : Magazine C
  deck : Deck K I C D
  well : deck.Fits v

attribute [instance] Tray.finC Tray.finD

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K]
    {I : Type}

structure Rack (T : Tray K I) (w : Shape I) extends Stage K I T.C where
  basic : toStage.Basic w T.v

namespace Tray
variable (T : Tray K I)

abbrev c := T.deck.c

def weight (d : T.D) := (T.deck.A d).mass / T.v (T.c d)
def rate := ∏ d, T.weight d

lemma weight_pos (d) : 0 < T.weight d :=
  div_pos (T.well.pos d) (T.v.pos _)
lemma rate_pos : 0 < T.rate := prod_pos fun _ _ => T.weight_pos _

lemma nonneg (d) : 0 ≤ (T.deck.F d).mass := (T.deck.F d).pr.mass_nonneg

lemma fitA (d) : (T.deck.A d).mass ≤ T.v (T.c d) :=
  (le_add_of_nonneg_right (T.nonneg d)).trans (T.well.width d).le
lemma fitF (d) : (T.deck.F d).mass ≤ T.v (T.c d) :=
  (le_add_of_nonneg_left (T.well.pos d).le).trans (T.well.width d).le

end Tray

namespace Rack

variable {T : Tray K I} {w : Shape I} (R : Rack T w)

def pair (d : T.D) : Pair R.L where
  entry := R.basic.proj (T.deck.i d) (T.fitA d) false
  ret := (R.basic.proj (T.deck.j d) (T.fitF d) true).flip
  disj := (R.basic.compl_rail _ _ _ (T.well.pos d).le (T.nonneg d) (T.well.width d)).symm.disjoint

open Stage

variable {s : Set I} {t : Set T.C}

lemma splits {d} (hd : T.c d ∉ t) {x} (h : R.Built s t x) :
    (R.pair d).Splits x :=
  ⟨R.basic.splits hd h _ (T.fitA _) _, Proj.flip_splits _ |>.mpr
    (R.basic.splits hd h _ (T.fitF _) _)⟩

def circuit : Circuit R.L T.D where
  pair := R.pair
  cross {d e} h :=
    have out : T.c e ∉ ({T.c d} : Set _) := by simp [Ne.symm h]
    have hit := Set.mem_singleton (T.c d)
    have en : (R.pair e).Splits (R.pair d).entry.A :=
      R.splits out (built_packet (Set.mem_univ _) hit _)
    have ek : (R.pair e).Splits (R.pair d).entry.K :=
      R.splits (s := ∅) out (built_rail hit ..)
    have re : (R.pair e).Splits (R.pair d).ret.A :=
      R.splits (s := ∅) out (built_rail hit ..)
    have rk : (R.pair e).Splits (R.pair d).ret.K :=
      R.splits out (built_packet (Set.mem_univ _) hit _)
    ⟨Proj.commute _ _ en.1 ek.1, Proj.commute _ _ en.2 ek.2,
      Proj.commute _ _ re.1 rk.1, Proj.commute _ _ re.2 rk.2⟩

lemma built_dom (u : Finset T.D) (h : ∀ d ∈ u, T.c d ∈ t) :
    R.Built s t (R.circuit.dom u) :=
  built_inf fun d hd => built_rail (h d hd) ..

lemma rk_dom (u : Finset T.D) :
    rk (R.circuit.dom u) = ∏ d ∈ u, T.weight d := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using R.basic.one
  | @insert d u hd ih =>
    have hb : R.Built ∅ ({T.c d} : Set _)ᶜ (R.circuit.dom u) :=
      R.built_dom _ fun e he => by simp [ne_of_mem_of_not_mem he hd]
    rw [Circuit.dom_insert, prod_insert hd]
    change rk (R.rail (T.c d) true (T.deck.F d).mass ⊓ _) = _
    rw [R.basic.rail_product (by simp) hb, ih, R.basic.rk_rail _ _ _ (T.nonneg _) (T.fitF _),
      show T.v (T.c d) - (T.deck.F d).mass = (T.deck.A d).mass from
        sub_eq_of_eq_add (T.well.width d).symm]
    rfl

lemma product_dom (u : Finset T.D) (hu : ∀ d ∈ u, T.c d ∉ t)
    {x} (hx : R.Built s t x) :
    rk (R.circuit.dom u ⊓ x) = (∏ d ∈ u, T.weight d) * rk x := by
  rw [R.basic.product (Set.empty_disjoint _) (t := tᶜ) disjoint_compl_left
    (R.built_dom u hu) hx, R.rk_dom]

abbrev Out := R.circuit.sys.Stable
abbrev test := R.circuit.sys.test

lemma axis_clean (i t) : R.circuit.Clean (R.axis i t) :=
  fun _ => R.splits (t := ∅) (by simp) (built_axis (Set.mem_univ _) _)

def ax (i : I) (t : ℝ) : R.Out := (R.axis_clean i t).cut

lemma mono_ax (i) : Monotone (R.ax i) :=
  fun _ _ h => Circuit.Clean.cut_mono _ _ (R.basic.mono_axis _ h)

lemma zero : rk (⊥ : R.Out) = 0 := R.basic.zero
lemma rate : rk (⊤ : R.Out) = T.rate := R.rk_dom univ

lemma rk_cut {x} (hc : R.circuit.Clean x)
    (hu : ∀ d, T.c d ∉ t) (hx : R.Built s t x) :
    rk hc.cut = T.rate * rk x :=
  R.product_dom univ (fun d _ => hu d) hx

lemma rk_ax (i t) :
    rk (R.ax i t) = T.rate * (min (max t 0) (w i) / w i) := by
  rw [← R.basic.rk_axis]
  exact R.rk_cut (t := ∅) _ (by simp) (built_axis (Set.mem_univ _) _)

variable {c : T.C} (hc : c ∉ Set.range T.c)
include hc

lemma packet_clean (i A) : R.circuit.Clean (R.packet i c A) :=
  fun d => R.splits (fun h => hc ⟨d,h⟩)
    (built_packet (Set.mem_univ _) (Set.mem_singleton _) _)

lemma rail_clean (p a) : R.circuit.Clean (R.rail c p a) :=
  fun d => R.splits (s := ∅) (fun h => hc ⟨d,h⟩) (built_rail (Set.mem_singleton _) ..)

/-- Packet on a spare chip. -/
def spare (i : I) (A : Light K) : R.Out :=
  (R.packet_clean hc i A).cut

lemma spare_mono (i) {A F : Light K} (le : A ≤ F) (h : F.mass ≤ T.v c) :
    R.spare hc i A ≤ R.spare hc i F :=
  Circuit.Clean.cut_mono _ _ (R.basic.mono_packet i c le h)

lemma spare_compl (i) {A : Light K} (h : A.mass ≤ T.v c) :
    ∃ x, IsCompl (R.spare hc i A) x := by
  have g := R.packet_clean hc i A
  have k := R.rail_clean hc true A.mass
  have e := R.basic.compl i c A h true
  refine ⟨k.cut, disjoint_iff_inf_le.mpr ?_, codisjoint_iff_le_sup.mpr ?_⟩
  · rw [spare, ← g.inf_cut, ← Circuit.Clean.bot_cut]
    exact Circuit.Clean.cut_mono _ _ e.inf_eq_bot.le
  · rw [spare, ← g.sup_cut, ← Circuit.Clean.top_cut]
    exact Circuit.Clean.cut_mono _ _ e.sup_eq_top.ge

lemma val_spare_inf (i A) (x : R.Out) :
    (R.spare hc i A ⊓ x).val = R.packet i c A ⊓ x.val := by
  change _ ⊓ R.packet i c A ⊓ x.val = _
  rw [inf_comm _ (R.packet ..), inf_assoc, inf_eq_right.mpr x.le_dom]

lemma spare_product (i) {A : Light K} (h : A.mass ≤ T.v c)
    (hout : c ∉ t) {x : R.Out} (hx : R.Built s t x.val) :
    rk (R.spare hc i A ⊓ x) = A.mass / T.v c * rk x := by
  rw [← System.rk_val, R.val_spare_inf]
  exact R.basic.packet_product hout hx i h

lemma spare_distrib (i) {A : Light K} (h : A.mass ≤ T.v c)
    (hout : c ∉ t) {x y : R.Out} (hx : R.Built s t x.val) (hy : R.Built s t y.val) :
    R.spare hc i A ⊓ (x ⊔ y) = (R.spare hc i A ⊓ x) ⊔ (R.spare hc i A ⊓ y) := by
  ext
  rw [R.val_spare_inf, System.val_sup,System.val_sup, R.val_spare_inf,R.val_spare_inf]
  exact Proj.inf_sup_of_split _ (R.basic.splits hout hx i h true) (R.basic.splits hout hy ..)

end Rack

def Engine.rack [SecondCountableTopology K] [Fintype I] {S : Site K}
    (E : Engine S) (T : Tray K I) (w : Shape I) : Rack T w :=
  ⟨_, E.basic _ _⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
