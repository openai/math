module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Refine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Concrete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat.Agrees.Formulas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen.Nil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProofGrowth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlacePins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RR.Adapter.Key
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen.Factor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Place
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardControl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat.Recurrence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Rigidity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameModel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Module

/-!
# Assembly: numerical RR from a frame
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RR.Adapter

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I P : Type*} [Fintype I] [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [Apart P] [Mass P ℝ] [Controls P] [HasOrdinary P] [RefinesPole P]
variable {C : Type*} [Category* C] [Abelian C] {L : LocalLen C}
variable {R : ChDiagram (Twist I P Seam) C}

local notation "T" => Twist I P Seam

-- Uniform blocks of assumptions in this proof.

section

variable (P)

def anchor (a b : ℝ) : Cut P :=
  ⟨ordinary P (Pole.band a b),map_nonneg _ (Pole.band_nonneg _ _)⟩

def thick (p : Cut P) : Prop := ∃ a b, a < b ∧ p = anchor P a b

lemma thick_exists (P : Type*) [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Apart P] [Mass P ℝ] [Controls P] [HasOrdinary P] [RefinesPole P] :
    ∃ p : Cut P, thick P p :=
  ⟨_,0,1,zero_lt_one,rfl⟩

lemma thick_pos (P : Type*) [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Apart P] [Mass P ℝ] [Controls P] [HasOrdinary P] [RefinesPole P]
    {p} (hp : thick P p) : 0 < mass p.val := by
  obtain ⟨a,b,h,rfl⟩ := hp
  simp [anchor,h]

lemma thick_split {x} (hx : thick P x) :
    ∃ y z : Cut P, thick P y ∧ thick P z ∧ apart y.val z.val ∧ y+z=x := by
  obtain ⟨a,b,h,rfl⟩ := hx
  obtain ⟨t,ha,hb⟩ := exists_between h
  refine ⟨anchor P a t,anchor P t b,⟨_,_,ha,rfl⟩,⟨_,_,hb,rfl⟩,
    RefinesPole.apart_ordinary ?_,Subtype.ext ?_⟩
  · rintro (x|z)
    · left; simp
    · by_cases hz : z.t < t
      · right; simp [Pole.band_inr,hz.not_ge]
      · left; simp [Pole.band_inr,hz]
  · have he : Pole.band a b = Pole.band a t + Pole.band t b := by
      ext x
      cases x with
      | inl => simp
      | inr z =>
        simp only [Pole.band_inr,Pole.add_apply,Set.mem_Ico]
        split_ifs <;> grind
    simp [anchor,he]

def place : ℕ ↪ Place ℚ :=
  letI : Infinite (Place ℚ) :=
    Infinite.of_injective (fun q : Nat.Primes => Place.finite (ratPlace q)) (by
      intro _ _ h; exact Place.finite.inj h)
  Infinite.natEmbedding _

def pin (n : ℕ) : ℝ →+o P where
  toFun x := ordinary P (x • Pole.atBase (place n))
  map_zero' := by simp
  map_add' x y := by simp [add_smul]
  monotone' := fun _ _ h => (ordinary P).monotone'
    (smul_le_smul_of_nonneg_right h (Pole.atBase_nonneg _))

lemma mass_pin (P : Type*) [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Apart P] [Mass P ℝ] [Controls P] [HasOrdinary P] [RefinesPole P]
    (n x) : mass (pin P n x) = x := by
  change mass (ordinary P (_ • _)) = _
  simp

lemma fresh_pin (P : Type*) [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Apart P] [Mass P ℝ] [Controls P] [HasOrdinary P] [RefinesPole P]
    (p : Cut P) : ∀ᶠ n in atTop, ∀ y, apart p.val (pin P n y) := by
  have ht : Tendsto place atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact place.injective.tendsto_cofinite
  exact ht.eventually (RefinesPole.eventually_apart p.val)

lemma generate (r : Cut Seam) : ∃ x y : Cut Seam,
    toParent x.val ∧ toParent y.val ∧ r.val = x.val + rev y.val :=
  let ⟨x,y,h,hx,hy⟩ := Seam.split_capped r
  ⟨x,y,hx,hy,h⟩

lemma cheap (x : Seam) {e : ℝ} (he : 0 < e) :
    ∃ u v, Allowance x u v ∧ u ≤ e :=
  ⟨_,_,x.allow_allowance e,x.allow_mu he⟩

end

public theorem worksOn (h : IsFrame 0 0 FrameRule R) (L : LocalLen C)
    (hw : ∀ D : T, D.Wide → L.ok ((R.obj D).homology 0)) :
    L.WorksOn R := by
  have : Nonempty (Atlas P) := PoleSite.atlas_exists
  exact h.property L.ok hw

variable (h : IsFrame 0 0 FrameRule R)
include h

omit h in
lemma bounded {I P : Type*} [Fintype I] [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ] [Controls P] [HasOrdinary P] [RefinesPole P]
    {C : Type*} [Category* C] [Abelian C] {R : ChDiagram (Twist I P Seam) C}
    (h : IsFrame 0 0 FrameRule R)
    (d : Twist I P Seam) : (R.obj d).CohBounded :=
  ⟨_,_,h.lower (U := ∅) (by simp), h.upper (U := ∅) (by simp)⟩

omit h in
lemma cr {I P : Type*} [Fintype I] [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ] [Controls P] [HasOrdinary P] [RefinesPole P]
    {C : Type*} [Category* C] [Abelian C] {R : ChDiagram (Twist I P Seam) C}
    (h : IsFrame 0 0 FrameRule R)
    (i : I) {x y : Cut P} (ha : apart x.val y.val) (ps) :
    SlotAcyclic R (unaryCut i x :: unaryCut i y :: ps) :=
  SlotAcyclic.subperm (h.cr i ha)
    (((List.nil_sublist ps).cons_cons _).cons_cons _).subperm

lemma chinese (i : I) {x y : Cut P} (ha : apart x.val y.val) (ps D) :
    (L.slotStat R).Vanishes (unaryCut i x :: unaryCut i y :: ps) D :=
  fun n => L.zero (cr h i ha ps D n).isZero_homology

open RefinesPole

omit h in
lemma pin_repr {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Apart P] [Mass P ℝ] [Controls P] [HasOrdinary P] [RefinesPole P]
    {n} {p : Cut P} (hp : pin P n (mass p.val) = p.val) :
    ∃ w, p = pinCut P (place n) w :=
  ⟨⟨mass p.val,map_nonneg _ p.2⟩,Subtype.ext hp.symm⟩

lemma grid {i j : I} {n m} {p p' : Cut P}
    (hp : pin P n (mass p.val) = p.val) (hp' : pin P m (mass p'.val) = p'.val)
    (ne : n ≠ m) (hij : i ≠ j) (r : Cut Seam) {ps D} :
    (L.slotStat R).Vanishes (seamCut i j r :: unaryCut i p :: unaryCut j p' :: ps) D := by
  obtain ⟨w,rfl⟩ := pin_repr hp
  obtain ⟨w',rfl⟩ := pin_repr hp'
  exact fun k => L.zero (h.isolated (.places hij (place.injective.ne ne) w w')
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) r D k).isZero_homology

def Pin (p : Cut P) : Prop := ∃ x : Pole, ordinary P x = p.val ∧ 0 ≤ x ∧ x.IsPin

omit h in
lemma apart_anchor {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Apart P] [Mass P ℝ] [Controls P] [HasOrdinary P] [RefinesPole P]
    {p : Cut P} (hp : Pin p) (a b : ℝ) :
    apart p.val (anchor P a b).val := by
  obtain ⟨x,he,-,hx⟩ := hp
  rw [← he]
  apply apart_ordinary
  rintro (v|z)
  · right; simp
  · left; exact hx z

open scoped Classical

omit h in
lemma both_axes {I P : Type*} [Fintype I] [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ] [Controls P] [HasOrdinary P] [RefinesPole P]
    {C : Type*} [Category* C] [Abelian C] {L : LocalLen C}
    {R : ChDiagram (Twist I P Seam) C}
    {ps} {i j : I}
    (hs : ∀ a b k, k ∈ ({i,j} : Finset I) →
      SlotAcyclic R (unaryCut k (anchor P a b) :: ps)) :
    (L.slotStat R).Pliable ps {i,j} :=
  fun k hk M => ⟨_, by simp [anchor]; exact le_max_left _ _,fun D n =>
    L.zero (hs 0 M k hk D n).isZero_homology⟩

/-- Anchor invisibility in presence of a killing pin. -/
lemma paid {A B : Cut T} {i} {p : Cut P}
    (ht : FrameRule A B (unaryCut i p)) (hp : Pin p) (a b : ℝ) :
    SlotAcyclic R [unaryCut i (anchor P a b),B,A] :=
  (h.paid ht (apart_anchor hp a b)).subset (by simp)

lemma paid_edges {r t : Cut Seam} (hr : edge r.val) (ht : edge t.val)
    (ha : apart r.val t.val) {i j : I} (ne : i ≠ j) (a b : ℝ) :
    SlotAcyclic R [unaryCut j (anchor P a b),seamCut i j t,seamCut i j r] := by
  obtain ⟨p,hp⟩ := exists_costEdges P hr ht ha
  refine paid h (.costEdges ne hr ht ha hp) ?_ a b
  obtain ⟨x,he,hg⟩ := hp
  exact ⟨x,he,hg.nonneg,hg.pin⟩

/-- Two compact edges: use guard pins in both orientations
(as in RuleShape's spectator argument). -/
lemma pliable_edges {r t : Cut Seam} (hr : edge r.val) (ht : edge t.val)
    (ha : apart r.val t.val) {i j : I} (ne : i ≠ j) :
    (L.slotStat R).Pliable [seamCut i j t, seamCut i j r] {i,j} := by
  apply both_axes
  intro a b k hk
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · rw [← seamCut_rev j _ t, ← seamCut_rev j _ r]
    exact paid_edges h (ForestSite.rev_edge P ℝ hr) (ForestSite.rev_edge P ℝ ht)
      (SeamSite.apart_rev ha) ne.symm a b
  · exact paid_edges h hr ht ha ne a b

omit h in
lemma exists_pin_cost {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Apart P] [Mass P ℝ] [Controls P] [HasOrdinary P] [RefinesPole P]
    {r : Cut Seam} (hr : edge r.val) {p : Cut P} (hp : Pin p) :
    ∃ g : Cut P, Pin g ∧ costPin r.val p.val g.val := by
  obtain ⟨x,he,hx,px⟩ := hp
  have hd : Rx.ofSeam r.val ⊓ Rx.ofX x = 0 := by
    have : 0 ≤ r.val.toProfile := r.2
    ext <;> simp [hx,this]
  obtain ⟨y,hy⟩ := exists_guards hd r.val.smooth (by simp) hr (by simp)
  exact ⟨⟨ordinary P y,map_nonneg _ hy.nonneg⟩,
    ⟨y,rfl,hy.nonneg,hy.pin⟩, x,y,he,rfl,hx,px,hy⟩

lemma pliable_pin {r : Cut Seam} (hr : edge r.val)
    {p : Cut P} (hp : Pin p) {i j : I} (ne : i ≠ j) :
    (L.slotStat R).Pliable [unaryCut j p, seamCut i j r] {i,j} := by
  apply both_axes
  intro a b k hk
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · rw [← seamCut_rev j _ r]
    obtain ⟨_,hg,hcost⟩ := exists_pin_cost (r := revCut r) (ForestSite.rev_edge P ℝ hr) hp
    exact paid h (.costPin ne.symm hcost) hg a b
  · exact cr h _ (Apart.symm (apart_anchor hp a b)) _

variable (hw : L.WorksOn R)
include hw

lemma double {A B G : Cut T} (ht : FrameRule A B G) :
    (L.slotStat R).BoundsDouble A B G :=
  fun ps => hw.guard_bound ((h.guardSlot ht ps).perm (.swap ..))

lemma rigid {i j : I} (hne : i ≠ j) (f : Seam → ℝ) (h₀ : ∀ x, 0 ≤ f x)
    (hu : ∀ x a b, Allowance x a b → f x ≤ a*b)
    (hf : (L.slotStat R).RespectsCosts i j f) :
    ∀ x, f x = rrEnergy x := by
  apply Seam.rigidity f h₀ hu
  intro r t hr ht hrc htc ha p hg x
  have hc := hf ⟨r,hr⟩ ⟨t,ht⟩ ⟨ordinary P p,map_nonneg _ hg.nonneg⟩
    (double h hw (.costEdges hne hrc htc ha ⟨p,rfl,hg⟩))
    (pliable_edges h hrc htc ha hne)
    (pliable_pin h hrc ⟨p,rfl,hg.nonneg,hg.pin⟩ hne) x
  simp only [RefinesPole.mass_ordinary, Seam.mass_rev] at hc
  exact hc

lemma crt (i : I) {x y : Cut P} (ha : apart x.val y.val) (ps D k) :
    (L.slotStat R).betti (unaryCut i (x+y) :: ps) D k =
      (L.slotStat R).betti (unaryCut i x :: ps) D k +
      (L.slotStat R).betti (unaryCut i y :: ps) D k := by
  have he : (unaryCut i (x+y) : Cut T) = unaryCut i x + unaryCut i y :=
    Subtype.ext (by simp)
  rw [he]
  exact LocalLen.betti_crt hw _ _ ps D (cr h i ha ps D) k

omit h hw in
/-- It suffices to have same-place guard pins for uniform pins. -/
public theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.HasTurn.of_pins
    {I P : Type*} [Fintype I] [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ] [Controls P] [HasOrdinary P] [RefinesPole P]
    {C : Type*} [Category* C] [Abelian C] {R : ChDiagram (Twist I P Seam) C}
    {i j : I} {r : Cut Seam}
    (t : ∀ v w, ∃ w', IsGuard R [seamCut i j r, unaryCut i (pinCut P v w)]
      (unaryCut j (pinCut P v w'))) :
    HasTurn R i j r := by
  intro M
  let w : Cut ℝ := ⟨max M 0,le_max_right ..⟩
  obtain ⟨_,h₁⟩ := t (place 0) w
  obtain ⟨_,h₂⟩ := t (place 1) w
  exact ⟨_,_,_,_,h₁,h₂,apart_pinCut _ (place.injective.ne zero_ne_one) _ _,
    by simp [w],by simp [w]⟩

omit hw in
public theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.IsFrame.hasTurn {i j : I} {r : Cut Seam}
    (hne : i ≠ j) (hr : toParent r.val) : HasTurn R i j r :=
  .of_pins fun v w =>
    let ⟨_,hc⟩ := exists_costPin P r hr v w
    ⟨_,h.guard (.costPin hne hc)⟩

def rig : (L.slotStat R).Rig where
  toIsLES := hw.isLES (bounded h)
  pin := pin P
  mass_pin := mass_pin P
  fresh_pin := fresh_pin P
  thick := thick P
  exists_thick := thick_exists P
  thick_pos := thick_pos P
  split := thick_split P
  chinese := chinese h
  crt := crt h hw
  generate := generate
  cheap := cheap
  rigid := rigid h hw
  grid := grid h
  key := Key R
  unary_key := unary_key h
  edge_key ne hr := key_of_turn h ne (h.hasTurn ne hr)
  key_mono := key_mono
  discharge := discharge
  low := low h.toInertia L cheap
  high := high h.toInertia L cheap

open SlotStat

public theorem exists_agrees : ∃ c, (L.slotStat R).Agrees Finset.univ [] c :=
  let ⟨c,hc⟩ := Marked.initial (rig h hw)
  ⟨c,hc.agrees⟩

/-- Flexible version for larger classes of edge cuts. -/
public theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.IsFrame.agrees_grown {c}
    (hc : (L.slotStat R).Agrees Finset.univ [] c) {s ps w} (hg : Grown R s ps w) :
    (L.slotStat R).Agrees s ps (c * w) := by
  apply Marked.agrees (K := rig h hw)
  induction hg with
  | perm _ hp ih => exact ih.perm hp
  | root _ hi p ih => rw [← mul_assoc]; exact ih.root hi p
  | leaf _ hi hj r ht ih =>
    rw [← mul_assoc]
    exact ih.leaf hi hj r (key_of_turn h (ne_of_mem_of_not_mem hi hj) ht)
  | nil =>
    obtain ⟨c',hc'⟩ := Marked.initial (rig h hw)
    let D : T := Twist.rectangle fun _ => pin P 0 1
    have hu : UnitRect D Finset.univ :=
      ⟨by simp [D],by simp [D,mass_pin]⟩
    have eq : c = c' := hc.norm_unique hu.null (fun _ hi => by rw [hu.width _ hi]; simp)
      (hc'.agrees.at_null hu.null (fun _ hi => by rw [hu.width _ hi]; simp)).betti
    rw [mul_one,eq]
    exact hc'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RR.Adapter
