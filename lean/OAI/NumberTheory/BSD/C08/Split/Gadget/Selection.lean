module

public import OAI.NumberTheory.BSD.C08.Split.Gadget.Layout
import OAI.NumberTheory.BSD.Cat.NVol
import OAI.NumberTheory.BSD.C08.Slot.Nary
public import OAI.NumberTheory.BSD.C08.Slot.PairAction

/-!
# Selection

The near-commutation bound for prescription via seven-node blocks.
Selection by slope minimization. Domination by a probability law over
assignments to independent blocks; classical model and entropy estimates
for scene recovery. The goal is `Layout.select`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C08.Split.GadgetProof

open Finset
open scoped BigOperators
open HeckeWeil.AR ShaFiniteness Stage Stage.Obj

-- Use the standing category assumptions throughout.
set_option linter.unusedSectionVars false

variable {C : Stage} [C.Full] [C.Tensor] [C.TensorFlat] [C.TensorVol] [Slot.Core C]

variable {X Y Z T Ω : C.Obj} {L n m D : ℕ}

section apart
variable {p : Slot X Ω} {q : Slot Y Ω}

lemma len_apart (a : p.Apart q) {r : ℝ} (vol : Ω.vol = X.vol * Y.vol * r)
    (U : X.Cut) (V : Y.Cut) :
    len (p.cut U ⊓ q.cut V) = len U * len V * r := by
  rw [← Slot.pair_cut_tens a, len_slot _ (r := r) (by simpa using vol),
    Cut.len_tens]

lemma len_apart' (a : p.Apart q) (vol : Ω.vol = X.vol * Y.vol)
    (U : X.Cut) (V : Y.Cut) :
    len (p.cut U ⊓ q.cut V) = len U * len V := by
  rw [len_apart a (r := 1) (by rwa [mul_one]), mul_one]

lemma gap_apart (a : p.Apart q) (vol : Ω.vol = X.vol * Y.vol)
    (U V : X.Cut) (A : Y.Cut) :
    gap (p.cut U ⊓ q.cut A) (p.cut V) = gap U V * len A := by
  rw [gap_eq, inf_right_comm, ← p.cut_inf, len_apart' a vol,
    len_apart' a vol, gap_eq, sub_mul]

lemma leak_apart (a : p.Apart q) (vol : Ω.vol = X.vol * Y.vol)
    (U : X.Cut) (A : Y.Cut) (f : X ⟶ₒ X) :
    leak (p.cut U ⊓ q.cut A) (p.end f) = leak U f * len A := by
  rw [leak, leak, a.map_inf, ← gap_apart a vol]
  rw [gap_eq, gap_eq, ← inf_assoc, inf_right_comm (p.cut _ ⊓ _),
    inf_assoc (p.cut (f.map U)), inf_idem]

lemma factor (a : p.Apart q) (hx : X.vol = 1)
    (U : X.Cut) (A : Y.Cut) :
    len (p.cut U ⊓ q.cut A) = len U * len (q.cut A) := by
  simpa [hx] using a.len_inf U A

lemma factor_map (a : p.Apart q) (hx : X.vol = 1)
    (f : X ⟶ₒ X) (A : Y.Cut) :
    len ((p.end f).map (q.cut A)) = len f.range * len (q.cut A) := by
  rw [← factor a hx, ← Hom.map_top, ← a.map_inf, Slot.cut_top, top_inf_eq]

end apart

section

variable {I : Type} [Fintype I]

lemma stock' (I : Type) [Fintype I] (hx : X.vol = 1) :
    ∃ (Y : C.Obj) (s : I → Slot X Y), Slot.Joint s ∧ Y.vol = 1 :=
  ⟨_,_,Slot.joint_single _, by simp [hx]⟩

lemma stock (ht : T.vol = 1) :
    ∃ (Z : C.Obj) (_ : Bank T n Z), Z.vol = 1 := by
  obtain ⟨Z,s,j,v⟩ := stock' (Fin n) ht
  exact ⟨Z,⟨s,j⟩,v⟩

/-- Packing a set of wires as a single slot. -/
structure Pack (s : I → Slot X Ω) (z : Finset I) where
  obj : C.Obj
  slot : Slot obj Ω
  vol : obj.vol = 1
  supp : Slot.Supported s z slot
  wire : ↥z → Slot X obj
  joint : Slot.Joint wire
  lifts (v : ↥z) : slot.comp (wire v) = s v

private lemma pack {s : I → Slot X Ω} (hs : Slot.Joint s) (hx : X.vol = 1)
    (z : Finset I) : Nonempty (Pack s z) := by
  have j := hs.restrict z
  refine ⟨⟨_,Slot.join _ j, by simp [hx], ?_,_,Slot.joint_single _,by simp⟩⟩
  exact (Slot.supported_iff_subslot_restrict hs z _).mpr ⟨_,Slot.comp_id _⟩

private lemma Pack.lifts_inf {s : I → Slot X Ω} {z : Finset I}
    (r : Pack s z) (v : I → X.Cut) :
    ∃ A : r.obj.Cut, r.slot.cut A = z.inf (fun i => (s i).cut (v i)) := by
  refine ⟨⨅ i : ↥z, (r.wire i).cut (v i), ?_⟩
  rw [Slot.cut_iInf, Finset.inf_eq_iInf, iInf_subtype]
  refine iInf_congr fun i => iInf_congr fun hi => ?_
  rw [← Slot.comp_cut, r.lifts]

end

/-! ### Locality for prescriptions -/

namespace Bank
open Layout

variable (b : Bank T n X) (d : Device T L)

/-- Sites plus a fresh node. -/
def node : Vertex n → Slot T (X ⊗ₒ T)
  | some i => (Slot.left X T).comp (b.site i)
  | none => Slot.right X T

lemma node_joint : Slot.Joint b.node := by
  apply sum_joint_of_cover b.joint (jointOne T) some (fun _ => none)
  · rintro (_ | i)
    · exact ⟨.inr (),rfl⟩
    · exact ⟨.inl i,rfl⟩
  · exact fun _ => rfl
  · exact fun _ => (Slot.comp_id _).symm

def path (p : Pair n) := b.node_joint.pair p.i p.j p.ne

def test (p : Pair n) := d.test.place (b.path p)

lemma test_link (i : Fin n) : b.test d (linkPair i) = b.link d i := by
  apply congrArg d.test.place
  apply Slot.ext_lr <;> simp [path, linkPair, node]

lemma test_internal (e : Edge n) :
    b.test d e.internal = (b.edge d e).place (Slot.left X T) := by
  rw [edge, Test.place_place]
  apply congrArg d.test.place
  apply Slot.ext_lr <;> simp [path, Edge.internal, node]

lemma path_supported (p : Pair n) :
    Slot.Supported b.node p.support (b.path p) := by
  rw [Pair.support, coe_insert, coe_singleton]
  exact b.node_joint.supported_pair _ _ p.ne

lemma path_apart {p q : Pair n} (hd : Disjoint p.support q.support) :
    (b.path p).Apart (b.path q) :=
  b.node_joint (b.path_supported _) (b.path_supported _) (disjoint_coe.mpr hd)

private lemma sevenSet (hn : 7 ≤ n) (p q : Pair n) :
    ∃ z : Finset (Vertex n), z.card = 7 ∧ p.support ⊆ z ∧ q.support ⊆ z := by
  have h : (p.support ∪ q.support).card ≤ 7 :=
    (card_union_le ..).trans (by rw [p.card_support, q.card_support]; decide)
  obtain ⟨z,hz,_,eq⟩ := exists_subsuperset_card_eq (subset_univ _) h
    (by simpa [Vertex] using hn.trans (Nat.le_add_right n 1))
  exact ⟨z,eq,union_subset_iff.mp hz⟩

abbrev Zone (b : Bank T n X) (z : Finset (Vertex n)) := Pack b.node z

variable {K : Type} [Group K] [MetricSpace K] {val : Fin L → K} {δ α : ℝ}

namespace Zone
variable {b} {z : Finset (Vertex n)} (r : b.Zone z)

def pairTest (p : Pair n) (hp : p.support ⊆ z) : Test r.obj (Fin L) :=
  d.test.place (r.joint.pair ⟨_, hp p.i_mem⟩ ⟨_, hp p.j_mem⟩
    (fun e => p.ne (congrArg Subtype.val e)))

lemma lifts_pair (p : Pair n) (hp : p.support ⊆ z) :
    (r.pairTest d p hp).place r.slot = b.test d p := by
  rw [pairTest, Test.place_place]
  apply congrArg d.test.place
  apply Slot.ext_lr <;> simp [path,Pack.lifts]

lemma defect_bound (hex : Excellent d val δ α) (hz : z.card = 7)
    (p q : Pair n) (hp : p.support ⊆ z) (hq : q.support ⊆ z) (l k) :
    ∃ f : r.obj ⟶ₒ r.obj,
      r.slot.end f = Seed.defect (b.test d) p q l k ∧ len f.range ≤ α := by
  let ν : ↥z ≃ Fin 7 := Fintype.equivFinOfCardEq (by simpa)
  let s (i : Fin 7) := r.wire (ν.symm i)
  have hs : Slot.Joint s := r.joint.reindex _ ν.symm.injective
  have rep (a : Pair n) (ha : a.support ⊆ z) :
      ∃ e : E7, (onSeven d hs e).place r.slot = b.test d a := by
    refine ⟨⟨(ν ⟨_, ha a.i_mem⟩, ν ⟨_, ha a.j_mem⟩),
      fun e => a.ne (congrArg Subtype.val (ν.injective e))⟩, ?_⟩
    rw [onSeven, Test.place_place]
    apply congrArg d.test.place
    apply Slot.ext_lr <;> simp [s,Pack.lifts,path]
  obtain ⟨e,he⟩ := rep p hp
  obtain ⟨f,hf⟩ := rep q hq
  refine ⟨_, ?_, hex.comm _ r.vol s hs e f l k⟩
  rw [Seed.defect, ← he, ← hf, map_sub, map_mul, map_mul]
  rfl

lemma lifts_pin (g : Graph n D m) (s) (w)
    (h : ∀ a ∈ s, (g.pair a).support ⊆ z) :
    ∃ U : r.obj.Cut, r.slot.cut U = Seed.pin g (b.test d) s w := by
  refine ⟨⨅ a : ↥s, (r.pairTest d (g.pair a) (h _ a.2)).block (w a), ?_⟩
  rw [Seed.pin, Slot.cut_iInf]
  refine iInf_congr fun _ => ?_
  rw [← Test.place_block, lifts_pair]

end Zone

private lemma seed (g : Graph n D m) [NeZero L]
    (hx : X.vol = 1) (hα : 0 ≤ α) (small : Seed.coeff L D * α < 1/2)
    (loc : Seed.Local g (b.test d) α) :
    ∃ (w : Script D m L) (U : X.Cut),
      1 ≤ len U * base L ^ (D*m) ∧
      (∀ z, U ≤ (b.edge d (g.edge z)).block (w z)) ∧
      ∀ i, b.excess d U i ≤ Seed.coeff L D * α * len U := by
  obtain ⟨w,mass,ex⟩ := Seed.prescribe (by simp [hx,d.vol]) hα loc small
  let U := ⨅ z : ↥(univ : Finset (Idx D m)), (b.edge d (g.edge z)).block (w z)
  have eq : (Slot.left X T).cut U = Seed.pin g (b.test d) univ w := by
    rw [Seed.pin, Slot.cut_iInf]
    refine iInf_congr fun _ => ?_
    rw [Graph.pair, test_internal, Test.place_block]
  rw [← eq, len_slot_eq _ (by simp [d.vol])] at mass ex
  refine ⟨w,U,mass,fun z => iInf_le _ (⟨z,mem_univ _⟩ : ↥(univ : Finset (Idx D m))),fun i => ?_⟩
  rw [excess, ← test_link]
  exact ex _

lemma far {p q : Pair n} (hd : Disjoint p.support q.support) (l k) :
    Commute ((b.test d p).p l) ((b.test d q).p k) :=
  (b.path_apart hd).commute (d.test.p _) (d.test.p _)

lemma locality (g : Graph n D m) (hn : 7 ≤ n)
    (hex : Excellent d val δ α) :
    Seed.Local g (b.test d) α := by
  constructor
  · exact fun p q hd l k => sub_eq_zero.mpr (b.far d hd l k).eq
  intro p q
  obtain ⟨z,hz,hp,hq⟩ := sevenSet hn p q
  obtain ⟨r⟩ : Nonempty (b.Zone z) := pack b.node_joint d.vol z
  obtain ⟨s⟩ : Nonempty (b.Zone zᶜ) := pack b.node_joint d.vol zᶜ
  have apart := b.node_joint r.supp s.supp (disjoint_coe.mpr disjoint_compl_right)
  refine ⟨z,hz,fun l k t w dis => ?_⟩
  obtain ⟨f,eq,bd⟩ := r.defect_bound d hex hz p q hp hq l k
  obtain ⟨A,hA⟩ := s.lifts_pin d g t w (fun a ha _ hv =>
    mem_compl.mpr fun hz => disjoint_left.mp (dis a ha) hz hv)
  rw [← hA, ← eq, factor_map apart r.vol]
  exact mul_le_mul_of_nonneg_right bd (len_nonneg _)

end Bank

/-! ### Probability law on product assignments -/

namespace Domination

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

def bound (u : J → X.Cut) : Option J → ℝ
  | none => 1
  | some j => len (u j)

/-- Desired law. Domination of spans for any event forced by readings at two sites. -/
structure Law (s : I → Slot X Ω) (u : J → X.Cut) (A : Ω.Cut) where
  p : Weights (I → Option J)
  max (x) : p.w x ≤ Ω.vol * ∏ i, bound u (x i)
  pair (i j : I) (P : (I → Option J) → Prop)
    (B : Type) (v : B → Ω.Cut) :
    (∀ b, v b ≤ A ∧
      ∃ l k, v b ≤ (s i).cut (u l) ∧ v b ≤ (s j).cut (u k) ∧
      ∀ x, x i = some l → x j = some k → P x) →
    len (⨆ b, v b) ≤ p.prob P

lemma Law.single {s : I → Slot X Ω} {u : J → X.Cut} {A : Ω.Cut}
    (h : Law s u A) (i : I) (j : J) :
    len ((s i).cut (u j) ⊓ A) ≤ h.p.prob (fun x => x i = some j) := by
  rw [← iSup_const (ι := Unit) (a := (s i).cut (u j) ⊓ A)]
  exact h.pair i i _ _ _ (fun _ =>
    ⟨inf_le_right, j, j, inf_le_left, inf_le_left, fun _ he _ => he⟩)

/-- Add a failure block after spectator stabilization. -/
private lemma complete [MRP.Catalyst C] (u : J → X.Cut)
    (hu : len (⨆ j, u j) = ∑ j, len (u j)) :
    ∃ (Z : C.Obj) (b : Blocks (X ⊗ₒ Z).Cut (Option J)),
      Z.vol = 1 ∧ ∀ j, b.block (some j) = (Slot.left X Z).cut (u j) := by
  obtain ⟨Z,hz,f,hf⟩ := split_slot (⨆ j, u j)
  let p := Slot.left X Z
  refine ⟨Z, ⟨Option.elim' f.ker (fun j => p.cut (u j)), ?_, ?_⟩, hz, fun _ => rfl⟩
  · rw [iSup_option, sup_comm]
    simpa [p, Slot.cut_iSup] using hf.sup_ker
  · have vol : (X ⊗ₒ Z).vol = X.vol := by simp [hz]
    rw [Fintype.sum_option, add_comm]
    change (∑ j, len (p.cut (u j))) + len f.ker = _
    simp_rw [len_slot_eq _ vol]
    rw [← hu, ← len_slot_eq (Slot.left X Z) vol, ← len_val,
      hf.inf_ker, hf.sup_ker]
    simp

private def axis (b : Blocks X.Cut J) (p : Slot X Ω) : Blocks Ω.Cut J where
  block j := p.cut (b.block j)
  cover := by rw [← Slot.cut_iSup, b.cover, Slot.cut_top]
  mass := by simp only [p.len_cut, ← sum_mul, b.mass]; exact p.vol.symm

/-- Volume independence on product events. -/
def Product (s : I → Slot X Ω) : Prop :=
  ∀ v : I → X.Cut, len (⨅ i, (s i).cut (v i)) = Ω.vol * ∏ i, len (v i)

private lemma product_blocks (s : I → Slot X Ω) (hx : X.vol = 1)
    (prod : Product s) (b : Blocks X.Cut J) :
    ∃ m : Blocks Ω.Cut (I → J),
      (∀ x, len (m.block x) = Ω.vol * ∏ i, len (b.block (x i))) ∧
      (∀ i j, (s i).cut (b.block j) = m.mask {x | x i = j}) := by
  let e (x : I → J) := ⨅ i, (s i).cut (b.block (x i))
  have diag (x) (i) : e x ≤ (axis b (s i)).block (x i) := iInf_le _ i
  have mass (x) : len (e x) = Ω.vol * ∏ i, len (b.block (x i)) :=
    prod (fun i => b.block (x i))
  have one : ∑ j, len (b.block j) = 1 := b.mass.trans hx
  have total : (∑ x, len (e x)) = Ω.vol := by
    simp_rw [mass]
    rw [← mul_sum, ← Fintype.prod_sum (fun (_ : I) j => len (b.block j))]
    simp [one]
  have cover : (⨆ x, e x) = ⊤ :=
    eq_of_len_eq le_top ((len_span_axes (fun i => axis b (s i)) _
      _ Function.injective_id diag).trans total)
  refine ⟨⟨e,cover,total⟩, mass, fun i j => ?_⟩
  have h := mask_inf_span (axis b (s i)) {j} e (fun x => x i) (fun x => diag x i)
  rw [cover, inf_top_eq, Blocks.mask_singleton] at h
  exact h

private lemma law_of_blocks (s : I → Slot X Ω) (hx : X.vol = 1)
    (u : J → X.Cut) (A : Ω.Cut) (ha : len A = 1)
    (b : Blocks (X ⊗ₒ Z).Cut (Option J)) (hz : Z.vol = 1)
    (hb : ∀ j, b.block (some j) = (Slot.left X Z).cut (u j))
    (t : I → Slot Z Y) (hy : Y.vol = 1)
    (prod : Product (fun i => (s i).tens (t i))) :
    Nonempty (Law s u A) := by
  have xz : (X ⊗ₒ Z).vol = 1 := by simp [hx,hz]
  have bound' (j) : len (b.block j) ≤ bound u j := by
    cases j with
    | none => exact (len_mono le_top).trans xz.le
    | some j =>
      rw [hb, len_slot_eq _ (xz.trans hx.symm)]
      exact le_rfl
  obtain ⟨m,mass,coord⟩ := product_blocks _ xz prod b
  let p := Slot.left Ω Y
  have vol : (Ω ⊗ₒ Y).vol = Ω.vol := by simp [hy]
  obtain ⟨q,max,dom⟩ := mask_law m (p.cut A) ((len_slot_eq p vol _).trans ha)
  refine ⟨⟨q, fun x => (max x).trans ?_, ?_⟩⟩
  · rw [mass, vol]
    exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => len_nonneg _)
      (fun _ _ => bound' _)) Ω.vol_nonneg
  intro i j P B v hv
  rw [← len_slot_eq p vol, Slot.cut_iSup]
  refine le_trans (len_mono (iSup_le fun b' => ?_)) (dom P)
  obtain ⟨hA,l,k,h₁,h₂,h⟩ := hv b'
  refine le_inf ?_ (p.cut_mono hA)
  have mask (i : I) (a) : p.cut ((s i).cut (u a)) = m.mask {x | x i = some a} := by
    rw [← coord, hb, ← Slot.comp_cut, ← Slot.comp_cut, Slot.tens_comp_left]
  refine (le_inf (p.cut_mono h₁) (p.cut_mono h₂)).trans ?_
  rw [mask, mask, ← m.mask_inter]
  exact m.mono_mask (fun _ hx => h _ hx.1 hx.2)

lemma product {s : I → Slot X Ω} (hs : Slot.Joint s) (hx : X.vol = 1) :
    Product s := by
  intro v
  let u i := (s i).cut (v i)
  have aux (z : Finset I) : len (z.inf u) = Ω.vol * ∏ i ∈ z, len (v i) := by
    induction z using Finset.induction with
    | empty => simp
    | @insert i z hi ih =>
      obtain ⟨r⟩ := pack hs hx z
      have apart : (s i).Apart r.slot :=
        hs (Slot.supported_singleton s i) r.supp (Set.disjoint_singleton_left.mpr hi)
      obtain ⟨A,hA⟩ := r.lifts_inf v
      change r.slot.cut A = z.inf u at hA
      rw [inf_insert, prod_insert hi, ← hA, factor apart hx, hA, ih, mul_left_comm]
  simpa [Finset.inf_eq_iInf] using aux univ

lemma law [MRP.Catalyst C] {s : I → Slot X Ω} (hs : Slot.Joint s) (hx : X.vol = 1)
    (u : J → X.Cut) (hu : len (⨆ j, u j) = ∑ j, len (u j))
    (A : Ω.Cut) (ha : len A = 1) :
    Nonempty (Law s u A) := by
  obtain ⟨Z,b,hz,hb⟩ := complete u hu
  obtain ⟨Y,t,j,hy⟩ := stock' I hz
  exact law_of_blocks s hx u A ha b hz hb t hy
    (product (hs.tens j) (by simp [hx,hz]))

end Domination

/-! ### Scene estimates and selection -/

/-- Numerical conditions on the tolerance for Good7. -/
structure Small (L D : ℕ) (η α : ℝ) : Prop where
  pos : 0 < α
  seed_lt : Seed.coeff L D * α < 1/2
  seed_low : Seed.coeff L D * α ≤ η
  entropy (m : ℕ) [NeZero m] (p : Weights (Fin m → Option Unit)) :
    (∀ x, p.w x ≤ (inflation L D ^ 2)^m *
      ∏ i, if x i = some () then Readout.coeff L 10 * α else 1) →
    𝔼 i, p.prob (fun x => x i = some ()) ≤ η

theorem choose_small (L D : ℕ) [NeZero L] {η : ℝ} (hη : 0 < η) :
    ∃ α, Small L D η α := by
  obtain ⟨β,hβ,ent⟩ := entropy (inflation L D ^ 2) η
    (one_le_pow₀ (inflation_one L D)) hη
  have s := Seed.coeff_nonneg L D
  have r := Readout.coeff_pos L 10
  let α := min (min η (1/4) / (Seed.coeff L D + 1)) (β / Readout.coeff L 10)
  have hα : 0 < α := by unfold α; positivity
  have h : Seed.coeff L D * α ≤ min η (1/4) :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hα.le).trans
      ((le_div_iff₀' (by positivity)).mp (min_le_left ..))
  refine ⟨α, hα, (le_min_iff.mp h).2.trans_lt (by norm_num), (le_min_iff.mp h).1, ?_⟩
  intro m hm p hp
  refine ent m hm p (fun x => (hp x).trans (mul_le_mul_of_nonneg_left
    (prod_le_prod₀ ?_ ?_) (by positivity)))
  · intro i _; split <;> positivity
  · intro i _; split
    · exact (le_div_iff₀' r).mp (min_le_right ..)
    · exact le_rfl

private lemma rare [NeZero m] {s : Fin m → Slot X Ω}
    {η α : ℝ} (h : Small L D η α)
    (hΩ : Ω.vol ≤ (inflation L D ^ 2)^m)
    {U : X.Cut} (hu : len U ≤ Readout.coeff L 10 * α)
    {A : Ω.Cut} (q : Domination.Law s (fun _ : Unit => U) A) :
    𝔼 i, len ((s i).cut U ⊓ A) ≤ η := by
  refine (expect_le_expect fun i _ => q.single i ()).trans
    (h.entropy _ _ (fun x => (q.max x).trans ?_))
  have nn (j : Option Unit) : 0 ≤ Domination.bound (fun _ => U) j := by
    cases j
    · exact zero_le_one
    · exact len_nonneg _
  refine mul_le_mul hΩ (prod_le_prod₀ (fun _ _ => nn _) ?_)
    (prod_nonneg fun _ _ => nn _) (by positivity)
  intro i _
  cases x i
  · rw [ite_eq_right (by simp)]
    exact le_rfl
  · rw [ite_eq_left rfl]
    exact hu

namespace Layout
open Scene

variable (b : Bank T n X) (d : Device T L) (A : X.Cut) (hA : len A = 1)
  (c : Bank T n Z)

def twin (o : Obs L) : (triple T).Cut :=
  (tripleTest d false).block o.1 ⊓ (tripleTest d true).block o.2

private lemma twin_mass :
    len (⨆ o, twin d o) = ∑ o, len (twin d o) := by
  let f (o : Obs L) : Bool → Fin L
    | false => o.1
    | true => o.2
  apply len_span_axes (fun a => (tripleTest d a).blocks) _ f
  · exact fun _ _ h => Prod.ext (congrFun h false) (congrFun h true)
  · rintro o (_|_)
    · exact inf_le_left
    · exact inf_le_right

private lemma le_twin (e : Edge n) (i : Bool) (V : (space X T).Cut) (o : Obs L)
    (h₁ : V ≤ ((scene b d A hA).link false (e.atBit i) (addr i)).block o.1)
    (h₂ : V ≤ ((scene b d A hA).link true (e.atBit i) (addr i)).block o.2) :
    (emb X c e).cut V ≤ (tripleAt b c (e.atBit i)).cut (twin d o) := by
  rw [twin, Slot.cut_inf, ← Test.place_block, ← Test.place_block,
    ← emb_link b d A hA, ← emb_link b d A hA,
    Test.place_block, Test.place_block]
  exact le_inf (Slot.cut_mono _ h₁) (Slot.cut_mono _ h₂)

abbrev Book (n L : ℕ) := Fin n → Option (Obs L)

def observe [NeZero L] (i : Fin n) (x : Book n L) : Obs L :=
  (x i).getD (0,0)

private lemma model_of_law [NeZero L] (hz : Z.vol = 1)
    (q : Domination.Law (tripleAt b c) (twin d) (gate (Z ⊗ₒ Z) A)) :
    (scene b d A hA).Model q.p observe := by
  intro r e good P hP
  rw [← len_slot_eq (emb X c e) (vol_big X d.vol hz), Readout.span, Slot.cut_iSup]
  apply q.pair e.i e.j
  rintro ⟨y,hy⟩
  have blk := Readout.cell_le_block ((scene b d A hA).tests r e)
    (scene b d A hA).Y y
  refine ⟨?_, fst y, snd y,
    le_twin b d A hA c e false _ _ (blk 0) (blk 1),
    le_twin b d A hA c e true _ _ (blk 2) (blk 3), ?_⟩
  · rw [← emb_gate b d A hA c e]
    exact Slot.cut_mono _ (Readout.cell_le ..)
  · intro x hi hj
    rw [observe, observe, hi, hj]
    exact hP y hy

variable [MRP.Catalyst C]

private lemma model [NeZero L] (c : Bank T n Z) (hz : Z.vol = 1) :
    ∃ p : Weights (Book n L), (scene b d A hA).Model p observe := by
  obtain ⟨q⟩ := Domination.law (triple_joint b c) (by simp [triple,d.vol])
    _ (twin_mass d) _ (gate_len (Y := Z ⊗ₒ Z) A hA (by simp [hz]))
  exact ⟨_,model_of_law b d A hA c hz q⟩

private lemma control (g : Graph n D m) (w : Script D m L) :
    (scene b d A hA).Control g w (b.excess d A) (b.owing d g w A) := by
  constructor
  · intro a i t l
    let f := (b.link d i).p l
    change leak _ ((path X T a t).end f) ≤ _
    rw [sceneY_link b d A hA a t]
    have vol : (space X T).vol = (X ⊗ₒ T).vol * X.vol := by simp [space,ports,d.vol]
    rw [leak_apart (path_apart X T a t) vol]
    rw [hA, mul_one]
    exact b.leak_link d A i l
  · intro l
    have h : (outer X T).Apart (Slot.left (X ⊗ₒ X) (ports T)) :=
      (Slot.apart_left_right ..).symm.pre_left _
    exact (gap_of_le (h.stable (d.test.p l) (A ⊗ₛ A))).le
  · intro a z
    let V := (b.edge d (g.edge z)).block (w z)
    rw [sceneY b d A hA a]
    change gap _ (((b.edge d (g.edge z)).place (wire X T a)).block _) ≤ gap A V
    rw [Test.place_block]
    have vol : (space X T).vol = X.vol * X.vol := by simp [space,ports,d.vol]
    rw [gap_apart (wire_apart X T a) vol, hA, mul_one]

variable {K : Type} [Group K] [MetricSpace K] {val : Fin L → K}
  {δ α η : ℝ}

private lemma hitAvg [NeZero m] (c : Bank T n Z) (hz : Z.vol = 1)
    (vol : X.vol ≤ inflation L D ^ m)
    (hex : Excellent d val δ α) (small : Small L D η α)
    (r : Bool) (M : Matching n m) :
    𝔼 k, (scene b d A hA).hit val δ r (M.e k) ≤ η := by
  obtain ⟨q⟩ := Domination.law (match_joint b c M) (seven_vol d.vol)
    (fun _ : Unit => spike d val δ r) (by simp)
    _ (gate_len A hA (by simp [hz]))
  have hv : (big X Z).vol ≤ (inflation L D ^ 2)^m := by
    rw [pow_right_comm, sq]
    simpa [big,hz] using mul_self_le_mul_self X.vol_nonneg vol
  refine (expect_congr rfl (fun k _ => hit b d A hA c val δ (M.e k) r hz)).trans_le ?_
  exact rare small hv (hex.spike_bound r) q

/-- Select the state, and the bucket/site/conjugators for the gadget. -/
theorem select [IsIsometricSMul K K] [IsIsometricSMul Kᵐᵒᵖ K]
    [NeZero n] [NeZero m] [NeZero L] (hc : Scales C)
    {ζ κ ε ξ : ℝ} {P N : ℕ} {dst : Fin N → K}
    (g : Graph n D m) (hp : 0 < P) (hn : n = P*m)
    (hζ : 0 < ζ) (sz : Size D n m ζ η) (hη : 0 ≤ η)
    (cost : rawCost L P η + η + η ≤ κ)
    (hex : Excellent d val δ α) (small : Small L D η α)
    (hε : 0 < ε) (hδ : δ ≤ ε/20)
    (dec : Decodes g.layer val dst ε ξ δ κ) :
    ∃ (X : C.Obj) (b : Bank T n X) (A : X.Cut) (hA : len A = 1)
      (w : Script D m L)
      (bucket : K → Fin N) (j : Fin n) (conj : Fin n → K),
      SplitCut A ∧ b.Terminal d g w A ζ ∧
      (scene b d A hA).Consistent val bucket j dst ε ∧
      (scene b d A hA).Predicts val bucket j conj ξ := by
  obtain ⟨Z,c,hz⟩ := stock (n := n) d.vol
  obtain ⟨w,U,mass,pin,low⟩ := c.seed d g hz small.pos.le small.seed_lt
    (c.locality d g sz.many hex)
  obtain ⟨X,b,A,split,term,calm⟩ := c.descend d g w hc hζ sz U hz mass pin
    (fun i => (low i).trans (mul_le_mul_of_nonneg_right small.seed_low (len_nonneg U)))
  obtain ⟨p,hp'⟩ := model b d A calm.mass c hz
  have loss := (scene b d A calm.mass).lossOK val δ hp hn hη cost
    (control b d A calm.mass g w) (b.excess_nonneg d A)
    calm.excess calm.debt (hitAvg b d A calm.mass c hz calm.volume hex small)
  obtain ⟨bucket,j,conj,h,h'⟩ := (scene b d A calm.mass).recover val δ hε hδ dec hp' loss
  exact ⟨X,b,A,calm.mass,w,bucket,j,conj,split,term,h,h'⟩

end Layout
end OAI.NumberTheory.BSD.C08.Split.GadgetProof
