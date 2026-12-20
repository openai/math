module

public import OAI.NumberTheory.BSD.C14.Register.Address
public import OAI.NumberTheory.ShaFiniteness.Flags.Address
public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical
public import OAI.NumberTheory.ShaFiniteness.Flags.Simple
public import OAI.NumberTheory.ShaFiniteness.Tensor.Block
import OAI.NumberTheory.ShaFiniteness.Flags.Convex
import OAI.NumberTheory.ShaFiniteness.Flags.Push
import OAI.NumberTheory.ShaFiniteness.Tensor.BlockIndep

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C14
open ShaFiniteness HeckeWeil.AR
universe u

/-- Rank lattice with independent register addresses and bit action,
normalized to total length 1. -/
structure Bank (σ : Type u) where
  L : Type u
  [lat : RankLat L]
  total_eq : total L = 1
  sub : Set (Addr σ) → CompleteSublattice L
  sub_mono : Monotone sub
  indep {I J} (hd : Disjoint I J) {U V : L} (hU : U ∈ sub I) (hV : V ∈ sub J) :
    len (U ⊓ V) = len U * len V
  neutral : CompleteSublattice L
  rename : Rename σ →* RIso L L
  rename_congr {I U} (hU : U ∈ sub I) {r s : Rename σ} (h : Set.EqOn r s I) :
    rename r U = rename s U
  rename_mem {I U} (r : Rename σ) (hU : U ∈ sub I) : rename r U ∈ sub (r '' I)
  rename_neutral {U} (r : Rename σ) (hU : U ∈ neutral) : rename r U ∈ neutral
  gate : GateAction L
  gate_fix {I U} (hU : U ∈ sub I) {g : Gate} {w : Set ℕ} (hg : g.On w)
      (hd : Disjoint (Addr.bit '' w) I) :
    gate g U = U
  gate_mem {I U} (hU : U ∈ sub I) {g : Gate} {w : Set ℕ} (hg : g.On w)
      (hw : Addr.bit '' w ⊆ I) :
    gate g U ∈ sub I
  gate_neutral {U} (g : Gate) (hU : U ∈ neutral) : gate g U ∈ neutral
  rename_gate (r : Rename σ) (g : Gate) (U : L) :
    rename r (gate g U) =
      gate (Gate.rename r.bit.toEmbedding g) (rename r U)
  gate_addr {g : Gate} {p} (hg : g.Addr p) : gate g = rename (.ofBit p)

attribute [instance] Bank.lat

namespace Bank
variable {σ : Type u} (B : Bank σ)

/-- Flag space. -/
abbrev X : Type u := F B.L

/-- Finite support for a cut. -/
def Here (S : Finset (Addr σ)) (U : B.L) : Prop := U ∈ B.sub S

/-- Support for a flag, allowing infinite sets. -/
abbrev Over (I : Set (Addr σ)) (x : B.X) : Prop := Lives (B.sub I) x

/-- Finite support for a flag. -/
def On (S : Finset (Addr σ)) (x : B.X) : Prop :=
  ∀ t, B.Here S (cut x t)

/-- Neutral flag. -/
abbrev Neutral (x : B.X) : Prop := Lives B.neutral x

/-- Supported, neutral step flag. -/
structure Step (S : Finset (Addr σ)) (x : B.X) : Prop where
  supp : B.On S x
  neutral : B.Neutral x
  simple : Simple x

/-- Neutral split step flag on specified addresses. -/
structure Split (S : Finset (Addr σ)) (x : B.X) : Prop extends B.Step S x where
  compl : ∀ t, ∃ V : B.L, B.Here S V ∧ V ∈ B.neutral ∧ IsCompl (cut x t) V

/-- Rename registers on flags. -/
def move (r : Rename σ) : B.X → B.X := pushF (B.rename r)

/-- Bit permutation action on flags; uses the *forward* action convention
`act (g*h) = act g ∘ act h`, agreeing with `OAI.NumberTheory.ShaFiniteness.gateAct`. -/
def act (g : Gate) : B.X → B.X := pushF (B.gate g)

theorem rate_eq : rate B.X = 1 := (rate_F B.L).trans B.total_eq

variable {B} {S T : Finset (Addr σ)} {I J : Set (Addr σ)} {U V : B.L} {x y : B.X}

theorem Here.mono (hU : B.Here S U) (h : S ⊆ T) : B.Here T U :=
  B.sub_mono h hU

theorem Here.inf (hU : B.Here S U) (hV : B.Here S V) : B.Here S (U ⊓ V) :=
  (B.sub S).inf_mem hU hV

theorem Here.sup (hU : B.Here S U) (hV : B.Here S V) : B.Here S (U ⊔ V) :=
  (B.sub S).sup_mem hU hV

theorem Here.len_inf (hU : B.Here S U) (hV : B.Here T V) (hd : Disjoint S T) :
    len (U ⊓ V) = len U * len V :=
  B.indep (Finset.disjoint_coe.mpr hd) hU hV

theorem Over.mono (hx : B.Over I x) (h : I ⊆ J) : B.Over J x :=
  Lives.mono (B.sub_mono h) hx

theorem Over.dil (hx : B.Over I x) (s : ℝ) : B.Over I (dil s x) := Lives.dil hx s

theorem Over.shift (hx : B.Over I x) (s : ℝ) : B.Over I (shift x s) := Lives.shift hx s

theorem Over.inf (hx : B.Over I x) (hy : B.Over I y) : B.Over I (x ⊓ y) :=
  Lives.inf hx hy

theorem Over.sup (hx : B.Over I x) (hy : B.Over I y) : B.Over I (x ⊔ y) :=
  Lives.sup hx hy

theorem Over.cadd (hx : B.Over I x) (hy : B.Over I y) : B.Over I (cadd x y) :=
  Lives.cadd hx hy

theorem Over.chord (hx : B.Over I x) (hy : B.Over I y) (t) : B.Over I (chord x y t) :=
  Lives.chord hx hy t

theorem Neutral.dil (hx : B.Neutral x) (s : ℝ) : B.Neutral (dil s x) := Lives.dil hx s

theorem Neutral.shift (hx : B.Neutral x) (s : ℝ) : B.Neutral (shift x s) := Lives.shift hx s

theorem Neutral.inf (hx : B.Neutral x) (hy : B.Neutral y) : B.Neutral (x ⊓ y) :=
  Lives.inf hx hy

theorem Neutral.sup (hx : B.Neutral x) (hy : B.Neutral y) : B.Neutral (x ⊔ y) :=
  Lives.sup hx hy

theorem Neutral.cadd (hx : B.Neutral x) (hy : B.Neutral y) : B.Neutral (cadd x y) :=
  Lives.cadd hx hy

theorem Neutral.chord (hx : B.Neutral x) (hy : B.Neutral y) (t) : B.Neutral (chord x y t) :=
  Lives.chord hx hy t

theorem On.over (hx : B.On S x) : B.Over S x := hx

theorem On.mono (hx : B.On S x) (h : S ⊆ T) : B.On T x :=
  hx.over.mono h

theorem On.dil (hx : B.On S x) (s : ℝ) : B.On S (dil s x) := hx.over.dil s

theorem On.shift (hx : B.On S x) (s : ℝ) : B.On S (shift x s) := hx.over.shift s

theorem On.inf (hx : B.On S x) (hy : B.On S y) : B.On S (x ⊓ y) :=
  hx.over.inf hy

theorem On.sup (hx : B.On S x) (hy : B.On S y) : B.On S (x ⊔ y) :=
  hx.over.sup hy

theorem On.cadd (hx : B.On S x) (hy : B.On S y) : B.On S (cadd x y) :=
  hx.over.cadd hy

theorem On.chord (hx : B.On S x) (hy : B.On S y) (t) : B.On S (chord x y t) :=
  hx.over.chord hy t

@[simp] theorem on_indic : B.On S (indic U) ↔ B.Here S U :=
  lives_indic (D := B.sub S)

@[simp] theorem neutral_indic : B.Neutral (indic U) ↔ U ∈ B.neutral :=
  lives_indic

variable (B)

@[simp] theorem here_bot (S) : B.Here S ⊥ := (B.sub S).bot_mem
@[simp] theorem here_top (S) : B.Here S ⊤ := (B.sub S).top_mem
theorem here_iSup {ι : Sort*} {f : ι → B.L} (hf : ∀ i, B.Here S (f i)) :
    B.Here S (⨆ i, f i) :=
  (B.sub S).iSup_mem hf
theorem here_iInf {ι : Sort*} {f : ι → B.L} (hf : ∀ i, B.Here S (f i)) :
    B.Here S (⨅ i, f i) :=
  (B.sub S).iInf_mem hf

@[simp] theorem on_zero (S) : B.On S 0 := lives_zero (X := B.X) (B.sub S)
@[simp] theorem on_anchor (S) (s : ℝ) : B.On S (anchor s) :=
  lives_anchor (X := B.X) (B.sub S) s
@[simp] theorem neutral_zero : B.Neutral 0 := lives_zero (X := B.X) B.neutral
@[simp] theorem neutral_anchor (s : ℝ) : B.Neutral (anchor s) :=
  lives_anchor (X := B.X) B.neutral s

theorem on_closed (S) : IsClosed {x | B.On S x} :=
  lives_closed_F (B.sub S)
theorem neutral_closed : IsClosed {x | B.Neutral x} :=
  lives_closed_F _

section
variable (r : Rename σ)

theorem cut_move (x : B.X) (t : ℝ) : cut (B.move r x) t = B.rename r (cut x t) :=
  (B.rename r).toPush.cut_push (X := B.X) (Y := B.X) x t

@[simp] theorem move_one (x : B.X) : B.move 1 x = x := by
  apply cut_ext; intro t
  rw [cut_move, map_one]; rfl

theorem move_mul (s : Rename σ) (x : B.X) :
    B.move (r * s) x = B.move r (B.move s x) := by
  apply cut_ext; intro t
  rw [cut_move, cut_move, cut_move, map_mul, RIso.mul_apply]

@[simp] theorem move_inv_move (x : B.X) : B.move r⁻¹ (B.move r x) = x := by
  rw [← move_mul, inv_mul_cancel, move_one]

@[simp] theorem move_move_inv (x : B.X) : B.move r (B.move r⁻¹ x) = x := by
  rw [← move_mul, mul_inv_cancel, move_one]

theorem isometry_move : Isometry (B.move r) :=
  (B.rename r).isometry_push (X := B.X) (Y := B.X)

theorem move_mono : Monotone (B.move r) :=
  (B.rename r).toPush.push_mono (X := B.X) (Y := B.X)

theorem move_le_move_iff : B.move r x ≤ B.move r y ↔ x ≤ y :=
  ⟨fun h => by simpa using B.move_mono r⁻¹ h, fun h => B.move_mono r h⟩

@[simp] theorem move_zero :
    B.move r 0 = 0 :=
  (B.rename r).toPush.push_zero (X := B.X) (Y := B.X)

@[simp] theorem move_anchor (s : ℝ) :
    B.move r (anchor s) = anchor s :=
  (B.rename r).toPush.push_anchor (X := B.X) (Y := B.X) s

theorem move_indic (U : B.L) :
    B.move r (indic U) = indic (B.rename r U) :=
  (B.rename r).toPush.push_ind (X := B.X) (Y := B.X) U

theorem move_dil (s : ℝ) (x : B.X) :
    B.move r (dil s x) = dil s (B.move r x) :=
  (B.rename r).toPush.push_dil (X := B.X) (Y := B.X) s x

theorem move_shift (x : B.X) (s : ℝ) :
    B.move r (shift x s) = shift (B.move r x) s :=
  (B.rename r).toPush.push_shift (X := B.X) (Y := B.X) x s

theorem move_clip (x : B.X) (a b : ℝ) :
    B.move r (clip x a b) = clip (B.move r x) a b :=
  (B.rename r).toPush.push_clip (X := B.X) (Y := B.X) x a b

theorem move_inf (x y : B.X) :
    B.move r (x ⊓ y) = B.move r x ⊓ B.move r y :=
  (B.rename r).embed.push_inf (X := B.X) (Y := B.X) x y

theorem move_sup (x y : B.X) :
    B.move r (x ⊔ y) = B.move r x ⊔ B.move r y :=
  (B.rename r).embed.push_sup (X := B.X) (Y := B.X) x y

theorem move_cadd (x y : B.X) :
    B.move r (cadd x y) = cadd (B.move r x) (B.move r y) :=
  (B.rename r).embed.push_cadd (X := B.X) (Y := B.X) x y

theorem move_chord (x y : B.X) (t) :
    B.move r (chord x y t) = chord (B.move r x) (B.move r y) t :=
  (B.rename r).embed.push_chord (X := B.X) (Y := B.X) x y t

@[simp] theorem len_move (x : B.X) : len (B.move r x) = len x :=
  ((B.rename r).embed.toGrade.len_push (X := B.X) (Y := B.X) x).trans (one_mul _)

@[simp] theorem dist_move (x y : B.X) : dist (B.move r x) (B.move r y) = dist x y :=
  (B.isometry_move r).dist_eq x y

@[simp] theorem size_move (x : B.X) : size (B.move r x) = size x := by
  simpa [size] using B.dist_move r x 0

@[simp] theorem pair_move (x y : B.X) :
    pair (B.move r x) (B.move r y) = pair x y :=
  ((B.rename r).embed.pair_push (X := B.X) (Y := B.X) x y).trans (one_mul _)

@[simp] theorem gap_move (x y : B.X) :
    gap (B.move r x) (B.move r y) = gap x y :=
  ((B.rename r).embed.gap_push (X := B.X) (Y := B.X) x y).trans (one_mul _)

@[simp] theorem displ_move (x y : B.X) :
    displ (B.move r x) (B.move r y) = displ x y :=
  ((B.rename r).embed.displ_push (X := B.X) (Y := B.X) x y).trans (by simp)

@[simp] theorem call_move (x y : B.X) (s : ℝ) :
    call (B.move r x) (B.move r y) s = call x y s :=
  ((B.rename r).embed.call_push (X := B.X) (Y := B.X) x y s).trans (one_mul _)

@[simp] theorem d1_move (x y : B.X) : d1 (B.move r x) (B.move r y) = d1 x y := by
  simp only [d1, gap_move]
end

section
variable (g : Gate)

theorem cut_act (x : B.X) (t : ℝ) : cut (B.act g x) t = B.gate g (cut x t) :=
  (B.gate g).toPush.cut_push (X := B.X) (Y := B.X) x t

@[simp] theorem act_one (x : B.X) : B.act 1 x = x := by
  apply cut_ext; intro t
  rw [cut_act, map_one]; rfl

theorem act_mul (s : Gate) (x : B.X) :
    B.act (g * s) x = B.act g (B.act s x) := by
  apply cut_ext; intro t
  rw [cut_act, cut_act, cut_act, map_mul, RIso.mul_apply]

@[simp] theorem act_inv_act (x : B.X) : B.act g⁻¹ (B.act g x) = x := by
  rw [← act_mul, inv_mul_cancel, act_one]

@[simp] theorem act_act_inv (x : B.X) : B.act g (B.act g⁻¹ x) = x := by
  rw [← act_mul, mul_inv_cancel, act_one]

theorem isometry_act : Isometry (B.act g) :=
  (B.gate g).isometry_push (X := B.X) (Y := B.X)

theorem act_mono : Monotone (B.act g) :=
  (B.gate g).toPush.push_mono (X := B.X) (Y := B.X)

theorem act_le_act_iff : B.act g x ≤ B.act g y ↔ x ≤ y :=
  ⟨fun h => by simpa using B.act_mono g⁻¹ h, fun h => B.act_mono g h⟩

@[simp] theorem act_zero :
    B.act g 0 = 0 :=
  (B.gate g).toPush.push_zero (X := B.X) (Y := B.X)

@[simp] theorem act_anchor (s : ℝ) :
    B.act g (anchor s) = anchor s :=
  (B.gate g).toPush.push_anchor (X := B.X) (Y := B.X) s

theorem act_indic (U : B.L) :
    B.act g (indic U) = indic (B.gate g U) :=
  (B.gate g).toPush.push_ind (X := B.X) (Y := B.X) U

theorem act_dil (s : ℝ) (x : B.X) :
    B.act g (dil s x) = dil s (B.act g x) :=
  (B.gate g).toPush.push_dil (X := B.X) (Y := B.X) s x

theorem act_shift (x : B.X) (s : ℝ) :
    B.act g (shift x s) = shift (B.act g x) s :=
  (B.gate g).toPush.push_shift (X := B.X) (Y := B.X) x s

theorem act_clip (x : B.X) (a b : ℝ) :
    B.act g (clip x a b) = clip (B.act g x) a b :=
  (B.gate g).toPush.push_clip (X := B.X) (Y := B.X) x a b

theorem act_inf (x y : B.X) :
    B.act g (x ⊓ y) = B.act g x ⊓ B.act g y :=
  (B.gate g).embed.push_inf (X := B.X) (Y := B.X) x y

theorem act_sup (x y : B.X) :
    B.act g (x ⊔ y) = B.act g x ⊔ B.act g y :=
  (B.gate g).embed.push_sup (X := B.X) (Y := B.X) x y

theorem act_cadd (x y : B.X) :
    B.act g (cadd x y) = cadd (B.act g x) (B.act g y) :=
  (B.gate g).embed.push_cadd (X := B.X) (Y := B.X) x y

theorem act_chord (x y : B.X) (t) :
    B.act g (chord x y t) = chord (B.act g x) (B.act g y) t :=
  (B.gate g).embed.push_chord (X := B.X) (Y := B.X) x y t

@[simp] theorem len_act (x : B.X) : len (B.act g x) = len x :=
  ((B.gate g).embed.toGrade.len_push (X := B.X) (Y := B.X) x).trans (one_mul _)

@[simp] theorem dist_act (x y : B.X) : dist (B.act g x) (B.act g y) = dist x y :=
  (B.isometry_act g).dist_eq x y

@[simp] theorem size_act (x : B.X) : size (B.act g x) = size x := by
  simpa [size] using B.dist_act g x 0

@[simp] theorem pair_act (x y : B.X) :
    pair (B.act g x) (B.act g y) = pair x y :=
  ((B.gate g).embed.pair_push (X := B.X) (Y := B.X) x y).trans (one_mul _)

@[simp] theorem gap_act (x y : B.X) :
    gap (B.act g x) (B.act g y) = gap x y :=
  ((B.gate g).embed.gap_push (X := B.X) (Y := B.X) x y).trans (one_mul _)

@[simp] theorem displ_act (x y : B.X) :
    displ (B.act g x) (B.act g y) = displ x y :=
  ((B.gate g).embed.displ_push (X := B.X) (Y := B.X) x y).trans (by simp)

@[simp] theorem call_act (x y : B.X) (s : ℝ) :
    call (B.act g x) (B.act g y) s = call x y s :=
  ((B.gate g).embed.call_push (X := B.X) (Y := B.X) x y s).trans (one_mul _)

@[simp] theorem d1_act (x y : B.X) : d1 (B.act g x) (B.act g y) = d1 x y := by
  simp only [d1, gap_act]
end

theorem move_act (r : Rename σ) (g : Gate) (x : B.X) :
    B.move r (B.act g x) = B.act (Gate.rename r.bit.toEmbedding g) (B.move r x) := by
  apply cut_ext; intro t
  rw [cut_move, cut_act, cut_act, cut_move, rename_gate]

theorem act_addr {g : Gate} {p} (hg : g.Addr p) (x : B.X) :
    B.act g x = B.move (.ofBit p) x := by
  apply cut_ext; intro t
  rw [cut_act, cut_move, gate_addr _ hg]

variable {B} {g : Gate} {r s : Rename σ}

theorem Here.rename (hU : B.Here S U) (r : Rename σ) :
    B.Here (r.map S) (B.rename r U) := by
  rw [Here, Rename.coe_map]; exact B.rename_mem _ hU

theorem Neutral.move (hx : B.Neutral x) (r : Rename σ) :
    B.Neutral (B.move r x) := by
  intro t; rw [cut_move]; exact B.rename_neutral r (hx t)

theorem Over.move (hx : B.Over I x) (r : Rename σ) :
    B.Over (r '' I) (B.move r x) := by
  intro t; rw [cut_move]; exact B.rename_mem r (hx t)

theorem Over.move_congr (hx : B.Over I x) (h : Set.EqOn r s I) :
    B.move r x = B.move s x := by
  apply cut_ext; intro t
  rw [cut_move, cut_move]
  exact B.rename_congr (hx t) h

theorem Over.move_fix (hx : B.Over I x) (h : Set.EqOn r id I) :
    B.move r x = x :=
  (hx.move_congr (s := 1) h).trans (B.move_one _)

theorem On.move (hx : B.On S x) (r : Rename σ) :
    B.On (r.map S) (B.move r x) := by
  intro t; rw [cut_move]; exact (hx t).rename _

theorem On.move_congr (hx : B.On S x) (h : Set.EqOn r s S) :
    B.move r x = B.move s x :=
  hx.over.move_congr h

theorem On.move_fix (hx : B.On S x) (h : Set.EqOn r id S) :
    B.move r x = x :=
  hx.over.move_fix h

theorem Neutral.act (hx : B.Neutral x) (g : Gate) :
    B.Neutral (B.act g x) := by
  intro t; rw [cut_act]; exact B.gate_neutral g (hx t)

theorem Over.act (hx : B.Over I x) {w : Set ℕ} (hg : g.On w)
    (hw : Addr.bit '' w ⊆ I) :
    B.Over I (B.act g x) := by
  intro t; rw [cut_act]; exact B.gate_mem (hx t) hg hw

theorem Over.act_fix (hx : B.Over I x) {w : Set ℕ} (hg : g.On w)
    (hw : Disjoint (Addr.bit '' w) I) :
    B.act g x = x := by
  apply cut_ext; intro t
  rw [cut_act]; exact B.gate_fix (hx t) hg hw

variable {w : Finset ℕ}

theorem Here.gate (hU : B.Here S U) (hg : g.On w) (hw : bits w ⊆ S) :
    B.Here S (B.gate g U) :=
  B.gate_mem hU hg (by rw [← coe_bits]; exact hw)

theorem Here.gate_fix (hU : B.Here S U) (hg : g.On w) (hw : Disjoint (bits w) S) :
    B.gate g U = U :=
  B.gate_fix hU hg (by rw [← coe_bits]; exact Finset.disjoint_coe.mpr hw)

theorem On.act (hx : B.On S x) (hg : g.On w) (hw : bits w ⊆ S) :
    B.On S (B.act g x) := by
  intro t; rw [cut_act]; exact (hx t).gate hg hw

theorem On.act_bits (hx : B.On (bits w) x) (hg : g.On w) :
    B.On (bits w) (B.act g x) :=
  hx.act hg (by rfl)

theorem On.act_fix (hx : B.On S x) (hg : g.On w) (hw : Disjoint (bits w) S) :
    B.act g x = x := by
  apply cut_ext; intro t
  rw [cut_act]; exact (hx t).gate_fix hg hw

/-! ### Independence laws

Over arbitrary sets (`..._over`), then re-exported for finite supports.
-/

variable (B)

/-- Group addresses into countably many blocks. -/
def blocks (index : Addr σ → ℕ) : BlockSystem B.L where
  total_eq := B.total_eq
  lattice D := B.sub (index ⁻¹' D)
  mono _ _ h := B.sub_mono (Set.preimage_mono h)
  indep hd := B.indep (hd.preimage index)

theorem blocks_on (index : Addr σ → ℕ) (hx : B.Over I x) {D}
    (hi : Set.MapsTo index I D) :
    (B.blocks index).On D x :=
  hx.mono hi

private theorem twoBlocks (hd : Disjoint I J) :
    ∃ s : BlockSystem B.L, ∃ A C : Set ℕ, Disjoint A C ∧
      (∀ {x}, B.Over I x → s.On A x) ∧
      (∀ {y}, B.Over J y → s.On C y) := by
  classical
  let e (a : Addr σ) : ℕ := if a ∈ I then 0 else 1
  refine ⟨B.blocks e, {0}, {1}, by simp, ?_, ?_⟩
  · exact fun h => B.blocks_on e h (fun _ hi => ite_eq_left hi)
  · exact fun h => B.blocks_on e h (fun _ hj => ite_eq_right (Set.disjoint_right.mp hd hj))

variable {x' y' : B.X}

theorem pair_eq_over (hd : Disjoint I J)
    (hx : B.Over I x) (hy : B.Over J y) :
    pair x y = len x * len y := by
  obtain ⟨s, _, _, h, l, r⟩ := B.twoBlocks hd
  exact s.pair_eq h (l hx) (r hy)

theorem rotates_over (hd : Disjoint I J)
    (hx : B.Over I x) (hx' : B.Over I x') (hy : B.Over J y) :
    Rotates x x' y := by
  obtain ⟨s, _, _, h, l, r⟩ := B.twoBlocks hd
  exact s.rotates h (l hx) (l hx') (r hy)

theorem interchange_over (hd : Disjoint I J)
    (hx : B.Over I x) (hy : B.Over J y) (hx' : B.Over I x') (hy' : B.Over J y') :
    cadd (cadd x y) (cadd x' y') = cadd (cadd x x') (cadd y y') := by
  obtain ⟨s, _, _, h, l, r⟩ := B.twoBlocks hd
  exact s.interchange h (l hx) (r hy) (l hx') (r hy')

theorem pair_rect_over (hd : Disjoint I J)
    (hx : B.Over I x) (hy : B.Over J y) (hx' : B.Over I x') (hy' : B.Over J y') :
    pair (cadd x y) (cadd x' y') =
      pair x x' + pair y y' + len x * len y' + len y * len x' := by
  obtain ⟨s, _, _, h, l, r⟩ := B.twoBlocks hd
  exact s.pair_rect h (l hx) (r hy) (l hx') (r hy')

theorem pair_add_over (hd : Disjoint I J)
    (hx : B.Over I x) (hy : B.Over J y) (hx' : B.Over I x') (hy' : B.Over J y')
    (hx0 : len x = 0) (hy0 : len y = 0) :
    pair (cadd x y) (cadd x' y') = pair x x' + pair y y' := by
  obtain ⟨s, _, _, h, l, r⟩ := B.twoBlocks hd
  exact s.pair_add h (l hx) (r hy) (l hx') (r hy') hx0 hy0

theorem dist_sq_add_over (hd : Disjoint I J)
    (hx : B.Over I x) (hy : B.Over J y) (hx' : B.Over I x') (hy' : B.Over J y')
    (hl : len x = len x') :
    dist (cadd x y) (cadd x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  obtain ⟨s, _, _, h, l, r⟩ := B.twoBlocks hd
  exact s.dist_sq_add h (l hx) (r hy) (l hx') (r hy') hl

theorem chord_add_over (hd : Disjoint I J)
    (hx : B.Over I x) (hy : B.Over J y) (hx' : B.Over I x') (hy' : B.Over J y')
    (t) :
    chord (cadd x y) (cadd x' y') t = cadd (chord x x' t) (chord y y' t) := by
  obtain ⟨s, _, _, h, l, r⟩ := B.twoBlocks hd
  exact s.chord_add h (l hx) (r hy) (l hx') (r hy') t

theorem flat_rect_over (hd : Disjoint I J)
    (hx : B.Over I x) (hy : B.Over J y) (hx' : B.Over I x') (hy' : B.Over J y') :
    ∃ Z : Set B.X, MaxFlat Z ∧ x ∈ Z ∧ y ∈ Z ∧ x' ∈ Z ∧ y' ∈ Z := by
  obtain ⟨s, _, _, h, l, r⟩ := B.twoBlocks hd
  exact s.flat_rect h (l hx) (r hy) (l hx') (r hy')

theorem displ_add_over (hd : Disjoint I J)
    (hx : B.Over I x) (hy : B.Over J y) (hx' : B.Over I x') (hy' : B.Over J y') :
    displ (cadd x y) (cadd x' y') = (displ x x').conv (displ y y') := by
  obtain ⟨s, _, _, h, l, r⟩ := B.twoBlocks hd
  exact s.displ_add h (l hx) (r hy) (l hx') (r hy')

theorem dist_ext_over (hd : Disjoint I J)
    (hx : B.Over I x) (hy : B.Over J y) (hy' : B.Over J y') :
    dist (cadd x y) (cadd x y') = dist y y' := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [B.dist_sq_add_over hd hx hy hx hy' rfl, dist_self, sq, zero_mul, zero_add]

theorem displ_ext_over (hd : Disjoint I J)
    (hx : B.Over I x) (hy : B.Over J y) (hy' : B.Over J y') :
    displ (cadd x y) (cadd x y') = displ y y' := by
  rw [B.displ_add_over hd hx hy hx hy', displ_self, B.rate_eq]
  simp

theorem call_ext_over (hd : Disjoint I J)
    (hx : B.Over I x) (hy : B.Over J y) (hy' : B.Over J y')
    (t : ℝ) :
    call (cadd x y) (cadd x y') t = call y y' t := by
  rw [← displ_call, B.displ_ext_over hd hx hy hy', displ_call]

theorem gap_ext_over (hd : Disjoint I J)
    (hx : B.Over I x) (hy : B.Over J y) (hy' : B.Over J y') :
    gap (cadd x y) (cadd x y') = gap y y' := by
  rw [← call_zero, B.call_ext_over hd hx hy' hy, call_zero]

theorem d1_ext_over (hd : Disjoint I J)
    (hx : B.Over I x) (hy : B.Over J y) (hy' : B.Over J y') :
    d1 (cadd x y) (cadd x y') = d1 y y' := by
  rw [d1, B.gap_ext_over hd hx hy hy', B.gap_ext_over hd hx hy' hy, ← d1]

theorem sup_ext_over (hd : Disjoint I J)
    (hx : B.Over I x) (hy : B.Over J y) (hy' : B.Over J y') :
    cadd x (y ⊔ y') = cadd x y ⊔ cadd x y' := by
  symm
  apply eq_of_len_eq
  · exact sup_le (cadd_mono le_rfl le_sup_left) (cadd_mono le_rfl le_sup_right)
  · have h := B.gap_ext_over hd hx hy hy'
    rw [gap_eq_sup, gap_eq_sup, len_cadd] at h
    rw [len_cadd]
    linarith

theorem inf_ext_over (hd : Disjoint I J)
    (hx : B.Over I x) (hy : B.Over J y) (hy' : B.Over J y') :
    cadd x (y ⊓ y') = cadd x y ⊓ cadd x y' := by
  apply eq_of_len_eq
  · exact le_inf (cadd_mono le_rfl inf_le_left) (cadd_mono le_rfl inf_le_right)
  · have h := B.gap_ext_over hd hx hy hy'
    rw [gap, gap, len_cadd] at h
    rw [len_cadd]
    linarith

theorem pair_eq (hd : Disjoint S T)
    (hx : B.On S x) (hy : B.On T y) :
    pair x y = len x * len y :=
  B.pair_eq_over (Finset.disjoint_coe.mpr hd) hx.over hy.over

theorem rotates (hd : Disjoint S T)
    (hx : B.On S x) (hx' : B.On S x') (hy : B.On T y) :
    Rotates x x' y :=
  B.rotates_over (Finset.disjoint_coe.mpr hd) hx.over hx'.over hy.over

theorem interchange (hd : Disjoint S T)
    (hx : B.On S x) (hy : B.On T y) (hx' : B.On S x') (hy' : B.On T y') :
    cadd (cadd x y) (cadd x' y') = cadd (cadd x x') (cadd y y') :=
  B.interchange_over (Finset.disjoint_coe.mpr hd) hx.over hy.over hx'.over hy'.over

theorem pair_rect (hd : Disjoint S T)
    (hx : B.On S x) (hy : B.On T y) (hx' : B.On S x') (hy' : B.On T y') :
    pair (cadd x y) (cadd x' y') =
      pair x x' + pair y y' + len x * len y' + len y * len x' :=
  B.pair_rect_over (Finset.disjoint_coe.mpr hd) hx.over hy.over hx'.over hy'.over

theorem pair_add (hd : Disjoint S T)
    (hx : B.On S x) (hy : B.On T y) (hx' : B.On S x') (hy' : B.On T y')
    (hx0 : len x = 0) (hy0 : len y = 0) :
    pair (cadd x y) (cadd x' y') = pair x x' + pair y y' :=
  B.pair_add_over (Finset.disjoint_coe.mpr hd) hx.over hy.over hx'.over hy'.over hx0 hy0

theorem dist_sq_add (hd : Disjoint S T)
    (hx : B.On S x) (hy : B.On T y) (hx' : B.On S x') (hy' : B.On T y')
    (hl : len x = len x') :
    dist (cadd x y) (cadd x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 :=
  B.dist_sq_add_over (Finset.disjoint_coe.mpr hd) hx.over hy.over hx'.over hy'.over hl

theorem chord_add (hd : Disjoint S T)
    (hx : B.On S x) (hy : B.On T y) (hx' : B.On S x') (hy' : B.On T y')
    (t) :
    chord (cadd x y) (cadd x' y') t = cadd (chord x x' t) (chord y y' t) :=
  B.chord_add_over (Finset.disjoint_coe.mpr hd) hx.over hy.over hx'.over hy'.over t

theorem flat_rect (hd : Disjoint S T)
    (hx : B.On S x) (hy : B.On T y) (hx' : B.On S x') (hy' : B.On T y') :
    ∃ Z : Set B.X, MaxFlat Z ∧ x ∈ Z ∧ y ∈ Z ∧ x' ∈ Z ∧ y' ∈ Z :=
  B.flat_rect_over (Finset.disjoint_coe.mpr hd) hx.over hy.over hx'.over hy'.over

theorem displ_add (hd : Disjoint S T)
    (hx : B.On S x) (hy : B.On T y) (hx' : B.On S x') (hy' : B.On T y') :
    displ (cadd x y) (cadd x' y') = (displ x x').conv (displ y y') :=
  B.displ_add_over (Finset.disjoint_coe.mpr hd) hx.over hy.over hx'.over hy'.over

theorem dist_ext (hd : Disjoint S T)
    (hx : B.On S x) (hy : B.On T y) (hy' : B.On T y') :
    dist (cadd x y) (cadd x y') = dist y y' :=
  B.dist_ext_over (Finset.disjoint_coe.mpr hd) hx.over hy.over hy'.over

theorem displ_ext (hd : Disjoint S T)
    (hx : B.On S x) (hy : B.On T y) (hy' : B.On T y') :
    displ (cadd x y) (cadd x y') = displ y y' :=
  B.displ_ext_over (Finset.disjoint_coe.mpr hd) hx.over hy.over hy'.over

theorem call_ext (hd : Disjoint S T)
    (hx : B.On S x) (hy : B.On T y) (hy' : B.On T y')
    (t : ℝ) :
    call (cadd x y) (cadd x y') t = call y y' t :=
  B.call_ext_over (Finset.disjoint_coe.mpr hd) hx.over hy.over hy'.over t

theorem gap_ext (hd : Disjoint S T)
    (hx : B.On S x) (hy : B.On T y) (hy' : B.On T y') :
    gap (cadd x y) (cadd x y') = gap y y' :=
  B.gap_ext_over (Finset.disjoint_coe.mpr hd) hx.over hy.over hy'.over

theorem d1_ext (hd : Disjoint S T)
    (hx : B.On S x) (hy : B.On T y) (hy' : B.On T y') :
    d1 (cadd x y) (cadd x y') = d1 y y' :=
  B.d1_ext_over (Finset.disjoint_coe.mpr hd) hx.over hy.over hy'.over

theorem sup_ext (hd : Disjoint S T)
    (hx : B.On S x) (hy : B.On T y) (hy' : B.On T y') :
    cadd x (y ⊔ y') = cadd x y ⊔ cadd x y' :=
  B.sup_ext_over (Finset.disjoint_coe.mpr hd) hx.over hy.over hy'.over

theorem inf_ext (hd : Disjoint S T)
    (hx : B.On S x) (hy : B.On T y) (hy' : B.On T y') :
    cadd x (y ⊓ y') = cadd x y ⊓ cadd x y' :=
  B.inf_ext_over (Finset.disjoint_coe.mpr hd) hx.over hy.over hy'.over

/-! ### Step flags -/

theorem step_zero (S) : B.Step S 0 :=
  ⟨B.on_zero S, B.neutral_zero, simple_zero⟩

variable {B}

theorem Step.finite (hx : B.Step S x) : (Set.range (cut x)).Finite := hx.simple

theorem Step.capped (hx : B.Step S x) : Capped x := hx.simple.capped

theorem Step.mono (hx : B.Step S x) (h : S ⊆ T) : B.Step T x :=
  ⟨hx.supp.mono h, hx.neutral, hx.simple⟩

theorem Step.indic (h : B.Here S U) (hn : U ∈ B.neutral) : B.Step S (indic U) :=
  ⟨on_indic.mpr h, neutral_indic.mpr hn, simple_ind _⟩

theorem Step.dil (hx : B.Step S x) (s : ℝ) : B.Step S (dil s x) :=
  ⟨hx.supp.dil _, hx.neutral.dil _, hx.simple.dil _⟩

theorem Step.shift (hx : B.Step S x) (s : ℝ) : B.Step S (shift x s) :=
  ⟨hx.supp.shift _, hx.neutral.shift _, hx.simple.shift _⟩

theorem Step.inf (hx : B.Step S x) (hy : B.Step S y) : B.Step S (x ⊓ y) :=
  ⟨hx.supp.inf hy.supp, hx.neutral.inf hy.neutral, hx.simple.inf hy.simple⟩

theorem Step.sup (hx : B.Step S x) (hy : B.Step S y) : B.Step S (x ⊔ y) :=
  ⟨hx.supp.sup hy.supp, hx.neutral.sup hy.neutral, hx.simple.sup hy.simple⟩

theorem Step.cadd (hx : B.Step S x) (hy : B.Step S y) : B.Step S (cadd x y) :=
  ⟨hx.supp.cadd hy.supp, hx.neutral.cadd hy.neutral, hx.simple.cadd hy.simple⟩

theorem Step.chord (hx : B.Step S x) (hy : B.Step S y) (t) : B.Step S (chord x y t) := by
  rw [chord_eq_cadd]; exact (hx.dil _).cadd (hy.dil _)

theorem Step.move (hx : B.Step S x) (r : Rename σ) : B.Step (r.map S) (B.move r x) := by
  refine ⟨hx.supp.move _, hx.neutral.move _, ?_⟩
  exact (hx.finite.image (B.rename r)).subset (by rintro _ ⟨t,rfl⟩; exact ⟨_, ⟨t,rfl⟩,
    (B.cut_move ..).symm⟩)

theorem Step.act (hx : B.Step S x) (hg : g.On w) (hw : bits w ⊆ S) : B.Step S (B.act g x) := by
  refine ⟨hx.supp.act hg hw, hx.neutral.act _, ?_⟩
  exact (hx.finite.image (B.gate g)).subset (by rintro _ ⟨t,rfl⟩; exact ⟨_, ⟨t,rfl⟩,
    (B.cut_act ..).symm⟩)

theorem split_zero (B : Bank σ) (S) : B.Split S 0 := by
  refine ⟨B.step_zero _, fun t => ?_⟩
  rw [cut_zero]; split
  · exact ⟨⊥, B.here_bot _, B.neutral.bot_mem, isCompl_top_bot⟩
  · exact ⟨⊤, B.here_top _, B.neutral.top_mem, isCompl_bot_top⟩

theorem Split.mono (hx : B.Split S x) (h : S ⊆ T) : B.Split T x := by
  refine ⟨hx.toStep.mono h, fun t => ?_⟩
  obtain ⟨V, hV, hn, hc⟩ := hx.compl t; exact ⟨V, hV.mono h, hn, hc⟩

theorem Split.shift (hx : B.Split S x) (s : ℝ) : B.Split S (shift x s) :=
  ⟨hx.toStep.shift _, fun _ => by rw [cut_shift]; exact hx.compl _⟩

theorem Split.dil (hx : B.Split S x) (s : ℝ) : B.Split S (dil s x) := by
  rcases le_or_gt s 0 with hs | hs
  · rw [dil_nonpos hs]; exact B.split_zero _
  exact ⟨hx.toStep.dil _, fun _ => by rw [cut_dil hs]; exact hx.compl _⟩

theorem Split.move (hx : B.Split S x) (r : Rename σ) : B.Split (r.map S) (B.move r x) := by
  refine ⟨hx.toStep.move _, fun t => ?_⟩
  rw [cut_move]
  obtain ⟨V, hV, hn, hc⟩ := hx.compl t
  exact ⟨_, hV.rename r, B.rename_neutral r hn, hc.map (B.rename r).toOrderIso⟩

theorem Split.act (hx : B.Split S x) (hg : g.On w) (hw : bits w ⊆ S) :
    B.Split S (B.act g x) := by
  refine ⟨hx.toStep.act hg hw, fun t => ?_⟩
  rw [cut_act]
  obtain ⟨V, hV, hn, hc⟩ := hx.compl t
  exact ⟨_, hV.gate hg hw, B.gate_neutral g hn, hc.map (B.gate g).toOrderIso⟩

end Bank
end OAI.NumberTheory.BSD.C14
