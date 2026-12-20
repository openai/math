module

public import OAI.NumberTheory.BSD.C09.Vol.SilkAPI
public import OAI.NumberTheory.BSD.C09.Vol.SectionOps
public import OAI.NumberTheory.BSD.C09.Vol.Model
public import OAI.NumberTheory.BSD.C09.Rigid.API
public import OAI.NumberTheory.BSD.C09.Width.Cap
public import OAI.NumberTheory.BSD.Cat.Grid.RectStage
import OAI.NumberTheory.BSD.C09.Vol.ProfileMass
import OAI.NumberTheory.BSD.C09.Width.TripleLimit
import OAI.NumberTheory.BSD.C09.Rect
import OAI.NumberTheory.BSD.C09.Vol.Pair

noncomputable section

namespace OAI.NumberTheory.BSD.C09.Width
open Sum

variable {ι κ : Type}

/-! ## Index bookkeeping -/

public abbrev Rest (i : ι) := {j // j ≠ i}

def out (i : ι) : Rest i ⊕ Unit ≃ ι :=
  Equiv.ofBijective (Sum.elim Subtype.val (fun _ => i)) ⟨by
    rintro (j | _) (k | _) h
    · exact congrArg inl (Subtype.ext h)
    · exact (j.property h).elim
    · exact (k.property h.symm).elim
    · rfl, by
    intro j
    by_cases h : j = i
    · exact ⟨inr (), h.symm⟩
    · exact ⟨inl ⟨j, h⟩, rfl⟩⟩

/-- Pull i from probed graph too. -/
def out' (i : ι) : (Rest i ⊕ Unit) ⊕ Unit ≃ ι ⊕ Unit :=
  (Equiv.sumAssoc _ _ _).trans <|
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans <|
      (Equiv.sumAssoc _ _ _).symm.trans <|
        Equiv.sumCongr (out i) (Equiv.refl _)

public theorem mass_rest {α : Type} [AddCommMonoid α] [StarAddMonoid α] [EdgeMass α]
    [Fintype ι] [DecidableEq ι]
    (B : Edges ι α) (i : ι) (j : Rest i) :
    B.mass j = (B.sub Subtype.val).mass j + EdgeMass.val (B i j) := by
  rw [Edges.mass, ← (out i).sum_comp, Fintype.sum_sum_type]
  simp only [Fintype.sum_unique]
  rfl

lemma out'_sub {α : Type} [AddCommMonoid α] [StarAddMonoid α]
    (B : Edges ι α) (p : ι → α) (i : ι) :
    (B.aug p).sub (out' i ∘ inl) = (B.sub Subtype.val).aug (p ∘ Subtype.val) :=
  Edges.ext (by rintro (_ | _) (_ | _) <;> rfl)

lemma out'_star {α : Type} [AddCommMonoid α] [StarAddMonoid α]
    (B : Edges ι α) (p : ι → α) (i : ι) :
    (fun j => (B.aug p) (out' i (inr ())) (out' i (inl j))) =
      Sum.elim ((B i) ∘ Subtype.val) (fun _ => p i) := by
  funext j; cases j <;> rfl

/-! ## Actual widths -/

variable {A : AC} [A.Tensor] {G : PhaseGroup} {T : Kernel A G}

/-- Ordinary volume at actual widths. -/
@[expose] public def vol (T : Kernel A G) [Fintype ι] (B : PGraph G ι) (w : ι → ℝ) :=
  T.volume B (B.eff w)

/-- Before turning on the new condition, or after; holds actual widths
fixed. Edge profiles from the base to the probe are p. -/
@[expose] public def probe (T : Kernel A G) [Fintype ι] (B : PGraph G ι) (w : ι → ℝ)
    (p : ι → Profile G) (W : ℝ) :=
  vol T (B.aug p) (Sum.elim w (fun _ => W))

/-- Short name for the rectangle operation of two bundles. -/
public abbrev grid (X Y : A.Bundle) :
    Rect X.Cut Y.Cut (X ⊗ᵦ Y).Cut :=
  X.fiber.rect Y.fiber

/-- Slope hypotheses needed on neutral bundles. -/
@[expose] public def Caps (A : AC) [A.Tensor] : Prop :=
  ∀ {X Y : A.Bundle}, X.Neutral → Y.Neutral →
    Cap X.D Y.D (X ⊗ᵦ Y).D (grid X Y)

section index

variable [Fintype ι] [Fintype κ]

theorem vol_reindex [ArenaAPI] (B : PGraph G ι) (w : ι → ℝ) (e : κ ≃ ι) :
    vol T (B.sub e) (w ∘ e) = vol T B w := by
  rw [vol, Edges.eff_sub_equiv, T.volume_reindex, vol]

theorem aug_width (P : PGraph G κ) (p : κ → Profile G) (w : κ → ℝ)
    (d : κ → ℝ) (x : ℝ) :
    (P.aug (fun i => star (p i))).eff (Sum.elim (w - d) (fun _ => x)) =
      Sum.elim (fun i => P.eff w i - (p i).mass - d i)
        (fun _ => x - ∑ i, (p i).comass) := by
  funext i
  cases i <;> simp [Edges.eff_apply]
  ring

theorem aug_reindex [ArenaAPI] (B : PGraph G ι) (w : ι → ℝ) (e : κ ⊕ Unit ≃ ι)
    (w' d : κ → ℝ) (hw : ∀ i, w (e (inl i)) = w' i - d i) :
    let P := B.sub (e ∘ inl)
    let p := fun i => B (e (inr ())) (e (inl i))
    T.volume (P.aug (fun i => star (p i))) (Sum.elim
      (fun i => P.eff w' i - (p i).mass - d i)
      (fun _ => w (e (inr ())) - ∑ i, (p i).comass)) = vol T B w := by
  dsimp only
  rw [← aug_width]
  have he : w ∘ e = Sum.elim (w' - d) (fun _ => w (e (inr ()))) :=
    funext (by rintro (i | _); exact hw i; rfl)
  have hg := Edges.aug_self (B.sub e)
  simp only [Edges.sub_sub, Edges.sub_apply] at hg
  simp only [B.rev, hg, ← he]
  exact vol_reindex B w e

variable [ArenaAPI] [A.Ambient] [T.Sound]

/-- Integrate at the vertex corresponding to the last index, in any
chosen labelling of the others. -/
theorem call_at [VolumeAPI] (a : Arena T κ)
    (e : κ ⊕ Unit ≃ ι) {B : PGraph G ι} (h : B.Regular T.cost)
    (w : ι → ℝ) (hw : ∀ i, w (e (inl i)) = a.w i) :
    a.X.D.callOn (a.opp (B.sub (e ∘ inl)) (fun i => B (e (inr ())) (e (inl i))))
      (-w (e (inr ()))) = vol T B w := by
  rw [a.call_opp _ (fun _ => h _ _)]
  simpa using aug_reindex (T := T) B w e a.w 0 (by simpa)

/-- Ditto with clear-copy slots implementing widths. -/
theorem call_silk_at [SilkAPI] (a : Arena T κ) (s : Silks T)
    (e : κ ⊕ Unit ≃ ι) {B : PGraph G ι} (h : B.Regular T.cost)
    {c : κ → Profile G} (hc : ∀ i, T.cost.Regular (c i))
    (w : ι → ℝ) (hw : ∀ i, w (e (inl i)) = a.w i - (c i).mass) :
    a.X.D.callOn
      (a.oppSilk s (B.sub (e ∘ inl)) (fun i => B (e (inr ())) (e (inl i))) c)
      (-w (e (inr ()))) = vol T B w := by
  rw [a.call_oppSilk s (h.sub _) (fun _ => h _ _) hc]
  exact aug_reindex B w e a.w _ hw

end index

/-! ## The arm and fork at i

The arm is the opposite cut without the probe. Adding a probe, we
enlarge the arm to a fork. (Enlarge referring to ambient; also impose
new conditions.)
-/

variable [Fintype ι] {i : ι}

@[expose] public section

/-- Opposite cut for vertex i in base graph B. -/
def arm (a : Arena T (Rest i)) (B : PGraph G ι) : a.X.Cut :=
  a.opp (B.sub Subtype.val) ((B i) ∘ Subtype.val)

/-- Diagonal to the probe. -/
def edge (a : Arena T (Rest i)) (W : ℝ) (j : Rest i) (p : Profile G) :
    (a.X ⊗ᵦ T.tape W).Cut :=
  (a.snoc W).diag (inl j) (inr ()) p

/-- Opposite cut for vertex i in probed graph. -/
def fork (a : Arena T (Rest i)) (B : PGraph G ι)
    (p : ι → Profile G) (W : ℝ) : (a.X ⊗ᵦ T.tape W).Cut :=
  (arm a B ⊗ₛ T.K W (p i)) ⊓ ⨅ j : Rest i, edge a W j (p j)

end

section

variable [A.Ambient] [T.Sound]

public theorem arm_good [SectionAPI] (a : Arena T (Rest i)) {B : PGraph G ι}
    (h : B.Regular T.cost) : a.X.Good (arm a B) :=
  a.good_opp _ (fun _ => h _ _)

variable [ArenaAPI] [VolumeAPI] [DecidableEq ι]

theorem arm_call (a : Arena T (Rest i)) {B : PGraph G ι}
    (h : B.Regular T.cost) (w : ι → ℝ) (hw : a.w = w ∘ Subtype.val) :
    a.X.D.callOn (arm a B) (-w i) = vol T B w := by
  exact call_at a (out i) h w (by rw [hw]; exact fun _ => rfl)

public theorem arm_call_shift (a : Arena T (Rest i)) {B : PGraph G ι}
    (h : B.Regular T.cost) (w : ι → ℝ) (hw : a.w = w ∘ Subtype.val) (d : ℝ) :
    a.X.D.callOn (arm a B) (-w i - d) = vol T B (w + Pi.single i d) := by
  rw [← arm_call a h, Pi.add_apply, Pi.single_eq_same, neg_add', sub_eq_add_neg]
  rw [hw]
  exact funext fun j => by simp [j.property]

public theorem fork_call [SectionAPI] (a : Arena T (Rest i))
    {B : PGraph G ι} (h : B.Regular T.cost)
    (w : ι → ℝ) (hw : a.w = w ∘ Subtype.val)
    {p : ι → Profile G} (hp : ∀ j, T.cost.Regular (p j)) (W : ℝ) :
    (a.X ⊗ᵦ T.tape W).D.callOn (fork a B p W) (-w i) = probe T B w p W := by
  have he := call_at (a.snoc W) (out' i) (h.aug T.cost_good hp)
    (Sum.elim w (fun _ => W)) (by rw [Arena.snoc_w, hw]; rintro (_ | _) <;> rfl)
  have expand :
      (a.snoc W).opp ((B.sub Subtype.val).aug (p ∘ Subtype.val))
          (Sum.elim ((B i) ∘ Subtype.val) (fun _ => p i)) = fork a B p W := by
    unfold Arena.snoc
    rw [Edges.aug, Arena.opp_block]
    simp only [Arena.opp, Arena.sec_zero, top_inf_eq, Arena.single_slots, iInf_unique]
    rfl
  rw [out'_sub, out'_star, expand] at he
  exact he

end

/-! ## Layer projection -/

/-- Move on the probe profiles p → q, changing the one at i,
with associated increments P on base edges out of i. -/
public structure Move (i : ι) (p q : ι → Profile G)
    (P : PGraph G ι) : Prop where
  le : p i ≤ q i
  off : ∀ j ≠ i, p j = q j
  zero : ∀ j ≠ i, ∀ k ≠ i, P j k = 0
  rect : ∀ j ≠ i, (p j).Rect (P i j) (q i - p i)

section

variable [A.Ambient] [T.Sound] [SectionAPI]

/-- One-edge increment containment; use also with one increment
starting from zero, for matching. -/
public theorem edge_inc (a : Arena T (Rest i)) (W : ℝ) (j : Rest i)
    {p x y : Profile G} (r : p.Rect x y) (u v : Profile G) :
    edge a W j p ⊓ (a.K j u ⊗ₛ T.K W v) ≤
      (a.K j (u + x)).cross (T.K W (v + y)) := by
  rw [ShaFiniteness.Stage.Obj.Cut.tens_eq_inf]
  exact (a.snoc W).diag_inc (show inl j ≠ inr () from nofun) r u v

variable {p q : ι → Profile G} {P : PGraph G ι}

omit [A.Ambient] [SectionAPI] in
/--
After the move, the fork is cut further by the new right slot.
-/
public theorem Move.new (m : Move i p q P)
    (a : Arena T (Rest i)) (B : PGraph G ι) (W : ℝ) :
    fork a B q W = fork a B p W ⊓ ((⊤ : a.X.Cut) ⊗ₛ T.K W (q i)) := by
  let R := a.X.fiber.rect (T.tape W).fiber
  unfold fork
  simp only [← fun j : Rest i => m.off _ j.property]
  rw [inf_right_comm (_ ⊗ₛ T.K W (p i)), inf_comm (_ ⊗ₛ T.K W (p i))]
  have h := R.right_inf_box (T.K W (q i)) (arm a B) (T.K W (p i))
  rw [inf_eq_left.mpr (T.K_anti W m.le)] at h
  exact congrArg (· ⊓ _) h.symm

/--
Modulo the new right slot, the old fork already lands in the new arm
(and it already satisfies the old right slot).
-/
public theorem Move.old (m : Move i p q P)
    (a : Arena T (Rest i)) (B : PGraph G ι) (W : ℝ) :
    fork a B p W ≤
      (grid a.X (T.tape W)).cross (arm a (B + P)) (T.K W (q i)) := by
  let R := grid a.X (T.tape W)
  have hb : fork a B p W ≤ R.box (arm a B) (T.K W (p i)) := inf_le_left
  change _ ≤ R.cross _ _
  rw [arm, Arena.opp, Arena.slots, R.cross_inf_left, R.cross_iInf_left]
  refine le_inf ?_ (le_iInf fun j => ?_)
  · -- The unchanged base
    have eqn : ((B + P).sub (Subtype.val : Rest i → ι)) = B.sub Subtype.val :=
      Edges.ext fun j k => by simp [m.zero _ j.property _ k.property]
    rw [eqn]
    have le : arm a B ≤ a.sec (B.sub Subtype.val) := inf_le_left
    exact ((hb.trans (R.box_le_left ..)).trans (R.left_mono le)).trans le_sup_left
  · -- Each new slot via increment
    have inc := edge_inc a W j (m.rect j j.property) (B i j) (p i)
    rw [add_tsub_cancel_of_le m.le] at inc
    apply le_trans _ inc
    apply le_inf (inf_le_right.trans (iInf_le _ j))
    have le : arm a B ≤ a.K j (B i j) :=
      inf_le_right.trans (a.slots_le _ j)
    exact hb.trans (R.box_mono le le_rfl)

end

/-! ## The two probe edges in width comparison -/

section compare

variable [DecidableEq ι] {x y : ι}

/-- The two profiles p,F respectively on edges x→probe, y→probe. -/
@[expose] public def pair (x y : ι) (p F : Profile G) (j : ι) : Profile G :=
  if j = x then p else if j = y then F else 0

omit [Fintype ι] in
public theorem pair_y (h : x ≠ y) (p F : Profile G) : pair x y p F y = F := by
  simp [pair, h.symm]

omit [Fintype ι] in
public theorem pair_regular {C : Cost G} (g : C.Good) {p F : Profile G}
    (hp : C.Regular p) (hf : C.Regular F) (x y j : ι) :
    C.Regular (pair x y p F j) := by
  unfold pair
  split
  · exact hp
  split
  · exact hf
  · exact g.regular_zero

omit [Fintype ι] in
public theorem move_pair (h : x ≠ y) {p F r : Profile G}
    (rect : p.Rect (star r) F) :
    Move y (pair x y p 0) (pair x y p F) (Edges.single x y r) where
  le := by rw [pair_y h]; exact bot_le
  off j hj := by simp [pair, hj]
  zero j hj k hk := by rw [Edges.single_other _ (fun z => hk z.2) (fun z => hj z.2)]
  rect j hj := by
    rw [pair_y h, pair_y h, tsub_zero]
    by_cases hx : j = x
    · simpa [hx, pair, h]
    · rw [Edges.single_other _ (fun z => hj z.2) (fun z => hx z.1)]
      simp [Profile.Rect]

omit [DecidableEq ι] in
public theorem edge_clear [SectionAPI] [A.Ambient] [T.Sound] (a : Arena T (Rest i)) (W : ℝ)
    (j : Rest i) (p : Profile G) :
    (a.X ⊗ᵦ T.tape W).Clear (edge a W j p) :=
  ((a.snoc W).clear_diag (show inl j ≠ inr () from nofun) p)

variable [ArenaAPI] [T.Sound]

omit [DecidableEq ι] in
public theorem edge_zero (a : Arena T (Rest i)) (W : ℝ) (j : Rest i) :
    edge a W j 0 = ⊤ := (a.snoc W).diag_zero ..

public theorem fork_pair (a : Arena T (Rest x)) (B : PGraph G ι)
    (h : x ≠ y) (p F : Profile G) (W : ℝ) :
    fork a B (pair x y p F) W =
      (arm a B ⊗ₛ T.K W p) ⊓ edge a W ⟨y, h.symm⟩ F := by
  have ei : (⨅ j : Rest x, edge a W j (pair x y p F j)) = edge a W ⟨y, h.symm⟩ F := by
    apply le_antisymm
    · exact iInf_le_of_le ⟨y, h.symm⟩ (by simp [pair_y h])
    · refine le_iInf ?_
      rintro ⟨j, hx⟩
      by_cases hy : j = y
      · subst j
        simp [pair_y h]
      · simp [pair, hx, hy, edge_zero]
  rw [fork, ei]
  simp [pair]

end compare
end OAI.NumberTheory.BSD.C09.Width

namespace OAI.NumberTheory.BSD.C09.Width
open Sum

variable {A : AC} [A.Tensor] {G : PhaseGroup} {T : Kernel A G} {N : Numerics}

public theorem model_vol (m : Model T N) {ι : Type} [Fintype ι]
    (B : WGraph ι) (w : ι → ℝ) :
    N.vol B (B.eff w) = vol T (B.profile G) w := by
  rw [m.vol, vol, B.eff_profile m.standard]

/-! ## Three vertices -/

namespace Triple

/-- Move y last (x,z,y). -/
def cycle : Three ≃ Three :=
  ((Equiv.sumComm _ _).symm).trans (Equiv.sumAssoc _ _ _).symm

def stage (T : Kernel A G) (t w : ℝ) : Arena T Two :=
  (Arena.single T t).snoc w

/-- Opposite cut in the `(x,z)` arena. -/
def face (T : Kernel A G) (t w : ℝ) (B : PGraph G Three) :
    (T.tape t ⊗ᵦ T.tape w).Cut :=
  (stage T t w).opp (B.sub (cycle ∘ inl)) (fun k => B y (cycle (inl k)))

lemma box (T : Kernel A G) (t w : ℝ) (B : PGraph G Three) :
    face T t w B ≤
      (grid (T.tape t) (T.tape w)).box (T.K t (B y x)) (T.K w (B y z)) := by
  unfold face
  rw [Rect.box_eq_inf]
  exact ((stage T t w).opp_le_slots ..).trans (le_inf
    ((stage T t w).slots_le _ i) ((stage T t w).slots_le _ j))

variable [SilkAPI] [A.Ambient] [T.Sound]

lemma capture (s : Silks T) (t w : ℝ)
    {B : PGraph G Three} (h : B.Regular T.cost)
    {p q : Profile G} (hr : (B x z).Rect p q) :
    face T t w B ≤ (grid (T.tape t) (T.tape w)).cross (s.K' t p) (s.K' w q) := by
  let a := stage T t w
  have hface : face T t w B ≤ a.diag i j (B x z) :=
    (a.opp_le_sec ..).trans (a.sec_le _ i j)
  rw [a.diag_eq_silk s (by decide) (h x z)] at hface
  exact le_iInf_iff.mp (le_iInf_iff.mp (le_iInf_iff.mp hface p) q) hr

variable [ArenaAPI] [SectionAPI]

lemma face_call_inf (s : Silks T) (b t w : ℝ)
    {B : PGraph G Three} (h : B.Regular T.cost)
    {p : Profile G} (hp : T.cost.Regular p) :
    (T.tape t ⊗ᵦ T.tape w).D.callOn
        (face T t w B ⊓ (grid (T.tape t) (T.tape w)).left (s.K' t p)) (-b) =
      vol T B (three b (t - p.mass) w) := by
  let a := stage T t w
  let c : Two → Profile G := Sum.elim (fun _ => p) (fun _ => 0)
  have hc : ∀ k, T.cost.Regular (c k) := by
    rintro (_ | _)
    · exact hp
    · exact T.cost_good.regular_zero
  have hw : ∀ k, three b (t - p.mass) w (cycle (inl k)) = a.w k - (c k).mass := by
    rintro (_ | _)
    · rfl
    change w = w - (0 : Profile G).mass
    simp
  have silk : a.slots' s c = a.K' s i p := by
    rw [Arena.slots', iInf_sum, iInf_unique, iInf_unique]
    change a.K' s i p ⊓ a.cyl j (s.K' _ 0) = _
    rw [s.K'_zero, a.cyl_top, inf_top_eq]
  have ha := call_silk_at a s cycle h hc _ hw
  rw [Arena.oppSilk, silk] at ha
  exact ha

lemma face_call (s : Silks T) (b t w : ℝ)
    {B : PGraph G Three} (h : B.Regular T.cost) :
    (T.tape t ⊗ᵦ T.tape w).D.callOn (face T t w B) (-b) = vol T B (three b t w) := by
  simpa [s.K'_zero] using face_call_inf s b t w h T.cost_good.regular_zero

omit [SectionAPI] [A.Ambient] [SilkAPI] in
lemma single_sec (a : Arena T Unit) (P : PGraph G Unit) : a.sec P = ⊤ := by
  have : P = 0 := Edges.ext (by rintro _ _; simp)
  rw [this, a.sec_zero]

omit [SectionAPI] in
lemma tape_call_inf (s : Silks T) (b t : ℝ)
    {B : PGraph G Two} (h : B.Regular T.cost)
    {p : Profile G} (hp : T.cost.Regular p) :
    (T.tape t).D.callOn (T.K t (B i j) ⊓ s.K' t p) (-b) =
      vol T B (two b (t - p.mass)) := by
  have hc := call_silk_at (Arena.single T t) s (Equiv.sumComm Unit Unit) h
    (c := fun _ => p) (fun _ => hp) (two b (t - p.mass)) (fun _ => rfl)
  rw [Arena.oppSilk, Arena.opp, single_sec, top_inf_eq,
      Arena.slots, Arena.slots', iInf_unique, iInf_unique] at hc
  exact hc

lemma tape_call (s : Silks T) (b t : ℝ)
    {B : PGraph G Two} (h : B.Regular T.cost) :
    (T.tape t).D.callOn (T.K t (B i j)) (-b) = vol T B (two b t) := by
  simpa [s.K'_zero] using tape_call_inf s b t h T.cost_good.regular_zero

lemma step (caps : Caps A) (s : Silks T)
    {B : PGraph G Three} (h : B.Regular T.cost)
    {b : ℝ} (hb : 0 < b) (t w : ℝ)
    {p q : Profile G} (hp : T.cost.Regular p) (hq : T.cost.Regular q)
    (hr : (B x z).Rect p q) :
    b * (vol T B (three b t w) - vol T B (three b (t - p.mass) w)) ≤
      (vol T (B.sub left) (two b t) - vol T (B.sub left) (two b (t - p.mass))) *
        vol T (B.sub right) (two b (w - q.mass)) := by
  rw [← face_call s b t w h, ← face_call_inf s b t w h hp,
      ← tape_call s b t (h.sub left),
      ← tape_call_inf s b t (h.sub left) hp,
      ← tape_call_inf s b w (h.sub right) hq]
  obtain ⟨rp, dp⟩ := (T.tape t).deg_eq_zero.mp (s.clear t p).2
  obtain ⟨rq, dq⟩ := (T.tape w).deg_eq_zero.mp (s.clear w q).2
  exact (caps (T.neutral t) (T.neutral w)).triple_step (box ..) (capture s t w h hr)
    (T.good_K t (h y x)) (T.good_K w (h y z)) rp dp rq dq hb.le

public theorem triSlot (caps : Caps A) (m : Model T N) (s : Silks T)
    [N.Basic] [N.CenterLimit] : N.TriSlot := by
  apply Ordinary.triSlot
  refine ordinary_of_step T.cost_good (fun B => (B x z).profile G)
      (fun B => (m.regular _).lsc)
      (fun B => WaveSum.mass_profile _ m.standard) ?_
  intro B b t w hb p q hp hq hr
  simp only [v3, v2, model_vol m, Edges.profile_sub]
  exact step caps s (m.regular_graph B) hb t w hp hq hr

end Triple
end OAI.NumberTheory.BSD.C09.Width
