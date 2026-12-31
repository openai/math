module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Relay
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom.CutFar
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loupe

/-!
# Thickening a cut to erase a degree

Suppose we want to show a natural operator zero in one twist.
Transfer to a thicker slot (replace a cut by the cut plus a monic
increment). It suffices to show that there, the increment kills the operator
output. If one can divide that increment by the degree step, it suffices to
know the operator zero in a neighboring twist.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace Fabric

variable {R : Type} [Ring R]
variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D} {a b d : D} {K : Set D}
variable {L : Set D} {g : D}

namespace Op

theorem diag_restrict_map (θ : F.Op F K 0) (h : F.Covers K L) (x : F.slot K d) :
    ((θ.restrict h).diag d).f ((h.map d).f x) =
    (h.map d).f ((θ.diag d).f x) :=
  θ.restrict_map_apply h h ..

theorem restrict_diag_zero (θ : F.Op F K 0) (h : F.Covers K L) (z : θ.diag d = 0) :
    (θ.restrict h).diag d = 0 := by
  ext x
  obtain ⟨x,rfl⟩ := h.surj d x
  rw [diag_restrict_map,z]
  simp

theorem diag_shift (θ : F.Op F K 0) (h : a ≤ b) :
    (F.up K h).comp (θ.diag a) = (θ.diag b).comp (F.up K h) :=
  (θ.post _ h).trans (θ.pre h _).symm

/-- A neighboring test suffices to show that the increment kills.
The relay expresses `shift-by-g/shift-by-b`. -/
theorem Relay.kill_diag {r : F.Op F K (g-b)} (hr : r.Relay g) (hb : 0 ≤ b)
    (θ : F.Op F K 0)
    (z : θ.diag (d+b) = 0 ∨ θ.diag (d+(g-b)) = 0) :
    (F.up K (le_add_of_nonneg_right hr.nonneg)).comp (θ.diag d) = 0 := by
  rcases z with z | z
  · have h : d+b+(g-b) ≤ d+g := by rw [add_assoc,add_sub_cancel]
    rw [← hr.pre (le_add_of_nonneg_right hb) h le_rfl, DC.Hom.comp_assoc,
      θ.diag_shift, z, DC.Hom.zero_comp, DC.Hom.comp_zero]
  · rw [θ.diag_shift, ← hr.post le_rfl (add_le_add le_rfl (sub_le_self _ hb)) le_rfl,
      ← DC.Hom.comp_assoc, ← θ.diag_shift, z, DC.Hom.comp_zero, DC.Hom.zero_comp]

end Op

/-- From a thick cut to a thin cut: the kernel of the increment projects
to zero. -/
theorem Monic.thinning {M : Set D} (h : F.Covers K L)
    (k : K = insert (a+g) M) (l : L = insert a M)
    (ha : 0 ≤ a) (hg : F.Monic M g)
    {x : F.slot K d}
    (z : (F.up K (le_add_of_nonneg_right hg.nonneg)).f x = 0) :
    (h.map d).f x = 0 := by
  subst K L
  obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
  rw [F.up_rf, F.rf_zero, F.den_insert (add_nonneg ha hg.nonneg),
    show d+g-(a+g)=d-a by exact add_sub_add_right_eq_sub ..,
    DC.Sub.sup_space,Submodule.mem_sup] at z
  obtain ⟨y,hy,z,hz,eq⟩ := z
  rw [h.map_rf,F.rf_zero,F.den_insert ha,DC.Sub.sup_space]
  refine Submodule.mem_sup.mpr ⟨y,hy,z,?_,eq⟩
  have m := (F.monic_iff hg.nonneg _).mp hg (d+g)
  rw [add_sub_cancel_right] at m
  refine m ⟨?_,hz⟩
  rw [show z = x.val-y from (eq_sub_iff_add_eq').mpr eq]
  exact (F.w d).space.sub_mem x.2 (F.mono (sub_le_self _ ha) hy)

theorem Op.thin {M : Set D} (h : F.Covers K L)
    (k : K = insert (a+g) M) (l : L = insert a M)
    (ha : 0 ≤ a) (hg : F.Monic M g)
    (θ : F.Op F K 0)
    (z : (F.up K (le_add_of_nonneg_right hg.nonneg)).comp (θ.diag d) = 0) :
    (θ.restrict h).diag d = 0 := by
  ext x
  obtain ⟨x,rfl⟩ := h.surj d x
  rw [diag_restrict_map]
  exact Monic.thinning h k l ha hg (congrArg (fun v => v.f x) z)

end Fabric

/-!
# Test identities after marking a larger finite set

The pairs of marks are of the form `p c` and `p c'` at two fixed indices.
`Silent` means the operator on each such pair vanishes after adding
a chosen finite set of indices marked arbitrarily (by the same palette).
The marks must be of cofinal width.
-/

namespace Fabric

variable {R : Type} [Ring R]
variable {P S : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
variable {B : Type} [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
  {F : Fabric R (Twist P S)} {a : Roads S} {t : Bed P S B} {C : Type} {p : C → P}
local notation "D" => Twist P S

/-- Abstract coin/postage system, with ample width. -/
structure Stamps (t : Bed P S B) (p : C → P) : Prop where
  nonneg c : 0 ≤ p c
  top (b : B) : ∃ c, b ≤ t.pole (p c)
  add (c g) : ∃ c', p c' = p c + p g

/-- A family of operators at a pair of marks. -/
abbrev StampOp (F : Fabric R D) (p : C → P) (x y : ℕ) :=
  (c c' : C) → F.Op F {mark x (p c), mark y (p c')} 0

variable {x y : ℕ}

namespace StampOp

/-- Thick-to-thin compatibility. -/
def Melts (σ : F.StampOp p x y) : Prop :=
  ∀ ⦃a b c d⦄, p a ≤ p c → p b ≤ p d → ∀ h, (σ c d).restrict h = σ a b

def Quiet (σ : F.StampOp p x y) (d : D) : Prop :=
  ∀ a b, (σ a b).diag d = 0

def Silent (σ : F.StampOp p x y) (d : D) (T : Finset ℕ) : Prop :=
  ∀ (s : ℕ → C) (h : F.Covers {mark x (p (s x)), mark y (p (s y))} (marks T (p ∘ s))),
    (((σ (s x) (s y)).restrict h).diag d) = 0

variable {σ : F.StampOp p x y} {d : Twist P S} {T : Finset ℕ}

omit [Turn S] in
lemma Quiet.silent (z : σ.Quiet d) (T : Finset ℕ) : σ.Silent d T :=
  fun _ h => Op.restrict_diag_zero _ h (z ..)

omit [Turn S] in
lemma Silent.quiet (ne : x ≠ y) (z : σ.Silent d {x,y}) : σ.Quiet d := by
  intro a b
  specialize z (fun i => if i = y then b else a)
  rw [marks_insert,marks_singleton,Function.comp_apply,Function.comp_apply,
    ite_eq_right ne,ite_eq_left rfl] at z
  simpa using z (Covers.refl _ _)

open Function (update)

omit [Lattice P] [PartialOrder S] [Turn S] [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] in
lemma stamp_orig {i : ℕ} (hi : i ∉ T) (s : ℕ → C) (c : C) :
    marks (S:=S) T (p ∘ update s i c) = marks T (p ∘ s) := by
  ext
  constructor <;> rintro ⟨j,hj,rfl⟩ <;>
    exact ⟨j,hj,by simp [ne_of_mem_of_not_mem hj hi]⟩

end StampOp

/-- Strict detection on a legal route by restriction to a far mark. -/
lemma Loom.strict_far (h : F.Loom t a) (b : F.Bounds t a) (loupe : F.Loupe)
    {l : Route P S} (hl : l.Legal a) {i : ℕ} (hi : i ∉ l.pay)
    {d} (z : F.slot l.cuts d)
    (test : ∀ k : B, ∃ c, 0 ≤ c ∧ k ≤ t.pole c ∧ (F.cut _ (mark i c) d).f z = 0) :
    z = 0 := by
  choose c hc hcost hzero using test
  refine loupe.detect h.pos
    (fun k => F.to_res (Set.subset_insert (mark i (c k)) _)) ?_ z hzero
  intro e
  obtain ⟨k,hk⟩ := h.cut_far b hl hi e
  exact ⟨k,hk (hc k) (hcost k)⟩

namespace StampOp

variable {σ : F.StampOp p x y} {d : Twist P S} {T : Finset ℕ}

/-- Remove a test axis. -/
lemma Silent.drop (h : F.Loom t a) (b : F.Bounds t a) (loupe : F.Loupe)
    (post : Stamps t p) (hx : x ∈ T) (hy : y ∈ T)
    {i : ℕ} (z : σ.Silent d (insert i T)) : σ.Silent d T := by
  by_cases hi : i ∈ T
  · rwa [Finset.insert_eq_of_mem hi] at z
  intro s
  obtain ⟨l,hl,he,-,hk⟩ := exists_tags a T (p ∘ s) (fun _ _ => post.nonneg _)
  rw [←hk]
  intro cover
  ext v
  refine h.strict_far b loupe hl (by rwa [he]) _ (fun k => ?_)
  obtain ⟨c,hc⟩ := post.top k
  refine ⟨_,post.nonneg c,hc,?_⟩
  specialize z (Function.update s i c)
  rw [marks_insert, stamp_orig hi, ←hk] at z
  rw [Function.comp_apply, Function.update_self,
    Function.update_of_ne (ne_of_mem_of_not_mem hx hi),
    Function.update_of_ne (ne_of_mem_of_not_mem hy hi)] at z
  let deep := F.covers_subset (Set.subset_insert (mark i (p c)) l.cuts)
  change (deep.map d).f _ = 0
  rw [←Op.diag_restrict_map, Op.restrict_restrict, z]
  rfl

end StampOp

end Fabric

/-!
# Erase one degree step

Let the step use two indices (in applications this will be a seam).
Assume on a mark at one of these indices we can divide a mark
at the other by this step.
First mark both step indices (detection), then pay/thicken at the
other, to propagate vanishing of a compatible family of operators
across this step in either direction.
-/

namespace Fabric

variable {R : Type} [Ring R]

section Thicker

variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D} {a b d : D} {K : Set D}

theorem Covers.by_thicker {L : Set D}
    (h : ∀ a ∈ K, ∃ b ∈ L, 0 ≤ b ∧ b ≤ a) : F.Covers K L :=
  fun _ => F.den_le fun a ha _ => by
    obtain ⟨_,hb,nn,le⟩ := h a ha
    exact (F.mono (sub_le_sub_left le _)).trans (F.le_den hb nn _)

theorem Covers.thicker_pair {x y : D} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : a ≤ x) (hy : b ≤ y) : F.Covers {x,y} {a,b} := by
  apply by_thicker
  rintro _ (rfl|rfl)
  · exact ⟨_,Set.mem_insert ..,ha,hx⟩
  · exact ⟨_,by simp,hb,hy⟩

end Thicker

variable {P S : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
variable {B : Type} [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
  {F : Fabric R (Twist P S)} {a : Roads S} {t : Bed P S B} {C : Type} {p : C → P}
local notation "D" => Twist P S

namespace StampOp

variable {x y i j : ℕ} {T : Finset ℕ}
  {σ : F.StampOp p x y} {d E : Twist P S}
  (h : F.Loom t a) (post : Stamps t p) (m : σ.Melts)
  (ne : i ≠ j)
  (relay : ∀ c, ∃ g, F.Relay (mark j (p c)) E (mark i (p g)))
  (test : ∀ g, σ.Quiet (d+E) ∨ σ.Quiet (d+(mark i (p g)-E)))

include h post m ne relay test

omit [IsOrderedAddMonoid B] in
private theorem step_silent
    (hx : x ∈ T) (hy : y ∈ T) (hi : i ∈ T) (hj : j ∈ T) :
    σ.Silent d T := by
  intro s cover
  obtain ⟨g,hg⟩ := relay (s j)
  obtain ⟨c,hc⟩ := post.add (s i) g
  let s' := Function.update s i c
  have grow : p (s' i) = p (s i) + p g := by simpa [s'] using hc
  have larger (k) : p (s k) ≤ p (s' k) := by
    by_cases he : k = i
    · rw [he,grow]; exact le_add_of_nonneg_right (post.nonneg _)
    · simp [s',he]
  have nn (k) (a) : (0:D) ≤ mark k (p a) := mark_nonneg.mpr (post.nonneg _)
  have largerMark k := mark_le_mark (S:=S) (i:=k) |>.mpr (larger k)
  let thick := marks (S:=S) T (p ∘ s')
  have down : F.Covers thick (marks T (p ∘ s)) := by
    refine Covers.by_thicker ?_
    rintro _ ⟨k,hk,rfl⟩
    exact ⟨_,⟨k,hk,rfl⟩,nn _ _,largerMark k⟩
  have pair : F.Covers {mark x (p (s' x)), mark y (p (s' y))} thick := by
    refine F.covers_subset ?_
    rintro _ (rfl|rfl)
    · exact ⟨x,hx,rfl⟩
    · exact ⟨y,hy,rfl⟩
  let θ := (σ (s' x) (s' y)).restrict pair
  have ok : θ.restrict down = (σ (s x) (s y)).restrict cover := by
    rw [←m (larger x) (larger y)
      (Covers.thicker_pair (nn ..) (nn ..) (largerMark x) (largerMark y))]
    simp only [θ, Op.restrict_restrict]
  rw [←ok]
  obtain ⟨l,hl,hpay,-,cuts⟩ := exists_tags a (T.erase i) (p ∘ s) (fun _ _ => post.nonneg _)
  have mon := h.route_mark hl (i:=i) (by simp [hpay]) (post.nonneg g)
  have thin : marks T (p ∘ s) = insert (mark i (p (s i))) l.cuts := by
    simpa [cuts,Finset.insert_erase hi] using marks_insert (S:=S) i (T.erase i) (p ∘ s)
  have fat : thick = insert (mark i (p (s i)) + mark i (p g)) l.cuts := by
    rw [cuts, ← stamp_orig (show i ∉ T.erase i by simp) s c, ←map_add, ← grow]
    simpa only [thick,s', Function.comp_apply, Finset.insert_erase hi] using
      marks_insert (S:=S) i (T.erase i) (p ∘ s')
  refine θ.thin down fat thin (nn ..) mon ?_
  have sub : {mark j (p (s j))} ⊆ thick :=
    Set.singleton_subset_iff.mpr ⟨j,hj,by simp [s',Ne.symm ne]⟩
  refine ((hg.monic.relay_ok hg.guard).cut sub).kill_diag hg.monic.nonneg θ ?_
  exact (test g).imp (fun z => z.silent T s' pair) (fun z => z.silent T s' pair)

theorem mend (b : F.Bounds t a) (loupe : F.Loupe) (xy : x ≠ y) : σ.Quiet d := by
  apply Silent.quiet xy
  apply Silent.drop h b loupe post (by simp) (by simp) (i:=i)
  apply Silent.drop h b loupe post (by simp) (by simp) (i:=j)
  exact step_silent h post m ne relay test (by simp) (by simp) (by simp) (by simp)

end StampOp

end Fabric

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
