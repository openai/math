module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Request
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Ops

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Set Metric
variable {d : ℕ}

namespace Sync

variable {P : Type*} {R : ℝ}

structure Tags (tag : P → PC d) (R : ℝ) : Prop where
  dyadic : ∀ p, DyadPoint (tag p)
  snd : ∀ p, (tag p).2 = 0
  disjoint : Pairwise (fun p q =>
    Disjoint ((· + tag p) '' closedBall 0 R) ((· + tag q) '' closedBall 0 R))

theorem Tags.sep {tag : P → PC d} (h : Tags tag R)
    {p q : P} {A B : Set (PC d)}
    (ha : A ⊆ closedBall 0 R) (hb : B ⊆ closedBall 0 R)
    (hab : p = q → Disjoint A B) :
    Disjoint ((· + tag p) '' A) ((· + tag q) '' B) := by
  by_cases e : p = q
  · subst q
    exact disjoint_image_of_injective (add_left_injective _) (hab rfl)
  · exact (h.disjoint e).mono (image_mono ha) (image_mono hb)

theorem exists_tags (hd : 1 ≤ d) (P : Type*) [Finite P] (R : ℝ) :
    ∃ tag : P → PC d, Tags tag R := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin P
  obtain ⟨M, hM⟩ := exists_nat_gt (R + R)
  let tag : P → PC d := fun p => (fun _ => ((e p).val : ℝ) * M, 0)
  refine ⟨tag, fun p => ⟨fun _ => (IsDyad.natCast _).mul (IsDyad.natCast _),
    fun _ => IsDyad.zero⟩, fun _ => rfl, ?_⟩
  let i : Fin d := ⟨0, hd⟩
  have hle (x : PC d) (hx : x ∈ closedBall 0 R) : -R ≤ x.1 i ∧ x.1 i ≤ R :=
    abs_le.mp (((norm_le_pi_norm x.1 i).trans (norm_fst_le x)).trans (mem_closedBall_zero_iff.mp hx))
  have sep (p q : P) (h : e p < e q) :
      Disjoint ((· + tag p) '' closedBall 0 R) ((· + tag q) '' closedBall 0 R) := by
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have eq : y.1 i + ((e q).val : ℝ) * M = x.1 i + ((e p).val : ℝ) * M :=
      congrArg (fun z : PC d => z.1 i) hyx

    have h' : ((e p).val : ℝ) + 1 ≤ (e q).val := by exact_mod_cast (Fin.val_fin_lt.mp h)
    linarith only [eq, hM, (hle x hx).2, (hle y hy).1,
      mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (α := ℝ) M)]
  intro p q hpq
  rcases lt_or_gt_of_ne (e.injective.ne hpq) with h | h
  · exact sep _ _ h
  · exact (sep _ _ h).symm

end Sync

namespace SyncBranch

def shift (a b : PC d) (v : SyncBranch d) : SyncBranch d where
  dom := (· + a) '' v.dom
  word := Word.translate (-a) ++ v.word ++ Word.translate b

variable {a b : PC d} {v : SyncBranch d}

theorem Valid.shift (hv : v.Valid) (ha : DyadPoint a) (hb : DyadPoint b) :
    (v.shift a b).Valid where
  compact := hv.compact.image (continuous_id.add continuous_const)
  convex := by
    rw [SyncBranch.shift]
    change Convex ℝ ((· + a) '' v.dom)
    simp_rw [add_comm _ a]
    exact hv.convex.translate a
  nonempty := hv.nonempty.image _
  dyadic := ((Word.dyadic_translate ha.neg).append hv.dyadic).append (Word.dyadic_translate hb)

variable (v a b)

@[simp] theorem dom_shift : (v.shift a b).dom = (· + a) '' v.dom := rfl

theorem act_shift (z : PC d) : (v.shift a b).word.act (z + a) = v.word.act z + b := by
  simp [shift]

@[simp] theorem image_shift : (v.shift a b).image = (· + b) '' v.image := by
  rw [image, dom_shift, image, Set.image_image, Set.image_image]
  simp_rw [act_shift]

theorem K_shift (ha : a.2 = 0) (hb : b.2 = 0) (z : PC d) :
    (v.shift a b).word.K (z + a) = v.word.K z := by
  simp [shift, ha, hb]

end SyncBranch

theorem SyncReq.family_range {ι : Type*} [Finite ι] (f : ι → SyncBranch d)
    (hv : ∀ i, (f i).Valid)
    (hd : Pairwise fun i j => Disjoint (f i).dom (f j).dom)
    (hi : Pairwise fun i j => Disjoint (f i).image (f j).image) :
    SyncReq.Family (range f) where
  finite := finite_range f
  valid := by rintro _ ⟨i, rfl⟩; exact hv i
  dom := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact hd (ne_of_apply_ne _ hij)
  image := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact hi (ne_of_apply_ne _ hij)

namespace Sync

/-- Request on many phases `P`, with through versions indexed by `T`
and legs indexed by `L false` (sending) and `L true` (receiving). -/
structure Phases (d : ℕ) (P T : Type) (L : Bool → Type) where
  src : T → P
  tgt : T → P
  port : ∀ b, L b → P
  step : T → SyncBranch d
  leg : ∀ b, L b → SyncBranch d
  radius : ℝ

namespace Phases

variable {P T : Type} {L : Bool → Type} (q : Phases d P T L)

def thru (tag : P → PC d) (i : T) : SyncBranch d :=
  (q.step i).shift (tag (q.src i)) (tag (q.tgt i))

def transfer (tag : P → PC d) (b : Bool) (i : L b) : SyncBranch d :=
  (q.leg b i).shift 0 (tag (q.port b i))

def encode (tag : P → PC d) : SyncReq d where
  thru := range (q.thru tag)
  send := range (q.transfer tag false)
  recv := range (q.transfer tag true)
  radius := q.radius

/-- Hypotheses. Choose a working disk in each phase (common radius `R`)
large enough to enclose the finite prescriptions, reservations and
any extra required regions. -/
structure Valid (R : ℝ) : Prop where
  pos : 0 < q.radius
  step : ∀ i, (q.step i).Valid
  leg : ∀ b i, (q.leg b i).Valid
  source : ∀ i, (q.step i).dom ⊆ closedBall 0 R
  target : ∀ i, (q.step i).image ⊆ closedBall 0 R
  endpoint : ∀ b i, (q.leg b i).image ⊆ closedBall 0 R
  band : ∀ b i, (q.leg b i).dom ⊆ {z | ‖z‖ < q.radius ∧ z.1 ≠ 0}
  src : Pairwise (fun i j => q.src i = q.src j → Disjoint (q.step i).dom (q.step j).dom)
  tgt : Pairwise (fun i j => q.tgt i = q.tgt j → Disjoint (q.step i).image (q.step j).image)
  outgoing : ∀ i j, q.port false i = q.src j → Disjoint (q.leg false i).image (q.step j).dom
  incoming : ∀ i j, q.port true i = q.tgt j → Disjoint (q.leg true i).image (q.step j).image
  leg_dom : ∀ b, Pairwise (fun i j => Disjoint (q.leg b i).dom (q.leg b j).dom)
  leg_image : ∀ b, Pairwise (fun i j => q.port b i = q.port b j →
    Disjoint (q.leg b i).image (q.leg b j).image)

variable {q} {tag : P → PC d}

theorem transfer_dom (b : Bool) (i : L b) :
    (q.transfer tag b i).dom = (q.leg b i).dom := by
  simp [transfer]

theorem Valid.encode [Finite T] [∀ b, Finite (L b)] {R : ℝ}
    (h : q.Valid R) (ht : Tags tag R) : (q.encode tag).Valid := by
  have hf (b) : SyncReq.Family (range (q.transfer tag b)) := by
    apply SyncReq.family_range
    · exact fun i => (h.leg b i).shift .zero (ht.dyadic _)
    · simp_rw [transfer_dom]
      exact h.leg_dom b
    · intro i j hij
      simp only [transfer, SyncBranch.image_shift]
      exact ht.sep (h.endpoint b i) (h.endpoint b j) (h.leg_image b hij)
  refine ⟨h.pos, ?_, hf false, hf true, ?_, ?_, ?_, ?_⟩
  · apply SyncReq.family_range (q.thru tag)
    · exact fun i => (h.step i).shift (ht.dyadic _) (ht.dyadic _)
    · exact fun i j hij => ht.sep (h.source i) (h.source j) (h.src hij)
    · intro i j hij
      simp only [thru, SyncBranch.image_shift]
      exact ht.sep (h.target i) (h.target j) (h.tgt hij)
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    simp only [transfer, SyncBranch.image_shift]
    exact ht.sep (h.endpoint false i) (h.source j) (h.outgoing i j)
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    simp only [thru, transfer, SyncBranch.image_shift]
    exact ht.sep (h.endpoint true i) (h.target j) (h.incoming i j)
  · rintro _ ⟨i, rfl⟩
    rw [transfer_dom]
    exact h.band ..
  · rintro _ ⟨i, rfl⟩
    rw [transfer_dom]
    exact h.band ..

end Phases
end Sync
end OAI.MathematicalPhysics.NewtonianGravity.Two
