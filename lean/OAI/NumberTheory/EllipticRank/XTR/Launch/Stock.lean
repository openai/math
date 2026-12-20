module
public import OAI.NumberTheory.EllipticRank.XTR.Launch.Skew
public import OAI.NumberTheory.EllipticRank.XTR.Lookup.Activate

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096
open HX.Obj Tally

/-- Number of blocks. -/
@[scoped trop_unfold] abbrev repeats := QN 509700000

abbrev Block := HFin repeats
abbrev Dot := Block ×ᵢ Pairing

variable {G : Scale}

@[scoped trop_unfold] abbrev rich (G : Scale) := G.res locTier.v
/-- Precision for the pre-quantization bay. -/
@[scoped trop_unfold] abbrev pearl (G : Scale) := G.res (Q 509100000)
@[scoped trop_unfold] abbrev ruby (G : Scale) := G.res (Q 509300000)
@[scoped trop_unfold] abbrev spark := Q 509300002

theorem reps : 0 < repeats := by xtrop +cash
@[internal] def first : Block := ★[e:=reps](⟨0,e⟩)

@[internal] def dot (u : Pairing) : Dot := ipair first u

/-- Read from first block. -/
@[internal] def ink (r : Reads) : HFinset Dot :=
  ★[k:=first](r.map ⟨fun u => (k,u),fun _ _ e => congrArg Prod.snd e⟩)

@[internal] def full : Reads := oppSet ∅

@[simp] theorem ink_empty : ink ∅ = ∅ := by standardize; simp
@[simp] theorem mem_ink (u) (r : Reads) : dot u ∈ ink r ↔ u ∈ r := by
  standardize; simp
@[simp] theorem mem_full (u : Pairing) : u ∈ full := by standardize; simp
@[simp] theorem ink_singleton (u : Pairing) : ink {u} = {dot u} := by standardize; simp

@[scoped trop_trigger hnatCast] theorem ink_card (r) :
    (HFinset.card (ink r) : ℝˢ) = HFinset.card r := by standardize; simp
@[scoped trop_trigger hnatCast] theorem reads_bound (r : Reads) :
    (HFinset.card r : ℝˢ) ≤ 2 * N := by
  standardize; simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ r)

variable {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

/-- Launch under a located cube; menu keys aren't needed for construction. -/
structure Stock (T : NSA.Obj.{0}) [HFinite T] [Testable T] [Nonempty T] (pos : 0 < V.dim) where
  pool : HFinset Dot → (room T pos).Ray
  legal_pool : Legal pool
  perm (p : HPerm Dot) (S) :
    ∃ g, (pool (himage p S)).pull g ≈ᵣ[rich G] pool S
  none : pool ∅ = 0
  skew {a b c d} (h : Rect a b c d) :
    Thin (rich G) (pool a) (pool b) (pool c) (pool d)
  hot (u) : ¬ (pool {u}).energy ≺ₐ[price G] 1
  rise (s) : (pool s).energy.val ^ 2
    ≼ₐ[locPrice.v] ((HFinset.card s : ℝˢ) + 1)^3
  soot (s) {i : ℕ} (l : 100 ≤ i) (h : i ≤ 509999900)
      (k : (QS i).Mod (HFinset.card s)) :
    smoke (pool s) (Q (i+2)) ≺ₐ[G.res (Q i)] 1

attribute [legal] Stock.legal_pool

theorem ink_rect {a b c d : Reads} (h : Rect a b c d) :
    Rect (ink a) (ink b) (ink c) (ink d) := by
  unfold Rect at *
  standardize with h
  rintro ⟨k,x⟩
  specialize h x
  simp; tauto

namespace Stock

variable {T : NSA.Obj.{0}} [HFinite T] [Testable T] [Nonempty T]
    {pos : 0 < V.dim} (z : Stock T pos)

def X (r : Reads) := z.pool (ink r)
@[legal] theorem legal_X : Legal z.X := by unfold X; legal
@[simp] theorem empty : z.X ∅ = 0 := by rw [X,ink_empty,z.none]

theorem thin {a b c d} (h : Rect a b c d) :
    Thin (rich G) (z.X a) (z.X b) (z.X c) (z.X d) :=
  z.skew (ink_rect h)

theorem growth (r) : (z.X r).energy.val ^ 2
    ≼ₐ[locPrice.v] ((HFinset.card r : ℝˢ) + 1)^3 := by
  simpa only [ink_card,X] using z.rise (ink r)

theorem smoke_spark (r) : smoke (z.X r) spark ≺ₐ[ruby G] 1 :=
  z.soot _ (i:=509300000) (by decide) (by decide) (by trop)

variable [Deep G]

theorem mild (r) : (z.X r).Mild (nGoal G) := by
  xrtrop only [z.growth r]

end Stock

variable [Deep G] {R : NSA.Obj.{0}} [HFinite R] [Testable (Tape Dot R)]
    {pos : 0 < V.dim}

/-- Obtain stock from Fields output of `Produces`. `Keyed` kept separately
for recoding (`Rehearse`). -/
theorem farm {m : Menu Dot} {X : HFinset Dot → Tape Dot R → V.Flag}
    (l : Located ledgerD locPrice locTier LocStep V m X) :
    ∃ z : Stock (Tape Dot R) pos, Keyed (rich G) m z.pool := by
  have ll := l.legal_X
  let P s : (room (Tape Dot R) pos).Ray := ⟨X s,by legal⟩
  have k : Keyed (rich G) m P := by
    refine ⟨l.reads, ?_, ?_⟩
    · intro s g h ok
      rw [Ray.Near, Ray.d2_comm, Ray.d2, mean, room_mass]
      dsimp only [P,labEval]
      rtrop only [l.gate s g h ok]
    · intro s p
      rw [Ray.Near, Ray.d2_comm, Ray.d2, mean, room_mass]
      dsimp only [P,labEval]
      rtrop only [l.perm s p]
  refine ⟨⟨P, by unfold P; legal, fun p s => ⟨_,k.perm s p⟩, ?_,?_,?_,?_,?_⟩,k⟩
  · exact Ray.ext (funext l.zero)
  · intro a b c d h; constructor
    rw [gap_eq,stat,mean,room_mass]
    dsimp only [P,labEval]
    rtrop only [l.flat h]
  · intro u
    rw [← Ray.d2_zero, Ray.d2, mean, room_mass]
    dsimp only [P,labEval]
    rtrop only [l.signal u]
  · intro s
    rw [← Ray.d2_zero, Ray.d2, mean, room_mass]
    exact l.growth s
  · intro s i a b t
    rw [smoke, stat, mean, room_mass]
    dsimp only [P,labEval]
    have : Q i ≼ₐ[G.v] 1 := by
      have : i < 510000000 := by omega
      trop [Q_gap this]
    rtrop only [this,l.tails s (.two i a b) t]

end OAI.NumberTheory.RankCircuits.XTR.Player
