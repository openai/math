module
public import OAI.NumberTheory.EllipticRank.Engine.Capacity
public import OAI.NumberTheory.EllipticRank.Engine.Regions

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

variable {s : AlphabetH} {I : NSA.Obj.{0}}

/-- Partition memory into channels (for hyperfinite nonempty index). -/
@[internal] def channel (s : AlphabetH) (i : I) : Socket s := ★(s.channel I i)

theorem channel_apart [h : HFinite I] {i j : I} (n : i ≠ j) :
    (channel s i).Apart (channel s j) := by
  standardize with h n
  rintro _ ⟨x,rfl⟩ ⟨y,e⟩
  have : (i,x) = (j,y) := Alphabet.channel_joint e.symm
  exact n (congrArg Prod.fst this)

theorem channel_surj [h : HFinite I] (k : I) (x : Store s) :
    ∃ i : I, ∃ y : Store s, channel s i y = x := by
  have : ∃ i : I, True := ⟨k,trivial⟩
  standardize with h this
  have : Nonempty I := ⟨this.choose⟩
  exact Alphabet.channel_surj x

@[internal] def L (s : AlphabetH) : Socket s := channel (I := fixed Bool) s ★(false)
@[internal] def R (s : AlphabetH) : Socket s := channel (I := fixed Bool) s ★(true)

theorem LR : (L s).Apart (R s) :=
  have : HFinite (fixed Bool) := by standardize; infer_instance
  channel_apart (I := fixed Bool) (i := ★(false)) (j := ★(true)) (by standardize; decide)

/-- Assemble a family of apart sockets into one socket. -/
theorem glue_channels [h : HFinite I] (F : I ⟶ᵢ sockets s)
    (apart : ∀ i j, i ≠ j → Socket.Apart (F i) (F j)) :
    ∃ k : Socket s, ∀ i : I, k.comp (channel s i) = F i := by
  standardize with h apart
  rcases isEmpty_or_nonempty I with hi|hi
  · exact ⟨.refl _,fun i => isEmptyElim i⟩
  let e : I × s.Store ≃ s.Store := Equiv.ofBijective _
    ⟨Alphabet.channel_joint,fun x => by
      obtain ⟨i,y,a⟩ := Alphabet.channel_surj (I := I) x
      exact ⟨(i,y),a⟩⟩
  let u : I × s.Store ↪ s.Store := ⟨fun p => F p.1 p.2, by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    obtain rfl : i = j := by
      by_contra q
      exact apart i j q (Set.mem_range_self x) ⟨y,he.symm⟩
    obtain rfl : x = y := (F i).injective he
    rfl⟩
  refine ⟨e.symm.toEmbedding.trans u, fun i => ?_⟩
  ext x
  change u (e.symm (e (i,x))) = _
  rw [Equiv.symm_apply_apply]; rfl

theorem from_pair {f i : Socket s} (h : f.Apart i) :
    ∃ k : Socket s, k.comp (L s) = f ∧ k.comp (R s) = i := by
  have : HFinite (fixed Bool) := by standardize; infer_instance
  let F : fixed Bool ⟶ᵢ sockets s := ★(fun b => if b then i else f)
  obtain ⟨k,e⟩ := glue_channels F (by
    unfold F
    have := h.symm
    standardize with h this
    rintro (_|_) (_|_) n
    · exact (n rfl).elim
    · exact h
    · exact this
    · exact (n rfl).elim)
  refine ⟨k,?_⟩
  unfold F at e
  standardize with e; exact ⟨e false,e true⟩

/-- Repackage the contents of a socket and the remainder in the right
and left halves resp. -/
theorem socket_split (i : Socket s) :
    ∃ k : Socket s, k.comp i = R s ∧ ∀ j ∈ i.rangeᶜ, k j = L s j := by
  classical
  generalize hL : L s = l
  generalize hR : R s = r
  have : l.Apart r := hL ▸ hR ▸ LR
  standardize with this
  let k (x) := if h : x ∈ Set.range i then r h.choose else l x
  have inj : Function.Injective k := by
    intro x y he; unfold k at he
    split at he <;> split at he
    · rename_i h g
      exact h.choose_spec.symm.trans ((congrArg i (r.injective he)).trans g.choose_spec)
    · exact (this (Set.mem_range_self y) ⟨_,he⟩).elim
    · exact (this (Set.mem_range_self x) ⟨_,he.symm⟩).elim
    · exact l.injective he
  refine ⟨⟨k,inj⟩, ?_, fun x m => dite_eq_right m⟩
  ext x
  have h := Set.mem_range_self (f := i) x
  change k (i x) = _
  unfold k; rw [dite_eq_left h]
  rw [i.injective h.choose_spec]
