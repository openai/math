module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Range
public import OAI.NumberTheory.EllipticRank.FQ.Countable

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

open Classical

namespace Stamp

/-- Internal validity check through depth `d`. -/
@[internal] def Valid (d : ℝˢ) (s : Stamp a) := s.Fits ∧ s.depth ≤ d

@[internal] def ensure (d : ℝˢ) (s : Stamp a) : Stamp a :=
  if s.Valid d then s else pad a

theorem Valid.ready {s : Stamp a} {d} (h : s.Valid d) (hd : d ≼ z.A) : s.Ready :=
  s.ready h.1 (by trop [h.2])

theorem valid {s : Stamp a} (h : s.Ready) {d} (hd : s.depth ≤ d) : s.Valid d :=
  ⟨Batch.Ready.fits h,hd⟩

theorem valid_ensure {d} (hd : 0 ≤ d) (s : Stamp a) : (s.ensure d).Valid d := by
  unfold ensure
  split; assumption
  exact ⟨pad_fits,by simpa⟩

def encode (F : Frame) (a : Shape F.g) : Coin F a ↪ ℕ := by
  have := F.key_small
  have (t : F.C.Tok) : Finite (t.shape.Iso a) := Shape.finite_iso _ _
  have e := Countable.exists_injective_nat (Coin F a)
  exact ⟨e.choose,e.choose_spec⟩

@[internal] def number (s : Stamp a) : ℕˢ := ★[F := z.f](encode F _ s)

@[internal] def ofNum (a : z.sig.Wire) (n : ℕˢ) : Stamp a :=
  ★[F := z.f, s := pad a](
    letI := Nonempty.intro s
    Function.invFun (encode F _) n)

@[simp] theorem of_number (s : Stamp a) : ofNum a s.number = s := by
  std_named [F := z.f, l := a.val]
  have := Nonempty.intro s
  exact Function.leftInverse_invFun (encode F l).injective s

theorem bound {P : Obj} [tp : Testable P] {a : P → z.sig.Wire}
    {s : ∀ p, Stamp (a p)} (ha : Legal a) (hs : Legal s) (h : ∀ p, (s p).Ready) :
    ∃ N : ℕ, ∀ p, (s p).depth ≤ z.A * (N:ℝˢ) := by
  rcases isEmpty_or_nonempty P with e|e
  · exact ⟨0,isEmptyElim⟩
  let f := opack fun p => (s p).depth
  have k (p) : f p = (s p).depth := opack_apply (by legal) p
  obtain ⟨p,u⟩ : ∃ p, ∀ q, f q ≤ f p := by
    generalize f = g
    std_named [v := tp.finite] with e
    exact Finite.exists_max _
  obtain ⟨n,t⟩ : (s p).depth ≼ z.A := Batch.Ready.depth (h p)
  refine ⟨2^n,fun q => ?_⟩
  rw [← k]
  refine (u q).trans ?_
  rw [k]
  simpa [abs_of_nonneg (show 0 ≤ z.A by trop),mul_comm] using (le_abs_self _).trans t

end Stamp

theorem std_nat (n : ℕ) : 0 ≤ (n:ℝˢ) ∧ (n:ℝˢ) ≼ 1 := by
  induction n with
  | zero => rw [Nat.cast_zero]; trop
  | succ n ih => rw [Nat.cast_succ]; trop

/-- Zone from code: stamp, ensure valid through `A*n`. -/
def browse (z : Input) (n : ℕ) (a : z.sig.Wire) (i : ℕˢ) : (C z).Zone a :=
  let d := z.A * n
  ((Stamp.ofNum a i).ensure d).batch.zone
    ((Stamp.valid_ensure (show 0 ≤ d by unfold d; trop [std_nat n]) _).ready (by unfold d; trop [std_nat n]))

theorem legal_browse (z : Input) (n) : Legal (browse z n) := by unfold browse; legal

/-- All zone plots at high enough standard multiplier. -/
theorem enum_all {P : Probe} {a : P → z.sig.Wire} (ha : Legal a)
    {U : ∀ p, (C z).Zone (a p)} (hu : Legal U) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ i : P ⟶ᵢ ℕˢ, ∀ p, browse z n (a p) (i p) = U p := by
  obtain ⟨s,h,hs,rfl⟩ := present_stamp ha hu
  obtain ⟨N,k⟩ := Stamp.bound ha hs h
  refine ⟨N,fun n hn => ⟨opack (fun p => (s p).number),fun p => ?_⟩⟩
  have v := Stamp.valid (h p) ((k p).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by trop)))
  rw [opack_apply (by legal)]
  simp [browse,Stamp.ensure,v]
