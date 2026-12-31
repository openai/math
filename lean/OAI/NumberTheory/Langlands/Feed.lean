module

public import OAI.NumberTheory.Langlands.NFlag.Inflate

/-!
# Evaluating a seed flag

Take a family of endomorphisms indexed by words, and feed them through
a flag on the input array. Losses on the array control various losses
after evaluation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open bipro

variable {A : Ac} {W K : Type*} [Finite W] [Finite K] {X Y : A}

/-- Actions indexed by words with the identity amongst them. -/
structure Feed (W : Type*) (X : A) where
  act : W → Mor X X
  unit : ∃ w, act w = aid X

namespace Feed

variable (t : Feed W X)

def emit (K : Type*) [Finite K] : Mor (copies (W × K) X) (copies K X) :=
  desc (fun i => t.act i.1 ≫ₐ incl (fun _ => X) i.2)

theorem emit_entry [DecidableEq K] (j w i) :
    entry (t.emit K) j (w,i) = if i = j then t.act w else 0 := by
  by_cases h : i = j
  · subst j; simp [emit, entry]
  · simp [emit, entry, incl_proj_ne _ h, h]

theorem emit_epi [Abel A] : (t.emit K).Epic := by
  obtain ⟨w,h⟩ := t.unit
  let d : Mor (copies K X) (copies (W × K) X) :=
    desc (fun i => incl (fun _ => X) (w,i))
  have e : d ≫ₐ t.emit K = aid _ :=
    ext_out fun i => by simp [d, emit, ← Mor.seq_assoc, h]
  exact fun y => ⟨d y, by rw [← Mor.seq_apply, e]; simp⟩

end Feed

namespace NFlag

open CategoryTheory.Langlands

variable [Abel A] {n : ℕ}
  (F : NFlag n (Sb (copies (W × K) X))) (t : Feed W X)

def feed : NFlag n (Sb (copies K X)) :=
  F.push t.emit_epi

@[simp] theorem ge_feed (i) : (F.feed t).ge i = (t.emit K).push (F.ge i) := rfl

theorem feed_inflate [Tensor A] [TensorExact A] (p : Port X Y)
    (s : Feed W Y) (h : ∀ w, s.act w = p.insert (t.act w)) :
    (F.feed t).inflate (p.array K) = (F.inflate (p.array _)).feed s := by
  classical
  ext i : 1
  have r : p.rect (t.emit K) = s.emit K :=
    bipro.ext fun j (w,i) => by simp [Feed.emit_entry, h, apply_ite p.insert]
  simp [Port.array_push, r]

theorem Close.feed {F G : NFlag n (Sb (copies (W × K) X))}
    {k} (h : Close F G k) (t : Feed W X) :
    Close (F.feed t) (G.feed t) k :=
  h.map (t.emit K).push_mono (fun _ => rfl) (fun _ => rfl)

variable {F t} {G : NFlag n (Sb (copies (W × K) Y))} {s : Feed W Y} {k : ℕ}

theorem Loss.feed {f : Mor (copies (W × K) X) (copies (W × K) Y)}
    {g : Mor (copies K X) (copies K Y)}
    (h : Loss f F G k) (sq : t.emit K ≫ₐ g = f ≫ₐ s.emit K) :
    Loss g (F.feed t) (G.feed s) k :=
  h.push _ _ sq.symm

theorem MatLoss.feed [QLinear A] (t : Feed W X) {M : Matrix K K ℚ}
    (h : F.MatLoss (blockMat (Equiv.prodComm ..) (Equiv.prodComm ..) M) k) :
    (F.feed t).MatLoss M k := by
  classical
  let := Fintype.ofFinite W
  let := Fintype.ofFinite K
  apply Loss.feed h
  refine bipro.ext fun j (w,i) => ?_
  simp [entry_seq, Feed.emit_entry, blockMat_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single w]
  · simp
  · intro x _ h; simp [Ne.symm h]
  · simp

end NFlag

namespace Feed

/-- Route each word independently (or kill it); allowed to depend on register. -/
def route (f : K → W → Option W) : Matrix (W × K) (W × K) ℚ := by
  classical
  exact Matrix.of fun (v,j) (w,i) => if i = j ∧ f i w = some v then 1 else 0

variable [QLinear A]

theorem route_incl (X : A) (f : K → W → Option W) (w i) :
    incl _ (w,i) ≫ₐ scalar X (route f) =
      (f i w).elim 0 (fun v => incl (fun _ => X) (v,i)) := by
  classical
  apply ext_in
  rintro ⟨v,j⟩
  rw [Mor.seq_assoc]
  change entry _ _ _ = _
  rw [entry_scalar, route, Matrix.of_apply]
  cases e : f i w with
  | none => simp [e]
  | some a =>
    by_cases h : (a,i) = (v,j)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      simp [e]
    simp [e, incl_proj_ne _ h,
      show ¬(i = j ∧ a = v) from fun ⟨e,d⟩ => h (Prod.ext d e)]

theorem route_emit (t : Feed W X) (f : K → W → Option W) (w i) :
    incl _ (w,i) ≫ₐ scalar X (route f) ≫ₐ t.emit K =
      (f i w).elim 0 t.act ≫ₐ incl (fun _ => X) i := by
  rw [← Mor.seq_assoc, route_incl]
  cases f i w <;> simp [emit]

end Feed

namespace NFlag

variable [Abel A] {n k : ℕ}

theorem Loss.fsum {ι : Type*} {F : NFlag n (Sb X)} {G : NFlag n (Sb Y)}
    {f : ι → Mor X Y} (h : ∀ i, Loss (f i) F G k) (s : Finset ι) :
    Loss (∑ i ∈ s, f i) F G k := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact loss_zero F G k
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]; exact (h i).add ih

variable [QLinear A]
  {F : NFlag n (Sb (copies (W × K) X))} {s t : Feed W X} {g : K → Mor X X}

theorem lossRouteSum {ι : Type*} [Fintype ι]
    (f : ι → K → W → Option W) (b : ι → Mor X X)
    (mat : ∀ j, F.MatLoss (Feed.route (f j)) k)
    (free : ∀ j, Loss (bipro.map (fun _ => b j)) F F 0)
    (eq : ∀ i w, t.act w ≫ₐ g i = ∑ j, b j ≫ₐ (f j i w).elim 0 s.act) :
    Loss (bipro.map g) (F.feed t) (F.feed s) k := by
  have h (j) := ((free j).seq (mat j)).mono (by omega : _ ≤ k)
  apply Loss.feed (Loss.fsum h Finset.univ)
  refine ext_out fun (w,i) => ?_
  conv_lhs =>
    unfold Feed.emit
    rw [← Mor.seq_assoc, incl_desc, Mor.seq_assoc, incl_map, ← Mor.seq_assoc, eq]
  simp [Mor.seq_sum, Mor.sum_seq, Feed.route_emit]

theorem lossRoute (f : K → W → Option W) (b : Mor X X)
    (mat : F.MatLoss (Feed.route f) k)
    (free : Loss (bipro.map (fun _ => b)) F F 0)
    (eq : ∀ i w, t.act w ≫ₐ g i = b ≫ₐ (f i w).elim 0 s.act) :
    Loss (bipro.map g) (F.feed t) (F.feed s) k :=
  lossRouteSum (fun _ : Unit => f) (fun _ => b)
    (fun _ => mat) (fun _ => free) (fun i w => by simpa using eq i w)

theorem lossRouteId (f : K → W → Option W)
    (mat : F.MatLoss (Feed.route f) k)
    (eq : ∀ i w, t.act w ≫ₐ g i = (f i w).elim 0 s.act) :
    Loss (bipro.map g) (F.feed t) (F.feed s) k :=
  lossRoute f (aid _) mat
    (by rw [map_aid]; exact F.loss_id 0) (by simpa using eq)

end NFlag
end OAI.NumberTheory.Langlands

