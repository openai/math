module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw
public import OAI.ArithmeticGeometry.Langlands.Script.Req.Stack

/-!
# Compulsory ultrafilter refinement for Script
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open Filter ArithmeticGeometry.Langlands.Script Generic
open scoped Ac

variable {I H : Type} (U : UFrame I) {V : UFrame H}

/-- Reindex with room for simultaneous diagonalizations. If finitely
many requirements are solvable at almost every stage, this lifts to
all requirements almost everywhere (not necessarily uniformly). -/
def Room (r : V.Reindex U) (D : Type) : Prop :=
  ∀ (A : I → Type) [∀ i, Nonempty (A i)] (R : D → ∀ i, A i → Prop),
    (∀ s : Finset D, ∀ᶠ i in U.f, ∃ a, ∀ d ∈ s, R d i a) →
    ∃ f : (j : H) → A (r j), ∀ d, ∀ᶠ j in V.f, R d (r j) (f j)

theorem refine_many {L : Type} (D : L → Type) :
    ∃ (H : Type) (V : UFrame H) (_ : V.CI) (r : V.Reindex U),
      ∀ l, Room U r (D l) := by
  classical
  let S := ∀ l, Finset (D l)
  let W : UFrame S := ⟨Ultrafilter.of atTop⟩
  let B := UFrame.omega.prod W
  refine ⟨_, _, inferInstance, B.prodSnd U, ?_⟩
  intro l A _ R h
  choose f hf using fun s => U.eventually_exists.mp (h s)
  refine ⟨fun j => f (j.1.2 l) j.2, fun d => ?_⟩
  rw [UFrame.eventually_prod, UFrame.eventually_prod]
  refine Eventually.of_forall fun _ => ?_
  let s₀ : S := Function.update (fun _ => ∅) l {d}
  have h₀ : d ∈ s₀ l := by simp [s₀]
  have he : ∀ᶠ s in W.f, s₀ ≤ s := Ultrafilter.of_le _ (eventually_ge_atTop s₀)
  filter_upwards [he] with s hs
  filter_upwards [hf (s l)] with i hi
  exact hi d (hs l h₀)

namespace Compulsory

/-- One numbered request with a designated variable and contexts. -/
structure Job {L : Type} (ar : L → Type) (P : Type) where
  n : ℕ
  p : Fin n → P
  R : Req ar (Fin n)
  sel : Fin n

variable {P : Type} [AddSemigroup P] {L : Type} {ar : L → Type} [∀ l, Finite (ar l)]

section Single
variable {C : Ac.{0}} [Abel C] [Measured C] [Scalar C] [Tensor C]

/-- One ancilla and commuting operators for all jobs. -/
structure Play (ar : L → Type) (A : Raw C P) where
  Z : C
  len : len C Z = 1
  M : (j : Job ar P) → Fin j.n → Mor (Z ⊗ₒ A.Y) (Z ⊗ₒ A.Y)
  commute : ∀ j k x y, Commute (M j x) (M k y)

instance [TensorMeasured C] (A : Raw C P) : Nonempty (Play ar A) :=
  ⟨⟨tUnit C, len_tUnit C, fun _ _ => 0, fun _ _ _ _ => Commute.refl _⟩⟩

def shift (j : Job ar P) (p : P) : Fin j.n → P := fun x => p + j.p x

/-- Kernel and leakage requirements at one stage. -/
def Good {A : Raw C P} (g : Pal ar A.Y) (m : Play ar A)
    (j : Job ar P) (u δ : P) (ε : ℝ) : Prop :=
  (len C).sb (m.M j j.sel).ker ≤ ε ∧
  leak (wrap (m.M j)) ((tLeft m.Z).sub (A.w u))
    ((tLeft m.Z).sub (j.R.sol g (A.w ∘ shift j (u + δ)))) ≤ ε

end Single

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)] [∀ i, Scalar (C i)]
variable [∀ i, Tensor (C i)] [∀ i, TensorMeasured (C i)]
variable (valid : L → Prop) (A : (i : I) → Raw (C i) P) (g : ∀ i, Pal ar (A i).Y)

/-- Finite witness criterion at almost all stages (depending
on all the inputs) by Generic. -/
def Dominates : Prop :=
  ∀ {J T : Type} [Fintype J] [Finite T]
    (R : Req ar J) (_ : R.Fits valid) (p : J → P) (u : T → P) (ε : ℝ), 0 < ε →
    ∀ᶠ i in U.f, R.Ok (g i) ((A i).w ∘ p) ((A i).w ∘ u)
      (fun t x => (A i).w (u t + p x)) ε

def Positive (pad : ℕ → P) (j : Job ar P) : Prop :=
  ∀ n, ∃ ε > 0, ∀ᶠ i in U.f,
    ε ≤ j.R.score (g i) ((A i).w ∘ shift j (pad n)) j.sel

abbrev DemandSet (ar : L → Type) (P : Type) := Job ar P × P × ℕ × ℝ

/-- After diagonalization, the witnesses. -/
def Ready (pad : ℕ → P) (m : ∀ i, Play ar (A i)) : Prop :=
  ∀ (j : Job ar P), j.R.Fits valid → Positive U A g pad j →
  ∀ (u : P) (n : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ i in U.f, Good (g i) (m i) j u (pad n) ε

omit [∀ i, Tensor (C i)] [∀ i, TensorMeasured (C i)] in
theorem positive_reindex (r : V.Reindex U) (pad : ℕ → P) (j : Job ar P) :
    Positive V (C := fun i => C (r i)) (fun i => A (r i)) (fun i => g (r i)) pad j ↔
      Positive U A g pad j :=
  forall_congr' fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (by rw [← r.eventually_iff])

variable (pad : ℕ → P)

/-- Uniform padded supports for finitely many jobs/contexts. -/
private theorem rectangle (h : Dominates U valid A g) (S : Finset (Job ar P))
    (fits : ∀ j : S, j.val.R.Fits valid)
    (pos : ∀ j : S, Positive U A g pad j)
    (T : Finset P) (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in U.f, ∃ m : Play ar (A i), ∀ j ∈ S, ∀ u ∈ T,
      Good (g i) m j u (pad n) ε := by
  classical
  choose c cp hc using fun j => pos j n
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨ε,hε⟩
  obtain ⟨d,hd⟩ := Finite.exists_ge (fun j => (⟨c j,cp j⟩ : Set.Ioi (0:ℝ)))
  let R (j : S) := j.val.R
  let p (x : Σ j : S, Fin j.val.n) := shift x.1.val (pad n) x.2
  specialize h (Req.stack R) (Req.fits_stack R valid fits) p
    (fun u : T => (u : P)) (min ε d.val) (lt_min hε d.2)
  filter_upwards [eventually_all.mpr hc, h] with i hi hz
  obtain ⟨Z,M,one,comm,ker,leak⟩ := hz
  let m : Play ar (A i) := {
    Z := Z
    len := one
    M j := if h : j ∈ S then (fun x => M ⟨⟨j,h⟩,x⟩) else fun _ => 0
    commute := by intros; split_ifs; exact comm _ _; all_goals simp
  }
  refine ⟨m, fun j hj u hu => ?_⟩
  let k : S := ⟨j,hj⟩
  have mm : m.M j = M ∘ Sigma.mk k := dite_eq_left hj
  rw [Good,mm]
  constructor
  · have he := Req.score_le_stack R (g i) ((A i).w ∘ p) k j.sel
    exact (ker ⟨k,_⟩ (((min_le_right ε d.val).trans (hd k)).trans ((hi k).trans he))).trans
      (min_le_left _ _)
  · rw [show (A i).w ∘ shift j (u + pad n) =
        (fun z => (A i).w (u + p z)) ∘ Sigma.mk k from
        funext fun _ => congrArg _ (add_assoc ..)]
    exact (Req.leak_le_stack R (g i) _ k _ M).trans
      ((leak ⟨_,hu⟩).trans (min_le_left ..))

variable [LE P]

theorem dominated_ready (h : Dominates U valid A g)
    (pad_le : ∀ (p q : P) {n m : ℕ}, n ≤ m →
      p + pad m + q ≤ p + pad n + q)
    (mono : ∀ {p q : P}, p ≤ q → ∀ᶠ i in U.f, (A i).w p ≤ (A i).w q)
    {r : V.Reindex U} (room : Room U r (DemandSet ar P)) :
    ∃ m, Ready V valid (C := fun i => C (r i)) (fun i => A (r i)) (fun i => g (r i)) pad m := by
  classical
  let Ok (j : Job ar P) := j.R.Fits valid ∧ Positive U A g pad j
  let Rel (d : DemandSet ar P) (i : I) (m : Play ar (A i)) :=
    Ok d.1 → 0 < d.2.2.2 → Good (g i) m d.1 d.2.1 (pad d.2.2.1) d.2.2.2
  suffices mono : ∀ s : Finset (DemandSet ar P),
    ∀ᶠ i in U.f, ∃ m, ∀ d ∈ s, Rel d i m by
    obtain ⟨m,hm⟩ := room _ Rel mono
    refine ⟨m, fun j f p u n ε hε => ?_⟩
    rw [positive_reindex] at p
    exact (hm (j,u,n,ε)).mono fun i hi => hi ⟨f,p⟩ hε
  intro s
  let S := (s.image Prod.fst).filter Ok
  let T := s.image (fun d => d.2.1)
  have ov (j : S) : Ok j := (Finset.mem_filter.mp j.2).2
  obtain ⟨n,hn⟩ := Finite.exists_le fun d : s => d.val.2.2.1
  obtain ⟨ε,he⟩ := Finite.exists_ge fun d : {d : s // 0 < d.val.2.2.2} =>
    (⟨d.val.val.2.2.2,d.prop⟩ : Set.Ioi (0:ℝ))
  have hr := rectangle U valid A g pad h S (fun j => (ov j).1) (fun j => (ov j).2) T n ε ε.2
  have hl (d : s) (x : Fin d.val.1.n) :=
    mono (pad_le d.val.2.1 (d.val.1.p x) (hn d))
  filter_upwards [hr, eventually_all.mpr (fun d => eventually_all.mpr (hl d))] with i hi hl
  obtain ⟨m,hm⟩ := hi
  refine ⟨m, fun d hd ok hp => ?_⟩
  obtain ⟨hk,hlk⟩ := hm d.1 (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hd,ok⟩)
    _ (Finset.mem_image_of_mem _ hd)
  have ep := he ⟨⟨d,hd⟩,hp⟩
  refine ⟨hk.trans ep, (leak_mono _ _ ?_).trans (hlk.trans ep)⟩
  exact AF.sub_mono _ (d.1.R.mono _ (hl ⟨d,hd⟩))

end Compulsory

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
