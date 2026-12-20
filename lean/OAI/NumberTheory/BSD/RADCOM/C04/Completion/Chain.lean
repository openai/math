module

public import OAI.NumberTheory.BSD.RADCOM.C04.Completion.Defect
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.MapDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral

/-!
# Completion of chains of isogenies
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Completion
open Sheet Coh Filter Topology

variable {W : Coh}


structure Chain (W : Coh) where
  X : ℕ → W.C.Ob
  i : ℕ → W.C.Arr
  gate : ℕ → Prop
  ready : ∀ᶠ n in atTop, gate n
  succ {n} : gate n → gate (n+1)
  next {n} : gate n → W.Isogeny (X n) (X (n+1)) (i n)

namespace Chain

variable (s : Chain W)

structure End where
  Y : W.C.Ob
  leg : ℕ → W.C.Arr
  iso {n} : s.gate n → W.Isogeny (s.X n) Y (leg n)
  sq {n} : s.gate n → leg (n+1) ⊚ s.i n = leg n
  lim : Tendsto (fun n ↦ W.d (s.X n)) atTop (𝓝 (W.d Y))

variable {n : ℕ}

theorem up {m} (g : s.gate n) (le : n ≤ m) : s.gate m := by
  induction le with
  | refl => exact g
  | step _ ih => exact s.succ ih

@[wt] theorem bundle (g : s.gate n) : W.Bundle (s.X n) := (s.next g).source

variable {s} in
@[wt] theorem End.bundle (e : s.End) : W.Bundle e.Y := by
  obtain ⟨_,g⟩ := s.ready.exists
  exact (e.iso g).target

section
open Classical in
private def mark : ℕ → W.G.Arr
  | 0 => (W.η.ob (s.X 0)).id
  | n+1 => if s.gate n then mark n ⊚ (W.η.arr (s.i n)).inv else (W.η.ob (s.X (n+1))).id

private theorem mark_src (n) : (mark s n).src = W.η.ob (s.X n) := by
  cases n with
  | zero => rw [mark]; wt
  | succ n =>
    rw [mark]
    split
    · rename_i g; have := s.next g; wt
    · wt

private theorem mark_iso (n) : (mark s n).Iso := by
  induction n with
  | zero => rw [mark]; wt
  | succ n ih =>
    rw [mark]
    split
    · rename_i g; have := s.next g; have := mark_src s n; wt
    · wt

private theorem mark_i (g : s.gate n) :
    mark s (n+1) ⊚ W.η.arr (s.i n) = mark s n := by
  have h := s.next g
  have := mark_src s n
  rwₒ [mark, ite_eq_left g, Arr.comp_assoc, h.generic.inv_comp, Arr.comp_id]

variable [W.Strict]

omit [W.Strict] in
private theorem exists_slack [W.FormComplete] (T : ℕ → W.C.Ob)
    (b : ∀ {m}, s.gate m → W.Below (T m) (T (m+1)))
    {d : ℝ} (h : Tendsto (W.d ∘ T) atTop (𝓝 d)) :
    ∃ Y, (∀ {m}, s.gate m → W.Below (T m) Y) ∧ W.d Y = d := by
  classical
  obtain ⟨a,ga,min⟩ : ∃ a, s.gate a ∧ ∀ m, s.gate m → a ≤ m := by
    have e := s.ready.exists
    exact ⟨_,Nat.find_spec e,fun _ g ↦ Nat.find_min' e g⟩
  have shift : Tendsto (fun n ↦ a+n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_add_left n a) tendsto_id
  obtain ⟨Y,k,e⟩ := FormComplete.inc (fun n ↦ T (a+n)) d
    (fun n ↦ b (s.up ga (Nat.le_add_right ..))) (h.comp shift)
  refine ⟨Y,fun {m} g ↦ ?_,e⟩
  simpa [Nat.add_sub_cancel' (min m g)] using k (m-a)

theorem finish [W.FormComplete] {d : ℝ} (h : Tendsto (fun n ↦ W.d (s.X n)) atTop (𝓝 d)) :
    Nonempty s.End := by
  let T n := W.transport (s.X n) (mark s n)
  have chart {n} (g : s.gate n) : W.Isom (s.X n) (T n) (mark s n) :=
    W.transport_isom (s.bundle g) (mark_src s n) (mark_iso s n)
  have b {n} (g : s.gate n) : W.Below (T n) (T (n+1)) := by
    apply (chart g).below
    rw [← mark_i s g]
    have i := s.next g
    exact (chart (s.succ g)).toIntegral.comp (W.integral_eta i.source i.target i.on)
  obtain ⟨Y,k,rfl⟩ := exists_slack s T b
    (h.congr' (s.ready.mono fun _ g ↦ (chart g).d))
  have c {n} (g : s.gate n) : W.Integral (s.X n) Y (mark s n) :=
    (chart g).toIntegral.grow (k g)
  refine ⟨⟨Y,fun n ↦ W.lift (s.X n) Y (mark s n),?_,?_,h⟩⟩
  · intro n g
    exact ⟨(c g).left,(c g).right,W.lift_on ..,(c g).eta_lift.symm ▸ mark_iso s n⟩
  · intro n g
    have i := s.next g
    rw [← mark_i s g,
      (c (s.succ g)).lift_comp (W.integral_eta i.source i.target i.on),
      W.lift_eta i.source i.target i.on]
end

namespace End
variable [W.Strict] {s} (e : s.End)

/-- If all transitions from n onwards are local isomorphisms, the leg at n is too. -/
theorem localIso_leg (v : W.Place) (g : s.gate n)
    (h : ∀ m ≥ n, v.LocalIso (s.i m)) :
    v.LocalIso (e.leg n) := by
  have eq : ∀ m ≥ n, v.totalDefect (e.leg n) = v.totalDefect (e.leg m) := by
    intro m le
    induction le with
    | refl => rfl
    | @step m le ih =>
      have k := s.up g le
      rw [ih, ← e.sq k,
        (s.next k).total_pre (e.iso (s.succ k)) v (h m le)]
  apply ((e.iso g).total_zero_iff v).mp
  refine le_antisymm ?_ ((e.iso g).total_nonneg v)
  rw [← sub_self (W.d e.Y)]
  apply ge_of_tendsto (tendsto_const_nhds.sub e.lim)
  filter_upwards [eventually_ge_atTop n] with m le
  rw [eq m le]
  exact (e.iso (s.up g le)).total_le v

end End
end Chain
end OAI.NumberTheory.BSD.RADCOM.Completion
