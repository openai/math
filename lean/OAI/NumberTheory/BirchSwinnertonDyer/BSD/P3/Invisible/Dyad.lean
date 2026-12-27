module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.Wheel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectQuick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Division


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

attribute [-simp] End.one_def End.mul_def

namespace BSD.P3.Invisible

open Vol SharedCat
open P2 Box

variable {R : Realization} {D E F : R.Rect}

def hatch (R : Realization) (D : R.Rect) (S : Set ℝ) : Subring (R.V D).A :=
  Subring.closure {x | ∃ u : Route ℝ Pole, ∃ h : u.Valid D D,
    u.live ⊆ S ∧ run x = h.eval R.VDiagram}

namespace Dyad

def within (j : ℕ) (S : Set ℝ) (f : R.V D ⟶ R.V E) : Prop :=
  ∃ u : Route ℝ Pole, ∃ h : u.Valid D E, u.live ⊆ S ∧ u.length = j ∧
    (∀ a s, s ∈ u a → mass s.left ≤ (mass R.ref : ℝ)) ∧ f = h.eval R.VDiagram


lemma within_id (S) : within 0 S (𝟙 (R.V D)) :=
  ⟨.base, valid_base.mpr le_rfl, by simp, by simp, by simp, by simp [Valid.eval_base]; rfl⟩

lemma within.comp {S j k} {f : R.V D ⟶ R.V E} {g : R.V E ⟶ R.V F}
    (hf : within j S f) (hg : within k S g) : within (j+k) S (f ≫ g) := by
  obtain ⟨u,h,s,rfl,b,rfl⟩ := hf
  obtain ⟨v,h',s',rfl,b',rfl⟩ := hg
  refine ⟨_, h.append h', by simpa [live_append] using Set.union_subset s s',
    length_append .., fun a z hz => ?_, Valid.eval_eval ..⟩
  exact (List.mem_append.mp hz).elim (b a z) (b' a z)

lemma within_step (i : ℝ) (s : Node Pole) (b : mass s.left ≤ (mass R.ref : ℝ))
    (h : (step i s).Valid D E) : within 1 {i} (h.eval R.VDiagram) := by
  refine ⟨_, h, step_live (by simp) _, length_step .., fun a z hz => ?_, rfl⟩
  obtain rfl|ne := eq_or_ne a i
  · simp at hz; exact hz ▸ b
  · simp [ne] at hz

end Dyad
open Dyad

structure MonoBox (R : Realization) (D : R.Rect) where
  i : ℝ
  live : D.live ⊆ {i}
  pos : 0 < (D i).width
  bound : (D i).width ≤ R.ref.width

namespace MonoBox

variable (b : MonoBox R D)

def base (R : Realization) (i : ℝ) : MonoBox R .base where
  i := i
  live := by simp
  pos := ref_pos R.ref
  bound := le_rfl

lemma other {a} (ne : a ≠ b.i) : D a = R.ref :=
  by_contradiction fun h => ne (b.live h)

include b in
lemma width (a) : (D a).width ≤ R.ref.width := by
  obtain rfl|ne := eq_or_ne a b.i
  · exact b.bound
  · rw [b.other ne]

lemma single : (Box.single b.i (D b.i) : R.Rect) = D := by
  ext a
  obtain rfl|ne := eq_or_ne a b.i
  · simp
  · simp [ne, b.other ne]

lemma dim : (R.V D).dim = (D b.i).width / R.ref.width := by
  rw [R.V_dim, R.vol_volume]
  conv_lhs => rw [← b.single]
  simp [volume_single, ratio, max_eq_left b.pos.le]

def level : ℕ → R.Rect
  | 0 => D
  | j+1 => let E := level j; E.update b.i ((2:ℝ)⁻¹ • E b.i)

lemma depth (j) : (b.level j b.i).width = (D b.i).width / 2 ^ j := by
  induction j with
  | zero => simp [level]
  | succ j ih => rw [level, update_self, Pole.width_smul, ih, pow_succ]; ring

def leveled (j) : MonoBox R (b.level j) where
  i := b.i
  live := by
    intro a ha
    by_contra h
    apply ha
    clear ha
    induction j with
    | zero => exact b.other h
    | succ j ih => rw [level, update_of_ne _ h, ih]
  pos := by rw [depth]; exact div_pos b.pos (by positivity)
  bound := by
    rw [depth]
    exact (div_le_self b.pos.le (one_le_pow₀ (by norm_num))).trans b.bound

def next (j : ℕ) : Pole := (2:ℝ)⁻¹ • b.level j b.i

lemma next_level (j) : b.next j = b.level (j+1) b.i := by rw [level, update_self]; rfl

lemma next_bound (j) : (b.next j).width ≤ R.ref.width := by
  rw [next_level]; exact (b.leveled _).bound

def div (j) : Division (b.level j b.i) (b.next j) 2 :=
  (exists_division (by rw [next_level]; exact (b.leveled _).pos)
    (by simp [next])).some

def halves (j) : Parts (fun _ : Fin 2 => R.V (b.level (j+1))) (R.V (b.level j)) where
  ι k := ((b.div j).toBox k).eval R.VDiagram
  π k := ((b.div j).fromBox k).eval R.VDiagram
  ι_π := (b.div j).both _
  ι_π_ne h := (b.div j).both_ne _ _ _ h
  sum_id := ⟨_, (b.div j).recovery _⟩

lemma halves_in (j k) : within 1 {b.i} ((b.halves j).ι k) := by
  refine within_step b.i _ ?_ ((b.div j).toBox k)
  change mass ((b.div j).piece {k}) ≤ (mass R.ref : ℝ)
  rw [(b.div j).width]
  exact b.next_bound _

lemma halves_out (j k) : within 1 {b.i} ((b.halves j).π k) :=
  within_step _ _ (b.next_bound _) ((b.div j).fromBox k)

def racks : (j : ℕ) → Parts (fun _ : Cog j => R.V (b.level j)) (R.V D)
  | 0 => ({
      ι _ := 𝟙 _
      π _ := 𝟙 _
      ι_π _ := by simp
      ι_π_ne h := (h (Subsingleton.elim ..)).elim
      sum_id := ⟨{0}, by simp⟩ } : Parts (fun _ : Fin 1 => R.V D) _)
  | j+1 => ((racks j).nest (fun _ => b.halves j)).reindex (nextCog j).symm

lemma racks_ι (j i k) :
    (b.racks (j+1)).ι (nextCog j ⟨i,k⟩) = (b.halves j).ι k ≫ (b.racks j).ι i := by
  simp [racks]

lemma racks_π (j i k) :
    (b.racks (j+1)).π (nextCog j ⟨i,k⟩) = (b.racks j).π i ≫ (b.halves j).π k := by
  simp [racks]

lemma racks_in (j i) : within j {b.i} ((b.racks j).ι i) := by
  induction j with
  | zero => exact within_id _
  | succ j ih =>
    obtain ⟨⟨i,k⟩,rfl⟩ := (nextCog j).surjective i
    rw [racks_ι]
    simpa [Nat.add_comm] using (b.halves_in j k).comp (ih i)

lemma racks_out (j i) : within j {b.i} ((b.racks j).π i) := by
  induction j with
  | zero => exact within_id _
  | succ j ih =>
    obtain ⟨⟨i,k⟩,rfl⟩ := (nextCog j).surjective i
    rw [racks_π]
    exact (ih i).comp (b.halves_out j k)

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

include b in
lemma fast {κ : Type} (B : Budget κ) : Fast B (fun _ => D) :=
  ⟨.const .., _, .const .., fun _ => b.width⟩

def wheel : Wheel (R.V D) where
  tooth j := R.V (b.level j)
  p := b.racks
  child := b.halves
  next := b.racks_ι
  dim j := by
    rw [(b.leveled j).dim, b.dim]
    change (b.level j b.i).width / _ = _
    rw [depth]; ring
  incl j i := by
    obtain ⟨_, h, _, _, _, eq⟩ := b.racks_in j i
    rw [eq]
    exact R.integral_eval h
  proj j i := by
    obtain ⟨_, h, _, _, _, eq⟩ := b.racks_out j i
    rw [eq]
    exact R.integral_eval h
  grip := by
    choose u h _ len fw eq using fun t : Tiles =>
      (b.racks_out t.1 t.2.2).comp (b.racks_in t.1 t.2.1)
    refine (Lat.ScaledTame.basic_iff.mp (R.scaled_eval (b.fast _) ?_ h)).congr
      (fun i => (eq i).symm)
    refine ⟨?_, _, .const .., fw⟩
    simp_rw [len, Nat.cast_add]
    exact (Poly.refl _).add (Poly.refl _)

theorem hatch_e (j i k) : b.wheel.e j i k ∈ hatch R D {b.i} := by
  obtain ⟨u,h,s,_,_,eq⟩ := (b.racks_out j k).comp (b.racks_in j i)
  exact Subring.subset_closure ⟨u,h,s,eq⟩

def axis : Axis (R.V D).A := b.wheel.axis b.hatch_e

theorem healthy : b.axis.Healthy := b.wheel.healthy _

theorem lane : b.axis.lane = edge (hatch R D {b.i}) := rfl

end MonoBox

private lemma closure_comm {A : Type*} [Ring A] {x y : A} {s : Set A}
    (hx : x ∈ Subring.closure s) (h : ∀ a ∈ s, Commute a y) : Commute x y := by
  induction hx using Subring.closure_induction with
  | mem a ha => exact h a ha
  | zero => simp
  | one => simp
  | add _ _ _ _ ha hb => exact ha.add_left hb
  | neg _ _ ha => exact ha.neg_left
  | mul _ _ _ _ ha hb => exact ha.mul_left hb

theorem hatch_apart {S S' : Set ℝ} (h : Disjoint S S') {x y}
    (hx : x ∈ hatch R D S) (hy : y ∈ hatch R D S') : Commute x y := by
  refine closure_comm hx ?_
  rintro x ⟨u,hu,sx,hx⟩
  refine Commute.symm (closure_comm hy ?_)
  rintro y ⟨v,hv,sy,hy⟩
  apply run_injective
  rw [run_mul, run_mul, hx, hy, Valid.eval_eval, Valid.eval_eval]
  apply Valid.eval_congr
  ext i
  by_cases e : u i = []
  · simp [e]
  · have : v i = [] := by_contradiction fun e' => Set.disjoint_left.mp h (sx e) (sy e')
    simp [this]

theorem edge_mono {T : Probe} [T.Saturated] {W : Lat T}
    {L M : Subring W.A} (h : L ≤ M) : edge L ≤ edge M :=
  fun _ ⟨f,hf,h'⟩ => ⟨f,fun i => h (hf i), h'⟩

section
variable {d : ℕ} (R : Realization) (f : Fin d ↪ ℝ)

/-- One dyadic shift (and matrix units) per selected axis of W. -/
def fleet : Desk R.A d where
  col i := (MonoBox.base R (f i)).axis
  apart h := edge_apart fun hx _ hy => hatch_apart
    (Set.disjoint_singleton.2 (f.injective.ne h)) hx hy

theorem fleet_healthy : (fleet R f).Healthy := fun _ => MonoBox.healthy _

theorem fleet_supported (i) : ((fleet R f).col i).lane =
    edge (hatch R .base {f i}) := rfl

/-- In particular in the MS rank-closed support on these axes:
rank limit in A of elements of the ring generated by unary loops. -/
theorem fleet_mem (p) :
    (fleet R f).eval p ∈ edge (⨆ i, hatch R .base {f i}) :=
  (fleet R f).eval_mem (fun i => edge_mono (le_iSup (fun j => hatch R .base {f j}) i)) _

end

end BSD.P3.Invisible

end OAI.NumberTheory.BirchSwinnertonDyer
