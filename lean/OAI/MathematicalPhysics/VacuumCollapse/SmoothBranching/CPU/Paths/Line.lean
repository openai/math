module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths.Aperture
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Light
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Dust
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPURibbonJac
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.LocalTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# A line of passages

Schedule consecutive passages along a shot, with premasks (e.g.,
the sparse cut localizations), trims, and junction clips.

* Mask admissibility, compatibility with survival and plateaus.
* Extracting costly terms when splitting clips.
* Running a model message through the line, using transverse
  estimates under a price hypothesis.
* Clearance of the passage trims on a viable trace.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped FilterAll Ultra.Grow Ultra.LocalTactic

section

open Ultra Param Pass Ch Set

/-- A nonempty sequence of crossings, on consecutive pieces.
Indices from 0 through last. -/
structure Line where
  last : ℕ
  via : ℕ → Crossing
  cut : ℕ → ℕ
  deriving Inhabited

/-- Junction screens (used at 0 ≤ i < last). -/
abbrev Drapes := ℕ → Screen

namespace Line

variable (L : Line) (P : Drapes)

/-- Output clip of a passage. None at last. -/
def clip (i : ℕ) : Clip :=
  if i < L.last then (P i).clip else 1

def Has (n i : ℕ) : Prop :=
  i ≤ L.last ∧ n ∈ (L.via i).G.steps

def mask : Masks := by
  classical
  exact fun n =>
    if h : ∃ i, L.Has n i then
      (L.via h.choose).restrict (L.clip P h.choose) n
    else 1

structure Sequence (D : Shot) : Prop where
  slot (i : ℕ) (hi : i ≤ L.last) : Slotted D (L.via i) (L.cut i) (L.cut (i+1))

namespace Sequence

variable {L} {D : Shot} (h : L.Sequence D)
include h

theorem mono : StrictMonoOn L.cut (Iic (L.last+1)) :=
  strictMonoOn_of_lt_succ ordConnected_Iic fun i _ _ hi =>
    (h.slot i (Nat.le_of_succ_le_succ hi)).piece.2.1

theorem cut_le {i j : ℕ} (ij : i ≤ j) (hj : j ≤ L.last+1) :
    L.cut i ≤ L.cut j :=
  h.mono.monotoneOn (ij.trans hj) hj ij

variable {i j n : ℕ}

theorem loc (a : L.Has n i) : L.cut i ≤ n ∧ n < L.cut (i+1) := by
  have e := a.2
  rw [(h.slot _ a.1).grid] at e
  exact Finset.mem_Ico.mp e

theorem step (a : L.Has n i) : n ∈ D.G.steps :=
  let s := (h.slot i a.1).piece
  D.G.mem_steps.mpr ⟨s.1.trans (h.loc a).1,(h.loc a).2.trans_le s.2.2⟩

theorem unique (a : L.Has n i) (b : L.Has n j) : i = j := by
  rcases lt_trichotomy i j with ij|ij|ij
  · exact ((h.loc a).2.not_ge ((h.cut_le ij (Nat.le_succ_of_le b.1)).trans (h.loc b).1)).elim
  · exact ij
  · exact ((h.loc b).2.not_ge ((h.cut_le ij (Nat.le_succ_of_le a.1)).trans (h.loc a).1)).elim

theorem mask_at (a : L.Has n i) :
    L.mask P n = (L.via i).restrict (L.clip P i) n := by
  have e : ∃ i, L.Has n i := ⟨i,a⟩
  rw [mask,dite_eq_left e,h.unique e.choose_spec a]

end Sequence

theorem mask_gap {n : ℕ} (h : ¬∃ i, L.Has n i) : L.mask P n = 1 := by rw [mask,dite_eq_right h]

end Line

abbrev Crossing.edge (c : Crossing) : ℕ := c.G.hi - 1

theorem Slotted.edge {D : Shot} {c : Crossing} {a b : ℕ} (h : Slotted D c a b) :
    c.edge ∈ c.G.steps := by
  rw [Crossing.edge,h.grid,Grid.mem_steps,Grid.sub_lo,Grid.sub_hi]
  have := h.piece.2.1
  omega

variable [Scale] [Gait]

/-- A passage perched on premasks. -/
structure Placed (D : Hy Shot) (M : Hy Masks) (c : Hy Crossing)
    (a b : Hy ℕ) : Prop extends Scoped D c a b where
  studio : Ev (c.C = D.C)
  premasks : Ev (c.M = M)

/-- Line compatible with the shot. -/
structure InLine (D : Hy Shot) (M : Hy Masks) (L : Hy Line) : Prop where
  std : Std YY L.last
  placed {i : Hy ℕ} : Ev (i ≤ L.last) → Placed D M (L.via i) (L.cut i) (L.cut (i+1))

/-- Admissible clips at all junctions. -/
def Draped (L : Hy Line) (P : Hy Drapes) : Prop :=
  ∀ {i : Hy ℕ}, Ev (i < L.last) → ClipOK (P i).clip

variable {D : Hy Shot} {M : Hy Masks} {L : Hy Line} {P : Hy Drapes}
  {i : Hy ℕ}

omit [Gait] in
theorem ClipOK.congr {l l' : Hy Clip} (h : ClipOK l) (e : Ev (l = l')) : ClipOK l' where
  bounded := by
    filter_upwards [h.bounded,e] with _ b e
    rwa [← e]
  mask C := (h.mask C).congr (e.mono fun e => by rw [e])

omit [Gait] in
theorem Draped.clip (h : Draped L P) (i : Hy ℕ) : ClipOK (L.clip P i) := by
  by_cases hi : Ev (i < L.last)
  · exact (h hi).congr (hi.mono fun hi => (ite_eq_left hi).symm)
  · exact ClipOK.one.congr ((ev_not.mpr hi).mono fun hi => (ite_eq_right hi).symm)

namespace InLine

variable (s : InLine D M L)
include s

theorem seq : Ev (L.Sequence D) := by
  have h : Ev (∀ i, i ≤ L.last → Slotted D (L.via i) (L.cut i) (L.cut (i+1))) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hi => (s.placed hi).slot
  exact h.mono fun h => ⟨h⟩

theorem sched (h : Draped L P) (hi : Ev (i ≤ L.last)) :
    Scheduled D (M * L.mask P) (L.via i) (L.cut i) (L.cut (i+1)) (L.clip P i) where
  toScoped := (s.placed hi).toScoped
  masks := by
    filter_upwards [s.seq,hi,(s.placed hi).premasks] with _ seq hi e
    intro n hn
    rw [Pi.mul_apply,seq.mask_at P ⟨hi,hn⟩,e]
    rfl
  clip := (h.clip i).bounded

variable [EngineTheory]

theorem allows (h : Draped L P) (ok : Scale.Ok) :
    Allows D.C (L.mask P) D.G := by
  intro n _
  by_cases q : Ev (∃ i, L.Has n i)
  swap
  · exact Band.MaskAt.one.congr ((ev_not.mpr q).mono fun g => (L.mask_gap P g).symm)
  obtain ⟨i, hi⟩ := ev_exists.mp q
  obtain ⟨_,_,im⟩ := (s.placed hi.left).ready
  have loc : Local YY (fun C => Band.Mask C (L.mask P n)) := by show_local
  refine (loc.congr (s.placed hi.left).studio).mp ?_
  refine Band.MaskAt.congr (m := (L.via i).restrict (L.clip P i) n) ?_
    (filter_all _ => ((¡s.seq).mask_at P ¡hi).symm)
  refine Band.MaskAt.mul (m := (L.via i).clip (L.clip P i) n) ?_ ok
    ((im.mask n hi.right).mono ok (.of_forall (by intro; norm_num)))
  by_cases e : Ev (n = (L.via i).edge)
  · exact ((h.clip i).mask _).congr (e.mono fun e => (ite_eq_left e).symm)
  · exact Band.MaskAt.one.congr ((ev_not.mpr e).mono fun e => (ite_eq_right e).symm)

theorem stitch [Clock] [Drum] (h : Draped L P) (a : Stitch D M) :
    Stitch D (M * L.mask P) :=
  ⟨a.toTimed,a.toRolling,a.allows.mul a.ok (s.allows h a.ok)⟩

end InLine

/-! ## Masks on a trace -/

section
omit [Gait] [Scale]
variable [Clock] [Drum]

namespace Trace

variable (T : Trace)

def hit [UIdx] (c : Crossing) := (T.q c.edge).1

def admitted [UIdx] (c : Crossing) : Prop :=
  ∀ n ∈ c.G.steps, T.test c.image.m n ≠ 0

def cleared [UIdx] (c : Crossing) : Prop :=
  ∀ n ∈ c.G.steps, T.test c.image.m n = 1

end Trace

namespace Line.Sequence

variable {D : Shot} {L : Line} {P : Drapes}
    [UIdx] (s : L.Sequence D)
include s

theorem test (T : Trace) {n i : ℕ} (a : L.Has n i) :
    T.test (L.mask P) n =
      (if n = (L.via i).edge then L.clip P i (T.hit (L.via i)) else 1) *
      T.test (L.via i).image.m n := by
  rw [Trace.test,s.mask_at P a,Crossing.restrict]
  simp only [Pi.mul_apply,Crossing.clip]
  by_cases h : n = (L.via i).edge
  · rw [ite_eq_left h,ite_eq_left h,h]; rfl
  · rw [ite_eq_right h,ite_eq_right h]; rfl

theorem plateau (T : Trace) (im : ∀ i, i ≤ L.last → T.cleared (L.via i))
    (cl : ∀ i, i < L.last → (P i).clip (T.hit (L.via i)) = 1) :
    T.plateau (L.mask P) := by
  intro n _
  by_cases h : ∃ i, L.Has n i
  swap
  · rw [Trace.test,L.mask_gap P h]
    rfl
  obtain ⟨i,a⟩ := h
  rw [s.test T a,im i a.1 n a.2,mul_one,clip]
  split_ifs <;> try rfl
  exact cl _ ‹_›

variable {T : Trace} (g : T.g.steps = D.G.steps) (h : T.passes (L.mask P))
include g h

theorem admitted {i : ℕ} (hi : i ≤ L.last) : T.admitted (L.via i) := by
  intro n hn
  have a : L.Has n i := ⟨hi,hn⟩
  have e := h n (g.symm ▸ s.step a)
  rw [s.test T a] at e
  exact (mul_ne_zero_iff.mp e).2

theorem hit {i : ℕ} (hi : i < L.last) : (P i).clip (T.hit (L.via i)) ≠ 0 := by
  have a : L.Has (L.via i).edge i := ⟨hi.le,(s.slot i hi.le).edge⟩
  have e := h _ (g.symm ▸ s.step a)
  rw [s.test T a,ite_eq_left rfl,clip,ite_eq_left hi] at e
  exact (mul_ne_zero_iff.mp e).1

end Line.Sequence
end

namespace InLine
variable [Clock] [Drum] (s : InLine D M L) {T : Hy Trace}
include s

theorem plateau (im : ∀ i : Hy ℕ, Ev (i ≤ L.last) → Ev (T.cleared (L.via i)))
    (cl : ∀ i : Hy ℕ, Ev (i < L.last) → Ev ((P i).clip (T.hit (L.via i)) = 1)) :
    Ev (T.plateau (L.mask P)) := by
  have a : Ev (∀ i, i ≤ L.last → T.cleared (L.via i)) :=
    ev_forall.mpr fun i => ev_imp.mpr (im i)
  have b : Ev (∀ i, i < L.last → (P i).clip (T.hit (L.via i)) = 1) :=
    ev_forall.mpr fun i => ev_imp.mpr (cl i)
  exact filter_all _ => (¡s.seq).plateau T ¡a ¡b

variable (v : Viable D T) (h : Ev (T.passes (L.mask P)))
include v h

theorem admitted (hi : Ev (i ≤ L.last)) : Ev (T.admitted (L.via i)) :=
  filter_all _ => (¡s.seq).admitted ¡v.steps ¡h ¡hi

theorem hit (hi : Ev (i < L.last)) : Ev ((P i).clip (T.hit (L.via i)) ≠ 0) :=
  filter_all _ => (¡s.seq).hit ¡v.steps ¡h ¡hi

end InLine

/-! ## Splitting junction apertures -/

section
omit [Scale] [Gait]

/-- A menu of two alternatives for a screen. -/
def Split (A B C : Screen) : Prop :=
  A.clip = B.clip + C.clip ∨ A.clip = B.clip

namespace Line.Sequence

variable {D : Shot} {L : Line} (s : L.Sequence D) (M : Masks)
include s

private theorem change_edge {i : ℕ} {P Q : Drapes}
    (other : ∀ j, j < L.last → j ≠ i → (P j).clip = (Q j).clip) :
    let A := M * L.mask P
    let B := M * L.mask Q
    let n := (L.via i).edge
    B = A.put n (B n) := by
  intro A B n
  funext k
  by_cases h : k = n
  · rw [h,Masks.put_eq]
  rw [Masks.put_ne _ _ _ h]
  rw [show A = M * _ from rfl, show B = M * _ from rfl, Pi.mul_apply, Pi.mul_apply]
  by_cases hk : ∃ j, L.Has k j
  swap
  · rw [L.mask_gap _ hk,L.mask_gap _ hk]
  obtain ⟨j,a⟩ := hk
  rw [s.mask_at _ a,s.mask_at _ a]
  by_cases e : j = i
  · rw [e]
    simp only [Crossing.restrict,Pi.mul_apply,Crossing.clip]
    rw [ite_eq_right h, ite_eq_right h]
  · have : L.clip P j = L.clip Q j := by
      unfold Line.clip
      split_ifs with hj
      · exact other j hj e
      · rfl
    rw [this]

private theorem choose_edge {i : ℕ} (hi : i < L.last)
    (P : Drapes) (Q : Bool → Drapes)
    (other : ∀ b j, j < L.last → j ≠ i → (P j).clip = ((Q b) j).clip)
    (split : Split (P i) (Q false i) (Q true i)) :
    ∃ b, ‖D.read (M * L.mask P)‖ ≤ 2 * ‖D.read (M * L.mask (Q b))‖ := by
  let n := (L.via i).edge
  let eval (l : Clip) := M n * ((fun (_ _ : ℝ) x (_ : V 3) => l x) * (L.via i).image.m n)
  let cost (l : Clip) := D.read ((M * L.mask P).put n (eval l))
  have a : L.Has n i := ⟨hi.le,(s.slot i hi.le).edge⟩
  have e (R : Drapes)
      (h : ∀ j, j < L.last → j ≠ i → (P j).clip = (R j).clip) :
      D.read (M * L.mask R) = cost (R i).clip := by
    rw [s.change_edge M h]
    dsimp only [cost]
    rw [Pi.mul_apply,s.mask_at _ a,Line.clip,ite_eq_left hi,Crossing.restrict,
      Pi.mul_apply,Crossing.clip,ite_eq_left (show n = (L.via i).G.hi - 1 from rfl)]
  rw [e P (fun _ _ _ => rfl)]
  simp only [fun b => e (Q b) (other b)]
  have add (l r : Clip) : cost (l+r) = cost l + cost r := by
    have sum : eval (l+r) = eval l + eval r := by
      funext s t x k
      simp only [eval, Pi.mul_apply, Pi.add_apply, add_mul,mul_add]
    unfold cost
    rw [sum,D.site.add _ (s.step a)]
  rcases split with h|h
  · rw [h,add]
    rcases le_total ‖cost (Q false i).clip‖ ‖cost (Q true i).clip‖ with h|h
    · exact ⟨true,(norm_add_le ..).trans (by rw [two_mul]; exact add_le_add_left h _)⟩
    · exact ⟨false,(norm_add_le ..).trans (by rw [two_mul]; exact add_le_add_right h _)⟩
  · rw [h]
    exact ⟨false,by rw [two_mul]; exact le_add_of_nonneg_right (norm_nonneg _)⟩

private theorem mask_congr {P Q : Drapes} (h : ∀ j, j < L.last → (P j).clip = (Q j).clip) :
    L.mask P = L.mask Q := by
  funext n
  by_cases hn : ∃ i, L.Has n i
  · obtain ⟨i,a⟩ := hn
    rw [s.mask_at _ a,s.mask_at _ a]
    unfold clip
    split_ifs with hi
    · rw [h i hi]
    · rfl
  · rw [L.mask_gap _ hn,L.mask_gap _ hn]

private theorem extract (P : Drapes) (Q : ℕ → Bool → Screen)
    (split : ∀ i, i < L.last → Split (P i) (Q i false) (Q i true)) :
    ∃ b : ℕ → Bool,
      ‖D.read (M * L.mask P)‖ ≤ 2^L.last * ‖D.read (M * L.mask (fun i => Q i (b i)))‖ := by
  let R (n : ℕ) (b : ℕ → Bool) (i : ℕ) := if i < n then Q i (b i) else P i
  have aux (n : ℕ) (hn : n ≤ L.last) :
      ∃ b, ‖D.read (M * L.mask P)‖ ≤ 2^n * ‖D.read (M * L.mask (R n b))‖ := by
    induction n with
    | zero =>
      let b : ℕ → Bool := fun _ => false
      exact ⟨b,by rw [show R 0 b = P from funext fun _ => ite_eq_right (by omega),
        pow_zero,one_mul]⟩
    | succ n ih =>
      obtain ⟨b,h⟩ := ih (le_of_lt hn)
      let bc (c : Bool) := Function.update b n c
      obtain ⟨c,h'⟩ := s.choose_edge M hn (R n b) (fun c => R (n+1) (bc c))
        (fun c j _ hj => by simp only [bc,R,Function.update_of_ne hj,
          show (j < n+1 ↔ j < n) by omega])
        (by simpa [R,bc] using split n hn)
      exact ⟨bc c,h.trans (by rw [pow_succ,mul_assoc]; gcongr)⟩
  obtain ⟨b,h⟩ := aux _ le_rfl
  refine ⟨b,?_⟩
  rwa [s.mask_congr (Q := fun i => Q i (b i)) (P := R L.last b)
    (fun j hj => by simp [R,hj])] at h

end Line.Sequence
end

theorem InLine.extract (s : InLine D M L) (Q : Hy (ℕ → Bool → Screen))
    (split : ∀ i : Hy ℕ, Ev (i < L.last) → Ev (Split (P i) (Q i false) (Q i true))) :
    ∃ b : Hy (ℕ → Bool),
      ‖D.read (M * L.mask P)‖ ≲[sub] ‖D.read (M * L.mask (fun i => Q i (b i)))‖ := by
  have e : Ev (∀ i, i < L.last → Split (P i) (Q i false) (Q i true)) :=
    ev_forall.mpr fun i => ev_imp.mpr (split i)
  obtain ⟨b,h⟩ := ev_exists.mp (filter_all _ => (¡s.seq).extract M P Q ¡e)
  exact ⟨b,.trans (.of_le (.of_forall (norm_nonneg _)) h)
    (.mul_left ((s.std.map (fun n => (2:ℝ)^n)).level_bound.mono level_le_sub) .rfl)⟩

/-! ## Running through -/

namespace Line

/-- Start with the field after passage 0. -/
def run (L : Line) (P : Drapes) (g : Msg) : ℕ → Msg :=
  Nat.rec g (fun i => (P i).sendOn (L.via (i+1)))

end Line

/-- Propagating one step of an estimate. -/
structure LinkOK (c c' : Hy Crossing) (P : Hy Screen) (A B : Hy ℝ) : Prop where
  joins : Ev (P.Joins c.dst c'.src c.η c'.η)
  price : ∃ k Y q : Hy ℝ, Pitch k c'.K ∧ Surface c'.K Y P.χ P.Ψ ∧ A*q ≲[sub] B ∧
    ∀ v : Hy ℝ, Paid c' P k Y v q

/-- Costs at outputs of passages (scale can be multiplied). -/
structure Fare (L : Hy Line) (P : Hy Drapes) (B : Hy (ℕ → ℝ)) : Prop where
  moderate {i : Hy ℕ} : Ev (i ≤ L.last) → B i ≐[powb] 1
  link {i : Hy ℕ} : Ev (i < L.last) →
    LinkOK (L.via i) (L.via (i+1)) (P i) (B i) (B (i+1))

omit [Scale] [Gait] in
theorem through {p : Hy ℕ → Prop} (loc : Local YY p) {n : Hy ℕ} (std : Std YY n)
    (zero : p 0) (step : ∀ i : Hy ℕ, Ev (i < n) → p i → p (i+1))
    {i : Hy ℕ} (hi : Ev (i ≤ n)) : p i := by
  have l : Local YY (fun i : Hy ℕ => Ev (i ≤ n) → p i) := by show_local [loc]
  exact l.induction (fun _ => zero)
    (fun j _ h hj => step j hj (h (hj.mono Nat.le_of_succ_le))) i (std.of_le hi) hi

variable {B : Hy (ℕ → ℝ)} {g : Hy Msg}

namespace Fare
omit [Gait]
variable (h : Fare L P B)
include h

theorem mul {c : Hy ℝ} (m : c ≐[powb] 1) : Fare L P (fun i => c*B i) where
  moderate hi := by ugrow [m,h.moderate hi]
  link hi :=
    let ⟨j,k,ys,q,pk,s,b,p⟩ := h.link hi
    ⟨j,k,ys,q,pk,s,by ugrow [b],p⟩

theorem run [Fact Scale.Ok] (std : Std YY L.last)
    (spool : ∀ i : Hy ℕ, Ev (i ≤ L.last) → SpoolOK (L.via i).image.B)
    (seed : Clear g (B 0)) (hi : Ev (i ≤ L.last)) :
    Clear (L.run P g i) (B i) := by
  refine through (p := fun i => Clear (L.run P g i) (B i)) (by show_local) std seed ?_ hi
  intro j hj ih
  obtain ⟨_,_,_,pk,s,b,p⟩ := (h.link hj).price
  exact (ih.sendOn pk (spool _ hj) s (h.moderate (hj.mono le_of_lt)) p).mono b

end Fare

section
omit [Gait]

theorem Scheduled.clip_congr {j : Hy ℕ} {c : Hy Crossing} {l l' : Hy Clip}
    (a : Scheduled D M c i j l) (e : Ev (l = l')) :
    Scheduled D M c i j l' where
  toScoped := a.toScoped
  masks := by
    filter_upwards [a.masks,e] with _ h e
    rwa [← e]
  clip := by
    filter_upwards [a.clip,e] with _ h e
    rwa [← e]

theorem Carries.clip_congr {c : Hy Crossing} {l l' : Hy Clip}
    (a : Carries D M c i l g) (e : Ev (l = l')) :
    Carries D M c i l' g :=
  (show Local YY (fun l => Carries D M c i l g) from by show_local).congr e |>.mp a

end

variable [Clock] [Drum] [EngineTheory] [TestAPI]

namespace InLine

variable (s : InLine D M L) (d : Draped L P) (h : Fare L P B) (a : Stitch D M)
include s d h a

theorem run
    (c : Carries D (M*L.mask P) (L.via 0) (L.cut 1) (L.clip P 0) g)
    (seed : Clear g (B 0)) (hi : Ev (i ≤ L.last)) :
    Carries D (M*L.mask P) (L.via i) (L.cut (i+1)) (L.clip P i) (L.run P g i) ∧
      Clear (L.run P g i) (B i) := by
  let : Fact Scale.Ok := ⟨a.ok⟩
  have cl (j : Hy ℕ) (hj : Ev (j ≤ L.last)) :=
    h.run s.std (fun _ hi => (s.placed hi).spool) seed hj
  refine ⟨through (p := fun i => Carries _ _ (L.via i) (L.cut (i+1)) (L.clip P i)
    (L.run P g i)) ?_ s.std c ?_ hi, cl i hi⟩
  · show_local
  intro j hj car
  have e : Ev (L.clip P j = (P j).clip) := hj.mono (fun hj => ite_eq_left hj)
  obtain ⟨joins,_,_,_,_,sf,_⟩ := h.link hj
  have hj' := hj.mono le_of_lt
  exact (car.clip_congr e).sendOn ((s.sched d hj').clip_congr e) joins sf (cl j hj')
    (h.moderate hj').1 (s.stitch d a) (s.sched d hj)

/-- Price the masked contribution, with two exterior segments. -/
theorem across
    (l : Cut D (L.cut 0)) (r : Piece D (L.cut (L.last+1)) D.G.hi)
    (entry : (L.via 0).D * (L.via 0).K ≲[sub] B 0)
    {ext : Hy (V 3 → V 3)} (p : Port (L.via 0).src (L.via 0).η ext) :
    ‖D.read (M*L.mask P)‖ ≲[sub]
      D.rent (L.cut (L.last+1)) D.G.hi * (D.rent D.G.lo (L.cut 0) * B L.last) := by
  have st := s.stitch d a
  obtain ⟨g,c,b⟩ := st.firstPass p (s.sched d (.of_forall (Nat.zero_le _))) l
  have fare := h.mul (a.rent_moderate l)
  have hi : Ev (L.last ≤ L.last) := .of_forall le_rfl
  obtain ⟨car,cl⟩ := s.run d fare a c (b.mono (by ugrow [entry])) hi
  have cut : Cut D (L.cut L.last) := by
    filter_upwards [l,s.seq] with _ l seq
    have r := (seq.slot _ le_rfl).piece.2
    exact ⟨le_rfl,l.2.1.trans_le (seq.cut_le (Nat.zero_le _) (Nat.le_succ _)),
      r.1.le.trans r.2⟩
  exact st.exterior (s.sched d hi).cut r ((s.sched d hi).bound_sample st cut car
    (fare.moderate hi).2 cl.val)

end InLine

def Line.full [UIdx] (L : Line) (P : Drapes) (F : CFld) : Msg :=
  L.run P ((L.via 0).burst F) L.last

theorem InLine.wire (s : InLine D M L) (d : Draped L P) (h : Fare L P B) (a : Stitch D M)
    (l : Ev (L.cut 0 = D.G.lo)) (r : Ev (L.cut (L.last+1) = D.G.hi))
    (entry : (L.via 0).D * (L.via 0).K ≲[sub] B 0)
    {ext : Hy (V 3 → V 3)} (p : Port (L.via 0).src (L.via 0).η ext)
    (lit : Lit D (L.via 0))
    (rad : Radius (L.via L.last).η) (dst : SharpFace (L.via L.last).dst)
    (hx : ‖D.b'.x - (L.via L.last).dst.center‖ ≺[Budget.level YY] 1) :
    Receives D (M*L.mask P) (L.via L.last).dst (L.full P D.Y) := by
  let : Fact Scale.Ok := ⟨a.ok⟩
  have st := s.stitch d a
  have fst := s.sched d (i := 0) (.of_forall (Nat.zero_le _))
  obtain ⟨c,b⟩ := lit.burst p st (j := L.cut 1) ⟨⟨by
    filter_upwards [fst.slot,l] with _ h l
    rwa [← l],fst.ready⟩,fst.masks,fst.clip⟩
  obtain ⟨car,cl⟩ := s.run d h a c (b.mono entry) (.of_forall le_rfl)
  exact car.receives (r.mono fun r => ⟨ite_eq_right (lt_irrefl _),r⟩) rad dst st hx cl

end

/-! ## Clearance

Viable traces passing close (in phase space) at both ends of a
passage, with frequency in range at entry, clear the trims.
Conversely traces passing the trim at entry are close in phase
space there (up to standard tolerance specified).
-/

open scoped Ultra.LocalTools

open Ultra Param Pass Ch Set Geo Bichar

local notation "ly" => Budget.level YY

/-- Center and spatial momentum. -/
def focus (f : Face) : Phase :=
  (sp f.center, covGrad f (f.center 0) (sp f.center))

/-- Stamp agrees with the lift of the focus to the cone. -/
@[mk_iff]
structure LitFace (m : Hy Met) (f : Hy Face) : Prop where
  nz : Ev ((focus f).2 ≠ 0)
  stamp : (onRay m (f.center 0) (focus f)).gap f.stamp ≺[ly] 1

@[local_rule] theorem local_litFace :
    Local YY (fun p : Hy (Met × Face) => LitFace p.1 p.2) := by
  simp_rw [litFace_iff]
  show_local

variable {m : Hy Met} {f : Hy Face} {o : Hy ℝ}

namespace Slope

variable (h : SharpFace f)
include h

theorem diff :
    OnPatch YY f.center (fun x => Ev (DifferentiableAt ℝ f.phase x)) :=
  h.phase.mono fun _ j =>
    (j.of_le (j := 1) (.of_forall (giant_pos _))).cd.mono
      fun h => h.differentiableAt (by simp)

theorem jet : OnPatch YY f.center (fun x => JetAt ly 1 1 f.slope x) :=
  h.phase.mono fun _ j => .pi fun _ => (j.of_le
    ((Std.const (k := 0) 1).lt_giant (by decide))).pd _

theorem freq : OnPatch YY f.center (fun x =>
    ‖sp (f.slope x)‖ ≐[ly] 1 ∧ ‖f.slope x‖ ≐[ly] 1) :=
  ((h.covGrad.and (diff h)).and (jet h)).mono fun x ⟨⟨m,d⟩,j⟩ => by
    have : ‖sp (f.slope x)‖ ≐[ly] 1 := by
      uswap m
      exact d.mono fun d => congrArg _ (f.covGrad_eq d)
    exact ⟨this,j.val,this.2.trans (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (norm_sp_le _)))⟩

theorem lip {x y : Hy (V 4)} (hx : ‖x-f.center‖ ≺[ly] 1) (hy : ‖y-f.center‖ ≺[ly] 1) :
    ‖f.slope x - f.slope y‖ ≲[ly] ‖x-y‖ :=
  halo_lipschitz (fun _ => (jet h).halo) hx hy

theorem near [Scale] {q : Hy Face} {a : Hy ℝ} (b : SharpFace q)
    (n : NearFace f q a) (ha : hh ^ a ≺[sub] 1) :
    ‖f.slope f.center - q.slope f.center‖ ≲[sub] hh ^ a := by
  have j : JetAt sub 0 (hh ^ a)
      (fun x i => pd i (f.phase - q.phase) x) f.center :=
    .pi fun _ => (n.phase.center.of_le (.of_forall (giant_pos _))).pd _
  uswap j.val
  filter_upwards [(diff h).center,(diff b).halo (n.center_small ha)] with _ hf hb
  exact congrArg _ (funext fun _ => pd_sub hf hb)

end Slope

namespace LitFace

variable [Scale]

theorem of_optic (med : Medium o m) (t : NearTime o (f.center 0))
    {q : Hy Face} {a : Hy ℝ}
    (opt : Optic m q) (b : SharpFace q)
    (h : SharpFace f) (n : NearFace f q a) (ha : hh ^ a ≺[sub] 1) :
    LitFace m f := by
  let x : Hy (V 4) := f.center
  let p : Hy Phase := (sp x,covGrad q (x 0) (sp x))
  have near := n.center_small ha
  have e : Ev ((onRay m (x 0) p).k = q.slope x) := by
    obtain ⟨r,s,h⟩ := opt
    filter_upwards [h,(Slope.diff b).halo near,med.regular t,OnPatch.small_lt near s h.left]
      with _ h d a l
    have op := h.2 x l.le
    have w : Wav (m x) (q.slope x) := ⟨op.1,op.2⟩
    change wav (m (tx (x 0) (sp x))) (covGrad _ _ _) = _
    rw [tx_sp,q.covGrad_eq d]
    exact (w.eq a.sliced).symm
  have al : Alike .fine (focus f) p :=
    ⟨.refl _,Like.of_close h.covGrad.center.2 (by
      change ‖covGrad f (x 0) (sp x) - covGrad q (x 0) (sp x)‖ ≺[ly] 1
      ugrow [(n.covGrad h b ha).center,ha,level_le_sub])⟩
  refine ⟨al.left,Glint.trans (al.glint med t (Close.refl _)) (Glint.mk ?_ ?_)⟩
  · exact Close.of_eq (.of_forall (tx_sp _))
  · apply Dust.Has.axisErr
    apply Like.dirErr
    apply Like.symm
    refine Like.of_close (Slope.freq h).center.2.2 (Close.trans ?_ (Close.of_eq e).symm)
    change ‖f.slope x - q.slope x‖ ≺[ly] 1
    ugrow [Slope.near h b n ha,ha,level_le_sub]

theorem switch {m' : Hy Met} (h : LitFace m f) (v : Meet .fine o m m')
    (t : NearTime o (f.center 0)) :
    LitFace m' f where
  nz := h.nz
  stamp := (v.glint t h.nz).symm.trans h.stamp

theorem sight (h : LitFace m f) (med : Medium o m)
    (t : NearTime o (f.center 0)) {s : Hy ℝ} {p : Hy Phase} (nz : Ev (p.2 ≠ 0))
    (gap : (onRay m s p).gap f.stamp ≺[ly] 1) :
    sightGap f p ≺[ly] 1 := by
  have g : Glint .fine (onRay m (f.center 0) (focus f)) (onRay m s p) :=
    Glint.trans h.stamp (Glint.symm gap)
  obtain ⟨r,rp,a⟩ := g.restore med t h.nz nz
  exact a.normed.trans (Close.of_eq (rp.mono fun h => normed_rescale h p)) |>.symm.tiny

end LitFace

theorem dirErr_smul_right (x y : V 4) {r : ℝ} (hr : 0 < r) :
    dirErr x (r • y) = dirErr x y := by
  rw [dirErr,dirErr,norm_smul,Real.norm_of_nonneg hr.le,mul_inv_rev,
    smul_smul,mul_assoc,inv_mul_cancel₀ hr.ne',mul_one]

theorem glint_normed {s : Hy ℝ} (p : Hy Phase) :
    Glint .fine (onRay m s p) (onRay m s (normed p)) := by
  refine Glint.mk (.refl _) ?_
  apply Dust.Has.axisErr
  change Close .fine _ _
  apply Close.of_eq
  exact .of_forall fun {_} => by
    obtain ⟨r,rp,h⟩ := exists_rescale p
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    change dirErr (cov m s p) (cov m s (normed p)) = 0
    rw [h,Geo.cov_rescale _ _ _ _ rp.le, dirErr_smul_right _ _ rp, dirErr,sub_self,norm_zero]

/-- Resolution of gap on the cone from spatial aperture. -/
def Resolves (m : Met) (f : Face) (ε ζ : ℝ) : Prop :=
  ∀ p, sightGap f p ≤ 2*ε → (onRay m (f.center 0) p).gap f.stamp ≤ ζ

theorem LitFace.resolves [Scale] {ζ : Hy ℝ} (h : LitFace m f)
    (med : Medium o m) (t : NearTime o (f.center 0))
    (std : Std YY ζ) (pos : Ev (0 < ζ)) :
    ∃ ε : Hy ℝ, Std YY ε ∧ Ev (0 < ε) ∧ Ev (Resolves m f ε ζ) := by
  obtain ⟨r,_,sr,_,pr,g⟩ := OnPatch.uniform (k := YY) (d := sightGap f)
    (p := fun p => (onRay m (f.center 0) p).gap f.stamp ≤ ζ) (a := fun _ => 1) (by
      intro p hp
      have c : Close .fine (normed p) (normed (focus f)) := hp
      have a : Alike .fine (normed (focus f)) (normed p) :=
        ⟨c.symm.fst,.of_close (unit_norm (h.nz.mono fun n => rad_normed n)).2 c.symm.snd⟩
      have g : Glint .fine (onRay m (f.center 0) p) f.stamp :=
        (glint_normed p).trans ((a.glint med t (.refl _)).symm.trans
          ((glint_normed _).symm.trans h.stamp))
      exact ⟨(OnPatch.small_lt g.tiny std pos).mono le_of_lt,.refl _⟩)
  refine ⟨_,sr.map (·/2),pr.mono (fun p => half_pos p),g.mono fun g p hp =>
    (g p ?_).1⟩
  rw [abs_of_nonneg (show 0 ≤ sightGap f p from norm_nonneg _)]
  linarith only [hp]

variable [Scale] [Clock] [Drum] [Gait]
variable {D : Hy Shot} {T : Hy Trace}

/-- Clearance criterion for a sample near a face. -/
def TouchSight (f : Hy Face) : Prop :=
  ∀ {s : Hy ℝ} {p : Hy Phase}, Ev (p.2 ≠ 0) →
    (onRay g₀ s p).gap f.stamp ≺[ly] 1 → sightGap f p ≺[ly] 1

omit [Scale] [Gait] in
@[local_rule] theorem local_touchSight : Local YY TouchSight := by show_local

namespace Sample

variable {t : Hy ℝ} {p : Hy Phase} (h : Sample T t p) (v : Viable D T)
include h v

theorem alike : Alike .fine p (T.f t) :=
  .of_err_at (v.travels.follows.pos h.at_time) (h.same v).2 (h.tiny v)

theorem sight (tf : TouchSight f) (gap : (T.f.beam g₀ t).gap f.stamp ≺[ly] 1) :
    sightGap f p ≺[ly] 1 :=
  (h.alike v).normed.trans (show Close .fine _ _ from tf (h.alike v).right gap) |>.tiny

theorem resolves {ε ζ : Hy ℝ} (st : Std YY ε) (po : Ev (0 < ε))
    (r : Ev (Resolves g₀ f ε ζ))
    (s : Ev (sightGap f p ≤ ε)) (ht : Ev (t = f.center 0)) :
    Ev ((T.f.beam g₀ t).gap f.stamp ≤ ζ) := by
  filter_upwards [OnPatch.small_lt (h.alike v).normed.symm.tiny st po,r,s,ht] with _ e r s ht
  change (onRay g₀ t (T.f t)).gap _ ≤ _
  rw [ht] at e ⊢
  apply r
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add e.le s)

end Sample

/-- Comparable, up to factor R (for positive arguments). -/
def Factor (R x y : ℝ) : Prop := x ≤ R*y ∧ y ≤ R*x

section
omit [Scale] [Clock] [Drum] [Gait]

namespace Factor

variable {x y z R S : ℝ}

theorem symm (h : Factor R x y) : Factor R y x := ⟨h.2,h.1⟩

theorem join (h : Factor R x y) (g : Factor S y z) (r : 0 ≤ R) (s : 0 ≤ S) :
    Factor (R*S) x z :=
  ⟨h.1.trans (by rw [mul_assoc]; gcongr; exact g.1),
   g.2.trans (by rw [mul_comm R S,mul_assoc]; gcongr; exact h.2)⟩

theorem band (h : Factor R x y) (r : 0 < R) : x ∈ Icc (y/R) (R*y) :=
  ⟨(div_le_iff₀' r).mpr h.2,h.1⟩

end Factor
end

omit [Scale] [Clock] [Drum] [Gait] in
theorem factor_two {E : Type*} [SeminormedAddCommGroup E] {x y : Hy E}
    (h : ‖x-y‖ ≺[ly] ‖y‖) :
    Ev (Factor 2 ‖x‖ ‖y‖) := by
  have e : Ev (2*‖x-y‖ ≤ ‖y‖) := by ugrow [h]
  filter_upwards [e] with _ e
  constructor <;> linarith only [e, norm_nonneg y, abs_le.mp (abs_norm_sub_norm_le x y)]

/-! ## Aligning the gates -/

theorem Viable.drift (v : Viable D T) (m : Timed D) (i : Hy ℕ) :
    Snug (T.g.time i) (D.G.time i) := by
  by_cases l : Ev (i = D.G.lo)
  · refine Snug.trans (Snug.of_eq ?_) ((Snug.trans v.src.time m.srcTime).trans
      (Snug.of_eq (l.mono fun l => by rw [l]; rfl)))
    exact filter_all _ => by rw [¡l,← ¡v.lo]; rfl
  by_cases r : Ev (i = D.G.hi)
  · refine Snug.trans (Snug.of_eq ?_) ((Snug.trans v.tgt.time m.dstTime).trans
      (Snug.of_eq (r.mono fun r => by rw [r]; rfl)))
    exact filter_all _ => by rw [¡r,← ¡v.hi]; rfl
  apply Snug.of_eq
  filter_upwards [ev_not.mpr l,ev_not.mpr r,v.grid] with _ l r e
  rw [e,Grid.ends_time,ite_eq_right l,ite_eq_right r]

section
omit [Scale] [Gait]

namespace Trace

variable [UIdx]

/-- Mixed coordinate used at a trace step. -/
abbrev point (T : Trace) (n : ℕ) := (T.q n).1
abbrev freq (T : Trace) (n : ℕ) := (T.p n).2

end Trace

/-- Gate geometry at a slotted trace piece with endpoint time offsets. -/
structure Ports [UIdx] (T : Trace) (c : Crossing) (a b : ℝ) : Prop where
  gate : ∀ n ∈ c.G.steps, c.gate a b n (T.point n) (T.freq n)
  trim : ∀ n ∈ c.G.steps,
    c.trim c.image a b n (T.point n) (T.freq n) = T.test c.image.m n
  left :
    c.leftGap a b (T.point c.G.lo) (T.freq c.G.lo) = sightGap c.src (T.p c.G.lo)
  right :
    c.rightGap a b (T.point c.edge) (T.freq c.edge) = sightGap c.dst (T.q c.edge)

namespace Slotted

variable {D : Shot} {c : Crossing} {i j n : ℕ} (s : Slotted D c i j)
include s

omit [Clock] [Drum] in
theorem lo : c.G.lo = i := by rw [s.grid]; rfl

omit [Clock] [Drum] in
theorem bot : c.G.lo ∈ c.G.steps := by rw [s.grid]; exact Finset.mem_Ico.mpr ⟨le_rfl,s.piece.2.1⟩

omit [Clock] [Drum] in
theorem step (h : n ∈ c.G.steps) : n ∈ D.G.steps :=
  D.G.sub_steps_mono _ _ s.piece.1 s.piece.2.2 (s.grid ▸ h)

theorem ports [UIdx] {T : Trace} (g : T.g = D.G.ends T.s T.t)
    (w : WalkOK g₀ D.F 1 true T.g T.w) {a b : ℝ}
    (ha : c.src.center 0 + a = T.g.time i) (hb : c.dst.center 0 + b = T.g.time j) :
    Ports T c a b := by
  have site {n : ℕ} (h : n ∈ c.G.steps) : n ∈ T.g.steps := by rw [g]; exact s.step h
  have time {n : ℕ} (h : i ≤ n) (h' : n ≤ j) : (c.grid a b).time n = T.g.time n := by
    rw [Scan.grid,Grid.ends_time,s.grid,Grid.sub_lo,Grid.sub_hi,Grid.sub_time,ha,hb]
    split_ifs with e e
    · rw [e]
    · rw [e]
    have := s.piece.1
    have := s.piece.2.2
    rw [g,Grid.ends_time,ite_eq_right (by omega),ite_eq_right (by omega)]
  have times {n : ℕ} (h : n ∈ c.G.steps) :
      (c.grid a b).time n = T.g.time n ∧ (c.grid a b).time (n+1) = T.g.time (n+1) := by
    rw [s.grid] at h
    obtain ⟨hn,hj⟩ := Finset.mem_Ico.mp h
    exact ⟨time hn hj.le,time (Nat.le_succ_of_le hn) hj⟩
  constructor
  · intro n h
    have e : c.imp = D.G.pulse true i := by simp [s.imp,Grid.pulse]
    have pulse : c.G.pulse c.imp n = T.g.pulse true n := by
      rw [e,g,s.grid]
      exact D.G.sub_pulse true _ _ s.piece.1 (s.grid ▸ h)
    rw [Scan.gate,s.sym,pulse,(times h).1,(times h).2]
    exact w.gate n (site h)
  · intro n h
    rw [Scan.trim,(times h).1,(times h).2]
    rfl
  · dsimp only [Scan.leftGap]
    rw [s.sym,(times s.bot).1,(times s.bot).2]
    exact congrArg _ (Prod.ext (w.pos _ (site s.bot)).symm rfl)
  · dsimp only [Scan.rightGap]
    rw [s.sym,(times s.edge).1,(times s.edge).2]
    exact congrArg _ (Prod.ext rfl (w.mom _ (site s.edge)).symm)

end Slotted
end

/-- How close is close. R is frequency allowance at entry;
ζ spatial-phase-space resolution at entry (for exclusivity). -/
@[mk_iff]
structure Clearance (c : Hy Crossing) (R ζ : Hy ℝ) : Prop where
  port : ∃ e : Hy (V 3 → V 3), Port c.src c.η e
  left : TouchSight c.src
  right : TouchSight c.dst
  pos : Ev (0 < R)
  info : ∃ ε : Hy ℝ, Std YY ε ∧ Ev (0 < ε) ∧
    Ev (Resolves g₀ c.src ε ζ) ∧ ImageOK c.toScan ε (2*R) c.η c.image

omit [Gait] in
@[local_rule] theorem local_clearance :
    Local YY (fun p : Hy (Crossing × ℝ × ℝ) => Clearance p.1 p.2.1 p.2.2) := by
  simp_rw [clearance_iff]
  show_local

namespace Viable

variable {c : Hy Crossing} {i j : Hy ℕ} {R ζ : Hy ℝ}
    (v : Viable D T) (s : Ev (Slotted D c i j))
include v s

theorem arrive :
    Sample T (T.g.time i) (T.p c.G.lo) :=
  (v.p (s.mono fun s => s.step s.bot)).time (s.mono fun s => by rw [s.lo])

theorem depart :
    Sample T (T.g.time j) (T.q c.edge) :=
  (v.q (s.mono fun s => s.step s.edge)).time (s.mono fun s => by
    have := s.piece.2.1
    rw [Crossing.edge,s.grid,Grid.sub_hi,Nat.sub_add_cancel (by omega)])

variable (tm : Timed D)
include tm

theorem ports :
    ∃ a b : Hy ℝ, a ≺[ly] 1 ∧ b ≺[ly] 1 ∧ Ev (Ports T c a b) :=
  ⟨_,_,v.drift tm i,v.drift tm j,filter_all _ => (¡s).ports ¡v.grid ¡v.walk
    (by rw [(¡s).start]; ring) (by rw [(¡s).stop]; ring)⟩

variable (h : Clearance c R ζ)
include h

theorem cleared
    (gl : (T.f.beam g₀ (T.g.time i)).gap c.src.stamp ≺[ly] 1)
    (gr : (T.f.beam g₀ (T.g.time j)).gap c.dst.stamp ≺[ly] 1)
    (k : Ev (Factor R (T.f.freq (T.g.time i)) c.K)) :
    Ev (T.cleared c) := by
  obtain ⟨_,_,_,_,im⟩ := h.info
  obtain ⟨_,_,ha,hb,p⟩ := v.ports s tm
  have op := im.opens ha hb
  have l := v.arrive s
  have L := op.in_full _ _ (filter_all _ => (¡p).gate _ (¡s).bot)
    (by uswap (l.sight v h.left gl); exact p.mono fun p => p.left.symm)
    (by
      filter_upwards [factor_two (l.momentum v),k,h.pos] with _ e k r
      exact (e.join k (by norm_num) r.le).band (mul_pos (by norm_num) r))
  have R := op.out_full _ _ (filter_all _ => (¡p).gate _ (¡s).edge)
    (by uswap ((v.depart s).sight v h.right gr); exact p.mono fun p => p.right.symm)
  filter_upwards [L,R,p,im.middle] with _ L R p mid
  intro n hn
  by_cases l : n = c.G.lo
  · rw [← p.trim n hn,l]
    exact L
  by_cases r : n = c.edge
  · rw [← p.trim n hn,r]
    exact R
  rw [Trace.test,mid _ l r]
  rfl

theorem resolved (a : Ev (T.admitted c)) (left : Ev (D.G.lo < i)) :
    Ev ((T.f.beam g₀ (T.g.time i)).gap c.src.stamp ≤ ζ) := by
  obtain ⟨_,std,pos,r,im⟩ := h.info
  obtain ⟨_,_,ha,hb,p⟩ := v.ports s tm
  refine (v.arrive s).resolves v std pos r ?_ ?_
  · have k := (im.opens ha hb).in_only _ _ (filter_all _ => (¡p).gate _ (¡s).bot) (by
      filter_upwards [p,a,s] with _ p a s
      rw [p.trim _ s.bot]
      exact a _ s.bot)
    filter_upwards [p,k] with _ p k
    rwa [← p.left]
  · have u := v.inner (filter_all _ =>
      show i ∈ Ioo _ _ from ⟨¡left,(¡s).piece.2.1.trans_le (¡s).piece.2.2⟩)
    exact filter_all _ => (¡u).trans (¡s).start.symm

end Viable

namespace Clearance
omit [Gait]

variable {c : Hy Crossing} {R ζ : Hy ℝ}

theorem obtain_image {S : Hy Scan} {extra : Hy Image → Prop}
    (h : Imprints S extra) (src : SoftFace S.src)
    (med : Medium o g₀) (l : NearTime o (S.src.center 0)) (r : NearTime o (S.dst.center 0))
    (a : LitFace g₀ S.src) (b : LitFace g₀ S.dst)
    (rr : Radius R) (rz : Radius ζ) :
    ∃ p : Hy (Image × ℝ), Clearance ⟨S,p.1,p.2⟩ R ζ ∧ extra p.1 := by
  have : Fact Scale.Ok := ⟨med.ok⟩
  obtain ⟨ε,st,pos,res⟩ := a.resolves med l rz.std rz.pos
  obtain ⟨_,s,p,w⟩ := h st pos (rr.std.map (2*·)) (rr.pos.mono (mul_pos zero_lt_two))
  obtain ⟨η,_,port,le⟩ := exists_port src ⟨s,p⟩
  obtain ⟨I,im,x⟩ := w port.std (filter_all _ => ⟨¡port.pos,¡le⟩)
  exact ⟨(I,η),⟨⟨_,port⟩,fun nz => a.sight med l nz,fun nz => b.sight med r nz,
    rr.pos,ε,st,pos,res,im⟩,x⟩

variable (h : Clearance c R ζ)
include h

theorem radius : Radius c.η := let ⟨_,p⟩ := h.port; p.toRadius

theorem ready : ∃ ε W, ImageOK c.toScan ε W c.η c.image :=
  let ⟨_,_,_,_,q⟩ := h.info; ⟨_,_,q⟩

theorem spool : SpoolOK c.image.B := let ⟨_,_,q⟩ := h.ready; q.spool

end Clearance

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths
