module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Board
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Easel.EaselMethod
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.EdgeDefect

/-!
# Critical edge and cohomology of fixed-tuple models

Outputs `Board.disk`, `Board.laurent`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open Function Finset DC
open scoped Classical
open Easel

namespace Radial

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]
  {ι : Type} [Fintype ι] (D : Radial E X ι)
  (b : ι → ℝ)

/-- At one edge. -/
private theorem critical [DecidableEq ι] (broad : D.Broad)
    (pos : ∀ k, 0 < b k) {i j} (ne : i ≠ j) :
    let q := Layers (D.part (bed b {i,j}))
      (D.part (bed b {i}) ⊔ D.part (bed b {j}) ⊔ D.K i j (b i+b j))
    Solid q ∧ wt q = wt (D.part (bed b ∅)) := by
  let T : Twin D := ⟨i,j,ne,0,0,b i,b j,pos i,pos j,broad⟩
  let S : Finset ι := {i,j}
  have iS : i ∈ S := by simp [S]
  have jS : j ∈ S := by simp [S]
  have left : bed b S ∩ T.left = bed b {j} :=
    bed_insert (by simpa)
  have right : bed b S ∩ T.right = bed b {i} := by
    rw [show S = {j,i} from pair_comm ..]
    exact bed_insert (by simpa using ne.symm)
  have overlap : bed b S ∩ T.overlap = bed b ∅ := by
    rw [Twin.overlap, ← Set.inter_assoc,left]
    simpa using bed_insert (b := b) (notMem_empty j)
  have ker : T.kernel (bed b S) =
      D.part (bed b {i}) ⊔ D.part (bed b {j}) ⊔ D.K i j (b i+b j) := by
    rw [Twin.kernel,T.tails_part,left,right,sup_comm (D.part _)]
  dsimp only
  rw [← ker, ← overlap]
  refine T.formula ?_ ?_ (total (ι := ι) 0) (total b + 1) ?_
  · exact ⟨fun _ _ => (D.bed_honors iS jS ..).keeps,fun _ _ => (D.bed_honors jS iS ..).keeps⟩
  · intro a
    have z : bed b S ∩ high total a ⊆ beam i j (a - rest i j b) 0 := by
      rintro p ⟨hp,ha⟩
      have rest' (k) (hk : k ∈ aside univ i j) : 0 ≤ p k ∧ p k < b k :=
        mem_base.mp (hp k (by
          obtain ⟨ki,kj,_⟩ := mem_aside.mp hk; simp [S,ki,kj]))
      refine ⟨?_,fun k hk => (rest' k hk).1⟩
      have h : rest i j p ≤ rest i j b := subtotal_mono _ (fun k hk => (rest' k hk).2.le)
      change _ ≤ total p at ha
      rw [total_pair ne] at ha
      exact sub_le_iff_le_add.mpr (ha.trans (add_le_add le_rfl h))
    constructor
    · intro l w
      obtain ⟨q,hq⟩ := beam_bound i j (a - rest i j b) l w 0
      exact ⟨q,fun _ hp => hq ⟨z hp.1,hp.2⟩⟩
    · intro l w
      obtain ⟨q,hq⟩ := beam_bound j i (a - rest i j b) l w 0
      rw [beam_swap] at z
      exact ⟨q,fun _ hp => hq ⟨z hp.1,hp.2⟩⟩
  · rw [overlap]
    intro p hp
    have h (k) := mem_base.mp (hp k (notMem_empty _))
    exact ⟨total_mono (fun k => (h k).1),
      (total_mono (fun k => (h k).2.le)).trans_lt (lt_add_one _)⟩

end Radial

namespace Layers

variable {R : Type} [Ring R] {X : Type} [AddCommGroup X] [Module R X]
  {p q r k l n : Submodule R X}

private theorem defect (hp : p ≤ r) (hq : q ≤ r) (hk : k ≤ n) (hl : l ≤ n)
    (x : Layers r n) :
    jump le_rfl (show n ≤ p ⊔ q ⊔ n from le_sup_right) x = 0 ↔
      ∃ a b, jump hq hl b - jump hp hk a = x := by
  constructor
  · obtain ⟨x,rfl⟩ := proj_surj _ _ x
    rw [jump_proj,proj_zero]
    intro h
    obtain ⟨y,hy,z,hz,e⟩ := Submodule.mem_sup.mp h
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
    refine ⟨proj _ _ ⟨-a,p.neg_mem ha⟩,proj _ _ ⟨b,hb⟩,?_⟩
    rw [jump_proj,jump_proj,← map_sub,proj_eq,SModEq.sub_mem]
    change b - -a - x.val ∈ n
    change a + b + z = x.val at e
    rw [sub_neg_eq_add,add_comm b,← e]
    simpa using hz
  · rintro ⟨a,b,rfl⟩
    obtain ⟨a,rfl⟩ := proj_surj _ _ a
    obtain ⟨b,rfl⟩ := proj_surj _ _ b
    rw [map_sub,jump_jump,jump_jump,jump_proj,jump_proj,← map_sub,proj_zero]
    exact Submodule.mem_sup_left (Submodule.sub_mem _
      (Submodule.mem_sup_right b.prop) (Submodule.mem_sup_left a.prop))

end Layers

namespace Board

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]
  {ι : Type} [Fintype ι] {D : Radial E X ι}
  {J : Finset ℕ} (B : Board D J)
  {I V s t : Finset ℕ} {i j k : ℕ} {d : ℤ} {w v : ι → ℝ}
  {W : Ob E.R}

/-- Nominal coefficient length equals (or bounds) that of the
all-basic rectangle. -/
structure Size (W : Ob E.R) : Prop where
  stone : E.Stone W
  finite : E.length W < ⊤
  bound : wt (D.part (bed B.b ∅)) ≤ E.length W

private theorem filled_of_size (h : B.Size W) {Y : Ob E.R} (hy : E.Stone Y)
    (hwt : E.length Y = wt (D.part (bed B.b ∅))) : Filled W Y := by
  intro f inj
  have := Loc.of_stone hy
  have wt' : wt f.range = E.length W := E.length_range_of_injective f inj
  apply LinearMap.range_eq_top.mp
  refine (solid_range h.stone f).shut.eq_of_wt (by rw [wt']; exact h.finite) le_top ?_
  rw [wt',wt,E.length_top,hwt]
  exact h.bound

private theorem pair_filled (hw : B.Size W) (hij : i < j) (hi : i ∈ J) (hj : j ∈ J) :
    Filled W (((B.stencil B.b).cx ∅ {i,j}).H 2) := by
  let s : Finset ℕ := {i,j}
  have a : ({i} : Finset ℕ) ⊆ s := by simp [s]
  have b : ({j} : Finset ℕ) ⊆ s := by simp [s]
  have fi : Face J {i} := ⟨singleton_nonempty _,singleton_subset_iff.mpr hi⟩
  have fj : Face J {j} := ⟨singleton_nonempty _,singleton_subset_iff.mpr hj⟩
  have fs : Face J s := ⟨insert_nonempty .., insert_subset hi fj.sub⟩
  let k := B.row {i} ⊔ B.row {j} ⊔ B.kern B.b s
  let q := Layers (B.row s) k
  let Y := Ob.of E.R q
  let f : B.slot B.b s →ₗ[E.R] Y :=
    Layers.jump le_rfl (show B.kern B.b s ≤ k from le_sup_right)
  obtain ⟨g,hg⟩ := (B.stencil B.b).embed_edge hij fi fj fs f
    (fun x => Layers.defect (B.row_mono a) (B.row_mono b)
      (B.kern_mono a (fun _ _ => le_rfl)) (B.kern_mono b (fun _ _ => le_rfl)) x)
  have hq : Solid q ∧ wt q = wt (D.part (bed B.b ∅)) := by
    unfold q k s row seat kern
    rw [B.axes_insert,B.axes_singleton,B.axes_singleton,D.clique_pair]
    exact D.critical B.b B.broad B.pos (fun e => hij.ne (B.inj hi hj e))
  exact (B.filled_of_size hw (Y := Y) hq.1.stone hq.2).of_injective g hg

private theorem initial (hw : B.Size W) (many : 2 ≤ #J) :
    Profile W (B.stencil B.b).whole #J := by
  obtain ⟨i,j,hi,hj,hij⟩ := one_lt_card_iff.mp many
  wlog lt : i < j generalizing i j
  · exact this j i hj hi hij.symm (lt_of_le_of_ne (not_lt.mp lt) hij.symm)
  let V : Finset ℕ := {i,j}
  have sub : V ⊆ J := insert_subset hi (singleton_subset_iff.mpr hj)
  refine Profile.of_detect ((B.stencil B.b).restrict sub) ?_
    (fun d _ => (B.pair_quasi hij (by simp [V]) (by simp [V]) sub d).1)
  exact ⟨fun d h _ => Easel.van_above _ (by simp [V,hij]; omega),
    fun _ => B.pair_filled hw lt hi hj⟩

/-! ## Fixed-sector model criteria -/

/-- Disk model, imposing a quadrant. -/
abbrev diskModel : Easel E.R J := B.plain (quad 0)

theorem disk (W : Ob E.R) : Calculation W B.diskModel := by
  have van (d : ℤ) (h : 2 ≤ d) (lt : d+1 < #J) : B.diskModel.whole.Van d :=
    B.plain_van _ le_rfl (.inr (by omega)) (by omega)
  refine ⟨⟨fun d h => van d (by omega),?_⟩, fun d lt => B.plain_thin _ (by omega)⟩
  intro h f _ x
  have := van 2 (by omega) (by omega)
  exact ⟨0,Subsingleton.elim ..⟩

/-- Choose a cofinal sequence of widths. -/
def wide (n : ℕ) (k) := B.b k + n

theorem wide_zero : B.wide 0 = B.b := funext fun _ => by simp [wide]

theorem wide_mono : Monotone B.wide :=
  fun _ _ h _ => add_le_add le_rfl (Nat.cast_le.mpr h)

abbrev system (n) := B.stencil (B.wide n)

def step (n) : (B.system (n+1)).Pipe (B.system n) :=
  B.lower (B.wide_mono (Nat.le_succ n))

/-- A Laurent complex modeled by a clique inverse limit. -/
abbrev LaurentModel (A : Easel E.R J) := Easel.Limit A B.system B.step

theorem laurent (many : 2 ≤ #J) (hw : B.Size W) {A} (L : B.LaurentModel A) :
    Calculation W A := by
  have wide' (n) : B.b ≤ B.wide n :=
    B.wide_zero.ge.trans (B.wide_mono (Nat.zero_le n))
  refine Easel.Limit.calculation L ?_
    (fun n d lt => B.thin (wide' n) (by omega))
    (fun n s h => B.lower_surj (B.wide_mono (Nat.le_succ n)) s h)
    (fun n _ => B.lower_bij (B.wide_mono (Nat.le_succ n)) (wide' n))
  rw [system, B.wide_zero]
  exact B.initial hw many

end Board
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
