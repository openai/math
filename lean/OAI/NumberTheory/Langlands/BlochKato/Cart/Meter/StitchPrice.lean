module

public import OAI.NumberTheory.Langlands.BlochKato.Meter
public import OAI.NumberTheory.Langlands.BlochKato.StitchModel
public import OAI.NumberTheory.Langlands.CellFrame.FramePoint
import OAI.NumberTheory.Langlands.BlochKato.Cart.Meter.Still
import OAI.NumberTheory.Langlands.CellFlame
import OAI.NumberTheory.Langlands.BlochKato.Section.FramePaint
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Cargo
import OAI.NumberTheory.Langlands.CellFrame.FrameSpace

/-!
# D1–D6 centering for monochromatic stitches

Each stitch realizes a profile `f_j = (s - y_j) • a` in its
cells. Here `y` is the centered thermal dial on lane `a`.
We value the resulting model with (possibly) far insertions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam Descent Trace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} {F : Fam B.D}

namespace Cart.Meter

open Analysis.Langlands

variable [Scene F] [Gates F] {C : Cart F} (A : C.Meter)
variable [F.Sound] [BasicAPI]
lemma pin_twist (l : Stitch G C.Ext) {a} (ha : 0 ≤ B.rel a)
    (s : ℝ) (y : l.I → ℝ) (e : ∀ j, l.f j = (s - y j) • a) :
    l.model C.ext A.std =
      twist (-s • B.rel a) (C.ext.flame C.exact (B.rel a) (l.frame.point y)) := by
  have hx : (0 : Score C.Ext).Bounded := by simp
  have z := (C.ext.flame_glow C.exact A.std ha hx).unique (Glow.zero ha)
  have sp t : l.frame.Framed ((0 : Score C.Ext).ge t) := by
    change l.frame.Framed (if t ≤ 0 then ⊤ else ⊥)
    split
    · exact l.frame.framed_top
    · exact l.frame.framed_bot
  have v := C.ext.mix_flame l.frame A.std C.exact ha hx sp y
  rw [zero_add,z] at v
  change _ = twist _ (C.ext.flame _ _ (l.frame.score y))
  rw [v]
  have f d : twist d F.free = F.line d := by
    change twist _ (F.line 0) = _
    rw [F.basic.twist_line, add_zero]
  simp only [f]
  rw [Stitch.model]
  change _ = twist _ ((C.ext.framer l.frame A.std).panel (fun i => y i • B.rel a))
  rw [Framer.twist_panel _ F.hasTwists (fun _ _ => by rw [F.basic.twist_line,add_comm])]
  congr 1
  funext i
  rw [e,map_smul,sub_smul,neg_smul]
  abel

variable {l : Stitches G C.Ext} (hl : l.Valid) {a : l.ι → Age G}
variable (t : Tray (fun i => B.rel (a i))) (s : l.ι → ℝ)
variable (y : (i : l.ι) → (l.pin i).I → ℝ)
variable (center : ∀ i, ((l.pin i).frame.point (y i)).mean = 0)
variable (recipe : ∀ i j, (l.pin i).f j = (s i - y i j) • a i)
include A center recipe

omit [F.Sound] [BasicAPI] in
lemma mean_pin (i) : (l.pin i).mean = (s i) • a i := by
  have z := center i
  rw [CellFrame.mean_point] at z
  simp only [Stitch.mean, recipe, smul_smul, ← Finset.sum_smul,
    mul_sub, Finset.sum_sub_distrib, z, sub_zero]
  rw [← Finset.sum_mul, A.std.rk_sum,one_mul]

variable [AxisAPI] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI] [Fintype B.Bad]
include hl t
/-- Insert centered negative remote models. `w` is the meet of
the stitch model and these `v`; `r` describes their negative offset. -/
lemma stitch_meet {m v : Mint F} (hm : Coin m) (mc : ∀ p, rk (cash m p) = 0)
    (r : Bank B → ℝ) (vl : ∀ p, v p ≤ F.free)
    (shift : ∀ p, v p = twist (-r p • B.far p.1 p.2) (m p))
    {w} (glb : ∀ z, z ≤ w ↔ z ≤ l.model C.ext A.std ∧ ∀ p, z ≤ v p) :
    let D := B.rel l.mean + ∑ p, r p • B.far p.1 p.2
    w.Admissible ∧ w.charges = -B.D.deg D ∧
      C.price (fun i => B.rel (a i))
          (fun i => (l.pin i).frame.point (y i)) (cash m) =
        w.chi.toReal - B.form D := by
  intro D
  let d i := B.rel (a i)
  let x i := (l.pin i).frame.point (y i)
  have fx : Fine x := fun i => (l.pin i).frame.step _
  let h := Sum.elim (-s) (-r)
  let Y := Sum.elim (fun i => (l.pin i).model C.ext A.std) v
  have parts : ∀ j,
      Y j = twist (h j • (C.board d).d j) (C.chips d x m j)
    | .inl i => A.pin_twist _ (t.slot i).nonneg _ _ (recipe i)
    | .inr p => shift p
  have ew : w = load F.free Finset.univ Y := by
    apply eq_of_forall_le_iff
    intro z
    rw [glb, le_load, Stitches.le_model]
    simp [Sum.forall,Y,and_assoc]
  have p : Paste F.free Finset.univ (C.board d).d Y w := by
    rw [ew]
    apply load_paste (split C t)
    · intro j mem
      have n := (A.law t).mosaic (A.hit t fx hm) j mem
      rw [parts]
      exact n.2.trans (Near.step ((split C t).nonneg _ mem) _ _)
    · rintro (i|q) -
      · exact (hl.pins i).le_free _ _
      · exact vl q
  have z := A.moved t fx hm center mc h parts p
  have e : (∑ j, h j • (C.board d).d j) = -D := by
    rw [Fintype.sum_sum_type]
    change (∑ i, -s i • B.rel (a i)) + (∑ p, -r p • B.far p.1 p.2) = _
    simp only [D,Stitches.mean,A.mean_pin s y center recipe,map_sum,map_smul,neg_smul,
      Finset.sum_neg_distrib]
    abel
  dsimp only at z
  rw [e,map_neg,B.form_neg] at z
  exact ⟨z.1,z.2.1,eq_sub_of_add_eq z.2.2.symm⟩
lemma stitch :
    (l.model C.ext A.std).Admissible ∧
    (l.model C.ext A.std).charges = -B.D.deg (B.rel l.mean) ∧
    C.price (fun i => B.rel (a i))
        (fun i => (l.pin i).frame.point (y i)) 0 =
      (l.model C.ext A.std).chi.toReal - B.form (B.rel l.mean) := by
  have c : ∀ p : Bank B, rk (cash (fun _ => F.free) p) = 0 := by
    intro p
    rw [cash_free]
    change rk (0 : (F.farScope p.1 p.2).Room) = 0
    exact (F.valid_axisScope (B.far_nonneg p.1 p.2) F.free (B.deg_far_pos p.1 p.2)).rk_zero
  have z := A.stitch_meet hl t s y center recipe
    (Coin.base A.affine) c 0 (fun _ => le_rfl) (by simp)
    (fun _ => (and_iff_left_of_imp fun h _ => h.trans (l.le_free C.ext A.std)).symm)
  simpa using z

end Cart.Meter
end OAI.NumberTheory.Langlands.BlochKato
