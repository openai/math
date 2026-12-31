module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Stage
public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Mild

/-!
# The polygon condition at a stage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section _root_.MeasureTheory _root_.Topology Filter
open Transverse
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {p : Nat.Primes}
  {m : Mesh} {E : Type} [CompleteLattice E] [Ranked E]
  {P Q : Part E}
  {F : Fam B.D} {R : Radar F} {M : F.Model}

open Tilt

lemma Stencil.avg_nonneg (S : Stencil E) {f} (h : ∀ i, 0 ≤ f i) :
    0 ≤ S.avg f :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (S.nonneg i) (h i))

lemma Stencil.avg_div (S : Stencil E) (f) (c : ℝ) :
    S.avg (fun i => f i / c) = S.avg f / c := by
  simp only [div_eq_mul_inv,S.avg_scale]

namespace Stage
variable (a : Stage B p m P)

def charge (z : PhasePair G p) (v : Curve m) :=
  a.S.avg (fun i => ‖v - tune m (a.h z i)‖^2) / 2

def depth (z : PhasePair G p) (v : Curve m) (i) :=
  v + tune m (a.diff z i)

lemma depth_eval (z v i) (s : m.Index) :
    (a.depth z v i).eval s.val = v.eval s.val + a.diff z i s := by simp [depth]

def Bent (z : PhasePair G p) (v : Curve m) :=
  ∀ i, 0 ≤ (a.depth z v i).curv

def tab (z : PhasePair G p) (v : Curve m) :=
  a.S.avg (fun i => ‖a.depth z v i‖^2) / 2

def cell (F : Fam B.D) (b : Nib B) (z : PhasePair G p) (v : Curve m) (i) :=
  polygon p (a.depth z v i) (base F (a.d.val i + b))

def mask (g : Glass F E) (b : Nib B) (z : PhasePair G p) (v : Curve m) :=
  g.bracket a.S (a.cell F b z v)

lemma charge_nonneg (z v) : 0 ≤ a.charge z v :=
  div_nonneg (a.S.avg_nonneg (fun _ => sq_nonneg _)) (by norm_num)

lemma tab_nonneg (z v) : 0 ≤ a.tab z v :=
  div_nonneg (a.S.avg_nonneg (fun _ => sq_nonneg _)) (by norm_num)

lemma quiet (b z v i) : Quiet (a.cell F b z v i) :=
  (Quiet.base ..).poly ..

lemma mask_le (g : Glass F E) (b z v) : a.mask g b z v ≤ g.board a.d b :=
  g.bracket_mono (fun _ => polygon_le ..)

namespace Valid

variable {a} {H} (h : a.Valid H)
include h

lemma mono_depth (z) (hz : z ∈ H) (v) (s : m.Index) :
    Monotone (fun i => (a.depth z v i).eval s.val) := by
  simp only [depth_eval]
  exact fun _ _ l => add_le_add le_rfl (h.mono z hz l s)

lemma cell (b z) (hz : z ∈ H) (v) :
    Antitone (a.cell F b z v) := by
  intro i k l
  unfold Stage.cell
  rw [h.const l]
  exact poly_anti _ (fun s => h.mono_depth z hz v s l) _

lemma cost {g : Glass F E} {j : Gap F} (f : Clear g j p)
    {z v} (hz : z ∈ H) (nn : a.Bent z v) (b) :
    j (g.board a.d b) (a.mask g b z v) = ENNReal.ofReal (a.tab z v) := by
  refine (f.poly (fun i => a.d.val i+b) (fun l => by rw [h.const l]) _ nn
    (h.mono_depth _ hz _)).trans ?_
  rw [Stencil.avg_div]
  rfl

lemma light_diff (i s) : Light (fun z => a.diff z i s) :=
  (h.cash i s).sub (h.light i s)

lemma bent (v : Panel G m p) :
    ∀ᶠ n in atTop, ∀ z, a.Bent z (grow v n z) :=
  (eventually_all.mpr (fun i => grow_bent v (h.light_diff i))).mono
    (fun _ w z i => w i z)

variable (g : Glass F E) (b : Nib B) (v : PanelFn G p m)

lemma mild (i) (s : m.Index) :
    Light (fun z => (a.depth z (v z) i).eval s.val) := by
  simp only [depth_eval]
  exact (v.eval _).add (h.light_diff i s)

lemma mask_soft (w : Atlas R M p) :
    Soft R (fun z => a.mask g b z (v z)) :=
  Soft.bracket g (fun i =>
    Soft.poly (fun z => (w.clear g z).base _) (h.mild v i))

lemma rect :
    ∀ᶠ c in atTop, ∀ z,
      F.rect p c c (g.board a.d b) ≤ a.mask g b z (v z) := by
  filter_upwards [eventually_all.mpr (fun i => poly_rect (F := F) (h.mild v i))] with c k z
  unfold Fam.rect Glass.board
  rw [Glass.monoCut_bracket,Glass.monoCut_bracket]
  exact sup_le
    (g.bracket_mono (fun i => le_trans le_sup_left (k i z _)))
    (g.bracket_mono (fun i => le_trans le_sup_right (k i z _)))

end Valid
end Stage

lemma Stage.land {g : Glass F E} {j : Gap F} (a : Stage B p m P) (s : m.Index)
    {u b : Nib B} {z v} (r : ∀ i, Reach j z (a.d.val i + b) u)
    (e : b.foot z s.val = 0)
    {k : F} (l : k ≤ a.mask g b z v) (m : k ≤ M.val) (t) :
    j (F.triangle p s.val t k)
      (g.pull M z s.val u (a.color z s) (t+v.eval s.val)) = 0 := by
  refine j.inf_zero.mpr ⟨j.zero ((F.triangle_le ..).trans m),?_⟩
  refine j.zero_trans (j.zero ((F.triangle_mono p s.val t l).trans (g.tri_bracket ..)))
    (g.null j (fun i => ?_))
  have l' : a.cell F b z v i ≤
      F.triangle p s.val ((a.depth z v i).eval s.val) (base F (a.d.val i + b)) :=
    polygon_le_triangle ..
  refine j.zero_trans (j.zero (double_le l')) ((r i).hit s.pos ?_)
  rw [Nib.add,e,Stage.depth_eval]
  dsimp only [Stage.color]
  linarith only

end OAI.NumberTheory.Langlands.BlochKato.Sheets
