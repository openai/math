module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.NullKernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Subdivision
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.MultiDual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Flexible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Volume
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Stair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject

/-!
# Test calculus

Query subdivision, functoriality, and duality of the kernel condition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C]
variable {I : Type*}

attribute [local instance 2000] Preorder.smallCategory

open SharedCat
open BirchSwinnertonDyer.CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject hiding inf inf_le_left inf_le_right le_inf sup sInf sInf_le le_sInf sSup sSup_le le_sSup
variable [Abelian C]


variable {V W : Net (I → Pole) C} {B D E : I → Pole} {i j : I} {o : I → ℝ}
variable {a b : Pole} {x y : Tick} {p q : Profile} {s t : SeamTuple I Seam}

section

theorem test_query (V : Net (I → Pole) C) (B i j x y) :
    test V B i j x y = query V B i j x.nonneg y.nonneg := rfl

namespace BoxLaw

variable [Finite I] {X : Subobject (V.obj B)}
variable (hV : BoxLaw o V)
include hV

theorem runCut (r : TickRun) (h : ∀ k, X ≤ cut V B i (r.tick k).nonneg) :
    X ≤ cut V B i r.nonneg :=
  hV.le_cut_sum _ r.disj h

theorem runLeft (ij : i ≠ j) (r : TickRun) {hb : 0 ≤ b}
    (h : ∀ k, X ≤ query V B i j (r.tick k).nonneg hb) :
    X ≤ query V B i j r.nonneg hb :=
  hV.le_query_sum_left ij _ r.disj h

theorem runRight (ij : i ≠ j) {ha : 0 ≤ a} (r : TickRun)
    (h : ∀ k, X ≤ query V B i j ha (r.tick k).nonneg) :
    X ≤ query V B i j ha r.nonneg :=
  hV.le_query_sum_right ij _ r.disj h

theorem runs (ij : i ≠ j) (r s : TickRun)
    (h : ∀ k l, X ≤ test V B i j (r.tick k) (s.tick l)) :
    X ≤ query V B i j r.nonneg s.nonneg :=
  hV.runLeft ij r fun k => hV.runRight ij s (h k)

theorem subdivide (ij : i ≠ j) {P} (d : Tick.Subdivides x y P)
    (h : ∀ x' y', P x' y' → X ≤ test V B i j x' y') :
    X ≤ test V B i j x y := by
  obtain ⟨r,s,e,f,k⟩ := d.runs
  exact (hV.runs ij r s fun i j => h _ _ (k i j)).trans (query_congr V e f).le

theorem pairKernel_sup [SubobjectComplete C] (ij : i ≠ j) (hq : Continuous q) :
    pairKernel V B i j (p ⊔ q) = pairKernel V B i j p ⊓ pairKernel V B i j q := by
  refine le_antisymm (le_inf (pairKernel_anti le_sup_left) (pairKernel_anti le_sup_right)) ?_
  refine le_pairKernel.mpr fun _ _ k => hV.subdivide ij (k.subdivide_sup hq) ?_
  rintro x y (h|h)
  · exact inf_le_left.trans (pairKernel_le_test h)
  · exact inf_le_right.trans (pairKernel_le_test h)

end BoxLaw

variable [SubobjectComplete C]

theorem pairKernel_go (V : Net (I → Pole) C) (h : B ≤ D) (i j) (p : Profile) :
    MapsTo (V.go h) (pairKernel V B i j p) (pairKernel V D i j p) :=
  MapsTo.iInf fun _ => .iInf fun _ => .iInf fun _ => query_go V h i j _ _

theorem pairKernel_natural (f : V ⟶ W) (B i j) (p : Profile) :
    MapsTo (f.app B) (pairKernel V B i j p) (pairKernel W B i j p) :=
  MapsTo.iInf fun _ => .iInf fun _ => .iInf fun _ => query_natural f B i j _ _

theorem seamKernel_go (V : Net (I → Pole) C) (h : B ≤ D) (s : SeamTuple I Seam) :
    MapsTo (V.go h) (seamKernel V B s) (seamKernel V D s) :=
  MapsTo.iInf fun _ => .iInf fun _ => pairKernel_go V h _ _ _

theorem seamKernel_natural (f : V ⟶ W) (B) (s : SeamTuple I Seam) :
    MapsTo (f.app B) (seamKernel V B s) (seamKernel W B s) :=
  MapsTo.iInf fun _ => .iInf fun _ => pairKernel_natural f B _ _ _

/-- Increase through a tuple. -/
def Through (f : V ⟶ W) (s : SeamTuple I Seam) : Prop :=
  ∀ B, imageSubobject (f.app B) ≤ seamKernel W B s

theorem ImageLaw.through {f : V ⟶ W} (h : ImageLaw f s) : Through f s :=
  fun B => (h B).le

@[simp] theorem through_zero (f : V ⟶ W) : Through f 0 := fun _ => by simp

theorem Through.mono {f : V ⟶ W} (h : Through f s) (le : t ≤ s) : Through f t :=
  fun B => (h B).trans (seamKernel_anti le)

variable {U : Net (I → Pole) C}

theorem Through.pre {f : V ⟶ W} (h : Through f s) (g : U ⟶ V) :
    Through (g ≫ f) s := fun B => (imageSubobject_comp_le _ _).trans (h B)

theorem Through.post {f : V ⟶ W} (h : Through f s) (g : W ⟶ U) :
    Through (f ≫ g) s := by
  intro B
  simp only [NatTrans.comp_app,image_comp]
  exact (push_mono _ (h B)).trans (seamKernel_natural g B s)

variable [Finite I] {o' : I → ℝ} {F G : Net (I → Arc Pole) C}

theorem through_ports (hF : ArcLaw o F) (hG : ArcLaw o' G) (α : F ⟶ G) :
    Through (secsNat α) s ↔
      ∀ i j, i ≠ j → ∀ x y, (s i j).Qual x y → PortZero α i j x.pole y.pole := by
  simp only [Through,le_seamKernel,le_pairKernel,test_query]
  exact ⟨fun h i j ij x y v =>
    (hF.portZero_iff hG α ij x.nonneg y.nonneg).mpr fun B => h B i j ij x y v,
    fun h B i j ij x y v => (hF.portZero_iff hG α ij x.nonneg y.nonneg).mp
      (h i j ij x y v) B⟩

def Port.rev (k : Pole) (A : Port Pole) : Port Pole :=
  ⟨k-A.hi,k-A.lo,sub_le_sub_left A.le _⟩

@[simp] theorem Port.inc_rev (k : Pole) (A : Port Pole) : (A.rev k).inc = A.inc := by
  simp [rev,inc]

omit [SubobjectComplete C] [Finite I] in
theorem PortZero.dual [SubobjectComplete C] [Finite I] {F G : Net (I → Arc Pole) C}
    (k : Pole) {α : F ⟶ G} (h : PortZero α i j a b) :
    PortZero (dualNat k α) i j a b := by
  rintro z A B x y rfl rfl
  have u : α.app (revAll k z) = 0 :=
    h (A := A.rev k) (B := B.rev k)
      (congrArg (Arc.rev k) x) (congrArg (Arc.rev k) y) (by simp) (by simp)
  change (α.app _).op = 0
  rw [u,op_zero]

/-- P2 add-vanishing, duality clause. -/
theorem Through.dual [SubobjectComplete Cᵒᵖ]
    (hF : ArcLaw o F) (hG : ArcLaw o' G)
    {α : F ⟶ G} (h : Through (secsNat α) s) {k : Pole} (k0 : mass k = 0) :
    Through (secsNat (dualNat k α)) s :=
  (through_ports (hG.dual k0) (hF.dual k0) _).mpr fun _ _ ij _ _ v =>
    PortZero.dual k ((through_ports hF hG α).mp h _ _ ij _ _ v)

end

section


variable [Finite I] {o' : I → ℝ}

/-- Box lowered by a pair of decrements. -/
def down (B : I → Pole) (i j : I) (a b : Pole) := lower B i a ⊓ lower B j b

omit [Finite I] in
theorem down_le [Finite I] (B : I → Pole) (i j) (ha : 0 ≤ a) (_hb : 0 ≤ b) :
    down B i j a b ≤ B :=
  inf_le_left.trans (lower_le _ _ ha)

theorem BoxLaw.image_down (hV : BoxLaw o V) (B i j) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    imageSubobject (V.go (down_le B i j ha hb)) = cut V B i ha ⊓ cut V B j hb :=
  (hV.image_go_inf (lower_le _ _ ha) (lower_le _ _ hb)).symm

omit [Finite I] in
theorem down_left [Finite I] (ij : i ≠ j) (ha : 0 ≤ a) :
    down B i j a b i = B i - a := by simp [down,ij,ha]

omit [Finite I] in
theorem down_right [Finite I] (ij : i ≠ j) (hb : 0 ≤ b) :
    down B i j a b j = B j - b := by simp [down,ij.symm,hb]

/-- After two cuts, the further cuts needed to reach a given query. -/
theorem BoxLaw.pull_query_down (hV : BoxLaw o V) (B) (ij : i ≠ j)
    {a' b' : Pole} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a') (hb' : 0 ≤ b') :
    pull (V.go (down_le B i j ha hb)) (query V B i j (add_nonneg ha ha') (add_nonneg hb hb')) =
      query V (down B i j a b) i j ha' hb' := by
  refine hV.pull_query ij _ _ _ ?_ ?_
  · simp [down_left ij ha,Trims,ha']
  · simp [down_right ij hb,Trims,hb']

namespace BoxLaw

variable (hV : BoxLaw o V) (hW : BoxLaw o' W)
include hV hW

theorem step (ij : i ≠ j) (f : V ⟶ W) {a' b' : Pole}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a') (hb' : 0 ≤ b')
    (h : ∀ D, imageSubobject (f.app D) ≤ query W D i j ha' hb') :
    cut V B i ha ⊓ cut V B j hb ≤
      pull (f.app B) (query W B i j (add_nonneg ha ha') (add_nonneg hb hb')) := by
  rw [← hV.image_down B i j ha hb,← push_le_iff_le_pull,← image_comp]
  simp only [f.go_naturality]
  rw [image_comp,push_le_iff_le_pull,hW.pull_query_down B ij ha hb ha' hb']
  exact h _

variable [SubobjectComplete C]

theorem stair_step (ij : i ≠ j) (f : V ⟶ W)
    (h : ∀ D, imageSubobject (f.app D) ≤ pairKernel W D i j q)
    (st : Profile.Stair p q x y) :
    push (f.app B) (pairKernel V B i j p) ≤ test W B i j x y := by
  obtain ⟨δ,hd,e⟩ := st
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hd
  let m := n+1
  have pos : 0 < (m:ℝ) := by unfold m; positivity
  let t (k : ℕ) := k/(m:ℝ)
  have mono : Monotone t := fun _ _ g =>
    div_le_div_of_nonneg_right (by exact_mod_cast g) pos.le
  have nonneg (k) : 0 ≤ t k := by dsimp [t]; positivity
  have succ (k) : 0 < t (k+1) := by dsimp [t]; positivity
  have small {k} (g : k < m) : 0 < 1 - t k :=
    sub_pos.mpr ((div_lt_one pos).mpr (by exact_mod_cast g))
  have stepSize (k) : t (k+1) - t k < δ := by simpa [t,← sub_div,m] using hn
  let X (l : I) (z : Tick) (k : ℕ) := cut V B l (smul_nonneg (nonneg k) z.nonneg)
  have anti l z : Antitone (X l z) := fun _ _ g =>
    cut_anti V (smul_le_smul_of_nonneg_right (mono g) z.nonneg)
  have zero l z : X l z 0 = ⊤ :=
    (cut_congr V (by simp [t])).trans (cut_zero ..)
  have last l z : X l z m = cut V B l z.nonneg :=
    cut_congr V (by simp [t,pos.ne'])
  rw [test_query,push_le_iff_le_pull]
  refine staircase (m := m) (n := m) (X i x) (X j y) (anti ..) (anti ..)
    (by simp [zero]) (by simp [zero]) ?_ ?_ ?_
  · rw [last]
    exact inf_le_left.trans (push_le_iff_le_pull.mp ((cut_natural ..).trans le_sup_left))
  · rw [last]
    exact inf_le_right.trans (push_le_iff_le_pull.mp ((cut_natural ..).trans le_sup_right))
  intro k km l lm
  rcases e _ _ _ _ (small km) (small lm) (succ k) (succ l) (stepSize k) (stepSize l) with g|g
  · left
    exact (pairKernel_le_test g).trans
      (query_congr V (Tick.scale_pole ..) (Tick.scale_pole ..)).le
  · right
    refine (step hV hW ij f (smul_nonneg (nonneg k) x.nonneg) (smul_nonneg (nonneg l) y.nonneg)
      (x.scale _ (small km)).nonneg (y.scale _ (small lm)).nonneg
      fun D => (h D).trans (pairKernel_le_test g)).trans ?_
    exact pull_mono _ (query_congr W (by simp [sub_smul]) (by simp [sub_smul])).le

/-- Add vanishing orders, starting from arbitrary pair kernel. -/
theorem add_vanish (ij : i ≠ j) (f : V ⟶ W)
    (h : ∀ D, imageSubobject (f.app D) ≤ pairKernel W D i j q)
    (hq : Continuous q) (B) (p) :
    MapsTo (f.app B) (pairKernel V B i j p) (pairKernel W B i j (p+q)) :=
  le_pairKernel.mpr fun _ _ g =>
    hW.subdivide ij (g.subdivide_stair hq) fun _ _ st =>
      stair_step hV hW ij f h st

end BoxLaw

variable [SubobjectComplete C] (hV : BoxLaw o V) (hW : BoxLaw o' W) {f : V ⟶ W}

include hV hW

theorem Through.add_pair (h : Through f s) (B) (ij : i ≠ j) (p : Profile) :
    MapsTo (f.app B) (pairKernel V B i j p) (pairKernel W B i j (p+(s i j : Profile))) :=
  hV.add_vanish hW ij f (fun D => (h D).trans (seamKernel_le i j))
    (s i j).continuous B p

theorem Through.raises (h : Through f s) : Raises f s :=
  fun B _ _ ij p _ => h.add_pair hV hW B ij p

theorem Through.add (h : Through f s) (B) (t : SeamTuple I Seam) :
    MapsTo (f.app B) (seamKernel V B t) (seamKernel W B (t+s)) :=
  le_seamKernel.mpr fun i j ij =>
    (push_mono _ (seamKernel_le i j)).trans (h.add_pair hV hW B ij _)

theorem Through.comp {U : Net (I → Pole) C} {g : U ⟶ V}
    (k : Through g t) (h : Through f s) :
    Through (g ≫ f) (t+s) := by
  intro B
  simp only [NatTrans.comp_app,image_comp]
  exact (push_mono _ (k B)).trans (h.add hV hW B t)

end

/-!
Continuity for cuts, and for passing to weak covers.
-/

open Filter Topology

variable [Finite I] [Length C] {c : ℝ}

private theorem clip {x y : ℝ} (h : x ≤ y) (w : ℝ) :
    (w-x)⁺ - (w-y)⁺ ≤ y - x := by
  rw [sub_le_iff_le_add]
  exact sup_le (by linarith [le_posPart (w-y)]) (add_nonneg (by linarith) (posPart_nonneg _))

theorem Measured.dir_cut (h : Measured o c V) (B i) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dirDist (cut V B i ha) (cut V B i hb) ≤ c * rest o B {i} * mass ((b-a)⁺) := by
  have e : (b-a)⁺ = (a ⊔ b) - a := by rw [sup_sub,sub_self,sup_comm]; rfl
  rw [dirDist,h.box.cut_inf,h.size_cut,h.size_cut,← mul_sub,e,map_sub]
  exact mul_le_mul_of_nonneg_left (clip (mass.monotone' le_sup_left) _)
    (mul_nonneg h.nonneg (rest_nonneg ..))

theorem Measured.dist_cut (h : Measured o c V) (B i) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (cut V B i ha) (cut V B i hb) ≤ c * rest o B {i} * mass |a-b| := by
  rw [dist_comm,dist_eq_dirDist_add,← posPart_add_negPart,map_add,mul_add]
  have e : (a-b)⁻ = (b-a)⁺ := by rw [← neg_sub a b]; rfl
  rw [e]
  exact add_le_add (h.dir_cut ..) (h.dir_cut ..)

theorem BoxLaw.tendsto_cut (h : BoxLaw o V) (B i)
    {L : Type*} {f : Filter L} {A : L → Pole}
    (ha : 0 ≤ a) (hA : ∀ k, 0 ≤ A k)
    (m : Tendsto (fun k => mass |A k-a|) f (𝓝 0)) :
    Tendsto (fun k => cut V B i (hA k)) f (𝓝 (cut V B i ha)) := by
  obtain ⟨c,hc⟩ := h.length
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun k => Measured.dist_cut ⟨h,hc⟩ B i (hA k) ha)
    (by simpa only [mul_zero] using m.const_mul (c * rest o B {i}))

theorem BoxLaw.tendsto_run_cut (h : BoxLaw o V) (B i) (x : Tick)
    {g : ℕ → ℝ} (p : ∀ n, 0 < g n) (lt : ∀ n, g n < 1)
    (t : Tendsto g atTop (𝓝 1)) :
    Tendsto (fun n => cut V B i (x.scale _ (p n)).nonneg) atTop
      (𝓝 (cut V B i x.nonneg)) := by
  refine h.tendsto_cut _ _ _ _ ?_
  have m := (tendsto_const_nhds (x := x.pole.width)).sub (t.mul_const x.pole.width)
  rw [one_mul,sub_self] at m
  refine m.congr (fun n => ?_)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (x.scale_le _ (lt n).le))]
  simp

variable [SubobjectComplete C]

/-- A weak cover still gives a test in the kernel definition. -/
theorem BoxLaw.le_query (h : BoxLaw o V) (ij : i ≠ j)
    (hp : Continuous p) (hc : p.Covers a b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pairKernel V B i j p ≤ query V B i j ha hb := by
  obtain ⟨r,rfl⟩ := hc.left.run ha
  obtain ⟨s,rfl⟩ := hc.right.run hb
  obtain ⟨g,-,gp,t⟩ := exists_seq_strictMono_tendsto' (show (0 : ℝ) < 1 from zero_lt_one)
  refine h.runs ij r s fun k l => ?_
  have h₁ := h.tendsto_run_cut B i (r.tick k) (fun n => (gp n).1) (fun n => (gp n).2) t
  have h₂ := h.tendsto_run_cut B j (s.tick l) (fun n => (gp n).1) (fun n => (gp n).2) t
  refine ge_of_tendsto' (h₁.sup_nhds h₂) fun n => pairKernel_le_test ?_
  exact (Profile.covers_runs.mp hc k l).qual_scale hp (gp n).1 (gp n).2

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
