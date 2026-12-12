import OAI.Geometry.Skein.FramedFamily.FramedPoints
import OAI.Geometry.Skein.FramedFamily.SmoothExtension

/-!
Normal coordinates near a regular zero give a family of centered transverse disks.
-/

/-! Local extension of a frame motion by ambient diffeomorphisms. -/

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Filter Set _root_.Topology Function _root_.Manifold
open Skein TangleCategory
open scoped Classical

lemma SmoothGermWithin.thenMap {k l m : ℕ} {A : OpenManifold k} {B : OpenManifold l}
    {C : OpenManifold m}
    {x : A.X} {s : Set A.X} {t : Set B.X} {f : A.X → B.X} {g : B.X → C.X}
    (hf : SmoothGermWithin A B f s x) (hg : SmoothGermWithin B C g t (f x)) (m : x ∈ s)
    (h : ∀ᶠ y in 𝓝[s] x, f y ∈ t) :
    SmoothGermWithin A C (g ∘ f) s x := hg.comp hf m h

namespace NormalDisplacement

variable {n k l m : ℕ}
variable {P : OpenManifold k} {A : OpenManifold l} {B : OpenManifold m} {s : Set P.X}

local notation "N" => TangleCategory.Euclidean 2
local notation "W" => Skein.Euclidean 2
local notation "Mat" => (Skein.Euclidean 2 →L[ℝ] Skein.Euclidean 2)

private lemma fiberNhds_prod {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (t : Set X) (x : X) (y : Y) :
    fiberNhds t (x, y) = 𝓝[t] x ×ˢ 𝓝 y := by
  have eq : t ×ˢ (univ : Set Y) = Prod.fst ⁻¹' t := by ext; simp
  simpa [fiberNhds, eq] using nhdsWithin_prod_eq x y t univ

def minNormOrZero (R : W → Prop) : W :=
  if h : ∃ v, R v ∧ ∀ u, ‖u‖ ≤ ‖v‖ → R u → u = v then h.choose else 0

lemma minNormOrZero_eq {R : W → Prop} {v} (h : R v)
    (e : ∀ u, ‖u‖ ≤ ‖v‖ → R u → u = v) : minNormOrZero R = v := by
  have ex := Exists.intro v (And.intro h e) (p := fun v =>
    R v ∧ ∀ u, ‖u‖ ≤ ‖v‖ → R u → u = v)
  rw [minNormOrZero, dite_eq_left ex]
  exact (le_total ‖ex.choose‖ ‖v‖).elim
    (fun l => e _ l ex.choose_spec.1)
    (fun l => (ex.choose_spec.2 _ l h).symm)

lemma minNormOrZero_eq_zero {R : W → Prop} (h : R 0) : minNormOrZero R = 0 :=
  minNormOrZero_eq h (by simp)

/-- Implicit function theorem with canonical solution. -/
lemma solve {R : P.X → W → Prop} {p : P.X}
    {f : P.X × W → W} (h : FiberwiseDiffeoAt P N N f s (p, 0)) (h0 : f (p, 0) = 0)
    (e : ∀ᶠ y in fiberNhds s (p, 0), R y.1 y.2 ↔ f y = 0) :
    SmoothGermWithin P N (fun x => minNormOrZero (R x)) s p ∧
    ∀ᶠ y in fiberNhds s (p, 0), R y.1 y.2 ↔ y.2 = minNormOrZero (R y.1) := by
  have hp : p ∈ s := h.mem
  obtain ⟨g, hg, l, r⟩ := h.inverse
  have eq : «over» f (p, 0) = (p, 0) := Prod.ext rfl h0
  have g0 : g (p, 0) = 0 := by
    calc
      _ = g («over» f (p, 0)) := congrArg _ eq.symm
      _ = 0 := congrArg Prod.snd (l.eq_of_nhdsWithin hp)
  rw [eq] at hg r
  have sg : SmoothGermWithin P N (fun x => g (x, 0)) s p :=
    hg.smoothGermWithin.comp (smoothAt_id.pair (smoothAt_const _)).smoothGermWithin hp self_mem_nhdsWithin
  have cg : Tendsto (fun x => (x, g (x, 0))) (𝓝[s] p) (fiberNhds s (p, 0)) :=
    track_tendsto (sg.continuous hp) g0
  have c0 : Tendsto (fun x => (x, (0 : W))) (𝓝[s] p) (fiberNhds s (p, 0)) :=
    track_tendsto (A := N) continuousWithinAt_const rfl
  have test : ∀ᶠ y in fiberNhds s (p, 0), R y.1 y.2 ↔ y.2 = g (y.1, 0) := by
    filter_upwards [e, l, tends_fiberNhds_fst.eventually (c0.eventually r)]
    rintro ⟨x, v⟩ e l r
    change R x v ↔ v = g (x, 0)
    refine e.trans ⟨fun h => ?_, ?_⟩
    · rw [← h]; exact congrArg Prod.snd l.symm
    · rintro rfl
      exact congrArg Prod.snd r
  have min : ∀ᶠ x in 𝓝[s] p, g (x, 0) = minNormOrZero (R x) := by
    have test' := test
    rw [fiberNhds_prod] at test'
    obtain ⟨t, ht, u, hu, i⟩ := mem_prod_iff.mp test'
    obtain ⟨ε, hε, iε⟩ := Metric.mem_nhds_iff.mp hu
    have ev : ∀ᶠ x in 𝓝[s] p, ‖g (x, 0)‖ < ε := by
      have cg0 : Tendsto (fun x => g (x, 0)) (𝓝[s] p) (𝓝 0) :=
        by
          have c : Tendsto _ _ (𝓝 (g (p, 0))) := sg.continuous hp
          rwa [g0] at c
      exact cg0.norm.eventually (gt_mem_nhds (by simpa using hε))
    filter_upwards [cg.eventually test, ht, ev] with x h hx he
    refine (minNormOrZero_eq (h.mpr rfl) ?_).symm
    intro v hv
    exact (show _ ↔ v = g (x, 0) from i (a := (x, v))
      ⟨hx,iε (by simpa using hv.trans_lt he)⟩).mp
  refine ⟨sg.congr min, ?_⟩
  filter_upwards [test, tends_fiberNhds_fst.eventually min] with y t e
  exact t.trans (by rw [e])

section Contact

lemma contact {p : P.X} {r : P.X → A.X} {f g : P.X × A.X → B.X}
    (hf : SmoothAt (P.prod A) B f (p, r p)) (hg : SmoothAt (P.prod A) B g (p, r p))
    (hr : SmoothAt P A r p)
    (e : ∀ᶠ x in 𝓝 p, f (x, r x) = g (x, r x))
    (d₂ : derivAt A B (fun v => f (p, v)) (r p) = derivAt A B (fun v => g (p, v)) (r p)) :
    derivAt (P.prod A) B f (p, r p) = derivAt (P.prod A) B g (p, r p) := by
  have h := smoothAt_id.pair hr
  have e' : f ∘ (fun y => (id y, r y)) =ᶠ[𝓝 p] g ∘ (fun y => (id y, r y)) := e
  have d₁ := d_congr (A := P) (B := B) e'
  rw [SmoothAt.d_comp _ h, SmoothAt.d_comp _ h] at d₁ <;> try assumption
  rw [smoothAt_id.d_pair hr, d_id] at d₁
  apply ContinuousLinearMap.ext
  rintro ⟨u, v⟩
  have dec :
      ((u, v) : ModelSpace P × ModelSpace A) = (u, derivAt P A r p u) +
        (0, v-derivAt P A r p u) := by
    ext <;> simp
  rw [dec, map_add, map_add, ← hf.d_slice, ← hg.d_slice, d₂]
  exact congrArg (· + _) (DFunLike.congr_fun d₁ u)

lemma smoothAt_coord {p : P.X} {L : P.X → Mat} {u : P.X → W}
    (hL : SmoothAt P (vec Mat) L p) (hu : SmoothAt P N u p) :
    SmoothAt P N (fun x => L x (u x)) p :=
  (hL.prodVec hu).post _ (contDiff_fst.clm_apply contDiff_snd) (N).atlas.dim

lemma smoothGermWithin_coord {p : P.X} {L : P.X → Mat} {u : P.X → W}
    (hL : SmoothGermWithin P (vec Mat) L s p) (hu : SmoothGermWithin P N u s p) :
    SmoothGermWithin P N (fun x => L x (u x)) s p :=
  (hL.prodVec hu).post _ (contDiff_fst.clm_apply contDiff_snd) (N).atlas.dim

lemma coord_d (L : Mat) (v r : W) :
    derivAt N N (fun u => L (u-r)) v = L :=
  (d_self (N).atlas.dim (N).atlas.dim _ _).trans
    (L.hasFDerivAt.comp v ((hasFDerivAt_id v).sub_const r)).fderiv

lemma pullFrame_contact {p : P.X} {S : P.X × W → A.X}
    {r v : P.X → W} {L : P.X → Mat} {w : Frame A}
    (h : RegularFrameAt A w (S (p, r p))) (hs : SmoothAt (P.prod N) A S (p, r p))
    (hr : SmoothAt P N r p) (hv : SmoothAt P N v p) (hL : SmoothAt P (vec Mat) L p)
    (mem : ∀ᶠ x in 𝓝 p, S (x, r x) ∈ TangleCategory.support w)
    (dL : L p = pullFrame N (fun u => S (p, u)) w (r p))
    (e : v p = r p) :
    pullFrame P (fun x => S (x, v x)) w p =
      derivAt P N (fun x => L x (v x-r x)) p := by
  let g : P.X × W → W := fun x => L x.1 (x.2-r x.1)
  obtain ⟨f, hf, k⟩ := h
  have df := (k.self_of_nhds.2 mem.self_of_nhds).2
  have hg : SmoothAt (P.prod N) N g (p, r p) :=
    smoothAt_coord (hL.comp smoothAt_fst) (smoothAt_snd.sub (hr.comp smoothAt_fst))
  have dS : pullFrame (P.prod N) S w (p, r p) = derivAt (P.prod N) N g (p, r p) := by
    rw [pullFrame_eq, ← df, ← hf.d_comp hs]
    apply contact (hf.comp hs) hg hr
    · filter_upwards [mem, (hs.comp (smoothAt_id.pair hr)).continuous.eventually k] with x m h
      exact (h.1.mpr m).trans (by simp [g])
    · exact (hf.d_comp hs.slice).trans <| by rw [df,show
        derivAt N N (fun u => g (p, u)) (r p) = L p from coord_d (L p) (r p) (r p), dL]; rfl
  rw [← e] at dS hs hg
  exact ((smoothAt_id.pair hv).pullFrame_comp hs w).symm.trans (by
    rw [pullFrame_eq]; erw [dS]
    exact (hg.d_comp (smoothAt_id.pair hv)).symm)

end Contact

section Disk
variable {X : Type}

def root (S : (X × A.X) × W → A.X) (a : X → Frame A) (z : X × A.X) : W :=
  minNormOrZero (fun v => S (z, v) ∈ TangleCategory.support (a z.1))

def slope (S : (X × A.X) × W → A.X) (a : X → Frame A) (z : X × A.X) : Mat :=
  pullFrame N (fun v => S (z, v)) (a z.1) (root S a z)

def coord (S : (X × A.X) × W → A.X) (a : X → Frame A) (z : X × A.X) (v : W) : W :=
  slope S a z (v-root S a z)

def delta (S : (X × A.X) × W → A.X) (a b : X → Frame A) (z : X × A.X) : W :=
  minNormOrZero (fun v => coord S b z v = coord S a z 0)

lemma delta_zero {S : (X × A.X) × W → A.X} {a b} {z : X × A.X} (e : a z.1 = b z.1) :
    delta S a b z = 0 :=
  minNormOrZero_eq_zero (by unfold coord slope root; rw [e])

end Disk

section Local
variable {S : (P.X × A.X) × W → A.X} {a b : P.X → Frame A} {z : P.X × A.X}

structure TransverseDisk (P : OpenManifold k) (A : OpenManifold l) (S : (P.X × A.X) × W → A.X)
    (s : Set P.X) (a : P.X → Frame A) (z : P.X × A.X) : Prop where
  mem : z.1 ∈ s
  regularFrameAt : RegularFamilyAt P A s a z
  supportLocus : z.2 ∈ TangleCategory.support (a z.1)
  smoothAt : SmoothAt ((P.prod A).prod N) A S (z, 0)
  center : ∀ᶠ y in 𝓝 z, S (y, 0) = y.2
  bij : Bijective (pullFrame N (fun v => S (z, v)) (a z.1) 0)

local notation "Q" => (P.prod A)
local notation "t" => Prod.fst ⁻¹' s

namespace TransverseDisk

lemma root_eq_zero (h : TransverseDisk P A S s a z) : root S a z = 0 :=
  minNormOrZero_eq_zero (by rw [h.center.self_of_nhds]; exact h.supportLocus)

lemma center_eq (h : TransverseDisk P A S s a z) : (z.1, S (z, 0)) = z :=
  Prod.ext rfl h.center.self_of_nhds

lemma tendsAlongDisk (h : TransverseDisk P A S s a z) :
    Tendsto (fun y => (y.1.1, S y)) (fiberNhds (t) (z, 0)) (fiberNhds s z) := by
  have hc := (smoothAt_fst.fst.pair h.smoothAt).continuous
  have ht :
      Tendsto (fun y => (y.1.1, S y)) (fiberNhds (t) (z, (0 : W))) (fiberNhds s (z.1, S (z, 0))) :=
    hc.continuousWithinAt.tendsto_nhdsWithin (s := Prod.fst ⁻¹' (t)) («t» := (t)) (fun _ => id)
  rwa [h.center_eq] at ht

lemma data (h : TransverseDisk P A S s a z) :
    SmoothGermWithin Q N (root S a) (t) z ∧
    SmoothGermWithin Q (vec Mat) (slope S a) (t) z ∧
    (∀ᶠ y in fiberNhds (t) (z, 0), S y ∈ TangleCategory.support (a y.1.1) ↔ y.2 = root S a y.1) ∧
    (∀ᶠ y in fiberNhds s z, Bijective (slope S a y)) := by
  obtain ⟨f, hf⟩ := h.regularFrameAt
  let g (y : (P.X × A.X) × W) := f (y.1.1, S y)
  have hg : SmoothAt ((Q).prod N) N g (z, 0) :=
    SmoothAt.comp (A := (Q).prod N) (B := Q) (f := fun y => (y.1.1, S y))
      (by dsimp; rw [h.center_eq]; exact hf.1) (smoothAt_fst.fst.pair h.smoothAt)
  have g0 : g (z, 0) = 0 := by
    change f (z.1, S (z, 0)) = 0
    rw [h.center_eq]
    exact (hf.test h.mem).mpr h.supportLocus
  have jet : ∀ᶠ y in fiberNhds (t) (z, 0),
      (S y ∈ TangleCategory.support (a y.1.1) ↔ g y = 0) ∧
      (S y ∈ TangleCategory.support (a y.1.1) →
        derivAt N N (fun v => g (y.1, v)) y.2 =
          pullFrame N (fun v => S (y.1,v)) (a y.1.1) y.2) := by
    filter_upwards [self_mem_nhdsWithin, h.smoothAt.near.filter_mono nhdsWithin_le_nhds,
      h.tendsAlongDisk.eventually (hf.near.filter_mono nhdsWithin_le_nhds)] with y m hs hf
    refine ⟨(hf.test m).symm, fun hy => ?_⟩
    change SmoothAt ((Q).prod N) A S (y.1, y.2) at hs
    refine (hf.1.slice.d_comp hs.slice).trans ?_
    exact congrArg (fun L : ModelSpace A →L[ℝ] W => L.comp _) (hf.jet m hy).2
  have j0 := jet.self_of_nhdsWithin h.mem
  have fib : FiberwiseDiffeoAt Q N N g (t) (z, 0) :=
    hg.fiber (hg.slice.localDiffeoAt (by rw [j0.2 (j0.1.mpr g0)]; exact h.bij)) h.mem
  obtain ⟨hr, test⟩ := solve (P := Q) (R := fun y v => S (y, v) ∈ TangleCategory.support (a y.1))
    fib g0 (jet.mono fun _ => And.left)
  refine ⟨hr, ?_, test, ?_⟩
  all_goals
    have tend : Tendsto (fun y => (y, root S a y)) (fiberNhds s z) (fiberNhds (t) (z, 0)) :=
      track_tendsto (P := Q) (A := N) (hr.continuous h.mem) h.root_eq_zero
    have de : ∀ᶠ y in fiberNhds s z, derivAt N N (fun v => g (y, v)) (root S a y) = slope S a y :=
      ((tend.eventually jet).and (tend.eventually test)).mono
        fun _ ⟨j, e⟩ => j.2 (e.mpr rfl)
  · change SmoothGermWithin Q N (root S a) _ _ at hr
    obtain ⟨r, hr, i⟩ := hr
    refine ⟨_, smoothAt_deriv_slice (N).atlas.dim (N).atlas.dim (g := g)
      (by rw [i.eq_of_nhdsWithin h.mem,h.root_eq_zero]; exact hg) hr,?_⟩
    filter_upwards [i, de] with y e d
    rw [e]; exact d
  · filter_upwards [tend.eventually fib.near, de] with y f e
    rw [← e]; exact f.localDiffeoAt.bij

lemma coord_zero (h : TransverseDisk P A S s a z) : coord S a z 0 = 0 := by
  rw [coord, h.root_eq_zero, sub_zero, map_zero]

lemma track (h : TransverseDisk P A S s a z) {u : P.X × A.X → W}
    (m : Tendsto u (fiberNhds s z) (𝓝 0)) :
    ∀ᶠ y in fiberNhds s z, S (y, u y) ∈ TangleCategory.support (a y.1) ↔ u y = root S a y := by
  have ht : Tendsto (fun y => (y, u y)) (fiberNhds s z) (fiberNhds (t) (z, 0)) := by
    rw [fiberNhds_prod (t)]
    exact tendsto_id.prodMk m
  exact ht.eventually h.data.2.2.1

lemma tendsto_root (h : TransverseDisk P A S s a z) : Tendsto (root S a) (fiberNhds s z) (𝓝 0) :=
  h.root_eq_zero ▸ h.data.1.continuous h.mem

lemma root_mem (h : TransverseDisk P A S s a z) :
    ∀ᶠ y in fiberNhds s z, S (y, root S a y) ∈ TangleCategory.support (a y.1) :=
  (h.track h.tendsto_root).mono fun _ h => h.mpr rfl

lemma root_tendsAlongDisk (h : TransverseDisk P A S s a z) :
    Tendsto (fun y => (y.1, S (y, root S a y))) (fiberNhds s z) (fiberNhds s z) :=
  h.tendsAlongDisk.comp (track_tendsto (h.data.1.continuous h.mem) h.root_eq_zero)

lemma equal (ha : TransverseDisk P A S s a z) (hb : TransverseDisk P A S s b z)
    (e : ∀ᶠ y in fiberNhds s z, a y.1 y.2 = b y.1 y.2) :
    ∀ᶠ y in fiberNhds s z, delta S a b y = 0 := by
  filter_upwards [ha.root_tendsAlongDisk.eventually e, ha.root_mem, hb.track ha.tendsto_root]
    with y e m test
  have i := test.mp (fun n => m (e.trans n))
  have j : slope S a y = slope S b y := by
    unfold slope
    rw [← i]
    exact pullFrame_mono e
  exact minNormOrZero_eq_zero (by rw [coord, coord, i, j])

set_option maxHeartbeats 400000 in
lemma adjust (ha : TransverseDisk P A S s a z) (hb : TransverseDisk P A S s b z) :
    SmoothGermWithin Q N (delta S a b) (t) z ∧
    Tendsto (delta S a b) (fiberNhds s z) (𝓝 0) ∧
    ∀ᶠ y in fiberNhds s z, coord S b y (delta S a b y) = coord S a y 0 := by
  let f (y : (P.X × A.X) × W) := coord S b y.1 y.2 - coord S a y.1 0
  have ca : SmoothGermWithin Q N (fun y => coord S a y 0) (t) z :=
    smoothGermWithin_coord ha.data.2.1 ((smoothAt_const _).smoothGermWithin.sub ha.data.1)
  have pr : SmoothGermWithin ((Q).prod N) Q Prod.fst (Prod.fst ⁻¹' (t)) (z, 0) :=
    smoothAt_fst.smoothGermWithin
  have sf : SmoothGermWithin ((Q).prod N) N f (Prod.fst ⁻¹' (t)) (z, 0) :=
    (smoothGermWithin_coord (pr.thenMap hb.data.2.1 ha.mem self_mem_nhdsWithin)
      (smoothAt_snd.smoothGermWithin.sub (pr.thenMap hb.data.1 ha.mem self_mem_nhdsWithin))).sub
        (pr.thenMap ca ha.mem self_mem_nhdsWithin)
  have fz : (fun v => f (z, v)) = fun v => coord S b z v := by
    funext v; simp [f, ha.coord_zero]
  have fib : FiberwiseDiffeoAt Q N N f (t) (z, 0) :=
    ⟨ha.mem, sf, (sf.slice ha.mem).localDiffeoAt (by
      rw [fz]
      erw [coord_d (slope S b z) 0 (root S b z)]
      exact hb.data.2.2.2.self_of_nhdsWithin hb.mem)⟩
  obtain ⟨sd, test⟩ := solve (P := Q) (R := fun y v => coord S b y v = coord S a y 0)
    fib (by simp [f, ha.coord_zero, hb.coord_zero]) (Eventually.of_forall fun _ => sub_eq_zero.symm)
  have d0 : delta S a b z = 0 := minNormOrZero_eq_zero (hb.coord_zero.trans ha.coord_zero.symm)
  change SmoothGermWithin Q N (delta S a b) (t) z at sd
  exact ⟨sd, d0 ▸ sd.continuous ha.mem,
    ((track_tendsto (sd.continuous ha.mem) d0).eventually test).mono fun _ h => h.mpr rfl⟩

def zeroSetFrame (A : OpenManifold l) (g : A.X → W) : Frame A :=
  fun x => if g x = 0 then derivAt A N g x else 0

lemma zeroSetFrame_congr {g g' : A.X → W} {x} (e : g =ᶠ[𝓝 x] g') :
    zeroSetFrame A g x = zeroSetFrame A g' x := by
  rw [zeroSetFrame, zeroSetFrame, e.eq_of_nhds, d_congr e]

lemma char (h : TransverseDisk P A S s a z) {u : P.X × A.X → W}
    (hu : SmoothGermWithin Q N u (t) z) (tu : Tendsto u (fiberNhds s z) (𝓝 0)) :
    ∀ᶠ y in fiberNhds s z,
      pullFamily A A (fun w => S (w, u w)) a y.1 y.2 =
        zeroSetFrame A (fun x => coord S a (y.1, x) (u (y.1, x))) y.2 := by
  obtain ⟨sr, sl, _, bij⟩ := h.data
  have gr : Tendsto (fun y => (y, root S a y)) (fiberNhds s z) (𝓝 (z, 0)) :=
    (tendsto_id.mono_right nhdsWithin_le_nhds).prodMk_nhds h.tendsto_root
  filter_upwards [self_mem_nhdsWithin, h.track tu, bij, fiberNhds_vert h.root_mem,
    h.root_tendsAlongDisk.eventually (h.regularFrameAt.near.filter_mono nhdsWithin_le_nhds),
    gr.eventually h.smoothAt.near,
    sr.near.filter_mono nhdsWithin_le_nhds,
    sl.near.filter_mono nhdsWithin_le_nhds,
    hu.near.filter_mono nhdsWithin_le_nhds]
  rintro ⟨p, x⟩ m test bij mem nice ss sr sl su
  have zero : coord S a (p, x) (u (p, x)) = 0 ↔ u (p, x) = root S a (p, x) :=
    (map_eq_zero_iff _ bij.1).trans sub_eq_zero
  rw [zeroSetFrame]
  split_ifs with e
  · have hsmooth : SmoothAt (A.prod N) A (fun w => S ((p, w.1), w.2))
        (x, root S a (p, x)) :=
      SmoothAt.comp (A := A.prod N) (B := (Q).prod N)
        (f := fun w => ((p, w.1), w.2)) ss
        (((smoothAt_const p).pair smoothAt_fst).pair smoothAt_snd)
    exact pullFrame_contact (S := fun w => S ((p, w.1), w.2))
      (r := fun y => root S a (p, y)) (v := fun y => u (p, y))
      (L := fun y => slope S a (p, y))
      (nice.slice m) hsmooth (sr.slice m) (su.slice m) (sl.slice m)
      mem rfl (zero.mp e)
  · exact pullFrame_mono (b' := 0) (not_not.mp (test.not.mpr (zero.not.mp e)))

lemma displacement_pullsFrame (ha : TransverseDisk P A S s a z) (hb : TransverseDisk P A S s b z) :
    ∀ᶠ y in fiberNhds s z,
      pullFamily A A (fun w => S (w, delta S a b w)) b y.1 y.2 = a y.1 y.2 := by
  obtain ⟨sd, td, h⟩ := ha.adjust hb
  filter_upwards [hb.char sd td, fiberNhds_vert h,
    ha.char (smoothAt_const 0).smoothGermWithin tendsto_const_nhds,
    fiberNhds_vert (ha.center.filter_mono nhdsWithin_le_nhds)]
  exact fun _ ib e ia c => ib.trans (((zeroSetFrame_congr e).trans ia.symm).trans
    ((pullFrame_germ _ (f' := id) c).trans (congrFun (pullFrame_id _) _)))

end TransverseDisk
end Local

variable {a : P.X → Frame A} {D : Set P.X} {K : Set A.X}

def supportLocus (a : P.X → Frame A) (D : Set P.X) (K : Set A.X) (s : Set P.X) :=
  {z | z ∈ (D ∩ s) ×ˢ K ∧ z.2 ∈ TangleCategory.support (a z.1)}

lemma supportLocus_closed (hd : IsClosed D) (hk : IsClosed K) (hs : IsClosed s)
    (hn : ∀ z ∈ (D ∩ s) ×ˢ K, RegularFamilyAt P A s a z) :
    IsClosed (supportLocus a D K s) := by
  refine isClosed_iff_frequently.mpr fun z hz => ?_
  have m := isClosed_iff_frequently.mp ((hd.inter hs).prod hk) z (hz.mono fun _ => And.left)
  refine ⟨m, ?_⟩
  by_contra off
  exact hz ((eventually_nhdsWithin_iff.mp ((hn z m).off m.1.2 off)).mono
    fun _ h y => h y.1.1.2 y.2)

lemma supportLocus_slope (v : EuclideanRetraction A K)
    (hn : ∀ z ∈ (D ∩ s) ×ˢ K, RegularFamilyAt P A s a z) :
    ContinuousOn (fun z : P.X × A.X => (a z.1 z.2).comp (v.retractDeriv z.2))
      (supportLocus a D K s) := by
  intro z mz
  obtain ⟨f, hf⟩ := hn z mz.1
  let g (y : (P.X × A.X) × Skein.Euclidean v.rank) := f (y.1.1, v.drop y.2)
  have hg : SmoothAt ((P.prod A).prod (TangleCategory.Euclidean v.rank)) N g (z, v.lift z.2) := by
    have inr := (v.smooth_drop _ mz.1.2).comp
      (x := (z, v.lift z.2)) (f := Prod.snd) (A := (P.prod A).prod (TangleCategory.Euclidean v.rank)) smoothAt_snd
    exact SmoothAt.comp (A := (P.prod A).prod (TangleCategory.Euclidean v.rank)) (B := P.prod A)
      (f := fun y => (y.1.1, v.drop y.2))
      (by dsimp; rw [v.at_drop mz.1.2]; exact hf.1)
      (smoothAt_fst.fst.pair inr)
  have hl : SmoothAt (P.prod A) (TangleCategory.Euclidean v.rank) (fun y => v.lift y.2) z :=
    (v.smooth_lift _).comp smoothAt_snd
  have h := smoothAt_deriv_slice (TangleCategory.Euclidean v.rank).atlas.dim (N).atlas.dim
    (a := fun y : (P.prod A).X => v.lift y.2) hg hl
  refine SmoothGermWithin.continuous (A := P.prod A) (B := vec (Skein.Euclidean v.rank →L[ℝ] W)) ?_
    mz
  refine h.smoothGermWithin.congr ?_
  filter_upwards [self_mem_nhdsWithin, hf.near.filter_mono nhdsWithin_le_nhds] with y my hf
  have k := v.at_drop my.1.2
  have c : SmoothAt A N (fun x => f (y.1, x)) (v.drop (v.lift y.2)) := by
    rw [k]; exact hf.1.slice
  refine (c.d_comp (A := TangleCategory.Euclidean v.rank) (B := A) (x := v.lift y.2) (f := v.drop)
      (v.smooth_drop _ my.1.2)).trans ?_
  rw [k, (hf.jet my.1.1.2 my.2).2]

lemma bij_ball {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : E →L[ℝ] E} (h : L ∈ Metric.ball (.id ℝ E) 1) : Bijective L := by
  suffices i : Injective L from
    ⟨i, L.toLinearMap.injective_iff_surjective.mp i⟩
  refine (injective_iff_map_eq_zero L).mpr fun x hx => ?_
  by_contra hx0
  rw [Metric.mem_ball, dist_eq_norm] at h
  have b := ((L - ContinuousLinearMap.id ℝ E).le_opNorm x).trans_lt
    (mul_lt_mul_of_pos_right h (norm_pos_iff.mpr hx0))
  rw [sub_apply, hx, ContinuousLinearMap.id_apply, zero_sub,
    norm_neg, one_mul] at b
  exact lt_irrefl _ b

lemma build_normal {H : Set P.X} [T2Space P.X] [SecondCountableTopology P.X]
    (hc : IsClosed H) {F : P.X → Skein.Euclidean n →L[ℝ] W}
    (ct : ContinuousOn F H) (surj : ∀ x ∈ H, Surjective (F x)) :
    ∃ b, (∀ x, SmoothAt P (vec (W →L[ℝ] Skein.Euclidean n)) b x) ∧
      (∀ x ∈ H, Bijective ((F x).comp (b x))) := by
  let C x := {L : W →L[ℝ] Skein.Euclidean n | (F x).comp L ∈ Metric.ball (.id ℝ W) 1}
  have cv x (_ : x ∈ H) : Convex ℝ (C x) :=
    (convex_ball (ContinuousLinearMap.id ℝ W) 1).linear_preimage
      (ContinuousLinearMap.compL ℝ W _ _ (F x)).toLinearMap
  obtain ⟨b, sb, hb⟩ := convex_constraints P rfl hc C cv (fun x hx => by
    obtain ⟨L, e⟩ := (F x).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (surj x hx))
    have c : ContinuousWithinAt (fun y => (F y).comp L) H x :=
      (ct x hx).clm_comp continuousWithinAt_const
    exact ⟨_, (smoothAt_const L).smoothGermWithin,
      c (show Metric.ball (.id ℝ W) 1 ∈ 𝓝 ((F x).comp L) from
        e.symm ▸ Metric.ball_mem_nhds _ one_pos)⟩)
  exact ⟨b, sb, fun x hx => bij_ball (hb x hx)⟩

structure CenteredDisk (P : OpenManifold k) (A : OpenManifold l)
    (S : (P.X × A.X) × W → A.X) (z : P.X × A.X) : Prop where
  smoothAt : SmoothAt ((P.prod A).prod N) A S (z, 0)
  center : ∀ᶠ y in 𝓝 z, S (y, 0) = y.2

lemma build_disk {ι : Type*} [Finite ι] {s : ι → Set P.X}
    [T2Space P.X] [SecondCountableTopology P.X]
    [T2Space A.X] [SecondCountableTopology A.X]
    (hd : IsClosed D) (hk : IsCompact K) (hs : ∀ i, IsClosed (s i))
    (hn : ∀ i, ∀ z ∈ (D ∩ s i) ×ˢ K, RegularFamilyAt P A (s i) a z) :
    ∃ S, (∀ z, z.2 ∈ K → CenteredDisk P A S z) ∧
      ∀ i, ∀ z ∈ supportLocus a D K (s i),
        Bijective (pullFrame N (fun v => S (z, v)) (a z.1) 0) := by
  cases isEmpty_or_nonempty A.X
  · exact ⟨fun y => y.1.2, fun z => isEmptyElim z.2, fun _ z => isEmptyElim z.2⟩
  obtain ⟨v⟩ := EuclideanRetraction.exists_euclideanRetraction hk
  let F (z : P.X × A.X) := (a z.1 z.2).comp (v.retractDeriv z.2)
  let H := ⋃ i, supportLocus a D K (s i)
  have hi i := supportLocus_closed hd hk.isClosed (hs i) (hn i)
  have ct : ContinuousOn F H :=
    (locallyFinite_of_finite _).continuousOn_iUnion hi fun i => supportLocus_slope v (hn i)
  have surj : ∀ z ∈ H, Surjective (F z) := by
    intro z mz
    obtain ⟨i, m⟩ := mem_iUnion.mp mz
    exact ((hn i z m.1).surjective m.1.1.2 m.2).comp (show Surjective (v.retractDeriv z.2)
      from fun u => ⟨_, v.left m.1.2 u⟩)
  let : T2Space (P.prod A).X := inferInstanceAs (T2Space (P.X × A.X))
  let : SecondCountableTopology (P.prod A).X :=
    inferInstanceAs (SecondCountableTopology (P.X × A.X))
  obtain ⟨b, sb, hb⟩ := build_normal (P := P.prod A)
    (isClosed_iUnion_of_finite hi) ct surj
  change P.X × A.X → W →L[ℝ] Skein.Euclidean v.rank at b
  let f (y : (P.X × A.X) × W) := v.lift y.1.2 + b y.1 y.2
  have sf (z) : SmoothAt ((P.prod A).prod N) (TangleCategory.Euclidean v.rank) f (z, 0) :=
    ((v.smooth_lift _).comp smoothAt_fst.snd).add
      ((((sb _).comp smoothAt_fst).prodVec smoothAt_snd).post _ (contDiff_fst.clm_apply contDiff_snd)
        (TangleCategory.Euclidean v.rank).atlas.dim)
  have f0 (z) : f (z,0) = v.lift z.2 := by simp [f]
  have sd z (m : z.2 ∈ K) : SmoothAt (TangleCategory.Euclidean v.rank) A v.drop (f (z, 0)) := by
    rw [f0]; exact v.smooth_drop _ m
  refine ⟨v.drop ∘ f, fun z m => ⟨(sd z m).comp (sf z), ?_⟩, fun i z m => ?_⟩
  · filter_upwards [continuousAt_snd.eventually (v.round _ m)] with y h
    rw [comp_apply, f0]; exact h
  · have df : derivAt N (TangleCategory.Euclidean v.rank) (fun u => f (z, u)) 0 = b z :=
      (d_self (N).atlas.dim (TangleCategory.Euclidean v.rank).atlas.dim _ _).trans
        ((b z).hasFDerivAt.const_add (v.lift z.2)).fderiv
    rw [pullFrame_eq]
    change Bijective (⇑((a z.1 ((v.drop ∘ f) (z, 0))).comp
      (derivAt N A (v.drop ∘ (fun u => f (z, u))) 0)))
    rw [(sd z m.1.2).d_comp (A := N) (B := TangleCategory.Euclidean v.rank) (x := 0)
      (f := fun u => f (z, u)) (sf z).slice, df]
    rw [comp_apply, f0, v.at_drop m.1.2]
    exact hb z (mem_iUnion.mpr ⟨i, m⟩)

end NormalDisplacement

end

end OAI.Geometry.Skein.FramedFamily
