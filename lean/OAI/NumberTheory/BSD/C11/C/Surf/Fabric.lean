module

public import OAI.NumberTheory.BSD.C11.C.Curve.Setup
import OAI.NumberTheory.BSD.C11.C.GrLim.API

/-!
# Surface interpolation

First sharpness detection on both axes and one diagonal. Then a
fabric of compatible path tuples, filling rectangular grids.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.Weave

open AG AuxGeom ShaFiniteness Stage HeckeWeil.AR Function Finset Filter
open scoped AuxFast


def Detector (D : FormMat) (S : Finset basePt) :=
  Cross (D 0 0) (D 1 1) |D 0 1| S

lemma exists_detector {D : FormMat} (hd : Big D) : ∃ S, Detector D S :=
  exists_cross (abs_nonneg _) hd.hor.le hd.ver.le

lemma detector_rect (I J : Finset Tors) :
    Detector (box #I #J) (rect I J) := by
  rw [Detector, box_b, box_h, box_l, abs_zero]
  exact cross_full I J

lemma prim_hor : Prim ![1,0] := ⟨1,0,by simp⟩
lemma prim_ver : Prim ![0,1] := ⟨0,1,by simp⟩
lemma prim_diag (e : ℤ) : Prim ![1,e] := ⟨1,0,by simp⟩

namespace Setup

variable {C : Stage} {W : C.Obj} {ℓ : Type} (s : Setup C W ℓ)
variable {H H' : Line M.sp} {d d' : ℤ} {w : letterDir}

variable {L : Line surf.sp} {D : FormMat}

def square (L : Line surf.sp) : Loom basePt W :=
  fun A => s.g.cut (fun n => squareCode (s.G₀ n) L A)

lemma compat_square (L : Line surf.sp) : (s.square L).Compat := by
  intro A B h
  apply Obj.Hom.map_le.mpr
  refine fun x hx => s.good.restrict_mem (fun r : B => (⟨r,h r.property⟩ : A)) ?_ x hx
  intro n y hy
  rw [mem_squareCode] at hy ⊢
  exact hy.imp fun v hv r => hv ⟨r,h r.property⟩

lemma positive (hd : Testable s.T D) (hw : w ≠ 0) : s.O.Positive w (val D w) :=
  ⟨hd.1.val_pos hw, fun l =>
    (val_add D (s.T l) w) ▸ (hd.2 l).val_pos hw⟩

variable [Geometry]

lemma square_restrict (h : Form L D) (hd : Big D)
    {A : Finset Tors} {B : Finset basePt} {x} (hx : x ∈ s.square L B)
    (t : basePt) (hw : w ≠ 0) (sub : ∀ r ∈ A, walk t w r ∈ B) :
    (fun r : A => x ⟨_,sub r r.property⟩) ∈ s.curve t w (pull L t w) A := by
  refine s.good.restrict_mem (fun r : A => (⟨_,sub r r.property⟩ : B)) ?_ x hx
  intro n y hy
  rw [mem_squareCode] at hy
  obtain ⟨v,hv⟩ := hy
  apply Gauge.mem_code_pool.mpr
  exact ⟨_, Geometry.square_path h hd (G := s.G₀ n) ⟨v, fun _ => rfl⟩ t hw,
    fun r => hv ⟨_,sub r r.property⟩⟩

lemma square_propagates (h : Form L D) (hd : Testable s.T D)
    {l : ℓ} {A : Finset Tors} (hA : Level A) (hw : Prim w)
    (large : s.O.Large w (val D w) A)
    {x} (hx : x ∈ (spray (rect A A) (s.e l)).map (s.square L (rect A A))) :
    Propagates (fun t => ∀ ht, x ⟨t,ht⟩ = 0) A w (val (D+s.T l) w) := by
  intro t ht I hI card vanish
  rw [val_add] at card
  let sub : A → rect A A := fun r => ⟨_, hA.mem_walk ht w r.property⟩
  have ker := s.projects w hw _ (s.positive hd hw.ne_zero) t _
    (Geometry.pull_deg h t w) A large l I hI card
  have vz : (fun r : A => x (sub r)) = 0 := by
    refine ker _ ?_ (fun r hr => vanish r hr _)
    obtain ⟨y,hy,rfl⟩ := Obj.Hom.mem_map.mp hx
    exact Obj.Hom.mem_map.mpr
      ⟨_, s.square_restrict h hd.1 hy t hw.ne_zero (fun _ => hA.mem_walk ht w), rfl⟩
  intro r hr _; exact congrFun vz ⟨r,hr⟩

variable [Finite ℓ]

/-- Once A is a sufficiently large finite subgroup, detection. -/
lemma eventually_detects (h : Form L D) (hd : Testable s.T D)
    {l : ℓ} {S} (hS : Detector (D + s.T l) S) :
    ∀ᶠ n : ℤ in atTop, ∀ A, Level A → n < #A →
      ∀ sub : S ⊆ rect A A,
      Detects ((spray (rect A A) (s.e l)).map (s.square L (rect A A))) sub := by
  let E := D + s.T l
  have he : Big E := hd.2 l
  obtain ⟨e,heps,heq⟩ := he.val_diag
  let large w := s.eventually_large w (val D w)
  filter_upwards [large ![1,0], large ![0,1], large ![1,e],
    eventually_ge_atTop (E 1 1 + E 0 0 * E 1 1)] with n hb hv he' size A hA hn sub x hx hz
  have vanish : ∀ t ∈ rect A A, ∀ ht, x ⟨t,ht⟩ = 0 := by
    refine Cross.fill hS he.hor he.ver heps hA sub (size.trans hn.le)
      ?_ ?_ ?_ (fun t ht _ => hz t ht)
    · rw [← val_hor (D + s.T l)]; exact s.square_propagates h hd hA prim_hor (hb A hn) hx
    · rw [← val_ver (D + s.T l)]; exact s.square_propagates h hd hA prim_ver (hv A hn) hx
    · rw [← heq]; exact s.square_propagates h hd hA (prim_diag _) (he' A hn) hx
  exact funext fun t => vanish t t.property _

lemma ready_square (h : Form L D) (hd : Testable s.T D)
    {l} {S} (hS : Detector (D + s.T l) S) :
    (s.square L).Ready s.e l S := by
  classical
  cases nonempty_fintype ℓ
  refine s.ready_of (fun l => Detector (D + s.T l))
    (fun l => exists_detector (hd.2 l)) ?_ hS
  intro V hV B
  obtain ⟨n,hn⟩ := (eventually_all.mpr fun l => s.eventually_detects h hd (hV l)).exists
  obtain ⟨B',hB'⟩ := Geometry.square_len h hd.1
  obtain ⟨A,hA,sub,size⟩ := exists_level (B ∪ B' ∪ univ.biUnion V) n
  rw [union_subset_iff, union_subset_iff] at sub
  have ss (l) := (subset_biUnion_of_mem V (mem_univ l)).trans sub.2
  refine ⟨rect A A, sub.1.1,
    ⟨ss, fun l => hn l A hA size _, ?_, fun l => s.stable l _⟩⟩
  rw [square, s.good.len_smul
    (fun n => hB' _ sub.1.2 _ (s.initial n).exact)]
  rw [diag_vol s.diag, ← det_mean s.mean s.mean_det]
  simp_rw [← fun l => (hd.2 l).card_cross (hV l), Int.cast_natCast]

/-- A surface filled by tuples satisfying every curve restriction. -/
lemma fabric [C.Strict]
    (I J : Finset Tors)
    (ht : ∀ l, Testable s.T (box #I #J - s.T l))
    (f : rect I J → W) :
    ∃ z : basePt → W, (∀ t : rect I J, z t = f t) ∧
      ∀ t w, w ≠ 0 →
        (fun r => z (walk t w r)) ∈ s.paths t w (pull (formLine (box #I #J)) t w) := by
  let L := formLine (box #I #J)
  have hL (l) := Geometry.form_sub (form_formLine (box_symm #I #J)) (s.twist_form l)
  have ready : Loom.ReadyPatch (fun l => s.square (L - s.O.theta l)) s.e (rect I J) :=
    ⟨s.diag, fun _ => s.compat_square _, fun l => s.ready_square (hL l) (ht l)
      (by rw [sub_add_cancel]; exact detector_rect ..)⟩
  obtain ⟨z,hz,v⟩ := (ready.fill f).exists
  refine ⟨z,v,?_⟩
  intro t w hw l A
  classical
  have hh := s.square_restrict (hL l) (ht l).1 (hz l (A.image (walk t w))) t hw
    (fun _ => mem_image_of_mem _)
  rw [pull, Line.sub_pull] at hh
  exact hh

end Setup

lemma pull_box (m n : ℕ) (t : basePt) (w : letterDir) :
    pull (formLine (box m n)) t w =
      m • θ (Map.const (t 0).pt + w 0 • Map.id) +
      n • θ (Map.const (t 1).pt + w 1 • Map.id) := by
  rw [pull, formLine, box, mat_pull, mat_diagonal, Fin.sum_univ_two]
  simp

lemma pull_hor (m n : ℕ) (y : Tors) :
    pull (formLine (box m n)) ![0,y] ![1,0] = standard m := by
  simp [pull_box, standard]

lemma pull_ver (m n : ℕ) (x : Tors) :
    pull (formLine (box m n)) ![x,0] ![0,1] = standard n := by
  simp [pull_box, standard]

namespace Setup

variable {C : Stage} {W : C.Obj} {ℓ : Type} (s : Setup C W ℓ)
variable {H H' : Line M.sp} {d d' : ℤ} {w : letterDir}

/-- Conclusion of the axis reconstruction. -/
structure AxisResult (G : Gauge W (Fin 2)) : Prop where
  good : G.Good s.k
  acts : ∀ a, s.g.Stable a → (∀ l, Commute a (s.e l)) → G.Acts a
  hor : ∀ᶠ m in atTop, ∀ y,
    G.pool ![0,y] ![1,0] (standard m) ≤ s.paths ![0,y] ![1,0] (standard m)
  ver : ∀ᶠ n in atTop, ∀ x,
    G.pool ![x,0] ![0,1] (standard n) ≤ s.paths ![x,0] ![0,1] (standard n)

def Hor (z : basePt → W) (m : ℕ) : Prop :=
  ∀ y, (fun r => z ![r,y]) ∈ s.paths ![0,y] ![1,0] (standard m)

def Ver (z : basePt → W) (n : ℕ) : Prop :=
  ∀ x, (fun r => z ![x,r]) ∈ s.paths ![x,0] ![0,1] (standard n)

def AllLines (z : basePt → W) (m n : ℕ) : Prop :=
  ∀ t w, w ≠ 0 → (fun r => z (walk t w r)) ∈ s.paths t w (pull (formLine (box m n)) t w)

variable {s} {m n : ℕ} {z : basePt → W}

lemma AllLines.hor (h : s.AllLines z m n) : s.Hor z m := by
  intro y
  simpa only [pull_hor, walk_hor] using h ![0,y] _ prim_hor.ne_zero

lemma AllLines.ver (h : s.AllLines z m n) : s.Ver z n := by
  intro x
  simpa only [pull_ver, walk_ver] using h ![x,0] _ prim_ver.ne_zero

variable [Finite ℓ] [C.Strict] [Geometry] [GaugeAPI]

lemma allLines_of_axes
    (ht : ∀ l, Testable s.T (box m n - s.T l))
    (hm : s.High ![1,0] m) (hn : s.High ![0,1] n)
    (hor : s.Hor z m) (ver : s.Ver z n) :
    s.AllLines z m n := by
  obtain ⟨I,rfl⟩ := Infinite.exists_subset_card_eq Tors m
  obtain ⟨J,rfl⟩ := Infinite.exists_subset_card_eq Tors n
  obtain ⟨z',v,h⟩ := s.fabric I J ht (fun t => z t)
  change s.AllLines z' #I #J at h
  have first (x y) (hy : y ∈ J) : z' ![x,y] = z ![x,y] := by
    have re := s.ready_paths ![0,y] prim_hor (deg_standard #I) hm (I := I) rfl
    exact congrFun (re.unique (h.hor y) (hor y)
      (fun i hi => v ⟨![i,y], mem_rect.mpr ⟨hi,hy⟩⟩)) x
  have e : z' = z := by
    funext t
    have re := s.ready_paths ![t 0,0] prim_ver (deg_standard #J) hn (I := J) rfl
    rw [show t = ![t 0,t 1] by ext i; fin_cases i <;> rfl]
    exact congrFun (re.unique (h.ver _) (ver _) (first _)) (t 1)
  rwa [← e]

namespace AxisResult

variable {G : Gauge W (Fin 2)} (r : s.AxisResult G)
include r

lemma high_restrict (t : basePt) (hw : Prim w) :
    ∀ᶠ m in atTop,
      G.pool t w (pull (formLine (box m m)) t w) ≤
      s.paths t w (pull (formLine (box m m)) t w) := by
  have high (w) : ∀ᶠ m : ℕ in atTop, s.High w m :=
    tendsto_natCast_atTop_atTop.eventually (s.eventually_high w)
  filter_upwards [Geometry.path_lift r.good.exact t hw,
    eventually_testable s.T s.symm, high ![1,0], high ![0,1], r.hor, r.ver]
    with m lift ht hi hj hor ver f hf
  obtain ⟨z,hz,v⟩ := lift f hf
  have big : Big (box m m) :=
    ⟨box_symm .., by simpa only [box_l, abs_zero, box_b] using hi.pos,
      by simpa only [box_l, abs_zero, box_h] using hj.pos⟩
  have paths := Geometry.square_path (form_formLine big.symm) big hz
  rw [← funext v]
  refine allLines_of_axes (fun l => ht l m le_rfl m le_rfl) hi hj (z := z)
    (fun y => hor y ?_) (fun x => ver x ?_) t w hw.ne_zero
  · simpa only [pull_hor, walk_hor] using paths ![0,y] prim_hor.ne_zero
  · simpa only [pull_ver, walk_ver] using paths ![x,0] prim_ver.ne_zero

lemma step_down (t : basePt) (hw : Prim w)
    (h : Deg H d) (hd : s.High w d)
    (h' : Deg H' d') (hd' : s.High w d') (gap : 1 < d' - d)
    (inc : G.pool t w H' ≤ s.paths t w H') :
    G.pool t w H ≤ s.paths t w H := by
  classical
  intro x hx
  obtain ⟨I,hI⟩ := exists_sample hd.pos.le
  obtain ⟨y,hy,v⟩ := ((s.ready_paths t hw h hd hI).fill (fun i => x i)).exists
  suffices x = y from this.symm ▸ hy
  funext i
  obtain ⟨f,hf,A,hA,fz,dj⟩ :=
    Geometry.reduced (Geometry.deg_sub h' h) gap (insert i I)
  obtain ⟨hi,dj⟩ := disjoint_insert_left.mp dj
  have card : (#(I ∪ A) : ℤ) = d' := by rw [card_union_of_disjoint dj]; omega
  have eq : (fun j => s.k.map W (f j) (x j)) = (fun j => s.k.map W (f j) (y j)) := by
    refine (s.ready_paths t hw h' hd' card).unique
      (inc (Gauge.pool_mul r.good.linear h.deg' hd.pos h'.deg' hd'.pos hf hx))
      (s.paths_mul h hd h' hd' hf hy) ?_
    intro j hj
    rcases mem_union.mp hj with hj|hj
    · exact congrArg _ (v ⟨j,hj⟩).symm
    · rw [(fz j).mpr hj, map_zero]; rfl
  have unit : s.k.map W ((f i)⁻¹) * s.k.map W (f i) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (mt (fz i).mp hi), map_one]
  change (1 : W.End) (x i) = (1 : W.End) (y i)
  rw [← unit]
  exact congrArg (s.k.map W ((f i)⁻¹)) (congrFun eq i)

lemma predict (t : basePt) (hw : Prim w)
    (h : Deg H d) (hd : s.High w d) :
    G.pool t w H ≤ s.paths t w H := by
  have tv : Tendsto (fun m => val (box m m) w) atTop atTop :=
    tendsto_atTop_mono (fun m => box_val_self m hw.ne_zero) tendsto_natCast_atTop_atTop
  obtain ⟨m,hm,hv,gap⟩ := ((r.high_restrict t hw).and (tv.eventually
    ((s.eventually_high w).and (eventually_gt_atTop (d+1))))).exists
  exact r.step_down t hw h hd (Geometry.pull_deg (form_formLine (box_symm ..)) t w)
    hv (by omega) hm

lemma mds (t : basePt) (hw : Prim w) (h : Deg H d) (hd : s.High w d) :
    G.MDS t w H d := by
  intro I hI
  have inj : Injective (G.ev t w H I) := by
    intro x y he
    have mem (z) : (fun a => G.read t w H a z) ∈ s.paths t w H :=
      r.predict t hw h hd (Gauge.mem_pool.mpr ⟨_, fun _ => rfl⟩)
    have v := (s.ready_paths t hw h hd hI).unique (mem x) (mem y)
      (fun i hi => congrFun he ⟨i,hi⟩)
    obtain ⟨J,hJ⟩ := Infinite.exists_subset_card_eq Tors (#I + 1)
    have large : d < #J := by omega
    exact GaugeAPI.ev_injective G h.deg' hd.pos large t w (funext fun j => congrFun v j)
  refine ⟨inj, Obj.Hom.range_eq_top.mp (eq_of_len_eq le_top ?_)⟩
  rw [Obj.Hom.range, Obj.Hom.len_map_of_injective inj]
  change (G.F.on (testVB t w H)).vol = (C.copies I W).vol
  rw [Gauge.vol_testVB r.good.exact h.deg' hd.pos, ← hI, copies, Obj.vol_pi]
  simp [mul_comm]

omit [C.Strict] [GaugeAPI] in
lemma matched : G.Matched s.k s.k₀ s.u s.g s.G₀ s.O s.e where
  good := r.good
  initial := s.initial
  grGood := s.good
  valid := s.valid
  diag := s.diag
  centered := s.centered
  stable := s.stable
  acts l := r.acts _ (s.stable l) (s.diag.commute l)

lemma matches_prim (hw : Prim w) : G.Matches s.g s.G₀ s.O s.e w := by
  have hi (l) : ∀ᶠ d in atTop, s.High w (d + s.O.slope l w) :=
    (tendsto_atTop_add_const_right atTop _ tendsto_id).eventually (s.eventually_high w)
  filter_upwards [s.O.eventually_positive w, eventually_all.mpr hi]
    with d hd hi t H h A hA
  have adj (l) := Geometry.deg_add h (s.valid l t w)
  apply r.matched.squeeze h hd hA adj
  intro l
  apply Obj.Hom.map_le.mpr
  intro x hx
  obtain ⟨y,hy,v⟩ := Gauge.mem_code_pool.mp hx
  have hp := r.predict t hw (adj l) (hi l) hy l A
  rw [adjusted, add_sub_cancel_right] at hp
  rw [← funext v]
  exact hp

omit [Finite ℓ] [GaugeAPI] in
lemma matches_zero : G.Matches s.g s.G₀ s.O s.e 0 := by
  filter_upwards [eventually_gt_atTop 0] with d hd t H h A hA l
  rw [Geometry.constant s.initial s.good r.good h hd hA.1, Offset.on, track_const,
    (s.twist_form l).rigid.pull_const, add_zero]

/-- Hence matching all requisite directions. -/
lemma letter : G.Letter s.k s.k₀ s.u s.g s.G₀ s.O s.e where
  toMatched := r.matched
  matches_dir _ hw := hw.elim r.matches_prim (fun h => h.symm ▸ r.matches_zero)
  high w hw := (s.eventually_high w).mono fun _ hi t _ h => r.mds t hw h hi
  acts_of_stable := r.acts

end AxisResult
end Setup
end OAI.NumberTheory.BSD.C11.Weave
