module
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Scaling
public import OAI.NumberTheory.BSD.RADCOM.Cat.Saturation.Linear
public import OAI.NumberTheory.BSD.RADCOM.Pencil.UL
import OAI.NumberTheory.BSD.RADCOM.Pencil.Push
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Complete

/-! Rank ultralimit with saturation for frames. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.SF.Frame

open Sheet Filter Topology

variable {T : Tower} {C : Sheet} [C.Length]
  {ι : Type} {U : Ultrafilter ι}
  {Ω : Set Pos} {p : Finset Pos} {u v : HMat ℕ} {x y : Pos} {F G : ι → Frame T C}

section
variable [UPTheory] [C.Reg] [C.Tensor] [C.Rectangle] [C.ProductLength]
section
variable (R : C.Ret U)

def ROb (X : ι → C.Ob) := R.φ.ob (UP.ob U X)
def RArr (f : ι → C.Arr) := R.φ.arr (UP.arr U f)

lemma ROb_eq {X Y} (h : ∀ᶠ i in U, X i = Y i) : ROb R X = ROb R Y :=
  congrArg R.φ.ob (UP.ob_congr h)
lemma RArr_eq {f g} (h : ∀ᶠ i in U, f i = g i) : RArr R f = RArr R g :=
  congrArg R.φ.arr (UP.arr_congr h)

lemma RArr_comp {f g : ι → C.Arr} (hg : UP.FitsArr U g) (hf : UP.FitsArr U f)
    (e : ∀ᶠ i in U, (f i).tgt = (g i).src) :
    RArr R g ⊚ RArr R f = RArr R (fun i => g i ⊚ f i) := by
  unfold RArr
  rw [UP.arr_comp hg hf, R.φ.arr_comp _ (R.φ.dom_all _) (R.φ.dom_all _) (R.φ.dom_all _)]
  rw [UP.tgt_arr, UP.src_arr]
  exact UP.ob_congr e

def ulim (F : ι → Frame T C) : Frame T C where
  obj u := ROb R (fun i => (F i).obj u)
  map u v s := RArr R (fun i => (F i).map u v s)
  sw x y u := RArr R (fun i => (F i).sw x y u)
  map_on _ _ _ := R.φ.arr_on (UP.arr_on (.of_forall fun i => (F i).map_on ..))
  sw_on _ _ _ := R.φ.arr_on (UP.arr_on (.of_forall fun i => (F i).sw_on ..))

lemma ulim_obj (u) : (ulim R F).obj u = ROb R (fun i => (F i).obj u) := rfl
lemma ulim_map (u v s) : (ulim R F).map u v s = RArr R (fun i => (F i).map u v s) := rfl
lemma ulim_sw (x y u) : (ulim R F).sw x y u = RArr R (fun i => (F i).sw x y u) := rfl

lemma ulim_pen (p) : (ulim R F).pen p =
    (Pen.ul U (fun i => (F i).pen p) (marks p) (box p)).push R.φ := rfl

end

lemma eventually_ulim_const (U : Ultrafilter ι) (X : Frame T C) :
    ∀ᶠ R in C.returns U, ulim R (fun _ => X) = X := by
  filter_upwards [
    returns_all (fun u => eventually_fixed U (X.obj u)),
    returns_all (fun u => returns_all (fun v => returns_all
      (fun s => eventually_keeps U (X.map u v s)))),
    returns_all (fun x => returns_all (fun y => returns_all
      (fun u => eventually_keeps U (X.sw x y u))))] with R ho hm hs
  exact ext_data (fun _ => R.ob_eq (ho _)) (fun _ _ _ => (hm ..).arr_eq)
    (fun _ _ _ => (hs ..).arr_eq)

end

structure Fits (U : Ultrafilter ι) (F : ι → Frame T C) (Ω : Set Pos) : Prop where
  obj {u : HMat ℕ} : Good Ω u → UP.Fits U (fun i => (F i).obj u)

lemma Fits.const (X : Frame T C) : Fits U (fun _ => X) Ω where
  obj {u} _ := ⟨X.r u, .of_forall fun _ => le_rfl⟩

lemma Fits.map (h : Fits U F Ω) (hu : Good Ω u) (hv : Good Ω v) (s) :
    UP.FitsArr U (fun i => (F i).map u v s) :=
  .of_on (h.obj hu) (h.obj hv) (.of_forall fun i => (F i).map_on ..)

lemma Fits.sw (h : Fits U F Ω) (s : Sw Ω x y) (hu : Good Ω u) :
    UP.FitsArr U (fun i => (F i).sw x y u) :=
  .of_on (h.obj hu) (h.obj (hu.swap s)) (.of_forall fun i => (F i).sw_on ..)

lemma Fits.pen (h : Fits U F Ω) (hp : (↑p : Set Pos) ⊆ Ω) :
    Pen.ULFits U (fun i => (F i).pen p) (box p) where
  mem hu := .of_forall fun _ => hu
  obj hu := h.obj ⟨_,hp,hu⟩

def Covers (U : Ultrafilter ι) (Ω : Set Pos) (W : ι → Set Pos) : Prop :=
  ∀ x ∈ Ω, ∀ᶠ i in U, x ∈ W i

lemma Covers.const : Covers U Ω (fun _ => Ω) :=
  fun _ hx => .of_forall fun _ => hx

variable {W : ι → Set Pos}

lemma Covers.sub (cv : Covers U Ω W) (hp : (↑p : Set Pos) ⊆ Ω) :
    ∀ᶠ i in U, (↑p : Set Pos) ⊆ W i :=
  (eventually_all_finset p).mpr (fun x hx => cv x (hp hx))

lemma Covers.good (cv : Covers U Ω W) (hu : Good Ω u) :
    ∀ᶠ i in U, Good (W i) u := by
  obtain ⟨p,hp,hu⟩ := hu
  exact (cv.sub hp).mono fun _ h => hu.good h

lemma Covers.sw (cv : Covers U Ω W) (s : Sw Ω x y) :
    ∀ᶠ i in U, Sw (W i) x y :=
  ((cv x s.left).and (cv y s.right)).mono fun _ h => ⟨h.1,h.2,s.kind⟩

lemma Covers.fits [T.Laws] [C.Linear KB] (cv : Covers U Ω W)
    (rd : ∀ᶠ i in U, (F i).Ready (W i)) (fit : UP.Fits U (fun i => (F i).obj 0)) :
    Fits U F Ω := by
  constructor
  rintro u ⟨p,hp,hu⟩
  obtain ⟨t,ht,h⟩ := hu.exists_le_radial
  obtain ⟨c,hc⟩ := fit
  refine ⟨(t:ℝ)^p.card * c, ?_⟩
  filter_upwards [rd,hc,cv.sub hp] with i rd hc hp
  apply (rd.valid.rank_mono (hu.good hp) ((ok_radial _ ht).good hp) h).trans
  rw [rd.tame hp t ht]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

variable [UPTheory] [C.Reg] [C.Tensor] [C.Rectangle] [C.ProductLength]
variable (R : C.Ret U)

lemma Fits.rank (h : Fits U F Ω) (hu : Good Ω u) :
    Tendsto (fun i => (F i).r u) U (𝓝 ((ulim R F).r u)) := by
  unfold r
  rw [ulim_obj, ROb, R.φ.rk_ob (R.φ.dom_all _)]
  exact UP.ob_rk (h.obj hu)

/-- Ent passes to the limit. -/
lemma Fits.ent (h : Fits U F Ω) (g : Fits U G Ω) (cv : Covers U Ω W)
    {f} (hf : ∀ᶠ i in U, (F i).Ent (W i) (G i) (f i)) :
    (ulim R F).Ent Ω (ulim R G) (RArr R f) := by
  let a i := Classical.epsilon fun a => (F i).Hom (W i) (G i) a ∧ a 0 = f i
  have ha : ∀ᶠ i in U, (F i).Hom (W i) (G i) (a i) ∧ a i 0 = f i :=
    hf.mono fun _ h => Classical.epsilon_spec h
  have on {u} (hu : Good Ω u) : ∀ᶠ i in U, a i u :ₒ (F i).obj u ⟶ (G i).obj u :=
    (ha.and (cv.good hu)).mono fun _ ⟨ha,hu⟩ => ha.1.on hu
  have fit {u} (hu : Good Ω u) := UP.FitsArr.of_on (h.obj hu) (g.obj hu) (on hu)
  refine ⟨fun u => RArr R (fun i => a i u), ⟨fun hu => R.φ.arr_on (UP.arr_on (on hu)),
    ?_, ?_⟩, RArr_eq R (ha.mono fun _ h => h.2)⟩
  · intro u v s hu hv hs
    rw [ulim_map, ulim_map, RArr_comp R (g.map hu hv _) (fit hu),
      RArr_comp R (fit hv) (h.map hu hv _)]
    · apply RArr_eq
      filter_upwards [ha,cv.good hu,cv.good hv] with i ha hu hv
      exact ha.1.natural hu hv hs
    · exact (on hv).mono fun _ hi => by simp [hi.src]
    · exact (on hu).mono fun _ hi => by simp [hi.tgt]
  · intro x y u s hu
    rw [ulim_sw, ulim_sw, RArr_comp R (g.sw s hu) (fit hu),
      RArr_comp R (fit (hu.swap s)) (h.sw s hu)]
    · apply RArr_eq
      filter_upwards [ha,cv.sw s,cv.good hu] with i ha s hu
      exact ha.1.comm s hu
    · exact (on (hu.swap s)).mono fun _ hi => by simp [hi.src]
    · exact (on hu).mono fun _ hi => by simp [hi.tgt]

section
variable [C.Linear KB] [R.φ.Linear KB]

lemma Fits.valid (h : Fits U F Ω) (cv : Covers U Ω W)
    (hf : ∀ᶠ i in U, (F i).Valid (W i)) : (ulim R F).Valid Ω where
  ex hp := by
    rw [ulim_pen]
    refine ((h.pen hp).ex (box_domain _) ?_).push R.φ (fun _ _ => R.φ.dom_all _)
    exact (hf.and (cv.sub hp)).mono fun _ h => h.1.ex h.2
  linear hp := by
    rw [ulim_pen]
    refine ((h.pen hp).linear ?_).push R.φ (fun _ _ => R.φ.dom_all _)
    exact (hf.and (cv.sub hp)).mono fun _ h => h.1.linear h.2
  sw_iso s hu := by
    rw [ulim_sw, RArr]
    refine R.φ.iso_arr (UP.arr_iso (h.sw s hu) ?_) (R.φ.dom_all _)
    filter_upwards [hf,cv.sw s,cv.good hu] with i hf s hu
    exact hf.sw_iso s hu
  sw_nat s hu hv hs := by
    simp only [ulim_map, ulim_sw]
    rw [RArr_comp R (h.map (hu.swap s) (hv.swap s) _) (h.sw s hu),
      RArr_comp R (h.sw s hv) (h.map hu hv _)]
    · apply RArr_eq
      filter_upwards [hf,cv.sw s,cv.good hu,cv.good hv] with i hf s hu hv
      exact hf.sw_nat s hu hv hs
    · simp
    · simp

lemma Fits.ready (h : Fits U F Ω) (cv : Covers U Ω W)
    (hf : ∀ᶠ i in U, (F i).Ready (W i)) : (ulim R F).Ready Ω := by
  refine ⟨h.valid R cv (hf.mono fun _ h => h.valid), ?_⟩
  intro p hp t ht
  refine tendsto_nhds_unique_of_eventuallyEq
    (h.rank R ((ok_radial _ ht).good hp)) ((h.rank R .zero).const_mul _) ?_
  exact (hf.and (cv.sub hp)).mono fun _ h => h.1.tame h.2 t ht
end


lemma eventually_RArr_of_tendsto {a : ι → C.Arr} {f} (h : Tendsto a U (𝓝 f)) :
    ∀ᶠ R in C.returns U, RArr R a = f := by
  have par := h.eventually (Arr.eventually_par f)
  have ft (X : C.Ob) : UP.Fits U (fun _ => X) := ⟨X.rk, .of_forall fun _ => le_rfl⟩
  have fa : UP.FitsArr U a :=
    .of_on (ft f.src) (ft f.tgt) (par.mono fun _ h => ⟨h.1,h.2⟩)
  have ff : UP.FitsArr U (fun _ => f) := ⟨ft _,ft _⟩
  have gra : (UP.arr U a).graph = (UP.arr U (fun _ => f)).graph := by
    rw [← UP.cut_graph fa, ← UP.cut_graph ff, UP.cut_eq_iff fa.graph ff.graph]
    simpa [Function.comp_def] using
      ((Arr.continuous_graph.tendsto f).comp h).dist (tendsto_const_nhds (x := f.graph))
  have eq : UP.arr U a = UP.arr U (fun _ => f) := by
    rw [← dist_eq_zero, Arr.dist_eq_graph ((UP.arr_par_iff fa ff).mpr par), gra]
    simp
  filter_upwards [eventually_keeps U f] with R hr
  rw [RArr, eq, hr.arr_eq]

variable [C.Sat]

lemma closed_ent (X Y : Frame T C) : IsClosed {f | X.Ent Ω Y f} := by
  apply isSeqClosed_iff_isClosed.mp
  intro a f ha hf
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have le : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have : FreeUl U := FreeUl.of_nat le
  obtain ⟨R,hR,hX,hY⟩ :=
    ((eventually_RArr_of_tendsto (hf.mono_left le)).and
      ((eventually_ulim_const U X).and (eventually_ulim_const U Y))).exists
  change X.Ent Ω Y f
  rw [← hX, ← hY, ← hR]
  exact Fits.ent R (.const X) (.const Y) .const (.of_forall ha)

variable [C.Linear KB] [C.Compatible KB]

lemma closed_sample (Ω : Set Pos) :
    IsClosed {s | ∃ F : Frame T C, F.Ready Ω ∧ F.sample Ω = s} := by
  apply isSeqClosed_iff_isClosed.mp
  intro a s ha hs
  choose F rd e using ha
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have le : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have : FreeUl U := FreeUl.of_nat le
  have t (u) : Tendsto (fun i => Sample.v ((F i).sample Ω) u) U (𝓝 (s.v u)) := by
    simp_rw [e]
    exact ((Sample.continuous_v u).tendsto s).comp (hs.mono_left le)
  have fit : Fits U F Ω := by
    constructor
    intro u hu
    obtain ⟨b,hb⟩ := exists_gt (s.v u)
    exact ⟨b, ((t u).eventually (gt_mem_nhds hb)).mono fun i hi =>
      ((F i).v_sample hu).symm.le.trans hi.le⟩
  obtain ⟨R,hR⟩ := (eventually_returns_linear U C KB).exists
  refine ⟨ulim R F, fit.ready R .const (.of_forall rd), Sample.ext fun u =>
    tendsto_nhds_unique ?_ (t u)⟩
  by_cases hu : Good Ω u
  · simp_rw [v_sample _ hu]
    exact fit.rank R hu
  · simp_rw [supported_sample _ _ hu]
    exact tendsto_const_nhds

end OAI.NumberTheory.BSD.RADCOM.SF.Frame

namespace OAI.NumberTheory.BSD.RADCOM.SF.Frame
open Filter

lemma covers_nat (U : Ultrafilter ℕ) [FreeUl U] (Ω : Set Pos) :
    ∃ p : ℕ → Finset Pos, (∀ n, (↑(p n) : Set Pos) ⊆ Ω) ∧ Covers U Ω (fun n => p n) := by
  classical
  obtain ⟨f,hf⟩ := exists_surjective_nat Pos
  refine ⟨fun n => ((Finset.range n).image f).filter (· ∈ Ω),
    fun _ _ h => (Finset.mem_filter.mp h).2, fun x hx => ?_⟩
  obtain ⟨i,rfl⟩ := hf x
  filter_upwards [(eventually_gt_atTop i).filter_mono (FreeUl.le_atTop U)] with n hn
  exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn), hx⟩

end OAI.NumberTheory.BSD.RADCOM.SF.Frame
