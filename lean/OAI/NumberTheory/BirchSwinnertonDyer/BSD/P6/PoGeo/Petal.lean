module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Vista
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.FormsSmooth

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Plate Filter _root_.Topology Topology

namespace Rim

variable {d : ℕ} {X : Type} [TopologicalSpace X] {M : Stage X} {x : X}

def book (M : Stage X) (a : X → Fin d → ℂ) : M.Form :=
  (List.ofFn (fun i => M.df (fun y => a y i))).prod

theorem vol_eq {a : X → Fin d → ℂ} (ha : M.SmoothAt (Room _) a x) :
    vol M a x = book M a x := by
  rw [vol, Blade.wedge_apply, book, Pi.list_prod_apply, List.map_ofFn]
  simp only [Function.comp_def,(ha.apply _).df_apply,ds]

theorem vol_agree {a : X → Fin d → ℂ} (ha : M.SmoothAt (Room _) a x) :
    M.Agree x (vol M a) (book M a) :=
  ha.eventually.mono fun _ => vol_eq

theorem good_vol {a : X → Fin d → ℂ} (ha : M.SmoothAt (Room _) a x) :
    M.Good (vol M a) x := by
  apply Stage.Good.congr _ (vol_agree ha).symm
  apply M.good_list_prod
  intro w hw
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
  exact (ha.apply i).good_df

end Rim

namespace Specimen.Good

open Rim
open scoped Common.Analytic

variable {d : ℕ} {p : Specimen d ℂ} (h : p.Good)

def sign (i : Fin (d+1)) : ℂ := (-1)^i.val

theorem sign_ne (i : Fin (d+1)) : sign i ≠ 0 := pow_ne_zero _ (by norm_num)

def light (i : Fin (d+1)) (z : h.space) : ℂ := sign i / h.W i z

/-- Sky (dome) chart formula, valid where $W\ne0$. -/
def bud (i : Fin (d+1)) : h.stage.Form :=
  h.light i • vol h.stage (h.X i)

variable {i : Fin (d+1)}

/-- The Euler coordinate formula, derived using the ordinary chart. -/
theorem bud_formula {D : Type} [TopologicalSpace D] {M : Stage D}
    {x : D} {f : D → h.space} {a : D → Fin (d+1) → ℂ} {w : D → ℂ}
    (hf : M.SmoothAt h.stage f x)
    (ha : M.SmoothAt (Room _) a x) (c : ∀ᶠ y in 𝓝 x, (f y).Coords (a y) (w y))
    (b : (f x).InChart i) :
    M.pull h.stage f (h.bud i) x =
      (w x)⁻¹ • halo M a x := by
  have cx := c.self_of_nhds
  have ai := ((cx.inChart i).mp b).ne_zero
  let t := fun y => h.X i (f y)
  have ht : M.SmoothAt (Room _) t x := hf.trans (h.hol_X b).smooth
  have hu : M.SmoothAt (Room _) (fun y => i.insertNth (α := fun _ => ℂ) 1 (t y)) x := by
    apply Stage.SmoothAt.pi; intro j
    induction j using Fin.succAboveCases i
    · simp; exact M.smoothAt_const _
    · rename_i j; simpa using ht.apply j
  have e : a =ᶠ[𝓝 x] fun y => a y i • i.insertNth (α := fun _ => ℂ) 1 (t y) := by
    filter_upwards [c,hf.continuousAt.eventually (h.near b)] with y cy by'
    dsimp only [t]
    rw [h.X_eq by']
    exact (by'.normalized cy).1.symm
  rw [halo_congr M e,halo_scale (ha.apply i) ai hu, halo_chart]
  rw [Stage.pull_apply,bud,Pi.smul_apply',map_smul,pull_vol hf (h.hol_X b).smooth,
    light, h.W_eq b, b.W_ratio cx,div_div_eq_mul_div,sign,smul_smul,smul_smul]
  congr 1
  ring

variable {z : h.space}

theorem bud_overlap {j : Fin (d+1)} (b : z.InChart i) (c : z.InChart j) :
    h.bud i z = h.bud j z := by
  let a : h.space → Fin (d+1) → ℂ := fun y => i.insertNth 1 (h.X i y)
  have s : h.stage.SmoothAt (Room _) a z := by
    apply Stage.SmoothAt.pi; intro l
    induction l using Fin.succAboveCases i
    · simp [a]; exact h.stage.smoothAt_const _
    · rename_i l; simpa [a] using! ((h.hol_X b).apply l).smooth
  have q : ∀ᶠ y in 𝓝 z, y.Coords (a y) (h.W i y) :=
    (h.near b).mono fun _ => h.coords
  have e := (h.bud_formula h.stage.smoothAt_id s q b).trans
    (h.bud_formula h.stage.smoothAt_id s q c).symm
  rwa [Stage.pull_id,Stage.pull_id] at e

/-- Candidate local extension (=ordinary bud on dome). -/
structure Unfolds (v : h.stage.Form) (z : h.space) : Prop where
  good : h.stage.Good v z
  match' : ∀ᶠ y in 𝓝 z, y ∈ h.dome → ∀ i, y.InChart i → v y = h.bud i y

variable {h} in
theorem Unfolds.unique {v v' : h.stage.Form}
    (l : h.Unfolds v z) (l' : h.Unfolds v' z) : v z = v' z := by
  apply l.good.eq_of_frequently l'.good
  apply (mem_closure_iff_frequently.mp (h.dense z)).mp
  filter_upwards [l.match',l'.match'] with y hy hy' yd
  obtain ⟨i,bi⟩ := y.exists_chart
  exact (hy yd i bi).trans (hy' yd i bi).symm

variable {h} in
theorem Unfolds.eventually {v : h.stage.Form} (l : h.Unfolds v z) :
    ∀ᶠ t in 𝓝 z, h.Unfolds v t := by
  filter_upwards [l.good.eventually, l.match'.eventually_nhds] with t g m using ⟨g,m⟩

/-- Factor in branch coordinates. -/
def dark (i : Fin (d+1)) (j : Fin d) (z : h.space) : ℂ :=
  sign i * 2 / h.edge i j z

theorem dark_formula (b : z.InChart i) (m : z ∈ h.dome)
    {j : Fin d} (hn : h.edge i j z ≠ 0) :
    h.dark i j z • vol h.stage (h.switch i j) z = h.bud i z := by
  have rel : (2*h.W i z) • vol h.stage (h.switch i j) z =
      h.edge i j z • vol h.stage (h.X i) z :=
    vol_rel (h.hol_X b).smooth (h.hol_W b).smooth
      ((h.near b).mono fun _ => h.sq) _
  have nz := (h.dome_iff b).mp m
  rw [bud, Pi.smul_apply', ← smul_right_inj hn,smul_comm _ (h.light i z),
      ← rel, smul_smul,smul_smul,dark,light]
  congr 1
  field_simp

theorem petal (z : h.space) :
    ∃ (a : h.space → Fin d → ℂ) (l : h.space → ℂ),
      h.view.HolAt (Salon _) a z ∧ Function.Bijective (h.stage.dv a z) ∧
      h.view.HolAt (Salon _) l z ∧ l z ≠ 0 ∧ h.Unfolds (l • vol h.stage a) z := by
  obtain ⟨i,b⟩ := z.exists_chart
  by_cases hw : h.W i z = 0
  · obtain ⟨j,hj⟩ := h.exists_edge b hw
    have ha := h.hol_switch b j
    have hl : h.view.HolAt (Salon _) (h.dark i j) z :=
      (h.view.holAt_const _).div (h.hol_edge b j) hj
    refine ⟨_,_,ha,h.dv_switch b hj,hl,
      div_ne_zero (mul_ne_zero (sign_ne i) two_ne_zero) hj,
      (good_vol ha.smooth).smul_fn hl.smooth, ?_⟩
    filter_upwards [h.near b,(h.hol_edge b j).continuousAt.eventually_ne hj]
      with y by' hy' m k c
    exact (h.dark_formula by' m hy').trans (h.bud_overlap by' c)
  · have ha := h.hol_X b
    have hl : h.view.HolAt (Salon _) (h.light i) z :=
      (h.view.holAt_const _).div (h.hol_W b) hw
    refine ⟨_,_,ha,h.dv_X b hw,hl,div_ne_zero (sign_ne i) hw,
      (good_vol ha.smooth).smul_fn hl.smooth, ?_⟩
    filter_upwards [h.near b] with y by' m k c using h.bud_overlap by' c

theorem exists_form : ∃ w : h.stage.Form, ∀ z, h.Unfolds w z := by
  have q (y) : ∃ v, h.Unfolds v y := by
    obtain ⟨_,_,_,_,_,_,e⟩ := h.petal y
    exact ⟨_,e⟩
  choose v hv using q
  let w : h.stage.Form := fun y => v y y
  refine ⟨w,fun y => ⟨(hv y).good.congr ?_,
    Eventually.of_forall fun t => (hv t).match'.self_of_nhds⟩⟩
  exact (hv y).eventually.mono fun t ht => (ht.unique (hv t) :)

/-- CY volume form. -/
def volume : h.stage.Form := h.exists_form.choose

theorem volume_spec (y : h.space) : h.Unfolds h.volume y := h.exists_form.choose_spec y

theorem volume_good (y : h.space) : h.stage.Good h.volume y := (h.volume_spec y).good

theorem volume_local (y : h.space) :
    ∃ (a : h.space → Fin d → ℂ) (l : h.space → ℂ),
      h.view.HolAt (Salon _) a y ∧ Function.Bijective (h.stage.dv a y) ∧
      h.view.HolAt (Salon _) l y ∧ l y ≠ 0 ∧
      h.stage.Agree y h.volume (l • vol h.stage a) := by
  obtain ⟨a,l,ha,bij,hl,nz,u⟩ := h.petal y
  exact ⟨a,l,ha,bij,hl,nz,u.eventually.mono fun t => (h.volume_spec t).unique⟩

theorem volume_ne (y : h.space) : h.volume y ≠ 0 := by
  obtain ⟨a,l,ha,bij,_,nz,e⟩ := h.volume_local y
  rw [e.eq]
  exact smul_ne_zero nz (vol_ne ha bij)

theorem volume_deg : h.stage.Deg d h.volume := by
  rw [Stage.deg_iff_forall]
  intro y
  obtain ⟨a,l,_,_,_,_,e⟩ := h.volume_local y
  rw [e.eq]
  exact (deg_vol _ a y).smul _

/-- Volume on a plot with coordinates. -/
theorem volume_formula {D : Type} [TopologicalSpace D] {M : Stage D}
    {x : D} {f : D → h.space} {a : D → Fin (d+1) → ℂ} {w : D → ℂ}
    (hf : M.SmoothAt h.stage f x)
    (ha : M.SmoothAt (Room _) a x) (c : ∀ᶠ y in 𝓝 x, (f y).Coords (a y) (w y))
    (hn : w x ≠ 0) :
    M.pull h.stage f h.volume x =
      (w x)⁻¹ • halo M a x := by
  obtain ⟨i,b⟩ := (f x).exists_chart
  have m := (h.mem_dome c.self_of_nhds).mpr hn
  rw [← h.bud_formula hf ha c b,Stage.pull_apply,Stage.pull_apply,
      (h.volume_spec _).match'.self_of_nhds m i b]

local notation "here" => RingHom.id ℂ

theorem volume_deck : h.stage.pull h.stage (h.deck.pt here) h.volume = -h.volume := by
  funext z
  apply (((h.volume_good _).pull ((h.deck.hol_pt here z).smooth))).eq_of_frequently
    (h.volume_good z).neg
  apply (mem_closure_iff_frequently.mp (h.dense z)).mono
  intro y m
  obtain ⟨i,b⟩ := y.exists_chart
  let a : h.space → Fin (d+1) → ℂ := fun t => i.insertNth 1 (h.X i t)
  have ha : h.stage.SmoothAt (Room _) a y := by
    apply Stage.SmoothAt.pi; intro l
    induction l using Fin.succAboveCases i
    · simp [a]; exact h.stage.smoothAt_const _
    · rename_i l; simpa [a] using! ((h.hol_X b).apply l).smooth
  have c : ∀ᶠ t in 𝓝 y, t.Coords (a t) (h.W i t) := (h.near b).mono fun _ => h.coords
  have n := (h.dome_iff b).mp m
  have e := h.volume_formula h.stage.smoothAt_id ha c n
  rw [Stage.pull_id] at e
  rw [Pi.neg_apply,e]
  exact (h.volume_formula (w := fun t => -h.W i t)
    (h.deck.hol_pt here y).smooth ha (c.mono fun _ ct => ct.turn) (neg_ne_zero.mpr n)).trans
    (by rw [inv_neg,neg_smul])

end Specimen.Good

namespace Specimen

open Rim
open scoped Common.Analytic
variable {d : ℕ}

abbrev Tstage (p : Specimen d ℂ) := (p.T.scene (.id ℂ)).toStage

def mist (p : Specimen d ℂ) : p.Tstage.Form := halo p.Tstage (fun x => x.val)

theorem mist_deg (p : Specimen d ℂ) : p.Tstage.Deg d p.mist :=
  (p.Tstage.deg_iff_forall ..).mpr (deg_halo p.Tstage (fun t => t.val))

namespace Good

variable {p : Specimen d ℂ} (h : p.Good)

local notation "here" => RingHom.id ℂ

theorem launch_volume (q : Specimen d ℂ) (x : q.T.pt here)
    (n : ‖MvPolynomial.eval x.val p.Q - 1‖ < 1/2) :
    q.Tstage.pull h.stage (p.launch q) h.volume x =
      (pale (MvPolynomial.eval x.val p.Q))⁻¹ • q.mist x :=
  h.volume_formula (M := q.Tstage) (x := x) (f := p.launch q) (a := fun t => t.val) (w := fun t => pale (MvPolynomial.eval t.val p.Q))
    (h.launch_hol q n).smooth (q.rays_hol x).smooth
    (Eventually.of_forall (p.coords_launch q)) (pale_ne n)

theorem mist_eq : p.mist = p.Tstage.pull h.stage (h.cover.pt here) h.volume := by
  symm; funext x
  exact (h.volume_formula (w := fun _ => 1) (h.cover.hol_pt here x).smooth
    (p.rays_hol x).smooth (Eventually.of_forall h.coords_cover)
    one_ne_zero).trans (by rw [inv_one,one_smul]; rfl)

include h

theorem mist_ne (x : p.T.pt here) : p.mist x ≠ 0 := by
  have := h.etale
  obtain ⟨_,q⟩ := h.cover.hom.localIso_app x
  rw [h.mist_eq]
  intro e
  exact h.volume_ne _ ((q.pull_eq_iff (c := h.volume) (e := 0)).mp (by rw [map_zero]; exact e))

theorem mist_spin {ζ : ℂ} (hz : ζ^(d+1) = -1) :
    p.Tstage.pull p.Tstage ((p.spin ζ (branch_root hz)).pt here) p.mist = -p.mist := by
  let S := p.Tstage
  let t := p.spin ζ (branch_root hz)
  have e : (fun x => h.cover.pt here (t.pt here x)) =
      (fun x => h.deck.pt here (h.cover.pt here x)) := by
    exact congrArg (fun f => (f.pt here : _ → _)) (h.spin_cover hz)
  rw [h.mist_eq]
  exact ((t.hol_pt here).smooth.pull_pull (h.cover.hol_pt here).smooth _).trans
    ((congrArg (fun f => S.pull h.stage f h.volume) e).trans
      (((h.cover.hol_pt here).smooth.pull_pull (h.deck.hol_pt here).smooth _).symm.trans (by
        erw [h.volume_deck, map_neg]
        rfl)))

end Good
end Specimen

namespace Flower.Splits.Flask

open Ad.Door Rim
open scoped Common.Analytic
variable {d : ℕ} {B : Latch} {F : Flower B d} {b : BaseLeaf d B.K} {h : F.Splits b}
    {R : ℝ} (f : h.Flask R) (z : B.U)

/-- Coordinate patch pullback of the CY form. -/
theorem u_volume (x : f.patch z) :
    ((ground b).cut (f.patch z)).pull (F.spec_good z).stage (f.u z)
      (F.spec_good z).volume x =
    let g := (b.bc B.σ).g.eval x.val.val
    (g * pale ((F.spec z).q.eval x.val.val / g ^ 2))⁻¹ •
      vol (ground b).toStage (fun a => a.val) x.val := by
  let M := ground b
  let D := M.cut (f.patch z)
  let g := (b.bc B.σ).g
  let r : (U g).pt (.id ℂ) → Fin d → ℂ := fun t => t.val
  let v : f.patch z → Fin (d+1) → ℂ := fun t => Fin.cons 1 (r t.val)
  let w (t : f.patch z) :=
    g.eval (r t.val) * pale ((F.spec z).q.eval (r t.val) / g.eval (r t.val) ^ 2)
  have hw : w x ≠ 0 := mul_ne_zero x.val.property.ne_zero (pale_ne (f.near z x))
  have hr : M.Hol (Salon _) r := Specimen.Good.Box.hol (U.ι g) _
  have hv : D.HolAt (Salon _) v x := by
    apply Scene.HolAt.pi; intro i
    cases i using Fin.cases with
    | zero => exact D.holAt_const _
    | succ i => simpa [v] using! (((M.hol_cut _ x).trans (hr _)).apply i)
  have hvv : halo D.toStage v x = vol M.toStage r x.val := by
    exact (halo_cons D.toStage (fun t => r t.val) x).trans
      (congrArg (Blade.wedge d) (funext fun i =>
        M.D_fromCut (f.patch z) (Room ℂ) (fun t => r t i) x))
  exact ((F.spec_good z).volume_formula (x := x) (M := D.toStage) (f := f.u z)
    (a := v) (w := w) (f.u_hol z x).smooth hv.smooth
    (Eventually.of_forall (f.coord z)) hw).trans (congrArg ((w x)⁻¹ • ·) hvv)

end Flower.Splits.Flask
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
