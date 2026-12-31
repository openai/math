module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.RigMOpticTrails
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.Curvature
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Distance
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Unpacking the estimates of the kernel device

The device works in boxes at a local scale `D` picked according to
distance to the pulse vertices. We need its estimates converted
to original coordinates and the norms of the flow comparison engine:
`price` on field values, `fee` on their boosted jets.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow

section
namespace Rig.Optic
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Optic

open SmoothBranching.Bichar SmoothBranching.Rig.Zoom SmoothBranching.Billing Branching.Ultra SmoothBranching.Ultra Filter Set Topology
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open SmoothBranching.Geometry SmoothBranching.Geometry.Kernel

local notation "X" => V 4
local notation "P" => V 3

variable {α β : Budget} {ε A τ L M : Hy ℝ} {k : ℕ}

def cDrift (proj : Bool) (g : Met) (c : Corr) : Drift :=
  if proj then Function.curry (pcField g c) else Function.curry (cField g c)

/-- Data for the device. -/
structure Carton where
  bg : Met
  g : Met
  D : X → ℝ
  e : X → ℝ

namespace Carton

def c (C : Carton) := device.corr C.bg C.g C.D C.e

def drift (C : Carton) (proj : Bool) := cDrift proj C.g C.c

def err (C : Carton) (proj : Bool) : State → Phase :=
  Function.uncurry (C.drift proj - Optic.drift proj C.bg)

lemma err_false (C : Carton) : C.err false = fieldError C.bg C.g C.c := rfl

lemma err_true (C : Carton) : C.err true = projError C.bg C.g C.c := by
  have h : cField C.bg Corr.unit = field C.bg := by
    funext q
    change fderiv ℝ Prod.snd q (1, field C.bg q) = field C.bg q
    rw [fderiv_snd]
    rfl
  funext q
  simp only [projError, Pi.sub_apply, pcField, h]
  rfl

lemma err_proj (C : Carton) (proj : Bool) :
    C.err proj = fun q => fderiv ℝ (reset proj) q.2 (C.err false q) := by
  funext q
  cases proj
  · change _ = fderiv ℝ id _ _
    rw [fderiv_id]
    rfl
  · exact (map_sub _ _ _).symm

/-- Box transform. -/
def loc (C : Carton) (x : X) : Carton where
  bg := box C.bg x (C.D x)
  g := box C.g x (C.D x)
  D := fun y => C.D (x + C.D x • y) / C.D x
  e := fun y => C.e (x + C.D x • y)

section
variable {C : Carton} {x : X}

lemma loc_match (h : C.D x ≠ 0) : Box.Match x (C.D x) C.c (C.loc x).c :=
  Box.match_corr x _ device _ _ (fun _ => mul_div_cancel₀ _ h) (fun _ => rfl)

lemma loc_reg (h : C.D x ≠ 0) {k : WithTop ℕ∞}
    (hc : (C.loc x).c.Regular k 0) : C.c.Regular k x := by
  simpa using ((loc_match h).regular_iff h).mp hc

lemma loc_err (h : C.D x ≠ 0) (proj : Bool) (q : State) :
    (C.loc x).err proj q = Box.scale (C.D x) (C.err proj (Box.point x (C.D x) q)) := by
  cases proj
  · exact Box.fieldError_eq h (loc_match h) _ _ q
  · rw [err_true, err_true]
    exact Box.projError_eq h (loc_match h) _ _ q

end

end Carton

/-! ## Device hypothesis in a box -/

def LocalInput (α : Budget) (ε A τ : Hy ℝ) (C : Hy Carton) :=
  ∀ k, Input α k ε A τ C.bg C.g C.D C.e 0

structure CartonReady (α : Budget) (A τ : Hy ℝ) (C : Hy Carton) (x : Hy X) : Prop where
  budget : mac ≤ α
  pos : Ev (0 < C.D x)
  input : LocalInput α (C.e x) A τ (C.loc x)

def LocalGraze (α : Budget) (ε : Hy ℝ) (C : Hy Carton) (p : Hy P) :=
  Grazing α ε C.bg C.g 0 p

variable {C : Hy Carton} {p : Hy P} {x : Hy X} {R w : Hy ℝ}

section Local

private lemma mix {E F G : Type}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    {f : Hy (E → F)} {g : Hy (E → F →L[ℝ] G)} {x : Hy E}
    (hf : AllJetAt α L f x) (hfo : AllOsc α M f x)
    (hg : AllJetAt α 1 g x) (hgo : AllOsc α ε g x)
    (h : L * ε ≲[α] M) :
    AllOsc α M (fun y => g y (f y)) x :=
  .of_center <| ((hg.clm_apply hfo.center |>.mono (by ugrow [])).add
    ((hgo.center.clm_apply (.const hf.val)).mono (by ugrow [h]))).congr
      (.of_forall <| .of_forall fun _ => by simp only [map_sub, sub_apply,
        sub_add_sub_cancel])

variable [Kernel.API]

lemma LocalInput.bounds (h : LocalInput α ε A τ C)
    (hm : mac ≤ α) (hp : Solid p) (k : ℕ) :
    Bounds α k ε A τ C.bg C.g C.c 0 p :=
  basic.bounds (h k) (by ugrow [hp.size,hm])

lemma LocalInput.err (h : LocalInput α ε A τ C)
    (hm : mac ≤ α) (hp : Solid p) (proj : Bool) :
    BJet α (A*τ) ε (C.err proj) (atPhase 0 p) ∧
    AllOsc α (ε*(A+A^2)) (probe ε (C.err proj) (atPhase 0 p)) 0 := by
  have he := (h 0).ε_pos
  have es := (h 0).small
  have j : BJet α (A*τ) ε (C.err false) (atPhase 0 p) :=
    fun k => (h.bounds hm hp k).value
  have d : BJet α (A+A^2) ε (fderiv ℝ (C.err false)) (atPhase 0 p) :=
    fun k => (h.bounds hm hp k).deriv
  have o := d.oscillate_of_fder (j.regular (by ugrow [he]))
  have hj : AllJetAt mac 1 (reset proj) (0,p) :=
    ((Ultra.Halo.univ_of_norm (by ugrow [])).prod hp.halo).allJetAt
      (fun _ a => reset_cd _ a.2)
  let q : Hy (State → Phase) := fun v => (atPhase 0 p + ε • v).2
  have aq : AllOsc α ε q 0 := (AllOsc.affine _ _).snd
  have hr : AllJetAt α 1 (fderiv ℝ (reset proj)) (q 0) :=
    (hj.fderiv.mono_budget hm).congr_point (.of_forall (by simp only [q,smul_zero,add_zero]; intro; rfl))
  have g := hr.after (aq.mono (by ugrow [es]))
  have go := (aq.chain hr.osc (by ugrow [es])).mono (B := ε) (by ugrow [])
  simp only [show ∀ c : Carton, _ from fun c => c.err_proj proj]
  exact ⟨(g.clm_apply j).mono (by ugrow []),mix j o g go
    (by ugrow [he,es,(h 0).A_pos,(h 0).hi])⟩

lemma LocalInput.graze (h : LocalInput α ε 1 (Real.sqrt ε) C)
    (hm : mac ≤ α) (hp : Solid p) (hg : LocalGraze α ε C p) (k : ℕ) :
    ∃ M : Hy ℝ, M ≺[α] ε ∧ OJet α k M (probe ε (C.err true) (atPhase 0 p)) 0 := by
  have he := (h 0).ε_pos
  have j := (h.err hm hp true).1
  let Z := (jnorm k (probe ε (fderiv ℝ (C.err true)) (atPhase 0 p)) 0 : Hy ℝ)
  have z : Z ≺[α] 1 := by
    unfold Z
    simp only [Carton.err_true]
    exact basic.enhanced (h k) (by ugrow [hm,hp.size]) hg
  have d : PJet α k Z ε (fderiv ℝ (C.err true)) (atPhase 0 p) :=
    ⟨(j.fder (by ugrow [he]) k).cd,.rfl⟩
  exact ⟨_,by ugrow [z,he],(d.oscillate_of_fder (j.regular (by ugrow [he]) _)).of_le (Nat.le_succ k)⟩

end Local

/-! ## Field estimates -/

abbrev Owes (β : Budget) (k : ℕ) (M R w : Hy ℝ) (D : Hy Drift) (t : Hy ℝ) (z : Hy Phase) :=
  Fee β k M w (fun v => D t (pad R w z v)) 0

/-- In box coordinates, the input phase boosts are no larger than
the kernel wavelength. -/
structure FitsBox (β : Budget) (R w : Hy ℝ) (C : Hy Carton) (x : Hy X) : Prop where
  weight : Ev (0 < w ∧ w ≤ 1)
  posBoost : R/C.D x ≲[β] C.e x
  momBoost : R/w ≲[β] C.e x

namespace CartonReady

lemma ep (h : CartonReady α A τ C x) : Ev (0 < C.e x) := (h.input 0).ε_pos

variable {t : Hy ℝ} {z : Hy Phase}

private lemma convertFee (h : CartonReady α A τ C (tx t z.1))
    (hf : FitsBox β R w C (tx t z.1)) (proj : Bool)
    (j : OJet β k M (probe (C.e (tx t z.1)) ((C.loc (tx t z.1)).err proj) (atPhase 0 z.2)) 0) :
    Owes β k ((1+w/C.D (tx t z.1))*M) R w (C.drift proj - drift proj C.bg) t z := by
  let f : Hy (Phase → State) := fun v => (0,(R/C.D (tx t z.1)) • v.1, z.2 + (R/w) • v.2)
  have jf : OJet β k (C.e (tx t z.1)) f 0 := by
    have i := OJet.id (E := Phase) (x := 0) (β := β) (k := k)
    exact (OJet.const 0).prodMk (((i.fst.const_smul hf.posBoost).mono (by ugrow [])).prodMk
      ((OJet.const z.2).add ((i.snd.const_smul hf.momBoost).mono (by ugrow []))))
  have jo := jf.probe_after (h := (C.loc (tx t z.1)).err proj) (A := M) (by
      simp [f]; exact j)
    (by ugrow [h.ep])
  have js : OJet β k M
      (fun v => Box.scale (C.D (tx t z.1)) (C.err proj (t,pad R w z v))) 0 := by
    apply jo.congr
    filter_upwards [h.pos] with i hi
    exact .of_forall fun v => by
      have he : Box.point (tx t z.1) (C.D (tx t z.1)) (f v) = (t,pad R w z v) := by
        simp [Box.point,f,pad,←mul_smul,mul_div_cancel₀ _ hi.ne']
      dsimp only
      rw [Carton.loc_err hi.ne', he]
  constructor
  · exact js.fst.mono (by ugrow [h.pos,hf.weight])
  · refine (((js.snd.const_smul (c := (C.D (tx t z.1))⁻¹) .rfl).mono
      (by ugrow [h.pos,hf.weight])).congr ?_)
    exact h.pos.mono fun hi => .of_forall fun _ => (inv_smul_smul₀ hi.ne' _).symm

variable [Kernel.API]

lemma value (h : CartonReady α A τ C (tx t z.1)) (hp : Solid z.2) (proj : Bool)
    (hw : Ev (0 < w ∧ w ≤ 1)) :
    price w (C.drift proj t z - drift proj C.bg t z) ≲[α] (1+w/C.D (tx t z.1))*(A*τ) := by
  have v := (h.input.err h.budget hp proj).1.value
  let q : Hy Phase := C.drift proj t z - drift proj C.bg t z
  have he : Ev ((C.loc (tx t z.1)).err proj (atPhase 0 z.2) = (q.1,C.D (tx t z.1) • q.2)) :=
    h.pos.mono fun hi => by
      rw [Carton.loc_err hi.ne', Box.point_atPhase, smul_zero,add_zero,
        show atPhase (tx t z.1) z.2 = (t,z) by simp [atPhase]]
      rfl
  have e : Ev (‖q.1‖ ≤ ‖(C.loc (tx t z.1)).err proj (atPhase 0 z.2)‖ ∧
      |C.D (tx t z.1)| * ‖q.2‖ ≤ ‖(C.loc (tx t z.1)).err proj (atPhase 0 z.2)‖) :=
    he.mono fun h => by
      rw [h,Prod.norm_def,norm_smul]
      exact ⟨le_max_left ..,le_max_right ..⟩
  apply (price_iff hw (z := q)).mpr
  ugrow [v,e,h.pos,hw]

lemma owes_value (h : CartonReady α A τ C (tx t z.1)) (hp : Solid z.2)
    (hb : α ≤ β) (hf : FitsBox β R w C (tx t z.1)) (proj : Bool) (k : ℕ) :
    Owes β k ((1+w/C.D (tx t z.1))*(A*τ)) R w (C.drift proj - drift proj C.bg) t z :=
  h.convertFee hf _ (((h.input.err h.budget hp proj).1.osc k).mono_budget hb)

lemma owes (h : CartonReady α A τ C (tx t z.1)) (hp : Solid z.2)
    (hb : α ≤ β) (hf : FitsBox β R w C (tx t z.1)) (proj : Bool) (k : ℕ) :
    Owes β k ((1+w/C.D (tx t z.1))*(C.e (tx t z.1)*(A+A^2))) R w (C.drift proj - drift proj C.bg) t z :=
  h.convertFee hf _ (((h.input.err h.budget hp proj).2 k).mono_budget hb)

lemma owes_enhanced (h : CartonReady β 1 (Real.sqrt (C.e (tx t z.1))) C (tx t z.1)) (hp : Solid z.2)
    (hg : LocalGraze β (C.e (tx t z.1)) (C.loc (tx t z.1)) z.2)
    (hf : FitsBox β R w C (tx t z.1)) (k : ℕ) :
    ∃ M : Hy ℝ, M ≺[β] C.e (tx t z.1) ∧
      Owes β k ((1+w/C.D (tx t z.1))*M) R w (C.drift true - drift true C.bg) t z := by
  obtain ⟨_,a,j⟩ := h.input.graze h.budget hp hg k
  exact ⟨_,a,h.convertFee hf _ j⟩

/-! ## Correction estimates -/

lemma regular (h : CartonReady α A τ C x) (k : ℕ) :
    Ev (C.c.Regular k x) := by
  filter_upwards [basic.reg (h.input k), h.pos] with i hr hi
  have le : (k : WithTop ℕ∞) ≤ ↑(k + 2 : ℕ) := by exact_mod_cast Nat.le_add_right ..
  refine (Carton.loc_reg (C := C) hi.ne' hr).mono fun _ a => ⟨a.1, fun p hp => ?_⟩
  exact ⟨(a.2 p hp).1.of_le le,(a.2 p hp).2.of_le le⟩

omit [Kernel.API] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.Budget.Bound.vcongr {E : Type} [NormedAddCommGroup E] {x y : Hy E}
    (h : ‖x‖ ≲[α] A) (e : Ev (y = x)) : ‖y‖ ≲[α] A := by
  have he : Ev (‖y‖ = ‖x‖) := e.mono fun h => by rw [h]
  ugrow [h,he]

lemma shift (h : CartonReady α A τ C x) (hp : Solid p) :
    ‖C.c.bwd x p - p‖ ≲[α] A * C.e x := by
  have j : PJet α 0 (A*C.e x) (C.e x) (correction (C.loc x).c) (0,p) :=
    (h.input.bounds h.budget hp 0).small
  have e : Ev (correction (C.loc x).c (0,p) = C.c.bwd x p - p) :=
    h.pos.mono fun hi => by simp [correction,(Carton.loc_match hi.ne').bwd]
  exact j.value.vcongr (e.mono fun h => by rw [h])

lemma vert (h : CartonReady α A τ C x) (hp : Solid p) :
    ‖vertical C.c (x,p)‖ ≲[α] A * Real.sqrt (C.e x) := by
  have j : PJet α 0 (A * Real.sqrt (C.e x)) (C.e x) (vertical (C.loc x).c) (0,p) :=
    (h.input.bounds h.budget hp 0).vert
  exact j.value.vcongr (h.pos.mono fun hi => by
    simp [vertical,correction,(Carton.loc_match hi.ne').bwd])

lemma correction_jet (h : CartonReady α A τ C x) (hp : Solid p) (hb : α ≤ β)
    (hd : R/C.D x ≲[β] C.e x) (he : R ≲[β] C.e x) :
    BJet β (A*C.e x) R (correction C.c) (x,p) := by
  have j : BJet α (A*C.e x) (C.e x) (correction (C.loc x).c) (0,p) :=
    fun k => (h.input.bounds h.budget hp k).small
  let f : Hy (X × P → X × P) := fun v => ((R/C.D x) • v.1,p + R • v.2)
  have i := AllOsc.id (E := X × P) (x := 0) (β := β)
  have jf : AllOsc β (C.e x) f 0 :=
    ((i.fst.const_smul hd).mono (by ugrow [])).prodMk
      ((AllOsc.const p).add ((i.snd.const_smul he).mono (by ugrow [])))
  have e : Ev ((0,p) = f 0) := .of_forall (by simp [f])
  refine (BJet.plot (by ugrow [h.ep]) jf ((j.congr_center e).mono_budget hb)).congr
    (h.pos.mono fun hi => .of_forall fun v => ?_)
  simp only [probe, correction, f, (Carton.loc_match hi.ne').bwd, ←mul_smul, mul_div_cancel₀ _ hi.ne']
  rfl

end CartonReady

/-! ## Adjusting the reference field -/

section

open scoped ContDiff
variable {E F G : Type}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    {f g : Hy (E → F)} {x : Hy E}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.AllJetAt.change_by (hg : AllJetAt β L g x)
    (h : AllJetAt β L (fun x => f x - g x) x) :
    AllJetAt β L f x := by simpa using h.add hg

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.AllJetAt.sub_pair {p q : Hy (E → G)}
    (h : AllJetAt β L (fun x => f x - g x) x) (i : AllJetAt β L (fun x => p x - q x) x) :
    AllJetAt β L (fun x => (f x,p x) - (g x,q x)) x :=
  h.prodMk i

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.AllJetAt.sub_self :
    AllJetAt β L (fun x => f x - f x) x := by simp only [_root_.sub_self]; exact .zero

@[elab_without_expected_type]
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.Halo.diff_jet [CompleteSpace G] {s : Set F}
    (h : Ultra.Halo 2 s (g x)) (hb : mac ≤ β)
    (P' : F → G) (hp : ∀ a ∈ s, ContDiffAt ℝ ∞ P' a)
    (hg : AllJetAt β 1 g x) (hd : AllJetAt β L (fun x => f x - g x) x)
    (hl : L ≺[β] 1) :
    AllJetAt β L (fun x => P' (f x) - P' (g x)) x := by
  have hf := hg.change_by (f := f) (hd.mono (by ugrow [hl]))
  refine (hd.comp_sub (B := 1) hf hg (fun _ hu => ?_)).mono (by ugrow [])
  exact ((h.perturb_norm (on_segment hu (by ugrow [hb,hl,hd.val]))).allJetAt hp).mono_budget hb

end

variable {cap t : Hy ℝ} {z : Hy Phase} {g₀ g₁ : Hy Met}

lemma Station.drift_diff (h₀ : Station cap g₀) (h₁ : Station cap g₁) (hz : Mark cap t z)
    (hb : mac ≤ β) (hl : L ≺[β] 1)
    (hd : AllJetAt β L (fun x => g₁ x - g₀ x) (tx t z.1))
    (proj : Bool) :
    AllJetAt β L (Function.uncurry (drift proj g₁ - drift proj g₀)) (t,z) := by
  have ph := (h₀.arena hz.stage).sound.halo.prod hz.solid.halo
  have i := hz.selfJet.mono_budget hb
  have j := (i.map scene).osc
  have g := (((h₀.jet hz.stage).mono_budget hb).after j).prodMk i.snd.snd
  have e : AllJetAt β L (fun x => symbol g₁ x - symbol g₀ x) (t,z) :=
    ph.diff_jet (f := fun x : State => (g₁ (scene x),x.2.2)) hb
      (fun a => ham a.1 a.2) (fun _ h => cd_ham h.1 h.2) g
      ((hd.after j).sub_pair .sub_self) hl
  have a : AllJetAt β L (fun x => field g₁ x - field g₀ x) (t,z) := by
    refine (e.fderiv.map canonical).congr ?_
    filter_upwards [hz.domain h₀.arena,hz.domain h₁.arena,
      (h₀.symbolJet hz 1).cd,(h₁.symbolJet hz 1).cd] with i d f s t
    filter_upwards [field_symbol d,field_symbol f,around_diff (k := 0) s,around_diff (k := 0) t]
      with y d f s t
    rw [d,f,fderiv_fun_sub t s,map_sub]
  cases proj
  · exact a
  · have rj := ((hz.resetJet true).fderiv.mono_budget hb).after i.snd.osc
    refine ((rj.clm_apply a).mono (by ugrow [])).congr ?_
    exact .of_forall (.of_forall fun y => (map_sub _ _ _).symm)

variable {B D H : Hy Drift}

lemma adjust_fee (hw : Ev (0 < w ∧ w ≤ 1)) (hr : R/w ≲[β] 1)
    (j : AllJetAt β L (Function.uncurry (B-D)) (t,z)) (hl : L*(R/w) ≲[β] M)
    (fee : Owes β k M R w (H-B) t z) :
    Owes β k M R w (H-D) t z := by
  have pad : OJet β k (R/w) (fun v => (t,pad R w z v)) 0 :=
    (OJet.const t).prodMk ((Fee.pad z).osc hw)
  have f := pad.chain ((j k).osc.congr_point (.of_forall (by simp [pad_zero]))) hr
  refine (fee.add ((f.mono hl).fee hw)).congr ?_
  exact .of_forall (.of_forall fun _ => (sub_add_sub_cancel ..).symm)

lemma price_trans (hw : Ev (0 < w ∧ w ≤ 1)) {x y z : Hy Phase}
    (h : price w (x-y) ≲[β] L) (i : price w (y-z) ≲[β] L) :
    price w (x-z) ≲[β] L := by
  rcases price_split (β := β) hw x y z with s|s
  · exact s.trans h
  · exact s.trans i

/-! ## Checking the boxed hypotheses in physical coordinates -/

namespace Carton

def diff (C : Carton) := C.g - C.bg

/-- Source measured in units of length `d`, on physical positions. -/
def signal (C : Carton) (d : ℝ) : Met :=
  fun x => d^2 • source C.bg C.g x

lemma source_loc (C : Carton) (x : X) :
    source (C.loc x).bg (C.loc x).g = probe (C.D x) (C.signal (C.D x)) x :=
  funext fun _ => Box.src ..

end Carton

structure ScaleJets (D e : Hy (X → ℝ)) (d ε : Hy ℝ) (y : Hy X) : Prop where
  pos : Ev (0 < D y)
  pos' : Ev (0 < e y)
  size : D y ≐[mac] d
  size' : e y ≐[mac] ε
  jet : BJet mac d d D y
  jet' : BJet mac ε d e y

structure Amplitude (α : Budget) (ε A τ : Hy ℝ) : Prop where
  pos : Ev (0 < A)
  amp : A * ε ^ (0.2 : ℝ) ≺[α] 1
  tau : Ev (0 < τ)
  lo : ε ^ (0.8 : ℝ) ≲[α] τ
  hi : τ ≲[α] Real.sqrt ε

structure Packet (α : Budget) (C : Hy Carton) (R d ε A τ : Hy ℝ) (y : Hy X) : Prop where
  incr : BJet α (A * ε) R C.diff y
  signal : BJet α (A * τ^2 / ε) R (C.signal d) y

/-- The footprint in physical positions. -/
def Footprint (d ε : Hy ℝ) (x y : Hy X) : Prop :=
  Ev (‖y-x‖ ≤ d * ε ^ (0.09:ℝ))

variable {d : Hy ℝ} {y : Hy X}

lemma physical_foot (hd : Ev (0 < d)) (hy : Within ε 0 y) : Footprint d ε x (x + d • y) :=
  filter_all _ => by
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (¡hd).le]
    exact mul_le_mul_of_nonneg_left (by simpa using ¡hy) (¡hd).le

/-- Conditions on the scales. -/
structure Boxed (α : Budget) (R cap : Hy ℝ) (D e : Hy (X → ℝ)) (x : Hy X) : Prop where
  budget : mac ≤ α
  pos : Ev (0 < D x)
  ep : Ev (0 < e x)
  size : D x ≲[mac] 1
  small : e x ≺[α] 1
  boost : D x * e x ≲[mac] R
  log : Real.log (e x) ≲[α] 1
  stage {y : Hy X} : Footprint (D x) (e x) x y → Stage cap y
  jets {y : Hy X} : Footprint (D x) (e x) x y → ScaleJets D e (D x) (e x) y

lemma BJet.reprobe {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (X → E)} (hj : BJet α A (d*ε) f (x + d • y)) :
    BJet α A ε (probe d f x) y :=
  hj.congr (.of_forall (.of_forall fun _ => by simp [probe,smul_add,mul_smul,add_assoc]))

lemma BJet.on_box {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (X → E)} (hj : BJet α A d f (x + d • y)) :
    AllJetAt α A (probe d f x) y := by
  apply BJet.back (s := 1) _ .rfl
  apply BJet.reprobe
  simpa only [mul_one]

lemma Boxed.ready (h : Boxed α R cap C.D C.e x)
    (ha : Amplitude α (C.e x) A τ)
    (hbg : Station cap C.bg) (hg : Arena cap C.g)
    (hp : ∀ y : Hy X, Footprint (C.D x) (C.e x) x y →
      Packet α C R (C.D x) (C.e x) A τ y) :
    CartonReady α A τ C x := by
  refine ⟨h.budget,h.pos,fun k =>
    ⟨h.ep,h.small,h.log,ha.pos,ha.amp,ha.tau,ha.lo,ha.hi, fun y hy => ?_⟩⟩
  have footprint := physical_foot (x := x) h.pos hy
  have stage := h.stage footprint
  have bg := hbg.arena stage
  have packet := hp _ footprint
  have s := h.jets footprint
  have rn : Ev (R ≠ 0) := by ugrow [h.boost,h.ep,h.pos]
  have hb : C.D x * C.e x ≲[α] R := by ugrow [h.boost,h.budget]
  have dj : AllJetAt mac 1 (C.loc x).D y := by
    have j := s.jet.on_box.const_smul (c := (C.D x)⁻¹) .rfl
    exact (j.mono (by ugrow [])).congr (.of_forall <| .of_forall fun _ => by
      simp only [Carton.loc,probe,smul_eq_mul,div_eq_inv_mul])
  have lift {a b : Hy ℝ} (g : a ≐[mac] b) : a ≐[α] b := by ugrow [g,h.budget]
  exact
    { sliced₀ := bg.sound.sliced
      sliced₁ := (hg stage).sound.sliced
      det := lift bg.sound.det
      inv := lift bg.sound.lapse
      reg := (((hbg.jet stage).probe_at h.size).on_box.mono_budget h.budget) _
      incr := (packet.incr.restrict rn hb).reprobe _
      src := by
        simp only [Carton.source_loc]
        exact (packet.signal.restrict rn hb).reprobe _
      D_pos := filter_all _ => div_pos ¡(s.pos) ¡(h.pos)
      e_pos := s.pos'
      D_size := by
        change C.D (x + C.D x • y) / C.D x ≐[α] 1
        ugrow [s.size,h.budget,h.pos]
      e_size := lift s.size'
      D_jet := (dj.mono_budget h.budget) _
      e_jet := (s.jet'.on_box.mono_budget h.budget) _ }

lemma CartonReady.enlarge (h : CartonReady α A τ C x) (hb : α ≤ β)
    (ha : A ≲[β] 1) (he : C.e x ≺[β] 1) :
    CartonReady β 1 (Real.sqrt (C.e x)) C x := by
  refine ⟨h.budget.trans hb,h.pos,fun k => ?_⟩
  have g := h.input k
  refine ⟨h.ep,he,by ugrow [g.log,hb],.of_forall one_pos,by ugrow [he,h.ep],
    by ugrow [h.ep],by ugrow [he,h.ep],.rfl,fun y hy => ?_⟩
  obtain ⟨s₀,s₁,det,inv,reg,i,src,d₀,e₀,sd,se,dj,ej⟩ := g.data y hy
  unfold BoostJet at i src
  exact ⟨s₀,s₁,by ugrow [det,hb],by ugrow [inv,hb],reg.mono_budget hb,
    (i.mono_budget hb).mono (by ugrow [ha]),
    (src.mono_budget hb).mono (by ugrow [ha,hb,g.hi]),
    d₀,e₀,by ugrow [sd,hb],by ugrow [se,hb],dj.mono_budget hb,ej.mono_budget hb⟩

/-- Extra input for the enhanced estimate, when `D` is an ordinary
scale and we're boosting at the physical wavelength. -/
structure Skim (β : Budget) (R : Hy ℝ) (C : Hy Carton) (x : Hy X) (p : Hy P) : Prop where
  transv {V y : Hy X} : ‖V‖ ≲[β] 1 → Ev (bil (C.bg x) (tangent C.bg x p) V = 0) →
    Footprint (C.D x) (C.e x) x y →
      ‖fderiv ℝ C.diff y V‖ ≺[β] 1 ∧
      R * ‖fderiv ℝ (C.signal (C.D x)) y V‖ ≺[β] 1
  slot {V y : Hy X} : ‖V‖ ≲[β] 1 →
    Footprint (C.D x) (C.e x) x y →
      ‖(fderiv ℝ C.diff y V) *ᵥ tangent C.bg x p‖ ≺[β] 1
  avg : ∃ V : Hy X, ‖V‖ ≲[β] 1 ∧
    ∀ l : Hy ℝ, Ev (0 < l) → R ≺[β] l → l ≲[β] R ^ (0.99 : ℝ) →
    ∀ y : Hy X, Footprint (C.D x) (C.e x) x y →
      ‖average (C.signal (C.D x)) y V l‖ ≺[β] 1

lemma average_probe (d : ℝ) (g : Met) (x y V : X) (l : ℝ) :
    average (probe d g x) y V l = average g (x + d • y) V (d*l) := by
  simp [average,probe,smul_add,mul_smul,add_assoc,smul_comm d]

lemma Carton.loc_bg (C : Carton) (x : X) : (C.loc x).bg 0 = C.bg x :=
  probe_zero (C.D x) C.bg x

lemma Carton.loc_tang (C : Carton) (x : X) (p : P) :
    tangent (C.loc x).bg 0 p = tangent C.bg x p := by simp [tangent,loc_bg]

lemma Carton.loc_diff (C : Carton) (x : X) :
    (C.loc x).g - (C.loc x).bg = probe (C.D x) C.diff x := rfl

lemma fder_probe_apply (d : ℝ) (g : Met) (x y v : X) :
    fderiv ℝ (probe d g x) y v = d • fderiv ℝ g (x + d • y) v := by rw [probe_fder]; rfl

lemma Skim.graze (h : Skim β R C x p)
    (hd : Ev (0 < C.D x)) (hu : C.D x ≐[β] 1)
    (he : C.e x ≐[β] R) (hep : Ev (0 < C.e x)) (hr : Ev (0 < R)) :
    LocalGraze β (C.e x) (C.loc x) p := by
  constructor
  · intro V hv ht y hy
    simp only [Carton.loc_tang,Carton.loc_bg] at ht
    simp only [Carton.loc_diff,Carton.source_loc,fder_probe_apply,norm_smul]
    ugrow [h.transv hv ht (physical_foot hd hy),hu,he]
  · intro V hv y hy
    simp only [Carton.loc_diff,Carton.loc_tang,fder_probe_apply,Matrix.smul_mulVec,norm_smul]
    ugrow [h.slot hv (physical_foot hd hy),hu]
  · obtain ⟨V,hv,a⟩ := h.avg
    refine ⟨V,hv,fun l hp hl hl' y hy => ?_⟩
    simp only [Carton.source_loc,average_probe]
    exact a _ (by ugrow [hp,hd]) (by ugrow [hu,he,hl]) (by ugrow [hep,hr,hu,he,hl']) _
      (physical_foot hd hy)

end Rig.Optic
end

/-!
# Box and wavelength scales

The length of a box is `D` comparable to regularized distance plus
a floor. To apply the kernel device we take a nominal wavelength
parameter `ε` a little smaller than `r/D`. Thus we have smallness
even at a pulse vertex; the footprint for the local estimates is
only a tiny fraction of the box. We use the intermediate budget
`fine`, large enough to absorb logarithmic losses but in which ε
is still small. In converting back to actual boost scales, we only
lose subpowers.
-/

namespace Rig.Optic
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Optic

open SmoothBranching.Bichar SmoothBranching.Rig.Zoom SmoothBranching.Billing Branching.Ultra SmoothBranching.Ultra Filter Set Topology
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable [Zoom]

/-- Intermediate factor, larger than log losses. -/
def dial : Hy ℝ := Real.exp (Real.sqrt (Real.log b⁻¹))

abbrev fine := Budget.subpow 0 dial

section
variable [Early]

lemma dial_large : Huge 2 dial :=
  (show Huge 2 (Real.sqrt (Real.log b⁻¹)) from by
    simp_rw [Real.sqrt_eq_rpow]; exact bsep.log.rpow (.const _) (.of_forall (by norm_num))).exp

lemma dial_huge : Huge 0 dial := dial_large.of_level (by decide)

lemma dial_tick : Ev (0 < dial) ∧ 1 ≺[fine] dial ∧ dial ≐[subp] 1 := by
  refine ⟨dial_huge.pos,dial_huge.one_strict,exp_subp ?_⟩
  ugrow [b_huge.log.one_strict,b_huge.log.pos]

lemma mac_fine : mac ≤ fine := by
  rintro x ⟨C,hC,h⟩
  refine dial_huge.subpow_ok_iff.mpr fun ε he hp => ?_
  filter_upwards [h,(dial_large.rpow (he.mono (by decide)) hp) C hC] with _ h g using h.trans g.le

lemma fine_subp : fine ≤ subp :=
  (Budget.subpow_le_poly ..).trans
    ((dial_huge.poly_le_iff (Budget.subpow_powers ..)).mpr dial_tick.2.2.1)

lemma fine_log [Depth] [Slow] : Real.log r⁻¹ ≲[fine] 1 := by
  have hd : Real.sqrt (Real.log b⁻¹) ≲[fine] 1 := by
    simpa only [fine,dial,Real.log_exp] using dial_huge.log_subpow
  ugrow [hd,b_huge.log.pos,log_r,(Kstd.map Nat.cast).level_bound,spare_mac,mac_fine]

end

variable [Depth]

/-- Estimates needed about box length and nominal wavelength. -/
structure Sizing (D ε : Hy ℝ) : Prop where
  pos : Ev (0 < D)
  ep : Ev (0 < ε)
  lo : r ≲[mac] D
  hi : D ≲[mac] 1
  freq : ε ≐[mac] r / D / dial

variable {D ε : Hy ℝ}

lemma Sizing.tick (h : Sizing D ε) :
    Ev (0 < D) ∧ Ev (0 < ε) ∧ r ≲[mac] D ∧ D ≲[mac] 1 ∧ ε ≐[mac] r/D/dial :=
  ⟨h.pos,h.ep,h.lo,h.hi,h.freq⟩

scoped macro &"tune" "[" hs:term,* "]" : tactic =>
  `(tactic| ugrow [mac_fine, fine_subp, subp_poly, poly_far, b_tick, r_tick, r_small, dial_tick, $hs,*])

-- Throughout these internal proofs we work at one deep zoom; keep
-- these parameters uniform (not every growth bound actually uses depth).

set_option linter.unusedSectionVars false

namespace Sizing

variable [Early] [Slow] [Deep]

lemma small (h : Sizing D ε) : ε ≺[fine] 1 := by tune [h.tick]

lemma boost (h : Sizing D ε) : D * ε ≲[mac] r := by tune [h.tick]

lemma log (h : Sizing D ε) : Real.log ε ≲[fine] 1 := by
  have e : Ev (0 < r^2 ∧ r^2 ≤ ε ∧ 0 < ε ∧ ε ≤ 1) := by tune [h.tick]
  have a : Ev (|Real.log ε| ≤ 2 * Real.log r⁻¹) :=
    e.mono fun h => by
      rw [Real.log_inv, abs_of_nonpos (Real.log_nonpos h.2.2.1.le h.2.2.2),mul_neg,neg_le_neg_iff]
      simpa using Real.log_le_log h.1 h.2.1
  ugrow [a,fine_log]

lemma footprint {x y : Hy (V 4)} (h : Sizing D ε) (hf : Footprint D ε x y) :
    ‖y-x‖ ≺[mac] D ∧ ‖y-x‖ ≺[far] r ^ (0.08:ℝ) := by
  unfold Footprint at hf
  tune [h.tick,hf]

end Sizing

local notation "X" => V 4

/-- The scales are tuned for this kit and floor. -/
structure Tuned (d : Hy Kit) (f : Hy ℝ) (C : Hy Carton) : Prop where
  floor : Ev (0 ≤ f ∧ f ≤ 1)
  dist {x : Hy X} : Solid x → C.D x ≐[mac] (f + d.rel r x)
  size {x : Hy X} : Solid x → Sizing (C.D x) (C.e x)
  jets {x : Hy X} : Solid x → ScaleJets C.D C.e (C.D x) (C.e x) x

variable {C : Hy Carton} {d : Hy Kit} {f : Hy ℝ} {x y : Hy X}

namespace Tuned

variable [Early] [Slow]

lemma zero_dist (h : Tuned d 0 C) (hx : Solid x) :
    C.D x ≐[mac] d.rel r x := by simpa using h.dist hx

lemma one_dist (h : Tuned d 1 C) (hx : Solid x) :
    C.D x ≐[mac] 1 := by ugrow [h.dist hx,rel_tick d x]

lemma near (h : Tuned d f C) (hx : Solid x) (hd : ‖y-x‖ ≺[mac] C.D x) :
    C.D y ≐[mac] C.D x := by
  have hy := hx.perturb (y := y) (by ugrow [hd,(h.size hx).hi])
  have e : Ev ((f+d.rel r y) - (f+d.rel r x) = d.rel r y - d.rel r x) :=
    .of_forall (add_sub_add_left_eq_sub ..)
  ugrow [e,rel_move (d := d) hx hy,hd,h.dist hx,h.dist hy]

variable [Deep]

lemma boxed {cap : Hy ℝ} (h : Tuned d f C) (hx : Stage cap x) :
    Boxed fine r cap C.D C.e x := by
  have s := h.size hx.solid
  have st {y : Hy X} (hf : Footprint (C.D x) (C.e x) x y) : Stage cap y :=
    hx.perturb (by ugrow [(s.footprint hf).1,s.hi])
  refine ⟨mac_fine,s.pos,s.ep,s.hi,s.small,s.boost,s.log,st,fun {y} hf => ?_⟩
  have hy := (st hf).solid
  have u := h.size hy
  have a := h.near hx.solid (s.footprint hf).1
  have b : C.e y ≐[mac] C.e x := by ugrow [a,u.freq,s.freq]
  have p := u.pos.mono (·.ne')
  exact ⟨u.pos,u.ep,a,b,((h.jets hy).jet.restrict p a.2).mono a.1,
    ((h.jets hy).jet'.restrict p a.2).mono b.1⟩

lemma fits {β : Budget} {w : Hy ℝ} (h : Tuned d f C) (hx : Solid x) (hb : subp ≤ β)
    (hw : Ev (0 < w ∧ w ≤ 1)) (hd : C.D x ≲[β] w) :
    FitsBox β r w C x :=
  ⟨hw,by tune [hb,(h.size hx).tick],by tune [hb,hd,hw,(h.size hx).tick]⟩

lemma fits_one (h : Tuned d f C) (hx : Solid x) :
    FitsBox subp r 1 C x :=
  h.fits hx le_rfl light_one (by ugrow [(h.size hx).hi,mac_subp])

end Tuned

/-! ## Construction -/

/-- Carton with regularized distance scaling. `R` is the width,
`f` the floor and `L` the intermediate factor. -/
def carton (d : Kit) (R f L : ℝ) (bg g : Met) : Carton where
  bg := bg
  g := g
  D := soft d (f+R)
  e := fun x => (rad x * (soft d (f+R) x)⁻¹) * (R/L)

omit [Zoom] [Depth] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.AllJetAt.inv_scaled {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (E → ℝ)} {x : Hy E}
    (h : AllJetAt mac (f x) f x) (p : Ev (f x ≠ 0)) :
    AllJetAt mac (f x)⁻¹ (fun y => (f y)⁻¹) x := by
  let g : Hy (E → ℝ) := fun y => (f x)⁻¹ * f y
  have j : AllJetAt mac 1 g x :=
    (h.const_smul (c := (f x)⁻¹) .rfl).mono (by ugrow [])
  have halo : Ultra.Halo 2 {z | z ≠ 0} (g x) :=
    .of_unit_st (by simp only [g,Real.norm_eq_abs]; ugrow [p])
  have k := j.comp_left (halo.allJetAt (f := fun u : ℝ => u⁻¹)
    fun _ hu => contDiffAt_id.inv hu)
  exact ((k.const_smul (c := (f x)⁻¹) .rfl).mono (by ugrow [])).congr
    (p.mono fun h => .of_forall fun _ => by
      simp only [g, smul_eq_mul, mul_inv, inv_inv, inv_mul_cancel_left₀ h])

lemma tuned [Early] [Slow] [Deep] (d : Hy Kit) (h : Ev (0 ≤ f ∧ f ≤ 1))
    (bg g : Hy Met) :
    Tuned d f (carton d r f dial bg g) := by
  let D : Hy (X → ℝ) := soft d (f+r)
  let e : Hy (X → ℝ) := fun x => (rad x * (D x)⁻¹) * (r/dial)
  have hr : Ev (f+r ∈ Ioc 0 2) :=
    filter_all _ => ⟨add_pos_of_nonneg_of_pos (¡h).1 ¡r_pos,
      (add_le_add (¡h).2 (¡r_lt).le).trans (by norm_num)⟩
  suffices goal : ∀ x : Hy X, Solid x → D x ≐[mac] (f + d.rel r x) ∧
      Sizing (D x) (e x) ∧ ScaleJets D e (D x) (e x) x from
    ⟨h,fun hx => (goal _ hx).1, fun hx => (goal _ hx).2.1, fun hx => (goal _ hx).2.2⟩
  intro x hx
  obtain ⟨pos,size,j⟩ := soft_control d hr hx.nz mac
  have shift : Ev (d.rel (f+r) x = f + d.rel r x) := .of_forall (add_assoc ..)
  change D x ≐[mac] _ at size
  change Ev (0 < D x) at pos
  have ds : D x ≐[mac] (f + d.rel r x) := by ugrow [size,hx.radius,shift]
  have bounds : r ≲[mac] D x ∧ D x ≲[mac] 1 := by ugrow [ds,h,rel_tick d x,r_pos]
  have ep : Ev (0 < e x) := by unfold e; tune [pos,hx.rpos]
  have k : BJet mac (D x) (D x) D x := by
    change BJet mac (D x) (d.rel (f+r) x * rad x) D x at j
    exact j.restrict (by ugrow [size,pos]) size.1
  refine ⟨ds, ⟨pos,ep,bounds.1,bounds.2,by unfold e; ugrow [hx.radius]⟩,
    pos,ep,by ugrow [],by ugrow [],k,?_⟩
  have i : AllJetAt mac (D x)⁻¹ (fun y => (probe (D x) D x y)⁻¹) 0 := by
    simpa only [probe_zero] using AllJetAt.inv_scaled (f := probe (D x) D x) (x := 0)
      (by simp only [probe_zero]; exact k) (by simpa only [probe_zero] using pos.mono (·.ne'))
  have a := (raw_rad mac hx.nz bounds.2).boost le_rfl hx (by ugrow [pos])
  exact (a.mul i).mul (.const (A := r/dial) (by simp only [Real.norm_eq_abs]; ugrow []))

/-! ## Echo -/

omit [Zoom] [Depth]
open SmoothBranching.Cyl (Echo dy rad_dy)
open SmoothBranching.Geometry.Kernel

private lemma echo_c (C : Carton) {p : ℕ}
    (h : Echo p C.bg) (g : Echo p C.g)
    (s : ∀ x : X, C.D (dy p x) = 2 ^ (p:ℤ) * C.D x) (e : Echo p C.e) :
    Echo p C.c.fwd ∧ Echo p C.c.bwd := by
  have hb (f : Met) (hf : Echo p f) : f = box f 0 (2 ^ (p:ℤ)) :=
    funext fun x => by simp only [box,zero_add]; exact (hf x).symm
  have eq := Box.match_corr 0 (2 ^ (p:ℤ)) device C.bg C.g
    (D := C.D) (D' := C.D) (e := C.e) (e' := C.e)
    (fun x => by rw [zero_add]; exact (s x).symm)
    (fun x => by rw [zero_add]; exact (e x).symm)
  rw [←hb _ h,←hb _ g] at eq
  exact ⟨fun x => by simpa only [zero_add,Carton.c,dy] using (eq.fwd x).symm,
    fun x => by simpa only [zero_add,Carton.c,dy] using (eq.bwd x).symm⟩

lemma carton_echo (d : Kit) (R f L : ℝ) {bg g : Met}
    (h : Echo d.period bg) (i : Echo d.period g) :
    Echo d.period (carton d R f L bg g).c.fwd ∧ Echo d.period (carton d R f L bg g).c.bwd := by
  have s (x : X) : soft d (f+R) (dy d.period x) =
      2 ^ (d.period:ℤ) * soft d (f+R) x := by
    simpa only [one_mul] using soft_dy d (f+R) 1 x
  refine echo_c (carton d R f L bg g) h i s (fun x => ?_)
  have hp : (2 ^ (d.period:ℤ) : ℝ) ≠ 0 := by positivity
  simp only [carton,rad_dy,s,mul_inv]
  rw [mul_mul_mul_comm (2 ^ (d.period:ℤ) : ℝ), mul_inv_cancel₀ hp, one_mul]

end Rig.Optic

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
