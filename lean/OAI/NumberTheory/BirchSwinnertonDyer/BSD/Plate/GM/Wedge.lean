module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GM.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GM.Wing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Restriction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Expansion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Slice

/-!
# Local wedge calculations and the exact sequence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace GM

open BSD.Common _root_.Topology Topology Filter Function
open scoped BSD.Common.Analytic

variable {X Y : QP ℂ}

abbrev AForms (X : QP ℂ) (v : View ℂ) := (emptyB X).forms v

namespace Axis
open Boundary

variable (A : Axis X) {v : View ℂ} {x : v.site X} {α : X.Raw}

lemma algAt (x : X.space.All) : Sch.AlgAt A.t x :=
  let ⟨p,i,h,e⟩ := A.coord x
  (p.coord_algAt h i).congr e

lemma reg (v : View ℂ) (x) : v.Reg A.t x := .of_algAt (A.algAt _)

section

variable (p : (emptyB X).Plaque) (i : p.ι)

private def lower (s : Finset p.ι) : X.Raw :=
  if i ∈ s then (-1:ℂ)^(Blade.crossings i s) • p.mono (s.erase i) else 0

private lemma valid_lower (hx : v.atPt x ∈ p.c.region) (s) :
    (emptyB X).Valid v (lower p i s) x := by
  rw [lower]
  split
  · simpa using (p.valid_mono hx (s.erase i)).sign (Blade.crossings i s)
  · exact .zero

private lemma cut_eq {y} (hy : y ∈ p.c.region)
    (u : X.space.Tangent y.pt) (hu : ∀ j, p.atomCov hy j u = if j = i then 1 else 0) (s) :
    Blade.cut u (p.mono s y) = lower p i s y := by
  rw [Blade.cut_eq, p.mono_apply_of_mem hy, Blade.contract_mono]
  simp [Blade.vec_apply, hu, lower]
  rw [← p.mono_apply_of_mem hy]
  split <;> rfl

end

lemma divide (h : (emptyB X).Valid v α x)
    (he : X.Match ((emptyB X).punct v x) (X.df A.t * α) 0) :
    ∃ β, (emptyB X).Valid v β x ∧
      X.Match ((emptyB X).punct v x) α (X.df A.t * β) := by
  obtain ⟨p,i,hx,e⟩ := A.coord (v.atPt x)
  obtain ⟨a,ha,k⟩ := p.expands hx h
  let β := ∑ s, a s • lower p i s
  refine ⟨β,Valid.sum _ (fun s _ => (valid_lower p i hx s).smul (ha s)),?_⟩
  have dt : X.Match (v.nh x) (X.df A.t) (p.atom i) := by
    rw [p.atom_free (fun ⟨j,_⟩ => (j.val : Empty).elim)]
    exact df_nh (e.filter_mono (v.nh_le x))
  filter_upwards [he,k,dt.filter_mono ((emptyB X).punct_le_nh v x),
      (p.c.region_mem hx).filter_mono ((emptyB X).punct_le v x)]
    with y hey ky dy hy
  obtain ⟨u,hu⟩ := p.atomCov_surj hy (mem_inner_none _) (fun j => if j = i then 1 else 0)
  have eq : Blade.cut u (α y) = β y := by
    rw [ky]
    simp [β,Finset.sum_apply,cut_eq p i hy u hu]
  rw [p.atom_apply hy] at dy
  have := congrArg (Blade.cut u) hey
  rw [Pi.mul_apply,dy,Blade.cut_of_mul, hu, _root_.ite_eq_left rfl,one_smul,
    eq,Pi.zero_apply,map_zero,sub_eq_zero] at this
  rwa [Pi.mul_apply,dy]

lemma dt_ne (x : X.space.All) : X.df A.t x ≠ 0 := by
  obtain ⟨p,i,hx,e⟩ := A.coord x
  rw [X.df_congr (x:=x) (e.filter_mono (X.thread_le .alg x)), ← p.atom_free
    (fun ⟨j,_⟩ => (j.val : Empty).elim), p.atom_apply hx]
  rw [Ne, map_eq_zero_iff _ Blade.of_injective]
  obtain ⟨u,hu⟩ := p.atomCov_surj hx (mem_inner_none _) (fun _ => 1)
  exact fun h => one_ne_zero ((hu i).symm.trans (LinearMap.congr_fun h u))

lemma df_shift (b) : X.df (A.shift b) = X.df A.t := by
  change X.df (A.t - View.alg.val X b) = _
  rw [map_sub,X.df_val,sub_zero]

lemma frequently (b : ℂ) (x : X.space.All) :
    ∃ᶠ y in X.thread x, A.shift b y ≠ 0 := by
  intro h
  have := X.df_congr (g := 0) (show A.shift b =ᶠ[X.thread x] 0 from
    h.mono fun _ hy => not_not.mp hy)
  rw [df_shift,map_zero] at this
  exact A.dt_ne x this

lemma cancel (h : (emptyB X).Valid v α x) {b}
    (he : X.Match ((emptyB X).punct v x) ((A.shift b) • α) 0) :
    X.Match ((emptyB X).punct v x) α 0 := by
  rw [punct_none] at he ⊢
  apply v.eventually_nh.mpr
  filter_upwards [h.eventually,v.persistent he] with y hy hey
  by_contra ne
  obtain ⟨z,nz,q,e⟩ := ((A.frequently b (v.atPt y)).and_eventually
    (((hy.fresh (mem_inner_none _)).eventually_ne .zero ne).and
      (hey.filter_mono (X.thread_le v y)))).exists
  exact q ((smul_eq_zero.mp e).resolve_left nz)

/-! ## Wedge exactness -/

lemma valid_fn (v x) : (emptyB X).Valid v (X.fn A.t) x := .fn (A.reg v x)
lemma valid_dt (v x) : (emptyB X).Valid v (X.df A.t) x := .df (A.reg v x)

variable (v)

def coordSec : (AForms X v).Γ :=
  (emptyB X).sec v _ (A.valid_fn v)

lemma deg_coordSec : (AForms X v).Γ.Deg 0 (A.coordSec v) :=
  (emptyB X).deg_sec v _ (X.deg_fn _)

def dt : (AForms X v).Γ := (AForms X v).Γ.d (A.coordSec v)

lemma dt_apply (x) : A.dt v x = (emptyB X).germ v x (X.df A.t) :=
  (A.valid_fn v x).d_germ

def wedge : (AForms X v).Hom (AForms X v) 1 :=
  ((emptyB X).mul v).left (A.dt v) (A.deg_coordSec v).d (DG.d_d ..)

lemma wedge_linear : (A.wedge v).Linear v.K :=
  ((emptyB X).mul_bilinear v).left _ _ _

variable {v}

lemma wedge_apply (x a) :
    A.wedge v x a = (emptyB X).mul v x (A.dt v x) a := rfl

lemma wedge_germ (h : (emptyB X).Valid v α x) :
    A.wedge v x ((emptyB X).germ v x α) = (emptyB X).germ v x (X.df A.t * α) := by
  rw [wedge_apply,dt_apply]
  exact (A.valid_dt v x).mul_germ h

lemma wedge_exact (v x) : Exact (A.wedge v x) (A.wedge v x) := by
  intro a
  constructor
  · intro e
    obtain ⟨α,h,rfl⟩ := (emptyB X).exists_germ v a
    rw [A.wedge_germ h, ((A.valid_dt v x).mul h).germ_eq_zero] at e
    obtain ⟨β,k,E⟩ := A.divide h e
    exact ⟨_, (A.wedge_germ k).trans ((emptyB X).germ_congr v E.symm)⟩
  · rintro ⟨b,rfl⟩
    obtain ⟨β,h,rfl⟩ := (emptyB X).exists_germ v b
    rw [A.wedge_germ h,A.wedge_germ ((A.valid_dt v x).mul h),
      ← mul_assoc, X.mul_self_of_deg_one (X.deg_df _), zero_mul, germ_zero]

lemma exists_alg : ∃ w : Wing (AForms X .alg), w.op = A.wedge .alg :=
  Wing.exists_wing (A.wedge_linear _) (A.wedge_exact _)

lemma exists_hol : ∃ w : Wing (AForms X hol), w.op = A.wedge hol :=
  Wing.exists_wing (A.wedge_linear _) (A.wedge_exact _)

def alg := A.exists_alg.choose
lemma alg_op : A.alg.op = A.wedge .alg := A.exists_alg.choose_spec

def holomorphic := A.exists_hol.choose
lemma holomorphic_op : A.holomorphic.op = A.wedge hol := A.exists_hol.choose_spec

/-! ## Specialization maps -/

namespace Slice
variable {A} {b : ℂ} (s : A.Slice Y b)

lemma raw_dt : s.inc.raw (X.df A.t) = 0 := by
  have e : A.t ∘ s.inc.hom.allApp = View.alg.val Y b :=
    funext fun y => sub_eq_zero.mp (s.shift_zero y)
  funext y
  rw [(QP.FiberReg.of_algAt (A.algAt _)).raw_df s.inc,e,QP.df_val]

variable (v)

abbrev pull : (AForms X v).Map (s.map v) (AForms Y v) :=
  (emptyB Y).formsPull (emptyB X) v s.inc ((Traces.none _).maps)

lemma dt_zero (y) : s.pull v y (A.dt v (s.map v y)) = 0 := by
  rw [dt_apply,pull,((emptyB Y).actsPull ..).germ (A.valid_dt v _),s.raw_dt,germ_zero]

lemma pull_wedge (y a) : s.pull v y (A.wedge v (s.map v y) a) = 0 := by
  rw [wedge_apply,pull,((emptyB Y).actsPull ..).mul,s.dt_zero]
  simp

def evAlg : A.alg.Q.Map (s.map .alg) (AForms Y .alg) :=
  A.alg.desc (s.pull .alg) (by rw [A.alg_op]; exact s.pull_wedge _)

def evHol : A.holomorphic.Q.Map s.mapPt (AForms Y hol) :=
  A.holomorphic.desc (s.pull hol) (by rw [A.holomorphic_op]; exact s.pull_wedge hol)

lemma evAlg_π (y a) : s.evAlg y (A.alg.π (s.map .alg y) a) = s.pull .alg y a :=
  A.alg.desc_π ..

lemma evHol_π (y a) : s.evHol y (A.holomorphic.π (s.mapPt y) a) = s.pull hol y a :=
  A.holomorphic.desc_π ..

lemma evAlg_linear : s.evAlg.Linear ℂ :=
  A.alg.lin_desc ((emptyB Y).formsPull_linear _ _ _ _) _

lemma evHol_linear : s.evHol.Linear ℂ :=
  A.holomorphic.lin_desc ((emptyB Y).formsPull_linear _ _ _ _) _

end Slice

end Axis

abbrev pass (X : QP ℂ) : (AForms X .alg).Map (X.fiberAll (.id ℂ)) (AForms X hol) :=
  (emptyB X).formsHol (.id ℂ)

namespace Axis
variable (A : Axis X)

lemma pass_wedge (y a) : pass X y (A.alg.op (X.fiberAll (.id ℂ) y) a) =
    A.holomorphic.op y (pass X y a) := by
  rw [alg_op,holomorphic_op,wedge_apply,wedge_apply,pass,
    ((emptyB X).actsHol _).mul,dt_apply,
    ((emptyB X).actsHol _).germ (A.valid_dt .alg _),dt_apply]
  rfl

abbrev passQ := A.alg.map A.holomorphic (pass X) A.pass_wedge

variable {A} {b : ℂ} (s : A.Slice Y b)

lemma Slice.pass_ev (y a) : pass Y y (s.evAlg (Y.fiberAll (.id ℂ) y) a) =
    s.evHol y (A.passQ (s.mapPt y) a) := by
  obtain ⟨a,rfl⟩ := A.alg.ses.surj _ a
  erw [s.evAlg_π,passQ,Wing.map_π,s.evHol_π]
  have := (emptyB Y).formsHol_naturality (.id ℂ) s.inc (Boundary.Traces.none _).maps
  exact congrArg (fun u => (Sheaf.Map.at_ u y) a) this

end Axis

/-! ## Algebraic specialization sequence -/

def leftZero {S : Type} [TopologicalSpace S] {A B C : Sheaf S}
    (p : A.Pair B C) (s : A.Γ) (hs : A.Γ.Deg 0 s)
    (h : ∀ x b, p x ((A.stalk x).d (s x)) b = 0) : B.Hom C where
  at_ x := ⟨p x (s x),(p x).ofDeg_left ((A.eval x).deg₀ hs),by
    simp [h,(show (A.stalk x).Deg 0 (s x) from (A.eval x).deg₀ hs).odd]⟩
  good' k := p.good (s.good _) k

namespace Axis
variable (A : Axis X)

lemma zero_dt (x a) :
    A.alg.π x (A.wedge .alg x a) = 0 := by rw [← alg_op,A.alg.π_op]

def T' : (AForms X .alg).Hom A.alg.Q :=
  leftZero (((emptyB X).mul .alg).post A.alg.π) (A.coordSec .alg) (A.deg_coordSec .alg)
    (fun x a => A.zero_dt x a)

lemma T'_germ {x α} (h : (emptyB X).Valid .alg α x) :
    A.T' x ((emptyB X).germ .alg x α) =
      A.alg.π x ((emptyB X).germ .alg x (A.t • α)) := by
  rw [← X.fn_mul, ← (A.valid_fn .alg x).mul_germ h]
  rfl

lemma T'_zero (x a) : A.T' x (A.alg.op x a) = 0 := by
  obtain ⟨α,h,rfl⟩ := (emptyB X).exists_germ .alg a
  erw [A.alg_op,A.wedge_germ h,A.T'_germ ((A.valid_dt .alg x).mul h),
    ← mul_smul_comm, ← A.wedge_germ (h.smul (A.reg ..)),A.zero_dt]

/-- Base coordinate multiplier. -/
def T : A.alg.Q.Hom A.alg.Q := A.alg.desc A.T' A.T'_zero

lemma T_linear : A.T.Linear ℂ := by
  apply A.alg.lin_desc
  intro x c a
  exact ((((emptyB X).mul_bilinear .alg).post (R:=ℂ) A.alg.lin_π).smul_right x c
    (A.coordSec .alg x) a)

variable {x : X.space.All} {α : X.Raw}
local notation "ok" => Boundary.Valid (emptyB X) View.alg

def rel (x : X.space.All) (α) := A.alg.π x ((emptyB X).germ .alg x α)

lemma exists_rel (x : X.space.All) (a : A.alg.Q.stalk x) :
    ∃ α, ok α x ∧ A.rel x α = a :=
  let ⟨a,ha⟩ := A.alg.ses.surj x a
  let ⟨α,h,e⟩ := (emptyB X).exists_germ .alg a
  ⟨α,h, by rw [rel,e,ha]⟩

lemma T_rel (h : ok α x) :
    A.T x (A.rel x α) = A.rel x (A.t • α) :=
  (A.alg.desc_π ..).trans (A.T'_germ h)

lemma rel_zero (h : ok α x) :
    A.rel x α = 0 ↔ X.Match ((emptyB X).punct .alg x) (X.df A.t * α) 0 := by
  erw [rel,A.alg.π_eq_zero,A.alg_op,A.wedge_germ h]
  exact ((A.valid_dt .alg x).mul h).germ_eq_zero

abbrev τ (b : ℂ) := A.T - b • A.alg.Q.id

lemma τ_rel (b : ℂ) (h : ok α x) :
    A.τ b x (A.rel x α) = A.rel x (A.shift b • α) := by
  change A.T x (A.rel x α) - b • A.rel x α = A.rel x ((A.t - View.alg.val X b) • α)
  rw [A.T_rel h]
  unfold rel
  rw [sub_smul,(h.smul (A.reg ..)).germ_sub (h.smul (View.Reg.val (v:=.alg) b)),map_sub,h.germ_smul]
  exact congrArg (_ - ·) (A.alg.lin_π.map_smul x b _).symm

lemma reg_shift (b x) : View.alg.Reg (A.shift b) x := (A.reg ..).sub (View.Reg.val (v:=.alg) b)

lemma τ_injective (b x) : Injective (A.τ b x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a
  obtain ⟨α,h,rfl⟩ := A.exists_rel x a
  erw [A.τ_rel b h, A.rel_zero (h.smul (A.reg_shift ..)), A.rel_zero h, mul_smul_comm]
  exact A.cancel ((A.valid_dt .alg x).mul h)

lemma rel_congr {β} (e : X.Match ((emptyB X).punct .alg x) α β) :
    A.rel x α = A.rel x β :=
  congrArg (A.alg.π x) ((emptyB X).germ_congr .alg e)

lemma rel_add_dt {β} (h : ok α x) (k : ok β x) :
    A.rel x (α + X.df A.t * β) = A.rel x α := by
  unfold rel
  erw [h.germ_add ((A.valid_dt .alg x).mul k), map_add,
    ← A.wedge_germ k,A.zero_dt,add_zero]

lemma τ_surjective {b} (n : A.shift b x ≠ 0) : Surjective (A.τ b x) := by
  intro a
  obtain ⟨α,h,rfl⟩ := A.exists_rel x a
  have r := A.reg_shift b x
  refine ⟨_, (A.τ_rel b (h.smul (r.inv n))).trans (A.rel_congr ?_)⟩
  rw [Boundary.punct_none]
  filter_upwards [r.eventually_ne n] with y ny
  exact smul_inv_smul₀ ny _

namespace Slice

variable {A} {b : ℂ} (s : A.Slice Y b)

lemma ev_τ (y a) : s.evAlg y (A.τ b (s.map .alg y) a) = 0 := by
  obtain ⟨α,h,rfl⟩ := A.exists_rel _ a
  have e : A.shift b ∘ s.inc.hom.allApp = 0 := funext s.shift_zero
  erw [A.τ_rel b h,rel,s.evAlg_π,pull,
    ((emptyB Y).actsPull ..).germ (h.smul (A.reg_shift ..)),QP.Hom.raw_smul,
    e, zero_smul, Boundary.germ_zero]

lemma specialization : Spec A.T b s.evAlg where
  closed := s.closed_map .alg
  inj := A.τ_injective b
  miss := fun x n => A.τ_surjective (mt (s.mem x).mpr n)
  surj := by
    intro y a
    obtain ⟨p,i,hx,_,w⟩ := s.cut (s.map .alg y)
    obtain ⟨c,rfl⟩ := w.pull_surjective (v:=.alg) (y:=y) hx a
    exact ⟨_, s.evAlg_π y c⟩
  exact := by
    intro y a
    constructor
    swap
    · rintro ⟨a,rfl⟩; exact s.ev_τ y a
    let x := s.map .alg y
    obtain ⟨p,i,hx,eq,w⟩ := s.cut x
    obtain ⟨α,h,rfl⟩ := A.exists_rel x a
    intro e
    erw [rel,s.evAlg_π] at e
    have t := (w.pull_eq_zero (y:=y) hx h).mp e
    obtain ⟨β,γ,k,q,m⟩ := t.one (p.coordFn i) (fun _ => rfl)
    refine ⟨_, (A.τ_rel b k).trans
      ((A.rel_add_dt (k.smul (A.reg_shift ..)) q).symm.trans (A.rel_congr ?_))⟩
    refine QP.Match.trans ?_ m.symm
    rw [Boundary.punct_none,← A.df_shift b]
    exact ((QP.Match.refl _).smul eq).add ((Boundary.df_nh (v:=.alg) eq).mul .rfl)

end Slice
end Axis
end GM
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
