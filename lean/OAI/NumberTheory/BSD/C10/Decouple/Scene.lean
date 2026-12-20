module
public import OAI.NumberTheory.BSD.C10.Decouple.Layout
public import OAI.NumberTheory.BSD.C10.Decouple.Roof
public import OAI.NumberTheory.BSD.C10.DSL.Covariance
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage
open scoped Quaternion Matrix Transport.External

namespace OAI.NumberTheory.BSD.C10.Decoupling

variable {e : Engine} {p : PConfig} {I : Idx} {S : Seed} {n : ℕ}

/-!
## Recovery syntax

No dependence on realization, covariance, or endpoint.
-/
namespace Layout

variable (l : Layout e p I S n)

abbrev o := Batch.pack l.M l.D

abbrev a := Axis.pack I l.hc

theorem pivot : S.ε ∈ Set.Ioc (0:ℝ) l.c :=
  ⟨S.ε_pos, (S.ε_lt.trans l.hc).le⟩

def brief (t : ℝ) : Exit l.o :=
  Batch.exitPi l.M l.D (short e.a I n t)

def x : Paths l.o l.a where
  long := Batch.exit l.M l.D (S.long n)
  short := l.brief S.ε
  aux := Axis.exit I l.hc l.pivot

@[implicit_reducible] def display : Roof p.cfg l.o l.a :=
  Roof.bridge l.pre.cfg l.old.hom l.M l.u l.D l.install.toAuxList

def G := amp e (e.out l.x.short)

theorem supply (s : Supply e) : s.Has l.G :=
  amp_supply e _ s (s.out _)

def J {E : e.External} (V : Formula e p.cfg E) : Formula e l.post.cfg (E ⊗ₓ l.G) :=
  normalize e (e.out l.x.short) (l.display.j l.x V)

theorem le_J {E : e.External} (V : Formula e p.cfg E) :
    (V.tr l.port.hom).cyl l.G ≤ l.J V := by
  unfold J G
  rw [← normalize_cyl]
  exact normalize_mono _ _ (l.display.le_j l.x V)

theorem brief_le {t : ℝ} (hle : ∀ i, short e.a I n t i ≤ S.long n) :
    l.brief t ≤ l.x.long :=
  Batch.monotone_exitPi _ _ hle

variable [e.Coherent]

theorem J_mono [FormulaLaws] {E : e.External} :
    Monotone (l.J (E := E)) :=
  fun _ _ h => normalize_mono _ _ (l.display.j_mono l.x h)

theorem brief_vol {t : ℝ} (ht : 0 < t) (hle : ∀ i, short e.a I n t i ≤ S.long n) :
    (e.out (l.brief t)).lim.vol = mass e.a I t := by
  have fit := Batch.exitPi_fits _ l.hD (fun i => (hle i).trans l.fits)
  exact (e.out_lim_vol fit).trans ((Batch.exitPi_weight _ _ (fun i => (short_pos _ _ _ ht i).le) _).trans
    (prod_short _ _ l.n_pos ht))

theorem short_vol : (e.out l.x.short).lim.vol = mass e.a I S.ε :=
  l.brief_vol S.ε_pos (S.short_ε_le _ _ _)

theorem aux_vol : (e.out l.x.aux).lim.vol = mass e.a I S.ε :=
  (e.out_lim_vol (Axis.fits I l.hc l.pivot _)).trans (Axis.weight ..)

theorem G_vol : l.G.lim.vol = 1 := by
  apply amp_vol
  rw [l.short_vol]
  exact mass_pos _ _ S.ε_pos

end Layout

/-- Evaluate a layout in a model of its pre-installation covariance.
We work always with good parameters, and at positive margin. -/
structure Scene (l : Layout e p I S n) (X : QHerm p.A) (B : Matrix p.A I ℍ)
    (r : ℝ) where
  cert : S.Cert e.N I n r
  ok : l.pre.OK (l.Y X B r)
  m : l.pre.Model (l.Y X B r)

namespace Scene
variable {l : Layout e p I S n} {X : QHerm p.A} {B : Matrix p.A I ℍ} {r : ℝ}
  (s : Scene l X B r) {E : e.External}

theorem nonempty [DSL] (cert : S.Cert e.N I n r) (ok : l.pre.OK (l.Y X B r)) :
    Nonempty (Scene l X B r) :=
  ok.model.elim fun m => ⟨⟨cert,ok,m⟩⟩

include s in
theorem r_pos : 0 < r := s.cert.ready.pos

include s in
theorem both_pos : 0 < r + S.ε := add_pos s.r_pos S.ε_pos

/-! Pre and post models and anchors. -/

abbrev q := s.m.q

def f : p.View s.q := l.old.view.trans s.m.view

def u : l.M ↪ s.q.A := l.u.trans s.m.view.anc

def v : I ↪ s.q.A := l.v.trans s.m.view.anc

theorem residual : (l.install.res s.m.view.cov).PD := by
  rw [s.m.cov]
  exact l.res_Y_pd X B s.r_pos

@[implicit_reducible] def lift : s.q.Install :=
  l.install.lift s.m.view s.residual

theorem lift_list : s.lift.toAuxList = Axis.list I s.v l.hc := rfl

abbrev q' := s.lift.post

def view : l.post.View s.q' :=
  l.install.liftView s.m.view s.residual

def f' : p.View s.q' := l.port.view.trans s.view

theorem cov : s.view.cov = l.Z X B r := by
  rw [view, PConfig.Install.liftView_cov, s.m.cov, l.up X B s.r_pos]

theorem pre_cov : s.f.cov = X := by
  rw [f, PConfig.View.trans_cov, s.m.cov]
  exact l.Y_old X B r

theorem post_cov : s.f'.cov = vary X B (S.δ/r) :=
  (l.port.view.trans_cov s.view).trans ((congrArg (·.submatrix l.port.view.anc) s.cov).trans
    (l.Z_port X B r))

theorem u_pre :
    l.D • (1 : QHerm l.M) - s.q.floor.submatrix s.u =
      pool e.a n ((r+S.ε) • (1 : QHerm I)) := by
  change l.D • (1 : QHerm l.M) - s.m.view.cov.submatrix l.u = _
  rw [s.m.cov, l.Y_u, sub_sub_cancel]

theorem joint :
    residue l.M I s.u s.v l.D l.c s.q.floor =
      pair e.a n (r • (1 : QHerm I)) S.ε := by
  change residue _ _ l.u l.v _ _ s.m.view.cov = _
  rw [s.m.cov, l.residue_Y]

theorem u_post :
    l.D • (1 : QHerm l.M) - s.q'.floor.submatrix s.u =
      pool e.a n (S.ε • (1 : QHerm I)) := by
  change l.D • (1 : QHerm l.M) - s.view.cov.submatrix l.u = _
  rw [s.cov, l.Z_u]

theorem lift_res : (s.lift.face.auxList.res s.q.floor) = r • (1 : QHerm I) := by
  -- avoid dependent rewrite on auxList
  have hr : s.lift.res s.q.floor = r • (1 : QHerm I) := by
    refine (l.install.lift_res_floor s.m.view s.residual).trans ?_
    rw [s.m.cov]
    exact l.res_Y _ _ _
  rw [← Face.res_aux, PConfig.Install.face_res]
  exact hr

/-! Realized diagram, volumes, and divisors. -/

@[implicit_reducible] def roof : Roof p.cfg l.o l.a :=
  Roof.bridge s.q.cfg s.f.hom l.M s.u l.D s.lift.toAuxList

theorem roof_base : s.roof.base = s.f.hom := rfl

private theorem lift_comm {p q : PConfig} (i : p.Install) (v : p.View q)
    (h : (i.res v.cov).PD) :
    v.hom.trans (i.lift v h).face.toHom = i.face.toHom.trans (i.liftView v h).hom :=
  (i.lift_sq v h).comm.symm

theorem roof_mid : s.roof.mid = s.f'.hom :=
  congrArg l.old.hom.trans (lift_comm l.install s.m.view s.residual)

def vol := (e.sec s.q.cfg).lim.vol
def vol' := (e.sec s.q'.cfg).lim.vol
def preDiv := s.vol * mass e.a I (r+S.ε)
def postDiv := s.vol' * mass e.a I S.ε
def z := (e.sec s.roof.bothPost).lim.vol / s.postDiv

include s in
theorem eval_j [DSL] [e.Coherent] (V : Formula e p.cfg E) :
    ((l.display.j l.x V).eval s.view.hom).lim = s.roof.jCut l.x V :=
  Roof.bridge_eval_j _ l.old.hom l.M l.u l.D l.install.toAuxList l.x s.m.view.hom V

variable [DSL] [e.Good] [e.N.CenterBasic]

theorem vol_pos : 0 < s.vol := e.sec_pos s.q
theorem vol'_pos : 0 < s.vol' := e.sec_pos s.q'

theorem preDiv_pos : 0 < s.preDiv :=
  mul_pos s.vol_pos (mass_pos _ _ s.both_pos)

theorem postDiv_pos : 0 < s.postDiv :=
  mul_pos s.vol'_pos (mass_pos _ _ S.ε_pos)

theorem vol'_eq : s.vol' = s.vol * mass e.a I r := by
  refine (e.sec_aux s.q s.lift.face (Axis.isEmpty_vert I l.hc)
    (by rw [s.lift_res]; exact QHerm.pd_one.smul s.r_pos)).trans ?_
  rw [s.lift_res, det_iso e.a s.r_pos.le]
  rfl

theorem both_vol :
    (e.sec s.roof.bothPost).lim.vol =
      s.vol' * e.N.V 0 (pool e.a n (S.ε • (1 : QHerm I))) := by
  refine (vol_batch e s.q' l.M s.u l.hD).trans ?_
  rw [s.u_post]
  rfl

private theorem shift :
    s.preDiv * (e.out l.x.aux).lim.vol = S.σ e.a (Fintype.card I) r * s.postDiv := by
  rw [l.aux_vol, preDiv, postDiv, s.vol'_eq, S.σ_ratio, ← mul_assoc _ _ (mass _ _ S.ε),
    mul_left_comm _ s.vol, div_mul_cancel₀ _ (mass_pos e.a I s.r_pos).ne']

theorem health :
    s.roof.Health e l.x S s.preDiv s.postDiv (S.σ e.a (Fintype.card I) r) where
  pos := s.preDiv_pos
  pos' := s.postDiv_pos
  slack := ⟨S.one_le_σ _ _ s.r_pos, s.cert.ready.slack⟩
  shift := s.shift
  lower := by
    rw [s.both_vol, postDiv, mul_left_comm]
    exact mul_le_mul_of_nonneg_left s.cert.lower s.vol'_pos.le
  early := by
    refine ⟨l.brief (r + S.ε), l.brief_le s.cert.short_le, ?_, ?_⟩
    · rw [l.brief_vol s.both_pos s.cert.short_le]; rfl
    · rw [preDiv, mul_left_comm]
      exact s.cert.early.sound e s.q l.M s.u l.hD s.u_pre
        (fun i => (short_pos _ _ _ s.both_pos i).le)
  late_div := by rw [l.short_vol]; rfl
  late := by
    rw [postDiv, mul_left_comm]
    exact s.cert.late.sound e s.q' l.M s.u l.hD s.u_post
      (fun i => (short_pos _ _ _ S.ε_pos i).le)
  joint := by
    rw [postDiv, vol'_eq, mul_assoc, mul_left_comm]
    exact s.cert.aux.sound e s.q l.M I s.u s.v l.hD l.hc l.pivot s.joint

/-!
## Realized comparisons

For the joint configuration we use covariance-independence to split,
since after hiding auxiliary columns the covariance on the old
and batch anchors really splits.
-/

variable [e.N.SpreadBase]

private theorem len_pair
    (p : PConfig) (M : Idx)
    {X : QHerm p.A} {Y : QHerm M} {q : PConfig}
    (v : (p.grow M).View q) (hv : v.cov = X.block 0 Y)
    (V : Formula e p.cfg E) (d : ℝ) :
    let u : M ↪ q.A := Function.Embedding.inr.trans v.anc
    let g := (p.toGrow M).hom.trans v.hom
    let f := Batch.face q.cfg M u d
    len (V.eval (g.trans f.toHom)).lim =
      (e.sec (Batch.add q.cfg M u d)).lim.vol * p.rank X V :=
  e.len_eval_split p (.blank M) v hv V (Batch.face q.cfg M _ d)
    ⟨_, _, _, Batch.face_sq ((p.inr (.blank M)).hom.trans v.hom) M (.refl _) d⟩

theorem len_spread (V : Formula e p.cfg E) :
    len (V.eval s.roof.spread).lim =
      p.rank (vary X B (S.δ/r)) V * (e.sec s.roof.bothPost).lim.vol := by
  let v := l.pairEmb.view.trans s.view
  have hv : v.cov = (vary X B (S.δ/r)).block 0 l.corner := by
    unfold v; rw [PConfig.View.trans_cov, s.cov]
    exact l.Z_pair X B r
  rw [Roof.spread, s.roof_mid, mul_comm]
  exact len_pair p l.M v hv V l.D

theorem rank_J (V : Formula e p.cfg E) :
    s.roof.jRank l.x s.postDiv V = l.post.rank (l.Z X B r) (l.J V) := by
  unfold Layout.J Layout.G
  rw [normalize_rank, ← s.cov, l.post.rank_cov, s.eval_j, l.short_vol,
    div_div]
  rfl

theorem compare :
    Comparison S E.lim.vol (S.σ e.a (Fintype.card I) r) s.z
      (p.rank X) (p.rank (vary X B (S.δ/r)))
      (s.roof.yRank (E := E) l.x s.preDiv)
      (s.roof.pRank l.x s.postDiv)
      (s.roof.tRank s.postDiv)
      (fun V => l.post.rank (l.Z X B r) (l.J V)) := by
  rw [← funext (s.rank_J (E := E))]
  refine s.health.compare (p.rank_le _) (p.rank_nonneg _) (p.rank_mono _) (p.rank_top _) ?_ ?_
    s.len_spread
  · intro V
    rw [s.roof_base, p.len_eval, s.pre_cov, mul_comm]
    rfl
  · intro V
    rw [s.roof_mid, p.len_eval, s.post_cov, mul_comm]
    rfl

end Scene

end OAI.NumberTheory.BSD.C10.Decoupling
