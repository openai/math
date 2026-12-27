module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample.Experiment
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Core.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Prod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Plane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ambient.ConvOn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ambient.Gaussian
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud.ConvLaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Mix

/-!
# Experiment geometry
-/

@[expose] public section
noncomputable section

/-!
## Spectators for a template

Midpoint representation from the cap lemma. Give each active factor its own
spectator. The two endpoints differ by reflecting the spectator label `y` to
`x − y`, controlled by the active label `x`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Ad.Sample

open Flat H _root_.Filter Filter Topology
open scoped Classical

open CAT H.Row

variable {A B : Slot} [Live A] [Live B] {e : Env}

/-- Shear midpoint relation. -/
def Shears (σ : Reindex A A) (x y : Core e A) :=
  mid x (σ ◂ₛ x) = y

lemma Shears.refl (x : Core e A) : Shears (.refl A) x x := by simp [Shears]

variable {σ : Reindex A A} {x y : Core e A}

lemma Shears.ten [HasConv e] (hx : Shears σ x y)
    {τ : Reindex B B} {u v : Core e B} (hu : Shears τ u v) :
    Shears (σ.mul τ) (x ⊗ₛ u) (y ⊗ₛ v) := by
  have ht : IsTensor (Core.ten (e:=e) (A:=A) (B:=B)) := ⟨Core.dist_sq_ten⟩
  unfold Shears mid at *
  rw [Core.perm_mul,← ht.map_mix,hx,hu]

def move (σ : Reindex A A) (f : Reindex A B) :=
  (f.symm.trans σ).trans f

lemma Shears.move' (hx : Shears σ x y) (f : Reindex A B) :
    Shears (move σ f) (f ◂ₛ x) (f ◂ₛ y) := by
  unfold Shears mid at *
  rw [move,Core.perm_trans,Core.perm_trans, Core.perm_symm_perm,
    ← (Core.isometry_perm f).catMix, hx]

namespace Twin

/-! Any abelian label law will do. Choose one to define the operations. -/

@[instance_reducible] def law (α : Type) [Fintype α] [Nonempty α] : AddCommGroup α := by
  letI : NeZero (Fintype.card α) := ⟨Fintype.card_pos.ne'⟩
  exact (Fintype.equivFin α).addCommGroup

variable (A)

def shear : Reindex (A*A) (A*A) :=
  letI := fun i => law (A i)
  Cross.reflY A

def bystander (a : Ambient) (t : ℝ) : Core a.env A :=
  letI := fun i => law (A i)
  a.plane A (2*t) t

lemma midpoint (a : Ambient) {t} (ht : 0 ≤ t) :
    Shears (shear A) ((0 : Core a.env A) ⊗ₛ a.q A (2*t))
      (a.ghz A 0 t ⊗ₛ bystander A a t) := by
  let := fun i => law (A i)
  unfold Shears
  simpa [shear,bystander] using a.mid_reflY A (by positivity : 0 ≤ 2*t)

lemma dist_sq (a : Ambient) (t) :
    dist (bystander A a t) (a.q A (2*t)) ^ 2 = a.rate A / 2 * t^2 := by
  let := fun i => law (A i)
  rw [← a.plane_self A]
  unfold bystander
  rw [a.dist_plane_sq A]
  ring

end Twin

namespace Template
variable (T : Template A)

/-- Spectator slot dedicated to this template. -/
abbrev Spec := T.X * T.Y

def spec (a : Ambient) : Core a.env T.Spec :=
  a.q T.X (2*T.tx) ⊗ₛ a.q T.Y (2*T.ty)

def bystander (a : Ambient) : Core a.env T.Spec :=
  Twin.bystander T.X a T.tx ⊗ₛ Twin.bystander T.Y a T.ty

def offset (p : Place) := p.rate T.X / 2 * T.tx ^ 2 + p.rate T.Y / 2 * T.ty ^ 2

omit [Live A] in
lemma offset_nonneg (p : Place) : 0 ≤ T.offset p :=
  add_nonneg (mul_nonneg (div_nonneg (p.rate_nonneg _) (by norm_num)) (sq_nonneg _))
    (mul_nonneg (div_nonneg (p.rate_nonneg _) (by norm_num)) (sq_nonneg _))

omit [Live A] in
lemma dist_sq (a : Ambient) :
    dist (T.bystander a) (T.spec a) ^ 2 = T.offset a.toPlace := by
  rw [spec,bystander,Core.dist_sq_ten,Twin.dist_sq,Twin.dist_sq]
  rfl

def arrange : Reindex (T.X*T.X*(T.Y*T.Y)*T.Z) (A*T.Spec) :=
  fun i => {
    toFun := fun (((x,u),(y,v)),z) => (T.perm i ((x,y),z),(u,v))
    invFun := fun (a,(u,v)) =>
      let ((x,y),z) := (T.perm i).symm a
      (((x,u),(y,v)),z)
    left_inv := by intro; simp
    right_inv := by intro; simp
  }

def shear : Reindex (A*T.Spec) (A*T.Spec) :=
  move (((Twin.shear T.X).mul (Twin.shear T.Y)).mul (.refl T.Z)) T.arrange

lemma arrange_eq (x x' : Core e T.X) (y y' : Core e T.Y) (z : Core e T.Z) :
    T.arrange ◂ₛ (x ⊗ₛ x' ⊗ₛ (y ⊗ₛ y') ⊗ₛ z) =
      T.perm ◂ₛ (x ⊗ₛ y ⊗ₛ z) ⊗ₛ (x' ⊗ₛ y') := by
  dance
  intros; rfl

lemma midpoint (a : Ambient) (hx : 0 ≤ T.tx) (hy : 0 ≤ T.ty) :
    Shears T.shear ((0 : Core _ A) ⊗ₛ T.spec a) (T.point a ⊗ₛ T.bystander a) := by
  have h := ((Twin.midpoint T.X a hx).ten (Twin.midpoint T.Y a hy)).ten
    (Shears.refl (0 : Core _ T.Z))
  have h' := h.move' T.arrange
  rw [arrange_eq,arrange_eq,Core.ten_zero_zero,Core.ten_zero_zero,Core.perm_zero] at h'
  exact h'

end Template

namespace Experiment
variable (E : Experiment) (a : Ambient)

abbrev Spec := E.source.Spec * E.target.Spec
abbrev Full := E.A * E.Spec

/-- Witness wires are initially identical on both sides. -/
def start : Core a.env E.Full :=
  (0 : Core _ E.A) ⊗ₛ (E.source.spec a ⊗ₛ E.target.spec a)

def finishS : Core a.env E.Full :=
  E.source.point a ⊗ₛ (E.source.bystander a ⊗ₛ E.target.spec a)

def finishT : Core a.env E.Full :=
  E.target.point a ⊗ₛ (E.source.spec a ⊗ₛ E.target.bystander a)

def offset (p : Place) := E.source.offset p + E.target.offset p

lemma offset_nonneg (p : Place) : 0 ≤ E.offset p :=
  add_nonneg (E.source.offset_nonneg p) (E.target.offset_nonneg p)

def reorder : Reindex (E.A*E.target.Spec*E.source.Spec) E.Full :=
  (Reindex.assoc _ _ _).trans ((Reindex.refl _).mul (.swap _ _))

def shearS : Reindex E.Full E.Full :=
  move (E.source.shear.mul (.refl _)) (.assoc _ _ _)

def shearT : Reindex E.Full E.Full :=
  move (E.target.shear.mul (.refl _)) E.reorder

lemma reorder_eq (x : Core a.env E.A) (y : Core a.env E.target.Spec)
    (z : Core a.env E.source.Spec) :
    E.reorder ◂ₛ (x ⊗ₛ y ⊗ₛ z) = x ⊗ₛ (z ⊗ₛ y) := by
  rw [reorder,Core.perm_trans,Core.ten_assoc,Core.perm_mul,Core.perm_refl,Core.ten_swap]

lemma midpointS {r} (h : E.source.Cool a.toPlace r) :
    Shears E.shearS (E.start a) (E.finishS a) := by
  have h' := ((E.source.midpoint a h.tx_nonneg h.ty_nonneg).ten
    (Shears.refl (E.target.spec a))).move' (.assoc _ _ _)
  rw [Core.ten_assoc,Core.ten_assoc] at h'
  exact h'

lemma midpointT {r} (h : E.target.Cool a.toPlace r) :
    Shears E.shearT (E.start a) (E.finishT a) := by
  have h' := ((E.target.midpoint a h.tx_nonneg h.ty_nonneg).ten
    (Shears.refl (E.source.spec a))).move' E.reorder
  rw [reorder_eq,reorder_eq] at h'
  exact h'

lemma dist_sq (g : Gate a.env E.A E.A) :
    dist ((E.finishS a).act (g.kron (.refl _))) (E.finishT a) ^ 2 =
      dist ((E.source.point a).act g) (E.target.point a) ^ 2 +
      E.offset a.toPlace := by
  rw [finishS,finishT,Core.act_kron,Core.act_refl,Core.dist_sq_ten,
    Core.dist_sq_ten,Template.dist_sq,dist_comm (E.target.spec a),Template.dist_sq]
  rfl

end Experiment
end BSD.Ad.Sample

/-!
## Wire seed is admissible and Gaussian

`Experiment.wire` gives an admitted program for the common seed and shows that
the seed forms a normal pair with the origin.
-/

namespace BSD.Ad.Sample

open Flat H _root_.Filter Filter Topology
open scoped Classical

open CAT H2 ProbabilityTheory

variable {A B : Slot} {a : Ambient}

structure Wire (a : Ambient) [Live A] (S : a.Sheet A) (x : Core a.env A)
    (m r : ℝ) : Prop where
  rated : a.Rated A
  rate_le : a.rate A ≤ m
  slim (n) : Nat.card (S.rack n).box.I = Nat.card (A n)
  admit : (a.env.gen S.gen).Admitted
  ofProg_eq : Cloud.ofProg (a.env.gen S.gen) = x.val
  normal : NormalPair 0 x.val
  dist_le : dist 0 x ≤ r

namespace Wire

lemma q (a : Ambient) (A : Slot) [Live A] (t : ℝ) {m r : ℝ}
    (h : a.Rated A) (hm : a.rate A ≤ m) (hr : |t| * √(a.rate A) ≤ r) :
    Wire a (a.qSheet A t) (a.q A t) m r where
  rated := h
  rate_le := hm
  slim _ := rfl
  admit := a.admitted_qGen h _
  ofProg_eq := a.ofProg_qGen h _
  normal := a.disp_zero_q _ _
  dist_le := by
    refine le_trans ?_ hr
    rw [← a.q_zero A]
    apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
    rw [a.dist_q_sq,zero_sub,neg_sq,mul_pow,sq_abs,Real.sq_sqrt (a.rate_nonneg _),
      mul_comm]

lemma prod_program (S : a.Sheet A) (T : a.Sheet B) :
    a.env.gen (S.prod T).gen = (a.env.gen S.gen).ten (a.env.gen T.gen) := by
  rw [Program.ten_gen]
  simp [Place.Sheet.gen, Layers.Gen.ten]
  rfl

variable [Live A] [Live B]
  {S : a.Sheet A} {T : a.Sheet B}
  {x : Core a.env A} {y : Core a.env B}
  {m m' r r' : ℝ}

lemma prod (h : Wire a S x m r) (k : Wire a T y m' r') :
    Wire a (S.prod T) (x ⊗ₛ y) (m+m') (r+r') where
  rated := h.rated.mul k.rated
  rate_le := by rw [Place.rate_mul h.rated k.rated]; exact add_le_add h.rate_le k.rate_le
  slim n := by
    change Nat.card ((S.rack n).box.I × (T.rack n).box.I) = Nat.card (A n × B n)
    rw [Nat.card_prod,Nat.card_prod,h.slim,k.slim]
  admit := by rw [prod_program]; exact h.admit.ten k.admit
  ofProg_eq := by
    rw [prod_program,Cloud.ofProg_ten h.admit k.admit,h.ofProg_eq,k.ofProg_eq,Core.val_ten]
  normal := by
    change NormalPair ((0 : Core _ (A*B))).val _
    have hx := h.normal; have hy := k.normal
    unfold NormalPair at *
    rw [← Core.ten_zero_zero, Core.dist_val, Core.dist_sq_ten]
    rw [Core.val_ten,Core.val_ten,Cloud.disp_ten,Core.val_zero,Core.val_zero,
      hx,hy,gaussianReal_conv_gaussianReal,add_zero,
      Real.toNNReal_add (sq_nonneg _) (sq_nonneg _)]
    rfl
  dist_le := by
    rw [← Core.ten_zero_zero]
    have ht : IsTensor (Core.ten (e:=a.env) (A:=A) (B:=B)) := ⟨Core.dist_sq_ten⟩
    exact (ht.dist_le ..).trans (add_le_add h.dist_le k.dist_le)

lemma mono (h : Wire a S x m r) (hm : m ≤ m') (hr : r ≤ r') : Wire a S x m' r' :=
  { h with rate_le := h.rate_le.trans hm, dist_le := h.dist_le.trans hr }

end Wire

namespace Template

def sheet (T : Template A) (p : Place) : p.Sheet T.Spec :=
  (p.qSheet _ (2*T.tx)).prod (p.qSheet _ (2*T.ty))

lemma wire (T : Template A) (a : Ambient) {m r}
    (h : a.Rated A) (hm : a.rate A ≤ m)
    (c : T.Cool a.toPlace r) :
    Wire a (T.sheet a.toPlace) (T.spec a) (2*m) (4*r) := by
  obtain ⟨hxy,hz⟩ := Place.rated_mul_iff.mp (h.perm T.perm.symm)
  obtain ⟨hx,hy⟩ := Place.rated_mul_iff.mp hxy
  have e := a.rate_perm T.perm
  rw [Place.rate_mul hxy hz,Place.rate_mul hx hy] at e
  have rx := a.rate_nonneg T.X
  have ry := a.rate_nonneg T.Y
  have rz := a.rate_nonneg T.Z
  have lx : a.rate T.X ≤ a.rate A := by linarith
  have ly : a.rate T.Y ≤ a.rate A := by linarith
  rw [two_mul, show 4*r=2*r+2*r by ring]
  refine (Wire.q a _ _ hx (lx.trans hm) ?_).prod (Wire.q a _ _ hy (ly.trans hm) ?_)
  · rw [abs_of_nonneg (mul_nonneg (by norm_num) c.tx_nonneg),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt lx) c.tx_nonneg).trans c.tx_le) (by norm_num)
  · rw [abs_of_nonneg (mul_nonneg (by norm_num) c.ty_nonneg),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt ly) c.ty_nonneg).trans c.ty_le) (by norm_num)

end Template

namespace Experiment

def sheet (E : Experiment) (p : Place) : p.Sheet E.Full :=
  (p.qSheet E.A 0).prod ((E.source.sheet p).prod (E.target.sheet p))

lemma wire {p : Place} {ι : Type*} {F : Frame ι}
    {E : Experiment} {C} (h : F.Bounds p E C) (d : Draw p) :
    Wire d.ambient (E.sheet p) (E.start d.ambient)
      (8*C*F.M) (8*C*F.R) := by
  have main := Wire.q d.ambient E.A 0 h.rated h.rate_le (r:=0) (by simp)
  rw [Ambient.q_zero] at main
  have mh := (p.rate_nonneg E.A).trans h.rate_le
  exact (main.prod ((E.source.wire d.ambient h.rated h.rate_le h.source).prod
    (E.target.wire d.ambient h.rated h.rate_le h.target))).mono (by linarith) (by linarith)

end Experiment
end BSD.Ad.Sample

/-!
## Lift experiments to panels

By `Experiment.charge_sq`, subtracting the spectator offset from the squared
panel charge recovers the squared experiment distance.
-/

namespace BSD.Ad.Sample

open Flat H _root_.Filter Filter Topology
open scoped Classical

open CAT H.Row

variable {p : Place} {ι : Type*}

namespace Experiment

variable (E : Experiment)

def pad : Mat E.Full E.Full Poly := E.G ⍟ 1

def fullGate (d : Draw p) : Gate d.ambient.env E.Full E.Full :=
  (d.gate E.G).kron (.refl E.Spec)

def panel (p : Place) : Panel p where
  A := E.Full
  sheet := E.sheet p
  seed d := (E.start d.ambient).val
  G
    | .sl => E.pad
    | .sr => E.pad ◆ E.shearS.mat Poly
    | .tl => 1
    | .tr => E.shearT.mat Poly
  u d
    | .sl => E.fullGate d
    | .sr => (Gate.perm E.shearS).trans (E.fullGate d)
    | .tl => .refl _
    | .tr => .perm E.shearT

variable {E} {F : Frame ι} {C : ℝ}

private lemma affordable (h : F.Bounds p E C) (k) :
    Affordable p F.K ((E.panel p).G k) (8*C*F.M) := by
  have hp : Affordable p F.K E.pad (C*F.M) := by
    unfold pad
    simpa only [add_zero] using h.affordable.kron (.one (A:=E.Spec))
  have m := hp.nonneg
  cases k
  · exact hp.mono (by linarith)
  · exact (hp.mm (.perm E.shearS)).mono (by linarith)
  · exact Affordable.one.mono (by linarith)
  · exact (Affordable.perm E.shearT).mono (by linarith)

lemma bounded [Nonempty (Draw p)] (hC : 0 < C) (h : F.Bounds p E C) :
    (E.panel p).Bounded F (8*C) := by
  have a := wire h (Classical.ofNonempty)
  refine ⟨a.rated,a.rate_le,a.slim,affordable h,?_⟩
  intro d i hd
  have w := wire h d
  have ww := h.works_at hd
  obtain ⟨hg,hv⟩ := d.gate_cost ww
  have r := mul_pos hC F.scale
  refine ⟨w.admit,w.ofProg_eq,w.normal,w.dist_le,?_,?_,?_⟩
  · intro k
    have padOK : Agrees p E.pad d.g d.z (E.fullGate d).change := by
      unfold Agrees pad
      rw [eval_kron, eval_one]
      filter_upwards [d.gate_agrees ww] with n hn
      exact congrArg (fun x => Matrix.kronecker x (1 : Matrix (E.Spec n) (E.Spec n) ℂ)) hn
    cases k
    · exact padOK
    · change Agrees p (E.pad ◆ E.shearS.mat Poly) d.g d.z
        ((Gate.perm E.shearS).trans (E.fullGate d)).change
      unfold Agrees
      rw [eval_mm,eval_mat]
      filter_upwards [padOK] with n hn
      exact congrArg (· * E.shearS.mat ℂ n) hn
    · exact .one
    · change Agrees p (E.shearT.mat Poly) d.g d.z (.perm E.shearT)
      unfold Agrees
      rw [eval_mat]
      exact Eventually.of_forall fun _ => rfl
  · intro k
    have hp := hg.kron (.one (A:=E.Spec))
    cases k
    · exact hp.mono (by linarith)
    · exact (hp.mm (.perm E.shearS)).mono (by linarith)
    · exact Place.Cost.one.mono (by linarith)
    · exact (Place.Cost.perm E.shearT).mono (by linarith)
  · intro k
    have hp := hv.kron (.one (A:=E.Spec))
    cases k
    · exact hp.mono (by linarith)
    · exact ((Place.Cost.perm E.shearS.symm).mm hp).mono (by linarith)
    · exact Place.Cost.one.mono (by linarith)
    · exact (Place.Cost.perm E.shearT.symm).mono (by linarith)

private lemma center {e : Env} {A : Slot} [Live A] (x y : Cloud e A) :
    (mid x y).core = mid x.core y.core := by
  unfold mid
  apply Core.ext
  rw [Core.val_mix,Cloud.val_core,H2.vol_mix in_half,Cloud.val_core,Cloud.val_core,
    H2.mix_shift_shift in_half]
  simp only [mul_neg,neg_add]

lemma charge_sq (h : F.Bounds p E C) (d : Draw p) :
    (E.panel p).charge d ^ 2 = E.measure d ^ 2 + E.offset p := by
  have a := E.midpointS d.ambient h.source
  have b := E.midpointT d.ambient h.target
  unfold Shears mid at a b
  let x := E.start d.ambient
  rw [Panel.charge,center,center]
  change dist (mid (x.act (E.fullGate d)) (x.act ((Gate.perm E.shearS).trans (E.fullGate d))))
    (mid (x.act (.refl _)) (E.shearT ◂ₛ x)) ^ 2 = _
  unfold mid
  rw [Core.act_refl,b,Core.act_trans,← (Core.isometry_act _).catMix]
  unfold Core.perm at a
  rw [a]
  exact E.dist_sq d.ambient (d.gate E.G)

end Experiment

namespace Scene

variable {S : Scene ι} {E : ℕ → Experiment}

lemma Bonds.panel [Nonempty (Draw p)] (h : S.Bonds p E) :
    S.InBudget (fun n => (E n).panel p) := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨8*C,by positivity,h.mono fun _ hn => Experiment.bounded hC hn⟩

lemma Bonds.transfer (h : S.Bonds p E)
    (d : ι → ℕ → Draw p) {c : ℝ}
    (hc : ∀ i, S.Goes (fun n => ((E n).panel p).charge (d i n)) c) :
    ∃ x, ∀ i, S.Goes (fun n => (E n).measure (d i n)) x := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, isEmptyElim⟩
  obtain ⟨C,_,h⟩ := h
  let off (n) := (E n).offset p / S.R n ^ 2
  unfold Goes at hc ⊢
  have lim i : Tendsto (fun n => ((E n).measure (d i n) / S.R n)^2 + off n) S.U
      (𝓝 (c^2)) := by
    refine ((hc i).pow 2).congr' ?_
    filter_upwards [h] with n hn
    rw [div_pow,div_pow,Experiment.charge_sq hn,add_div]
  have bound : ∀ᶠ n in S.U, off n ∈ Set.Icc 0 (c^2+1) := by
    filter_upwards [(lim Classical.ofNonempty).eventually
      (ge_mem_nhds (lt_add_one (c^2)))] with n hn
    exact ⟨div_nonneg ((E n).offset_nonneg p) (sq_nonneg _),
      le_trans (le_add_of_nonneg_left (sq_nonneg _)) hn⟩
  obtain ⟨b,_,hb⟩ := isCompact_Icc.ultrafilter_le_nhds (S.U.map off)
    (le_principal_iff.mpr bound)
  refine ⟨√(c^2-b),fun i => ?_⟩
  have ho : Tendsto off S.U (𝓝 b) := hb
  apply ((lim i).sub ho).sqrt.congr'
  filter_upwards with n
  rw [add_sub_cancel_right,Real.sqrt_sq
    (div_nonneg (by exact dist_nonneg) (S.frame n).scale.le)]

end Scene
end BSD.Ad.Sample

end OAI.NumberTheory.BirchSwinnertonDyer
