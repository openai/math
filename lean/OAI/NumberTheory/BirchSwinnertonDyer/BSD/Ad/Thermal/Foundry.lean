module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal.Triangle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Travel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Long.Lines

/-!
# Four ports in a scored triangle

Both cold ports placed at triangle tip; hot ports on base.
The sweep bound controls non-Arch price when the matrix (before any
new-hub operation) is homogeneous creation on hot blocks. Here
we slice on hot input degree; later sum slices under Arch prices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
open H Flat Real
open scoped _root_.Matrix

structure Frame where
  X : Type
  O : Type
  I : Type
  [hot : Fintype X]
  [output : Fintype O]
  [input : Fintype I]
  [cells : Nonempty X]
  [rows : Nonempty O]
  [columns : Nonempty I]

attribute [instance] Frame.hot Frame.output Frame.input Frame.cells Frame.rows Frame.columns

namespace Frame
variable (f : Frame)
abbrev cols := f.X × f.I
abbrev outs := f.X × f.O
abbrev mat (K : Type) := Matrix f.outs f.cols K
abbrev labels := f.outs × f.cols

@[instance_reducible] def box {E : Type} (a b c d : E) : Box E :=
  ((Box.leg a f.X).prod (Box.leg b f.O)).prod ((Box.leg c f.X).prod (Box.leg d f.I))

variable {f}

structure Spark (f : Frame) where
  F : Fock
  full : F.Full
  pos : 0 < F.n
  matchHot : F.X ≃ f.X

namespace Spark
variable (s : Spark f)

abbrev block (M : f.mat ℚ) (o : f.O) (i : f.I) : s.F.M :=
  Matrix.of fun x y => M (s.matchHot x,o) (s.matchHot y,i)

def Emits (M : f.mat ℚ) (j : ℕ) : Prop :=
  ∀ o i, s.F.Gr j (s.block M o i)

def strip (k : ℕ) (M : f.mat ℚ) : f.mat ℚ :=
  Matrix.of fun x y =>
    if s.F.deg (s.matchHot.symm y.1) = k then M x y else 0

private theorem slice (h y p : ℝ) {j M} (e : s.Emits M j) (k) :
    ∃ u : f.labels → s.F.M, ∃ d,
      Sweep s.F (f.box (port h y) (cold h p) (port 0 y) (cold h p))
        (triangle h y p) u d (-(p*j)) ∧
      Function.uncurry (s.strip k M) = fun z => s.F.τ (u z) := by
  let a := port h y
  let b := port 0 y
  let c := cold h p
  let B := f.box a c b c
  choose R gR hR using s.full.row
  choose L gL hL using s.full.col
  let v (x) := if s.F.deg x = k+j then R x else 0
  let w (x) := if s.F.deg x = k then L x else 0
  have va : Sweep s.F B (triangle h y p) (fun z => v (s.matchHot.symm z.1.1))
      (s.F.n-(k+j)) ((s.F.n-(k+j) : ℕ) * a.2) := by
    apply Sweep.port (by simp [triangle,base,a])
    · intro x y t; dsimp; rw [t.1.1 rfl]
    · intro z; unfold v; split
      · rename_i d; rw [← d]; exact gR _
      · exact .zero _
  have wb : Sweep s.F B (triangle h y p) (fun z => w (s.matchHot.symm z.2.1))
      k (k * b.2) := by
    apply Sweep.port (by simp [triangle,base,b])
    · intro x y t; dsimp; rw [t.2.1 rfl]
    · intro z; unfold w; split
      · rename_i d; rw [← d]; exact gL _
      · exact .zero _
  have ec : Sweep s.F B (triangle h y p) (fun z => s.block M z.1.2 z.2.2) j (j * c.2) := by
    apply Sweep.port (by simp [triangle,c])
    · intro x y t; dsimp; rw [t.1.2 rfl,t.2.2 rfl]
    · exact fun _ => e _ _
  have wt : -(p*j) = ((s.F.n-(k+j) : ℕ) * a.2 + j*c.2) + k*b.2 := by
    simp [a,b,c,port,cold,mul_comm]
  rw [wt]
  refine ⟨_,_,(va.mul ec).mul wb,?_⟩
  funext ⟨⟨x,o⟩,y,i⟩
  obtain ⟨x,rfl⟩ := s.matchHot.surjective x
  obtain ⟨y,rfl⟩ := s.matchHot.surjective y
  simp [strip,v,w,Fock.τ_apply]
  split
  · rename_i d
    split
    · simp [Matrix.mul_apply,hL,hR,block]
    · simp; by_contra ne; exact ‹_ ≠ k+j› (((e o i).raises ne).trans (by rw [d]))
  · simp

end Spark
end Frame

/-- Geometry and two prices. Parameter t for coefficient
discount: evaluate the gadget at exp(−2t) while bounds
on damped coefficients use exp(−t). -/
structure Foundry where
  lam : ℝ
  P : Price Base lam
  H : TF Base ℚ
  ht : H.Triv
  hr : H.Realizes
  inherits : P.Inherits H (algebraMap ℚ ℂ)
  h : ℝ
  y : ℝ
  ypos : 0 < y
  long : 4*y ≤ h
  t : ℝ
  mild : 0 ≤ t
  q : Base

def logsize (X : Type) := log (Nat.card X)

theorem logsize_prod (X Y : Type) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
    logsize (X × Y) = logsize X + logsize Y := by
  unfold logsize
  rw [Nat.card_prod,Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

namespace Foundry
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal.Frame

def sheet (z : ℂ) := coord z.re z.im

variable (W : Foundry) {f : Frame} (s : Spark f)

@[instance_reducible] def arena : Arena where
  H := W.H.pull sheet
  trivial := W.ht
  realizes x y := by
    rw [TF.pull_dist,W.hr,← sq_eq_sq₀ dist_nonneg dist_nonneg,sheet,sheet,Long.coord_sq]
    rw [dist_eq_norm, Complex.sq_norm,Complex.normSq_apply]
    simp [sq]
  F := s.F
  positive := s.pos
  full := s.full

def p := W.lam * W.t / 2

def a := coord W.h W.y
def b := coord 0 W.y
def c := coord (W.h/2) 0
def tipCost := W.h*log 2 + 128*W.y^2/W.h * exp (-W.p/(2*W.y))

private theorem triangle_cost {M j} (e : s.Emits M j) (k) :
    W.H ((f.box W.a W.c W.b W.c).tensor (Function.uncurry (s.strip k M))) ≤
      ↑(s.F.n * W.tipCost + W.p*j : ℝ) := by
  obtain ⟨u,d,v,e⟩ := s.slice W.h W.y W.p e k
  have h : (W.arena s).Bound (triangle W.h W.y W.p) W.tipCost := by
    have hp : 0 ≤ W.p := div_nonneg (mul_nonneg W.P.pos.le W.mild) (by norm_num)
    intro _ x r hr
    exact ((W.arena s).bound_phi _ x hr).trans
      ((W.arena s).triangle W.ypos (abs_of_pos W.ypos).le W.long hp)
  have ht := h.le (h:=0) v zero_lt_one
  rw [Arena.price, TF.scale_apply, inv_one, wbScale_one, TF.pull_apply,
    show (W.arena s).H = W.H.pull sheet from rfl,TF.pull_apply,
    Ten.push_push, sub_neg_eq_add] at ht
  rw [e]
  suffices ∀ (x : f.labels → ℚ),
      ((f.box (port W.h W.y) (cold W.h W.p) (port 0 W.y) (cold W.h W.p)).tensor x).push
        (fun p => sheet (Arena.dil 1 p)) =
      (f.box W.a W.c W.b W.c).tensor x by rwa [← this]
  intro x
  change Ten.of (((Format.leg _ _).prod (Format.leg _ _)).prod
    ((Format.leg _ _).prod (Format.leg _ _)) |>.map _) x = _
  simp only [Arena.dil, one_smul, Format.map_prod, Format.map_leg]
  rfl

@[instance_reducible] def stock (f : Frame) :=
  (Box.leg W.b f.X).prod (Box.leg (0 : Base) f.I)

@[instance_reducible] def hub (f : Frame) :=
  (Box.leg W.q f.outs).prod (W.stock f)

theorem shared_leg {E : Type} (p : E) (X Y : Type) [Finite X] [Finite Y] :
    (Format.leg p X).prod (Format.leg p Y) = Format.leg p (X × Y) := by
  ext q x y
  exact ⟨fun e h => Prod.ext (e.1 h) (e.2 h),
    fun e => ⟨fun h => congrArg _ (e h), fun h => congrArg _ (e h)⟩⟩

def charge (s : Spark f) :=
  s.F.n * W.tipCost + (dist W.a W.q * logsize f.X + dist W.c W.q * logsize f.O +
    dist W.c 0 * logsize f.I)

variable {s}

private theorem hub_cost {M j} (e : s.Emits M j) (k) :
    W.H ((W.hub f).tensor (Function.uncurry (s.strip k M))) ≤
      ↑(W.charge s + W.p*j : ℝ) := by
  have u := ((Travel.leg W.a W.q f.X).prod (Travel.leg W.c W.q f.O)).prod
    ((Travel.leg W.c 0 f.I).prodLeft (Format.leg W.b f.X))
  rw [shared_leg] at u
  refine (W.hr.travel u _).trans ((add_le_add (W.triangle_cost s e k) le_rfl).trans ?_)
  rw [← WithBot.coe_add, WithBot.coe_le_coe]
  unfold charge logsize
  exact (by ring : _ = _).le

private theorem post {X : Type} [Fintype X] (D : Matrix X X ℚ)
    (b : Box Base) (M : Matrix X b.I ℚ) :
    (((Box.leg W.q X).prod b).tensor (Function.uncurry (D*M))) ≤
      ((Box.leg W.q X).prod b).tensor (Function.uncurry M) := by
  classical
  let := Fintype.ofFinite b.I
  let k : Ker (Box.leg W.q X) (Box.leg W.q X) ℚ :=
    ⟨fun x y => D y x, Format.Local.sep (p:=W.q) (by
      intro x y e; dsimp; rw [e.1 rfl,e.2 rfl])⟩
  refine ⟨k.prod (Ker.id b ℚ),?_⟩
  funext ⟨x,i⟩
  change ∑ᶠ z : X × b.I, M z.1 z.2 * (D x z.1 * (if z.2=i then 1 else 0)) = (D*M) x i
  simp [finsum_eq_sum_of_fintype,Fintype.sum_prod_type,Matrix.mul_apply,mul_comm]

theorem damp_cost {M j} (e : s.Emits M j) (D : Matrix f.outs f.outs ℚ) (k) :
    W.H ((W.hub f).tensor (Function.uncurry (D * s.strip k M))) ≤
      ↑(W.charge s + W.p*j : ℝ) :=
  (W.ht.monotone (W.post D (W.stock f) _)).trans (W.hub_cost e k)

end Foundry

abbrev cplx := algebraMap ℚ ℂ

def fro {X Y : Type} [Finite X] [Finite Y] (M : Matrix X Y ℚ) :=
  l2 (Function.uncurry (M.map cplx))

def shade {X Y : Type} (M : Matrix X Y ℚ) (t : ℝ) (i : ℕ) : Matrix X Y ℂ :=
  (exp (-(2*t)*i) : ℂ) • M.map cplx

namespace Frame.Spark
variable {f : Frame} (s : f.Spark)

theorem strip_all (M : f.mat ℚ) :
    ∑ k : Fin (s.F.n + 1), s.strip k M = M := by
  rw [Fin.sum_univ_eq_sum_range (fun k => s.strip k M)]
  ext x y
  simp [Matrix.sum_apply,strip,Nat.lt_succ_of_le (s.F.deg_le _)]

theorem strip_fro (M : f.mat ℚ) (D : Matrix f.outs f.outs ℚ) (k) :
    fro (D * s.strip k M) ≤ fro (D * M) := by
  apply l2_mono
  rintro ⟨x,y⟩
  by_cases e : s.F.deg (s.matchHot.symm y.1) = k <;>
    simp [Matrix.mul_apply,strip,e]

end Frame.Spark

namespace Foundry
variable (W : Foundry) {f : Frame} {s : f.Spark}

theorem strip_cost {M i} (e : s.Emits M (2*i)) {D : Matrix f.outs f.outs ℚ}
    {ω} (u : fro (D*M) ≤ exp (ω + W.t*i)) (k) :
    W.P ((W.hub f).tensor (Function.uncurry (shade (D*s.strip k M) W.t i))) ≤
      ↑(W.charge s + W.lam*ω : ℝ) := by
  let x := (W.hub f).tensor (Function.uncurry (D*s.strip k M))
  change W.P ((exp _ : ℂ) • (x.mapCoeff cplx)) ≤ _
  rw [W.P.apply_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  have hx : (x.mapCoeff cplx).frob ≤ _ := (s.strip_fro M D k).trans u
  refine (add_le_add le_rfl ((W.inherits.le x).trans
    (add_le_add (W.damp_cost e D k) (fee_mono W.P.pos.le hx)))).trans ?_
  rw [fee_of_pos _ (exp_pos _), fee_of_pos _ (exp_pos _), log_exp, log_exp,
    ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe]
  unfold p
  push_cast
  exact (by ring : _ = _).le

end Foundry
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
