module

public import OAI.NumberTheory.BSD.C05.Grid.Calls.Sharp
public import OAI.NumberTheory.BSD.C05.Grid.Calls.Append
public import OAI.NumberTheory.BSD.C05.Grid.Calls.OnCurve
public import OAI.NumberTheory.BSD.C05.Grid.Rep.Sub
import OAI.NumberTheory.BSD.C05.Grid.Raise.Transport

/-!
# Matrix kernel resolutions

The PP calculations needed in the sharpness proof and asymptotic exactness
check.

Every interval has a resolution of length two by matrix kernels. We use
this for exactness on a PTest: we will be reduced to checking on the three
matrix kernels.

And it gives sharpness for any PP interval. Indeed:

* For a resolution and a spectator pencil, all the arrows and PP operations
  in the Koszul argument are available. The key point is that V is a matrix
  kernel.
* For sharpness we choose a cheap spectator (on L) and apply sharpness on V.

Here we assume the pencil exactness and monomial calculation, as well as
the spectator length formula; these will be supplied by the variation
results. We also explain the diagram bookkeeping: controlling defects via
resolutions, and computing actual kernel lengths via sweep.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05.Calls
open Term ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {M : MarkAlg} {C : Stage} [C.Tensor] {W : Ground M C}
variable {s t : Scope} {X Y E : Bundle W}

namespace MK
variable {K : X.Cut}

theorem ker {p : X.Map Y} (hp : Arrow s p) : MK s p.ker :=
  ⟨_,_,hp,fun _ _ => rfl⟩

theorem pp (h : MK s K) : PP s K := by
  obtain ⟨_,_,hp,e⟩ := h
  exact hp.ker.congr fun w hw => (e w hw).symm

theorem mono (h : MK s K) (hst : s ≤ t) : MK t K := by
  obtain ⟨_,_,hp,e⟩ := h
  exact ⟨_,_,hp.mono hst,fun w hw => e w (hw.mono hst)⟩

theorem pullWidth (h : MK s K) (d : DWidth (idx s)) : MK s (K.pull (shiftWidth d)) := by
  obtain ⟨_,_,hp,e⟩ := h
  exact ⟨_,_,hp.pullWidth d,fun w hw => e ((shiftWidth d).world w) hw⟩

theorem inf {L : X.Cut} (h : MK s K) (k : MK s L) : MK s (K ⊓ L) := by
  obtain ⟨_,_,hp,e⟩ := h
  obtain ⟨_,_,hq,f⟩ := k
  refine ⟨_,_,hp.prod hq,fun w hw => ?_⟩
  rw [Pi.inf_apply, e w hw, f w hw]
  ext x
  rw [Cut.mem_inf, Hom.mem_ker, Hom.mem_ker, Hom.mem_ker]
  exact ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

theorem prod {L : Y.Cut} (h : MK s K) (k : MK s L) : MK s (K.prod L) := by
  obtain ⟨_,_,hp,e⟩ := h
  obtain ⟨_,_,hq,f⟩ := k
  refine ⟨_,_,hp.prodMap hq,fun w hw => ?_⟩
  rw [Bundle.Cut.prod_apply, e w hw, f w hw]
  ext x
  rw [Cut.mem_prod, Hom.mem_ker, Hom.mem_ker, Hom.mem_ker]
  exact ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

end MK

variable {A B : E.Cut}

theorem resolution_exists (ha : PP s A) (hb : PP s B) :
    ∃ D : Resolution E, D.Good s B A := by
  obtain ⟨X,_,f,p,hf,hp,e⟩ := hb.exists_ker
  obtain ⟨Y,_,g,φ,hg,hφ,r⟩ := (hf.ker.inf (ha.comap hp)).exists_ker
  exact ⟨⟨X,Y,f.ker,g.ker,p,φ⟩, .ker hf, .ker hg, hp, hφ, e, r⟩

namespace Resolution

/-- Final resolving term. -/
def N (D : Resolution E) : D.Y.Cut :=
  D.L ⊓ D.φ.ker

variable {D : Resolution E}

theorem Good.n (h : D.Good s B A) : MK s D.N :=
  h.l.inf (.ker h.phi)

theorem Good.mono (h : D.Good s B A) (hst : s ≤ t) : D.Good t B A where
  k := h.k.mono hst
  l := h.l.mono hst
  p := h.p.mono hst
  phi := h.phi.mono hst
  eq w hw := h.eq w (hw.mono hst)
  rel w hw := h.rel w (hw.mono hst)

end Resolution

/-! Spectator pencil. -/

namespace Ray
variable (r : Ray s)

private theorem weight_a : r.a.weight = (1 : ℝ) • r.x.cost :=
  r.x.weight_single zero_le_one

private theorem weight_b : r.b.weight = (1 : ℝ) • r.x.cost := by
  rw [b, r.y.weight_single zero_le_one, r.alt.cost]

private theorem one_add :
    (1 : ℝ) • r.x.cost + (1 : ℝ) • r.x.cost = (2 : ℝ) • r.x.cost := by
  rw [← add_smul, one_add_one_eq_two]

theorem straight : r.Straight M := by
  intro σ h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lab, lab, h.walls, h.walls, DWallPos.carry_eq_lift,
      DWallPos.carry_eq_lift, ← FLbl.lift_ofWalls, ← FLbl.lift_ofWalls]
    exact (FLbl.Pencil.wall r.alt zero_lt_one zero_lt_one).lift _
  · rw [lab, FLbl.deg_ofWalls, h.walls, DWallPos.weight_carry, r.weight_a, h.width]
  · rw [lab, FLbl.deg_ofWalls, h.walls, DWallPos.weight_carry, r.weight_b, h.width]
  · rw [h.width, h.width, ← DWidth.carry_add, r.one_add]

theorem sq_mk {K : X.Cut} (h : MK s K) : MK s (r.sqCut K) :=
  (h.pullWidth _).prod (h.pullWidth _)

theorem sq_arrow {p : X.Map Y} (hp : Arrow s p) : Arrow s (r.sqMap p) :=
  (hp.pullWidth _).prodMap (hp.pullWidth _)

private theorem offset (t : ℝ) : (r.shift t).Offset (vx ⊥ (t • r.x.cost)) :=
  offset_shiftWidth _

theorem f_arrow (hx : X.Good s) : Arrow s (r.f X) :=
  (Arrow.slide_width hx offset_id (r.offset 1) (p := r.a)
    ((zero_add _).trans r.weight_a)).prod <|
      Arrow.slide_width hx offset_id (r.offset 1) (p := r.b)
        ((zero_add _).trans r.weight_b)

theorem g_arrow (hx : X.Good s) : Arrow s (r.g X) :=
  have k : (r.atOne X).Good s := hx.pullWidth _
  Arrow.sub
    ((Arrow.slide_width hx (r.offset 1) (r.offset 2) (p := r.b)
      (by rw [r.weight_b, r.one_add])).comp (.fst k k))
    ((Arrow.slide_width hx (r.offset 1) (r.offset 2) (p := r.a)
      (by rw [r.weight_a, r.one_add])).comp (.snd k k))

end Ray

namespace Resolution

variable {D : Resolution E} (r : Ray s)

theorem Good.works (h : D.Good s B A) : D.Works r :=
  have k := r.sq_mk h.k
  have l := h.l.pullWidth ((2 : ℝ) • r.x.cost)
  have eqn : Arrow s (D.eqn r) :=
    Arrow.sub ((r.g_arrow h.k.good).comp (.fst k.good l.good))
      ((h.phi.pullWidth _).comp (.snd k.good l.good))
  {
    straight := r.straight
    sq := r.sq_mk h.l
    v := (k.prod l).inf (.ker eqn)
    i := (r.f_arrow h.k.good).prod (.zero h.k.good l.good)
    j := (r.sq_arrow h.phi).prod (r.g_arrow h.l.good) }

variable {r}

theorem Works.J_pp (w : D.Works r) : PP s (D.J r) :=
  w.sq.pp.map w.j

theorem Good.Q_pp (h : D.Good s B A) (ha : PP s A) (hb : PP s B)
    {P : (D.Z r).Cut} (hp : PP t P) (hst : s ≤ t) : PP t (D.Q r B A P) :=
  have m := h.mono hst
  have w := h.works r
  ((((m.k.pp.inf ((hp.sup (w.J_pp.mono hst)).comap (w.i.mono hst))).map m.p).inf
    (hb.mono hst)).sup (ha.mono hst))

end Resolution

/-! ## Sharpness -/

open HeckeWeil.AR Filter

/-- Monomial calculation needed for matrix kernels. -/
def MonoReady (W : Ground M C) : Prop :=
  ∀ {s} (r : Ray s) {X Y : Bundle W} {p : X.Map Y}, Arrow s p →
    ∀ (m : ℕ) (w a : ℝ), 0 < w → a + m*w = 0 →
      ∃ P : X.Cut, PP s P ∧ P ≤ p.ker ∧ ∀ v : World, v.Valid s →
        len (P v) = (m+1 : ℝ)*len (p.ker ((r.shift a).world v)) -
          m*len (p.ker ((r.shift (a-w)).world v))

private theorem MonoReady.mkCut (poly : MonoReady W)
    (r : Ray s) {K : X.Cut} (hk : MK s K)
    (m : ℕ) (w a : ℝ) (hw : 0 < w) (ha : a + m*w = 0) :
    ∃ P : X.Cut, PP s P ∧ P ≤ K ∧ ∀ v : World, v.Valid s →
      len (P v) = (m+1 : ℝ)*len (K ((r.shift a).world v)) -
        m*len (K ((r.shift (a-w)).world v)) := by
  have hpp := hk.pp
  obtain ⟨_,p,hp,he⟩ := hk
  obtain ⟨P,hP,hle,l⟩ := poly r hp m w a hw ha
  refine ⟨P ⊓ K, hP.inf hpp, inf_le_right, fun v hv => ?_⟩
  have h : P v ≤ K v := by
    rw [he v hv]
    exact hle v
  rw [Pi.inf_apply, inf_eq_left.mpr h, he ((r.shift a).world v) hv,
    he ((r.shift (a-w)).world v) hv]
  exact l v hv

namespace Film.HasScenes

variable {F : Film M} (sc : F.HasScenes W) (c : Clean W) (poly : MonoReady W)
include sc c poly

theorem sharp_mk {K : X.Cut} (hk : MK s K) : F.Sharp K ⊥ := by
  obtain ⟨_,_,_,h⟩ := sc hk
  exact h.sharp c hk (.bot hk.good) fun r le => poly.mkCut r (hk.mono le)

theorem sharp (ha : PP s A) (hb : PP s B) (hab : A ≤ B) : F.Sharp B A := by
  obtain ⟨D,h⟩ := resolution_exists ha hb
  intro ε hε
  obtain ⟨_,_,_,scene⟩ := sc h.l
  obtain ⟨t,r,hst,fee⟩ := scene.fee_le _ (half_pos hε)
  have m := h.mono hst
  have w := m.works r
  obtain ⟨u,P,hp,_,pv,gap⟩ := sc.sharp_mk c poly w.v _ (half_pos hε)
  refine ⟨t ⊔ u, D.Q r B A P,
    m.Q_pp (ha.mono hst) (hb.mono hst) (hp.mono le_sup_right) le_sup_left,
    le_sup_right, sup_le inf_le_right hab, ?_⟩
  filter_upwards [fee, gap, F.valid t, F.valid u] with i hfee hgap ht hu
  exact (m.transfer w c _ ht ((F.sweep i).closed_pp hu hp) pv).trans
    ((add_le_add hgap hfee).trans_eq (add_halves ε))

end Film.HasScenes
end OAI.NumberTheory.BSD.C05.Calls
end

/-! ## Diagram control -/

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.C05.Calls
variable {C : Stage}

/-- A presentation length two; we will use this with test-exact objects. -/
def Presented {Q : Shape} (D K L N : Rep Q C) : Prop :=
  ∃ (T : Rep Q C)
    (a : N ⟶ᵣ L) (b : L ⟶ᵣ T) (c : T ⟶ᵣ K) (d : K ⟶ᵣ D),
    a.Short b ∧ c.Short d

namespace Presented
open Rep
variable {Q : Shape} {X Y E : Rep Q C}

private theorem exists_short
    (p : X ⟶ᵣ E) {T K : X.Cut} {U : E.Cut}
    (h : T = K ⊓ p.ker) (h' : U = p.map K) :
    ∃ (a : T.sub ⟶ᵣ K.sub) (b : K.sub ⟶ᵣ U.sub), a.Short b := by
  subst T U
  refine ⟨X.id.subMap _ _ (by rw [Hom.id_map]; exact inf_le_left), p.subMap _ _ le_rfl, ?_⟩
  intro i
  rw [Hom.subMap_app, Hom.subMap_app]
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    have e := congrArg Subtype.val h
    exact Subtype.ext e
  · ext ⟨x,hx⟩
    rw [Obj.Hom.mem_range, Obj.Hom.mem_ker]
    constructor
    · rintro ⟨⟨y,hy⟩,e⟩
      cases e
      exact Subtype.ext (Obj.Hom.mem_ker.mp hy.2)
    · intro h
      exact ⟨⟨x,hx,Obj.Hom.mem_ker.mpr (congrArg Subtype.val h)⟩,rfl⟩
  · rintro ⟨y,hy⟩
    change y ∈ (p.app i).map (K.app i) at hy
    rw [Obj.Hom.mem_map] at hy
    obtain ⟨x,hx,e⟩ := hy
    exact ⟨⟨x,hx⟩,Subtype.ext e⟩

theorem interval (p : X ⟶ᵣ E) (q : Y ⟶ᵣ X)
    {A B : E.Cut} {K : X.Cut} {L N : Y.Cut}
    (hB : B = p.map K)
    (hL : K ⊓ p.comap A = q.map L)
    (hN : N = L ⊓ q.ker) :
    Presented (A.interval B) K.sub L.sub N.sub := by
  obtain ⟨a,b,h⟩ := exists_short q hN hL
  obtain ⟨c,d,h'⟩ := exists_short (A.proj.comp p)
    (T := K ⊓ p.comap A) (K := K) (U := A.proj.map B)
    (by rw [Hom.ker, Hom.comp_comap, Hom.comap_bot, A.ker_proj])
    (by rw [Hom.comp_map,hB])
  exact ⟨_,a,b,c,d,h,h'⟩

end Presented

variable {M : MarkAlg} {ι : Bool → Type} [∀ b, Finite (ι b)]
variable {k : C.Scalars Kalg}

section
variable {ok : DFace ι → Prop}
variable {X K L N Y : Diagram M ι ok C}

private theorem euler_add
    (h : ∀ f W, (Y.cell f W).vol =
      (N.cell f W).vol + (L.cell f W).vol + (K.cell f W).vol)
    (τ : PTest M ι ok) :
    (τ.row Y).euler = (τ.row N).euler + (τ.row L).euler + (τ.row K).euler := by
  cases τ with
  | pencil => simp only [TestRow.euler, PTest.row, Obj.vol_prod, h]; abel
  | cut => simp only [TestRow.euler, PTest.row, h]; abel

private theorem Presented.control (p : Presented X K L N)
    (hk : K.Reg k) (hl : L.Reg k) (hn : N.Reg k) (hx : X.Rels k)
    (h : ∀ f W, (Y.cell f W).vol =
      (N.cell f W).vol + (L.cell f W).vol + (K.cell f W).vol) :
    Control k X Y := by
  refine ⟨hx, fun τ => ?_⟩
  rw [euler_add h, ← (hn.lex τ).defect_eq_euler,
    ← (hl.lex τ).defect_eq_euler, ← (hk.lex τ).defect_eq_euler]
  refine (τ.valid hx).ldefect_le_defect.trans ?_
  obtain ⟨T,a,b,c,d,h₁,h₂⟩ := p
  have ab := τ.vertical_short h₁
  have cd := τ.vertical_short h₂
  have t := (τ.vertical c).valid_of_injective cd.z.1 (hk.lex τ).valid
  exact (cd.defect_le t (hk.lex τ).valid).trans
    (add_le_add (ab.defect_le (hn.lex τ).valid (hl.lex τ).valid) le_rfl)

end

open Term

variable [C.Tensor] {W : Ground M C}

/-- Regularity input on bundles. -/
def Regular (W : Ground M C) (k : C.Scalars Kalg) : Prop :=
  ∀ {s} {X : Bundle W} (hx : X.Good s) (σ : Site), (hx.diag σ).Reg k

theorem Regular.clean (hr : Regular W k) : Clean W :=
  fun S _ _ h hx =>
    (hr hx S.site).lex (.pencil ⟨S.face,h⟩ S.a S.b S.pencil
      S.U S.V S.V S.T S.a₀ S.b₀ S.b₁ S.a₁)

variable {κ : Bool → Type} [∀ b, Fintype (κ b)] {P : Plot κ}
variable {X E : Bundle W}
variable (s : P.Lot) (Z : DCols κ ι)

theorem Regular.diag (hr : Regular W k) (hx : X.Good s.scope) :
    (s.diag Z hx).Reg k :=
  s.diag_reg Z hx (hr hx _)

theorem Regular.mk_reg (hr : Regular W k)
    {K : X.Cut} (hk : MK s.scope K) :
    (s.cut Z hk.pp).sub.Reg k := by
  obtain ⟨Y,p,hp,he⟩ := hk
  have e : s.cut Z (MK.pp (K := K) ⟨_,_,hp,he⟩) = (s.arr Z hp).ker :=
    Rep.Cut.ext_app fun i => he _ (s.ap_valid Z i)
  rw [e]
  exact (hr.diag s Z hp.src).ker (hr.diag s Z hp.tgt) (s.arr Z hp)

open HeckeWeil.AR in
theorem vol_sub {U : X.Cut} (hu : PP s.scope U) (f) (T) :
    ((s.cut Z hu).sub.cell f T).vol = len (U (s.ap Z ⟨f,T⟩)) :=
  Obj.Cut.vol_sub _

namespace Resolution
variable {A B : E.Cut}

/-- A single PP term watching all possible defects. -/
def watch (D : Resolution E) : ((D.Y.prod D.Y).prod D.X).Cut :=
  (D.N.prod D.L).prod D.K

variable {D : Resolution E}

theorem Good.watch_pp {t} (h : D.Good t B A) : PP t D.watch :=
  ((h.n.prod h.l).prod h.k).pp

theorem Good.presented (h : D.Good s.scope B A)
    (ha : PP s.scope A) (hb : PP s.scope B) :
    Presented ((s.cut Z ha).interval (s.cut Z hb))
      (s.cut Z h.k.pp).sub (s.cut Z h.l.pp).sub (s.cut Z h.n.pp).sub :=
  Presented.interval (s.arr Z h.p) (s.arr Z h.phi)
    (Rep.Cut.ext_app fun i => h.eq _ (s.ap_valid Z i))
    (Rep.Cut.ext_app fun i => h.rel _ (s.ap_valid Z i))
    (Rep.Cut.ext_app fun _ => rfl)

open HeckeWeil.AR in
theorem watch_len (D : Resolution E) (v : World) :
    len (D.watch v) = len (D.N v) + len (D.L v) + len (D.K v) := by
  refine (Obj.Cut.len_prod ..).trans (congrArg₂ (· + ·) (Obj.Cut.len_prod ..) rfl)

theorem Good.control (h : D.Good s.scope B A)
    (ha : PP s.scope A) (hb : PP s.scope B) (hr : Regular W k) :
    Control k ((s.cut Z ha).interval (s.cut Z hb)) (s.cut Z h.watch_pp).sub :=
  (h.presented s Z ha hb).control
    (hr.mk_reg s Z h.k) (hr.mk_reg s Z h.l) (hr.mk_reg s Z h.n)
    ((hr.diag s Z ha.good).rels.interval _ _)
    (fun _ _ => by simp only [vol_sub, watch_len])

end Resolution

open HeckeWeil.AR

theorem vol_interval {A B : X.Cut} (ha : PP s.scope A) (hb : PP s.scope B)
    (hab : A ≤ B) (f) (T) :
    (((s.cut Z ha).interval (s.cut Z hb)).cell f T).vol =
      len (B (s.ap Z ⟨f,T⟩)) - len (A (s.ap Z ⟨f,T⟩)) := by
  refine (Obj.Cut.vol_interval (A (s.ap Z ⟨f,T⟩)) (B (s.ap Z ⟨f,T⟩))).trans ?_
  rw [gap, inf_eq_right.mpr (hab _)]

/-! ## Sweeping on appended axes -/

abbrev Base (ι : Bool → Type) := {_f : DFace ι // True}

variable (f : Base ι) (U : DWidth ι) (p : Brush M ι)

@[implicit_reducible] def brushSweep : Sweep M where
  site := s.site ι
  face := f.val.carry .inr
  U := s.B.append Z U
  V := s.B.append Z (U + p.P)
  T := s.B.append Z (U + p.Q)
  a := p.a.pad .inr
  b := p.b.pad .inr
  pencil := p.pencil.pad _
  a₀ := by rw [FLbl.deg_pad, p.deg_a, Border.append_add]
  b₀ := by rw [FLbl.deg_pad, p.deg_b, Border.append_add]
  a₁ := by rw [FLbl.deg_pad, p.deg_a, ← Border.append_add, add_assoc, p.add]
  b₁ := by rw [FLbl.deg_pad, p.deg_b, ← Border.append_add, add_assoc, p.add]

theorem brushSweep_valid : (brushSweep s Z f U p).Valid s.scope :=
  s.site_ok f.val

omit [C.Tensor] in
private theorem chase {B I T : TestRow C} {Q : C.Obj}
    (cls : B.Vert I) (inc : B.Vert T)
    (j : I.Z ⟶ₒ Q) (pr : T.Z ⟶ₒ Q)
    (e : j ∘ₒ cls.z = pr ∘ₒ inc.z) :
    j ∘ₒ I.g ∘ₒ cls.y = pr ∘ₒ T.g ∘ₒ inc.y := by
  rw [← cls.right, ← Obj.Hom.assoc, e, Obj.Hom.assoc, inc.right]

theorem brushSweep_h0 {A B : X.Cut} (ha : PP s.scope A) (hb : PP s.scope B) :
    len ((p.test f U).row ((s.cut Z ha).interval (s.cut Z hb))).g.ker =
      (brushSweep s Z f U p).h0 B A := by
  let T := s.diag Z ha.good
  let A' : T.Cut := s.cut Z ha
  let B' : T.Cut := s.cut Z hb
  let S := brushSweep s Z f U p
  let τ := p.test f U
  refine (Window.h0_eq_len_ker (X := S.win X) (A := S.pair A) (B := S.pair B)
    (τ.row (A'.interval B')).g ?_).symm
  exact chase (τ.vertical (A'.cls B')) (τ.vertical B'.incl)
    ((A (S.w₂)).proj.map (B S.w₂)).incl (A (S.w₂)).proj rfl

end OAI.NumberTheory.BSD.C05.Calls
