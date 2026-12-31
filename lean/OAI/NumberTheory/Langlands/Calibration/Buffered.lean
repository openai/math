module

public import OAI.NumberTheory.Langlands.Calibration.Region
public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.DeformationAPI.DeformAPI
public import OAI.NumberTheory.Langlands.Law.Calc
public import OAI.NumberTheory.Langlands.LawEnvelope
import OAI.NumberTheory.Langlands.Calibration.CleftLemmas
import OAI.NumberTheory.Langlands.Calibration.Floor
import OAI.NumberTheory.Langlands.Calibration.Overlap
import OAI.NumberTheory.Langlands.Calibration.Cone
import OAI.NumberTheory.Langlands.Calibration.Uniform
import OAI.NumberTheory.Langlands.Calibration.Together
import OAI.NumberTheory.Langlands.Price.D
import OAI.NumberTheory.Langlands.AFExact

/-!
# Buffered wedge

Serves also as proof of global
version, see `Wedge.lean`.

A local version of calibration by subtracting probes: a new global
price `Q` satisfies on a region an Euler identity as a difference.
We deduce that its floor is itself a probe on a smaller region.
The PP optimality is tested in an intermediate region. We can then
still price-cut (and use octahedra) to prove rank inequalities,
as we can analyze these ranks in models on a larger region.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Calibration

open _root_.CategoryTheory Price Law ActionA

variable {A : Ac.{0}} [Tensor A] {C : TriCat.{0}} {S : ActionA C.ac A}

/-- Buffer against one price cut. -/
public structure Cushion (P : Price C) (r s : Region S) : Prop where
  le : r ≤ s
  cut {a X Y Z} : P.IsCut a X Y Z → r Y → s X ∧ s Z

public structure Buffered (P Q : Price C) (p b q c : ℝ) (w : C → ℝ)
    (v : Region S) : Prop where
  after : p ≤ b
  narrow : b ≤ p+1
  supported : Supported P w p (b+1)
  small ⦃X⦄ : v X → P.Low b X → w X ≤ P.r p X
  lower : ∀ ⦃X⦄, P.High p X → Q.High q X
  upper : ∀ ⦃X⦄, Q.High (q+1) X → P.High b X
  pos : 0 < c
  charge (X : C) : v X → turnIm q (Q.Z X) = c * (turnIm p (P.Z X) - chi w X)

namespace Buffered

open LatticeModifications

variable {P Q : Price C} {p b q c : ℝ} {w : C → ℝ}
  {s t u : Region S} {X Y V W : C}

/-- We test PP optimality via the difference n = rank(Ff) - rank(Gf)
for arrows f into Y. First prove analogous difference inequalities
for objects V in selected triangles V → Y → W. -/
private def Test (P Q : Price C) (p q : ℝ) (w : C → ℝ) (Y : C) (n : ℝ) :=
  (Q.Low (q+1) Y → n ≤ 0) ∧
  (Q.High (q+1) Y → n ≤ w Y - P.r p Y)

private lemma Test.mono {n m} (h : Test P Q p q w Y n) (l : m ≤ n) : Test P Q p q w Y m :=
  ⟨fun a => l.trans (h.1 a), fun a => l.trans (h.2 a)⟩

section Core

private lemma dual (f : ∀ ⦃X⦄, P.High p X → Q.High q X) (l : Q.Low q X) :
    P.Low p X :=
  P.low_of_orth fun _ a => Q.orth (f a) l

variable (d : Buffered P Q p b q c w t)
include d

private lemma center (x : t X) (a : P.High b X) (h : P.Low (p+1) X) :
    turnIm q (Q.Z X) = c * (P.r p X - w X) := by
  have i : P.Ioc p (p+1) X := ⟨P.high_mono a d.after, h⟩
  have s : Supported P w p (p+2) := d.supported.wide le_rfl (by linarith [d.narrow])
  rw [P.r_of_icc ⟨P.high_ge i.1,h⟩, d.charge _ x, s.chi_pair i,
    d.supported.high ((P.high_susp (C.shift_one X)).mpr a), sub_zero]

private lemma wide (h : P.Low (p+1) W) : Q.Low (q+1+1) W := by
  obtain ⟨_,s⟩ := C.exists_loop W
  exact (Q.low_susp s).mpr (dual (@d.upper) (P.low_mono ((P.low_susp s).mp h) d.after))

private lemma high (h : P.High b V) : Q.High q V :=
  d.lower (P.high_mono h d.after)

private lemma plus (x : t V) (e : C.ext V Y W) (v : P.High b V) (k : P.Low (p+1) W)
    (y : Q.Low (q+1) Y) : w V - P.r p V ≤ 0 := by
  have h := Q.low_left e y (d.wide k) le_rfl
  have a := Q.turnIm_nonneg ⟨d.high v,h⟩
  obtain ⟨_,s⟩ := C.exists_loop V
  rw [d.center x v ((P.low_susp s).mpr (dual (@d.lower) ((Q.low_susp s).mp h)))] at a
  exact sub_nonpos.mpr (sub_nonneg.mp (nonneg_of_mul_nonneg_right a d.pos))

variable (r : Rhythm (fun X : t.cat => w X.obj))
include r

private lemma test {V Y W : t.cat} (e : t.cat.ext V Y W)
    (v : P.High b V.obj) (k : P.Low (p+1) W.obj) :
    Test P Q p q w Y.obj (w V.obj - P.r p V.obj) := by
  refine ⟨d.plus V.property (t.ext.mp e) v k, fun y => ?_⟩
  have h := Q.high_right (t.ext.mp e) y (d.high v) le_rfl
  have a := Q.turnIm_nonneg ⟨h,d.wide k⟩
  rw [turnIm_add_one, d.center W.property (d.upper h) k, neg_nonneg] at a
  have le := nonpos_of_mul_nonpos_right a d.pos
  have eq : w V.obj + w W.obj ≤ w Y.obj := by
    obtain ⟨f,g,e⟩ := e
    obtain ⟨_,u⟩ := t.cat.exists_loop W
    obtain ⟨l, tl⟩ := e.rot' u
    obtain ⟨_,s⟩ := t.cat.exists_susp V
    obtain ⟨m,tm⟩ := e.rot s
    have left := r.src l
    have right := r.tgt m
    rw [d.supported.low ((P.low_susp (t.susp.mp u)).mp k)] at left
    rw [d.supported.high ((P.high_susp (t.susp.mp s)).mpr v)] at right
    linarith [r.cohom e, r.cohom tl, r.cohom tm]
  linarith [P.r_triangle p (t.ext.mp e)]

omit d r in
private lemma cut (su : Cushion P s u) (ut : u ≤ t) (a : ℝ) {Y : t.cat} (y : s Y.obj) :
    ∃ X Z : t.cat, P.IsCut a X.obj Y.obj Z.obj ∧ u X.obj ∧ u Z.obj := by
  let k := P.cut a Y.obj
  obtain ⟨i,j⟩ := su.cut k y
  exact ⟨⟨_,ut _ i⟩, ⟨_,ut _ j⟩, k, i, j⟩

/-- Trim in the P-variable to remove the upper-phase requirement
on V. This uses one P-buffer step. -/
private lemma trim (ut : Cushion P u t) {V Y W : t.cat} (v : u V.obj)
    (e : t.cat.ext V Y W) (k : P.Low (p+1) W.obj) :
    Test P Q p q w Y.obj (w V.obj - P.r p V.obj) := by
  obtain ⟨X,Z,h,-,-⟩ := cut ut le_rfl b v
  have i : t.cat.ext X V Z := t.ext.mpr h.ext
  obtain ⟨_,a,b⟩ := i.assoc e
  have low := P.low_ext (t.ext.mp b) (P.low_mono h.low d.narrow) k
  exact (d.test r a h.high low).mono (by
    linarith [P.r_split p h, r.ext i, d.small Z.property h.low])

omit r in
-- Octahedron: R = fiber(f), with high piece H and low L.
-- Taking V = cone(H → R → source), f factors through V.
-- In G we get epi then mono, so compare ranks via V.
-- This cut uses the other P-buffer step.
private lemma reduce (su : Cushion P s u) (ut : Cushion P u t)
    {D E : Ac.{0}} [Abel D] [Measured D] [Abel E] [Measured E]
    {F : AF t.cat.ac E} {G : AF t.cat.ac D}
    (l : FitsModel F (fun X => w X.obj)) (m : FitsModel G (fun X => P.r p X.obj))
    {X Y : t.cat} (x : s X.obj) (y : s Y.obj) (f : X ⟶ Y) :
    Test P Q p q w Y.obj ((len E).rk (F.onTri f) - (len D).rk (G.onTri f)) := by
  obtain ⟨R,i,a⟩ := t.cat.fiber f
  obtain ⟨H,L,h,h1,-⟩ := cut su ut.le p (s.stable.left (t.ext.mp a.ext) x y)
  obtain ⟨j,_,e⟩ := t.ext.mpr h.ext
  obtain ⟨V,k,v⟩ := t.cat.cone (j ≫ i)
  have vu := u.stable.right (t.ext.mp v.ext) h1 (su.le _ x)
  obtain ⟨_,_,v',_,rfl⟩ := e.oct a v
  obtain ⟨_,z⟩ := t.cat.exists_susp L
  apply (d.trim l.rhythm ut vu (v'.ext.rot z) ((P.low_susp (t.susp.mp z)).mpr h.low)).mono

  obtain ⟨_,z⟩ := t.cat.exists_susp H
  obtain ⟨_,v''⟩ := v.rot z
  have epi := m.1.epic v'' ((len_faithful D) _
    ((m.2 _).trans (P.r_ge (P.high_ge ((P.high_susp (t.susp.mp z)).mpr h.high)))))
  have mono := m.1.monic' v' ((len_faithful D) _ ((m.2 _).trans (P.r_low h.low)))
  rw [F.onTri_comp, G.onTri_comp, (len D).rk_seq_monic _ mono, (len D).rk_epic epi]
  exact sub_le_sub (((len E).rk_seq_le_left ..).trans (((len E).rk_le_tgt _).trans_eq (l.2 V)))
    (m.2 V).ge

end Core

/- `testing`: descend our inequality to the smaller region s. -/

private def larger (h : s ≤ t) (X : s.cat) : t.cat := ⟨X.obj, h _ X.property⟩

private def up (h : s ≤ t) {X Y : s.cat} (f : X ⟶ Y) : larger h X ⟶ larger h Y := ⟨f.hom⟩

private lemma same (h : s ≤ t)
    (r : Rhythm (fun X : s.cat => w X.obj)) (a : Rhythm (fun X : t.cat => w X.obj))
    (fin : Bounded (fun X : s.cat => w X.obj))
    {X Y : s.cat} (f : X ⟶ Y) : r.rk f = a.rk (up h f) := by
  let v : Rhythm (fun X : s.cat => w X.obj) :=
    ⟨fun f => a.rk (up h f), fun _ => a.nn _, fun _ _ _ _ _ x => a.cohom x⟩
  obtain ⟨_,_,m⟩ := s.cat.cone f
  exact r.unique v fin (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) m m

variable [Abel A] [Measured A] [TensorMeasured A] [Calc] {D : Ac.{0}} [Abel D] [Measured D]

private lemma testing [EnvelopeAPI] (d : Buffered P Q p b q c w t)
    (su : Cushion P s u) (ut : Cushion P u t)
    (wt : t.Gains w) (ft : t.Gains (P.r p))
    {F G : AF s.cat.ac D}
    (l : FitsModel F (fun X => w X.obj)) (m : FitsModel G (fun X => P.r p X.obj))
    {X Y : s.cat} (f : X ⟶ Y) :
    Test P Q p q w Y.obj ((len D).rk (F.onTri f) - (len D).rk (G.onTri f)) := by
  obtain ⟨_, _, _, _, F', _, _, hf', lf'⟩ := wt.model
  obtain ⟨_, _, _, _, G', _, _, hg', lg'⟩ := ft.model
  have a : FitsModel F'.toAF (fun X => w X.obj) := ⟨hf', lf'⟩
  have i : FitsModel G'.toAF (fun X => P.r p X.obj) := ⟨hg', lg'⟩
  have h := su.le.trans ut.le
  change Test P Q p q w Y.obj (l.rhythm.rk f - m.rhythm.rk f)
  rw [same h l.rhythm a.rhythm (wt.mono h).bounded,
    same h m.rhythm i.rhythm (ft.mono h).bounded]
  exact d.reduce su ut a i (X := larger h X) (Y := larger h Y)
    X.property Y.property (up h f)

private lemma vanish [EnvelopeAPI] [AllLengths A] (d : Buffered P Q p b q c w t)
    (su : Cushion P s u) (ut : Cushion P u t) (wt : t.Gains w) (ft : t.Gains (P.r p))
    {T : ActionA D A}
    (unif : Uniform S) {F G : ModFun s.action T} {n : ModTrans F G}
    (opt : Optimal n) (ms : T.IsMeasured) (hf : F.toAF.Cohom) (hg : G.toAF.Cohom)
    (l : ∀ X, len D (F.toAF.sample X) = w X.obj)
    (m : ∀ X, len D (G.toAF.sample X) = P.r p X.obj)
    (Y : s.cat) :
    (Q.Low (q+1) Y.obj → (len D).sb (n.app (s.cat.pack Y)).ker = 0) ∧
    (Q.High (q+1) Y.obj → len D (n.app (s.cat.pack Y)).range.quot = 0) := by
  let Z := s.cat.pack Y
  let Z' (a : A) := s.cat.unpack (s.action Z a)
  constructor
  · intro h
    refine le_antisymm (opt.kernel_le hf hg ?_) ((len D).sb_nonneg _)
    intro a _ X f
    have le := d.testing su ut wt ft (F := F.toAF) (G := G.toAF) ⟨hf,l⟩ ⟨hg,m⟩ f.untri
    rw [zero_mul, add_zero]
    exact sub_nonpos.mp (le.1 (unif.low Q a h))
  · intro h
    suffices i : (len D).sb (n.app Z).ker ≤ w Y.obj - P.r p Y.obj by
      have b := (len D).ker_add_rk (n.app Z)
      have a := (len D).sb_add_quot (n.app Z).range
      rw [← Length.rk] at a
      rw [← l, ← m] at i
      change len D (n.app Z).range.quot = 0
      apply le_antisymm _ ((len D).nonneg _)
      change _ ≤ len D (F.toAF Z) - len D (G.toAF Z) at i
      linarith
    apply opt.kernel_le hf hg
    intro a _ X f
    have le := d.testing su ut wt ft (F := F.toAF) (G := G.toAF) ⟨hf,l⟩ ⟨hg,m⟩ f.untri
    have bound : (len D).rk (F.map f) - (len D).rk (G.map f) ≤ w (Z' a).obj - P.r p (Z' a).obj :=
      le.2 (unif.high Q a h)
    have eq : w (Z' a).obj - P.r p (Z' a).obj = (w Y.obj - P.r p Y.obj) * len A a := by
      rw [← l, ← m, ← l, ← m]
      change len D (F.toAF (s.action Z a)) - len D (G.toAF (s.action Z a)) =
        (len D (F.toAF Z) - len D (G.toAF Z)) * len A a
      rw [← (len D).iso (F.move Z a), ← (len D).iso (G.move Z a), ms.len_mul, ms.len_mul,
        sub_mul]
    rw [eq] at bound
    linarith

variable [AllLengths A] {r a : Region S}

/-- Euler recognition on a region: read on the middle piece. -/
private lemma recognize (ra : Cushion Q r a) (as' : Cushion Q a s)
    (z : 0 < c) (h : s.Gains w) (k : Supported Q w q (q+1))
    (e : ∀ X, s X → turnIm q (Q.Z X) = c * chi w X) : r.Gains (Q.r q) := by
  have m : r.Gains (c • w) := (h.mono (ra.le.trans as'.le)).smul z.le
  refine m.congr fun X x => ?_
  let f := Q.cut q X
  let g := Q.cut (q+1) (Q.upper q X)
  obtain ⟨A,L⟩ := ra.cut f x
  obtain ⟨H,M⟩ := as'.cut g A
  have Xs := as'.le _ (ra.le _ x)
  have As := as'.le _ A
  have Ls := as'.le _ L
  have low : w X = w (Q.upper q X) := by
    apply le_antisymm
    · simpa [k.low f.low] using h.triangle_mem f.ext As Ls
    obtain ⟨_,j⟩ := C.exists_loop (Q.lower q X)
    simpa [k.low (Q.low_shift j f.low (by linarith))]
      using h.triangle_mem (f.ext.rot' j) ((s.stable.susp j).mp Ls) Xs
  have high : w (Q.upper q X) = w (Q.piece q (q+1) X) := by
    change _ = w (Q.lower (q+1) (Q.upper q X))
    apply le_antisymm
    · simpa [k.high g.high] using h.triangle_mem g.ext H M
    obtain ⟨_,j⟩ := C.exists_susp (Q.upper (q+1) (Q.upper q X))
    simpa [k.high (Q.high_shift j g.high (by linarith))]
      using h.triangle_mem (g.ext.rot j) As ((s.stable.susp j).mpr H)
  rw [Pi.smul_apply, smul_eq_mul, low, high, ← k.chi (Q.piece_ioc ..)]
  exact (e _ M).symm

public theorem floor [EnvelopeAPI] [Lifting.DeformationAPI]
    (d : Buffered P Q p b q c w t) (join : JoinPrinciple A)
    (ra : Cushion Q r a) (as' : Cushion Q a s) (su : Cushion P s u) (ut : Cushion P u t)
    (reg : Regular S) (fl : Probe S (P.r p)) (wt : t.Gains w) : r.Gains (Q.r q) := by
  have st := su.le.trans ut.le
  have ws := wt.mono st
  have fs := fl.gains s
  obtain ⟨D, _, _, T, F, G, n, real, opt, hf, hg, l, m⟩ := together join ws fs
  obtain ⟨a⟩ := (s.regular reg).shift
  obtain ⟨v, probe, chi_v, cost⟩ := probe_cone join a real n hf hg l m ws.bounded fs.bounded
  have vn := d.vanish su ut wt (fl.gains t) reg.uniform opt real.measured hf hg l m
  refine recognize ra as' d.pos probe.extend ?_ ?_
  · constructor
    · intro X h
      by_cases x : s X
      swap; · exact s.extend_not _ x
      let Y : s.cat := ⟨X,x⟩
      have h' := dual (@d.lower) h
      have zero := (m Y).trans (P.r_low h')
      rw [show X = Y.obj from rfl, s.extend_obj, cost]
      refine add_eq_zero_iff_of_nonneg ((len D).sb_nonneg _) ((len D).nonneg _) |>.mpr
        ⟨(vn _).1 ((Q.low_susp (s.susp.mp (a.susp Y))).mpr h), ?_⟩
      exact le_antisymm (((len D).epic_le (n.app _).range.proj_epic).trans_eq zero)
        ((len D).nonneg _)
    · intro X h
      by_cases x : s X
      swap; · exact s.extend_not _ x
      let Y : s.cat := ⟨X,x⟩
      have h' := d.upper h
      have zero := (l _).trans (d.supported.high ((P.high_susp (s.susp.mp (a.susp Y))).mpr h'))
      change Q.High _ Y.obj at h
      rw [show X = Y.obj from rfl, s.extend_obj, cost, (vn Y).2 h, add_zero]
      exact le_antisymm (((len D).sb_le _).trans_eq zero) ((len D).sb_nonneg _)
  · intro X x
    let Y : s.cat := ⟨X,x⟩
    have ext : chi v Y = chi (s.extend v) X := by
      simpa only [Region.extend_obj] using probe.extend.chi_eq Y
    rw [d.charge _ (st _ x), ← ext, chi_v, Pi.sub_apply, ws.chi_eq, fs.chi_eq, fl.chi_floor]

end Buffered
end OAI.NumberTheory.Langlands.Calibration
