module
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Split
import OAI.NumberTheory.BSD.RADCOM.C11.Build.VerticalLimit
import OAI.NumberTheory.BSD.RADCOM.C11.Build.Recovery
import OAI.NumberTheory.BSD.RADCOM.C11.World.Symmetry
import OAI.NumberTheory.BSD.RADCOM.C11.World.Coherent
import OAI.NumberTheory.BSD.RADCOM.C11.World.PSDTest
import OAI.NumberTheory.BSD.RADCOM.C11.Power.Distributor
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.UPLinkTen
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Intervals
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Boundary
import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.ChartTheory

namespace OAI.NumberTheory.BSD.RADCOM.C11.Build
open Diag Filter Topology Sheet OAI.NumberTheory.HeckeWeil.AR Energy

variable [UPTheory]
  {u : Ultrafilter ℕ}
  {G : QGroup} {W T D D' : Coh} [W.Here] [T.Here] [D.Here] [D'.Here]
  [D.Linear KB] [D'.Linear KB] [D'.G.Linear ℂ]
  {M : Joint u D D'}
  {F : W.Strong T} {ι : Type 1} {U : Ultrafilter ι} {N : Joint U T D'}
  {β : Beta} {l : M.g.UPLink}
  {X : ℕ → D.G.Ob}

structure Seal (l : M.g.UPLink) (w : ∀ i, Plane β (X i)) (e : ℕ → β.Euler (Fin 2))
    (E : β.Euler (Fin 2)) (v : Plane β l.tgt) (r : Realize G F N PProbe) : Prop where
  net : Plane.Net u w e E
  vertical : Plane.Vertical l w v
  valid : r.Valid l.tgt
  agrees : r.Agrees v.words PProbe.translate

namespace Seal

variable {w : ∀ i, Plane β (X i)} {e : ℕ → β.Euler (Fin 2)} {E : β.Euler (Fin 2)}
  {v : Plane β l.tgt} {r : Realize G F N PProbe} (h : Seal l w e E v r)
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

/-! ## Per-column recovery pairs and call convergence, on ambient cuts -/

section
variable {a : ∀ i, ((X i).word I).Col} {A : (l.tgt.word I).Col} {m : M.g.UPLink}
  (c : (l.word I).Col m a A)

abbrev Rec (_h : Seal l w e E v r) (_c : (l.word I).Col m a A)
    (q : I → UQuat) (xs : ℕ → D.G.Cut) (x : D'.G.Cut) :=
  Deg.VRecover u m.Cut (fun i => ((w i).phase q).D (a i)) ((v.phase q).D A) xs x

theorem pair (q : I → UQuat) {x y}
    (hx : (v.chart I).Reg A x) (hy : (v.chart I).Reg A y) (le : x ≤ y) :
    ∃ xs ys, xs ≤ ys ∧ h.Rec c q xs x ∧ h.Rec c q ys y := by
  let x' : A.total.Lat := ⟨x, (h.vertical.law (I := I) 0).le hx⟩
  let y' : A.total.Lat := ⟨y, (h.vertical.law (I := I) 0).le hy⟩
  obtain ⟨xs,ys,hxy,hxs,hys⟩ := (h.vertical.eiLimit h.net c
    (tendsto_const_nhds (x := q))).recover_pair (x := x') (y := y') hx hy le
  exact ⟨_, _, fun i => hxy i, c.ends.vrecover_iff.mp hxs, c.ends.vrecover_iff.mp hys⟩

omit [UPTheory] in
theorem call_dtype {G : Sheet} [G.Tensor] [G.Length] [G.Complete] {Z : G.Ob}
    (v : Plane β Z) (p : I → PProbe) (A : (Z.word I).Col) (x y : A.total.Lat) :
    ((((v.phase (PProbe.qs p)).lat A).test (β.sq (PProbe.xs p))).interval x y).H =
      (((v.words.chart p).D A).interval x.val y.val).H := by
  change (((v.test _ _).lat A).interval x y).H = _
  rw [Plane.test_sq]
  -- Same proof as Sec.Degree.IntervalCall (avoiding extra deps).
  funext t
  unfold Deg.H
  refine congrArg sSup (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨⟨z.val.val,z.property⟩,hz,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨⟨⟨z.val, z.property.2.trans y.property⟩, z.property⟩,hz,rfl⟩

theorem call [FreeUl u] (p : I → PProbe)
    {xs ys x y} (hx : h.Rec c (PProbe.qs p) xs x) (hy : h.Rec c (PProbe.qs p) ys y)
    (le : ∀ᶠ i in u, xs i ≤ ys i) (t : ℝ) :
    Tendsto (fun i => ((((w i).words.chart p).D (a i)).interval (xs i) (ys i)).H t) u
      (𝓝 ((((v.words.chart p).D A).interval x y).H t)) := by
  have lift (x : A.total.Lat) {xs} (hx : h.Rec c (PProbe.qs p) xs x.val) :
      ∃ zs : ∀ i, (a i).total.Lat, (∀ᶠ i in u, xs i = (zs i).val) ∧
        Deg.VRecover u c.ends.rankCone.Rep
          (fun i => ((w i).phase (PProbe.qs p)).lat (a i)) ((v.phase (PProbe.qs p)).lat A) zs x := by
    obtain ⟨zs,e,hz⟩ := c.ends.lift_rep hx.rep
    exact ⟨zs,e,hz,hx.reg,(hx.ev.and e).mono fun i hi =>
      show (((w i).phase (PProbe.qs p)).D (a i)).Reg _ from hi.2 ▸ hi.1,
      hx.lim.congr' (e.mono fun i hi =>
        congrArg (((w i).phase (PProbe.qs p)).D (a i)).deg hi)⟩
  obtain ⟨zs,ex,hz⟩ := lift ⟨_,c.ends.le_full hx.rep⟩ hx
  obtain ⟨ts,ey,ht⟩ := lift ⟨_,c.ends.le_full hy.rep⟩ hy
  have hle : ∀ᶠ i in u, zs i ≤ ts i := by
    filter_upwards [le,ex,ey] with i hi ex ey
    rwa [ex,ey] at hi
  have lim := (h.vertical.eiLimit h.net c tendsto_const_nhds).tendsto_H_interval
    tendsto_const_nhds (.of_forall fun _ => β.sq_nonneg (PProbe.xs p))
    hz ht hle (tendsto_const_nhds (x := t))
  rw [call_dtype] at lim
  refine lim.congr' ?_
  filter_upwards [ex,ey] with i ex ey
  rw [ex,ey,call_dtype]

omit [D'.Here] in
theorem scalar {h : Seal l w e E v r} {c : (l.word I).Col m a A}
    (p : I → PProbe) {xs x} (hx : h.Rec c (PProbe.qs p) xs x) :
    Tendsto (fun i => ((w i).words.chart p).deg (a i) (xs i)) u
      (𝓝 ((v.words.chart p).deg A x)) :=
  Form.tendsto_iff_quad.mp hx.lim (PProbe.xs p)

omit [D'.Here] in
/-- Recovery criterion. Scalar degrees must converge and give the right
answer *provided* the cut is regular; regularity itself will follow
from existence of those scalar limits. -/
theorem rec_of_scalar (q : I → UQuat) {xs x}
    (rep : m.Cut xs x) (ev : ∀ᶠ i in u, ((w i).chart I).Reg (a i) (xs i))
    (lim : ∀ z, ∃ d,
      Tendsto (fun i => ((w i).words.chart (PProbe.arr q z)).deg (a i) (xs i)) u (𝓝 d) ∧
      ((v.chart I).Reg A x → (v.words.chart (PProbe.arr q z)).deg A x = d)) :
    h.Rec c q xs x := by
  let f : β.Form (I × Fin 2) →ₗ[ℝ] ((I × Fin 2 → ℝ) → ℝ) := {
    toFun g := g.quad
    map_add' a b := by ext x; simp [Form.quad, -Form.bilin_self]
    map_smul' b a := by ext x; simp [Form.quad, -Form.bilin_self] }
  choose d hd he using lim
  let s i := ((w i).phase q).deg (a i) (xs i)
  have lim : Tendsto (fun i => f (s i)) u (𝓝 d) := tendsto_pi_nhds.mpr hd
  have reg : (v.chart I).Reg A x := by
    obtain ⟨g,rfl⟩ := f.range.closed_of_finiteDimensional.mem_of_tendsto lim
      (.of_forall fun i => ⟨_,rfl⟩)
    have hs : Tendsto s u (𝓝 g) := Form.tendsto_iff_quad.mpr hd
    exact (((h.vertical.moving tendsto_const_nhds).relax c).lower rep ev hs).1
  refine ⟨rep,reg,ev,Form.tendsto_iff_quad.mpr fun z => ?_⟩
  change Tendsto _ _ (𝓝 ((v.words.chart (PProbe.arr q z)).deg A x))
  rw [he z reg]
  exact hd z
end

/-! ## Horizontal degrees -/

noncomputable abbrev obj (_h : Seal l w e E v r)
    (p : I → PProbe) (A : (l.tgt.word I).Col) :=
  r.ampObj A (fun i => .H (p i))

include h

omit [D'.Here] in
theorem hreg (p : I → PProbe) {A x} (hx : (v.chart I).Reg A x) :
    D'.Reg (h.obj p A) x :=
  h.agrees.reg A (fun i => .H (p i)) hx

omit [D'.Here] in
theorem hdeg (p : I → PProbe) {A x} (hx : (v.chart I).Reg A x) :
    (v.words.chart p).deg A x = D'.deg (h.obj p A) x :=
  h.agrees.eq A (fun i => .H (p i)) hx

/- Column representatives also represent in a split context. -/
section Splits
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
  {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]
  (s : J ⊕ K ≃ I)
  {a : ∀ i, ((X i).word J).Col} {A : (l.tgt.word J).Col}
  {b : ∀ i, ((X i).word K).Col} {B : (l.tgt.word K).Col}
  {m n : M.g.UPLink}
  (ca : (l.word J).Col m a A)
  (cb : (l.word K).Col n b B)

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] [Nonempty I] [Nonempty J] [Nonempty K] in
omit [D'.Here] in
include ca cb in
theorem boxCol :
    (l.word I).Col (m*n)
      (fun i => ((X i).wordBox s).box (a i) (b i)) ((l.tgt.wordBox s).box A B) := by
  refine ca.box (fun i => (X i).wordSplit_on s) (fun i => (X i).wordSplit_iso s)
    (l.tgt.wordSplit_on s) (l.tgt.wordSplit_iso s) cb ?_
  rw [← h.vertical.src]
  exact Map.UPLink.Arr.splitTen (fun _ => l) s

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] [Nonempty I] [Nonempty J] [Nonempty K] in
theorem osplit (p : I → PProbe) :
    h.obj p ((l.tgt.wordBox s).box A B) =
      h.obj (p ∘ s ∘ Sum.inl) A * h.obj (p ∘ s ∘ Sum.inr) B :=
  h.valid.ampObj_split (fun i => .H (p i)) s A B

/-! ## Rectangles -/

theorem rectangle (p : I → PProbe) {x y} (hx : (v.chart J).Reg A x) (hy : (v.chart K).Reg B y)
    (hr : (v.chart I).Reg ((l.tgt.wordBox s).box A B) (x*y)) :
    (v.words.chart p).deg ((l.tgt.wordBox s).box A B) (x*y) =
      (v.words.chart (p ∘ s ∘ Sum.inl)).deg A x * len y +
      len x * (v.words.chart (p ∘ s ∘ Sum.inr)).deg B y := by
  rw [h.hdeg _ hr, h.hdeg _ hx, h.hdeg _ hy, h.osplit]
  exact ((h.hreg _ hx).deg_mul (h.hreg _ hy)).trans (add_comm ..)

theorem rec_mul (q : I → UQuat) {xs ys x y}
    (hx : h.Rec ca (q ∘ s ∘ Sum.inl) xs x) (hy : h.Rec cb (q ∘ s ∘ Sum.inr) ys y) :
    h.Rec (h.boxCol s ca cb) q (fun i => xs i * ys i) (x*y) := by
  refine h.rec_of_scalar _ _ (hx.rep.mul hy.rep) ((hx.ev.and hy.ev).mono fun i hr =>
      ((h.net.stage i).law.boxed s 0).reg_mul hr.1 hr.2) ?_
  intro z
  let p := PProbe.arr q z
  refine ⟨_, ?_, h.rectangle s p hx.reg hy.reg⟩
  refine (((scalar (p ∘ s ∘ Sum.inl) hx).mul hy.rep.len).add
    (hx.rep.len.mul (scalar (p ∘ s ∘ Sum.inr) hy))).congr' ?_
  filter_upwards [hx.ev,hy.ev] with i hx hy
  exact (((h.net.stage i).law.boxed s p).deg_mul hx hy).symm

theorem reg_mul {x y} (hx : (v.chart J).Reg A x) (hy : (v.chart K).Reg B y) :
    (v.chart I).Reg ((l.tgt.wordBox s).box A B) (x*y) := by
  obtain ⟨m,a,ca⟩ := h.vertical.exists_col A
  obtain ⟨n,b,cb⟩ := h.vertical.exists_col B
  obtain ⟨_,_,-,hx,-⟩ := h.pair ca 1 hx hx le_rfl
  obtain ⟨_,_,-,hy,-⟩ := h.pair cb 1 hy hy le_rfl
  exact (h.rec_mul s ca cb 1 hx hy).reg

theorem boxed (p : I → PProbe) :
    (v.words.chart (p ∘ s ∘ Sum.inl)).Boxed (v.words.chart (p ∘ s ∘ Sum.inr))
      (v.words.chart p) (l.tgt.wordBox s) where
  reg_mul hx hy := h.reg_mul s hx hy
  deg_mul hx hy := h.rectangle s p hx hy (h.reg_mul s hx hy)
  strips hx' hx lx hy' hy ly := by
    have hw := h.reg_mul s hx' hy
    have hz := h.reg_mul s hx hy'
    rw [h.hdeg p (h.reg_mul s hx' hy'), h.hdeg p hw, h.hdeg p hz,
        h.hdeg p (((h.vertical.law p).law trivial).sup hw hz), h.osplit]
    exact (h.hreg _ hx).strips (h.hreg _ hy) (h.hreg _ hx') (h.hreg _ hy') lx ly
  plusMul _ _ _ := (h.vertical.columns p).plusMul (h.vertical.law p)
    (l.tgt.wordSplit_on s) (l.tgt.wordSplit_iso s) _ _ _
  mulPlus _ _ _ := (h.vertical.columns p).mulPlus (h.vertical.law p)
    (l.tgt.wordSplit_on s) (l.tgt.wordSplit_iso s) _ _ _

theorem rec_strips (q : I → UQuat) {xs xs' ys ys' x x' y y'}
    (hx : h.Rec ca (q ∘ s ∘ Sum.inl) xs x) (hx' : h.Rec ca (q ∘ s ∘ Sum.inl) xs' x')
    (lx : x ≤ x') (tx : xs ≤ xs')
    (hy : h.Rec cb (q ∘ s ∘ Sum.inr) ys y) (hy' : h.Rec cb (q ∘ s ∘ Sum.inr) ys' y')
    (ly : y ≤ y') (ty : ys ≤ ys') :
    h.Rec (h.boxCol s ca cb) q (fun i => xs i * ys' i ⊔ xs' i * ys i) (x*y' ⊔ x'*y) := by
  have h₁ := h.rec_mul s ca cb q hx hy'
  have h₂ := h.rec_mul s ca cb q hx' hy
  refine h.rec_of_scalar _ _ (h₁.rep.sup h₂.rep) ((h₁.ev.and h₂.ev).mono fun i hr =>
    (((h.net.stage i).law.law (I := I) 0).law trivial).sup hr.1 hr.2) ?_
  intro z
  let p := PProbe.arr q z
  refine ⟨_, (((scalar p h₁).add (scalar p h₂)).sub (scalar p (h.rec_mul s ca cb q hx hy))).congr'
    ?_, fun _ => eq_sub_of_add_eq' ((h.boxed s p).strips hx.reg hx'.reg lx hy.reg hy'.reg ly)⟩
  filter_upwards [hx.ev,hx'.ev,hy.ev,hy'.ev] with i hx hx' hy hy'
  exact (eq_sub_of_add_eq' (((h.net.stage i).law.boxed s p).strips
    hx hx' (tx i) hy hy' (ty i))).symm

theorem cyl [FreeUl u] (p : I → PProbe) (hz : p ∘ s ∘ Sum.inr = 0) :
    (v.words.chart (p ∘ s ∘ Sum.inl)).Cyl (v.words.chart (I := K) 0)
      (v.words.chart p) (l.tgt.wordBox s) := by
  intro A B x x' y y' hx hx' lx hy hy' ly t
  obtain ⟨m,a,ca⟩ := h.vertical.exists_col A
  obtain ⟨n,b,cb⟩ := h.vertical.exists_col B
  obtain ⟨xs,xs',tx,hx,hx'⟩ := h.pair ca (PProbe.qs p ∘ s ∘ Sum.inl) hx hx' lx
  obtain ⟨ys,ys',ty,hy,hy'⟩ := h.pair cb (PProbe.qs p ∘ s ∘ Sum.inr) hy hy' ly
  refine tendsto_nhds_unique (h.call (h.boxCol s ca cb) p
    (h.rec_strips s ca cb _ hx hx' lx tx hy hy' ly ty)
    (h.rec_mul s ca cb _ hx' hy')
    (.of_forall fun i => sup_le (mul_le_mul' (tx i) le_rfl) (mul_le_mul' le_rfl (ty i))) t)
    (((h.call ca (p ∘ s ∘ Sum.inl) hx hx' (.of_forall tx) t).mul
      (hy'.rep.len.sub hy.rep.len)).congr' ?_)
  filter_upwards [hx.ev,hx'.ev,hy.ev,hy'.ev] with i hx hx' hy hy'
  exact ((h.net.stage i).spectator.cyl s p hz hx hx' (tx i) hy hy' (ty i) t).symm

end Splits

theorem finish [FreeUl u] : v.WithGood E where
  law := {
    law := h.vertical.law
    columns := h.vertical.columns
    reg _ _ _ _ := Iff.rfl
    rename' := h.vertical.rename
    boxed' s p _ := h.boxed s p
  }
  spectator := {
    zero := by
      intro J _ _ _ A x _
      change ((v.phase (I := J) 1).deg A x).quad 0 = 0
      simp [Form.quad, -Form.bilin_self]
    cyl' s p _ := h.cyl s p
  }
  scalars := h.vertical.kb
  compatible := h.vertical.compatible
  rk := h.vertical.rk h.net
  total := h.vertical.total h.net
  ei q A := by
    obtain ⟨m,a,c⟩ := h.vertical.exists_col A
    exact (h.vertical.eiLimit h.net c tendsto_const_nhds).good (h.net.tight _ c.card)

end Seal
end OAI.NumberTheory.BSD.RADCOM.C11.Build

namespace OAI.NumberTheory.BSD.RADCOM.C11.Build

public theorem sealTask : SealTask where
  finish := by
    intro _ u hu G W T D D' _ _ _ _ _ _ _ M F ι U N β l X w e E hn v hv r hr ha
    let := FreeUl.of_nat hu
    exact (Seal.mk hn hv hr ha).finish

end OAI.NumberTheory.BSD.RADCOM.C11.Build
