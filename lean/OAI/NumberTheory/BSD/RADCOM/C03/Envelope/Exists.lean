module
public import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.Signature
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Spec
public import OAI.NumberTheory.BSD.RADCOM.C03.Strict.Signature
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeDefs
import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.Realization
import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.Frame
import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.Port
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Box
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Additive
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalReflection

/-!
# The abelian envelope theorem

For a full chart, we have:

* a regular category B modeling its frames/words (`FrameModel`);
* a general theorem (`Seaworthy.port`), for passing from a B of this
  kind to a Coh, with B embedding as the bundles.

Here we connect these (`seaworthy`), and identify the required degrees
(`reg` below). Strictness gives literal operation preservation after
lifting isometries.

Then for non-full charts use free completion.
-/

-- Uniform hypotheses on generic category and frame model.
set_option linter.unusedSectionVars false

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Envelope
open Sheet Sheet.Ob Sheet.Arr

variable {G B : Sheet} [B.Reg] [B.Tensor]

namespace FrameModel

variable [G.Ab] [G.Tensor] [G.Rectangle] [G.Length]
  {S : Shell G} {c : Chart S ℝ} {P : S.Box S S} {I : S.F} {q : S.Shapes}
  {Q : B.Map G} [Q.Total] [Q.PP] [Q.Faithful]
  (k : FrameModel c P I Q)

private theorem mono {f : B.Arr} (m : (Q.arr f).Mono) : f.Mono := by
  let i := f.src.incl f.ker
  have h : i.im = f.ker := im_incl f.ker_le_full
  have z : i = i.src.zero i.tgt := by
    rwₒ [← Q.arr_injT, Q.arr_zeroT, eq_zero_iff_im, ← Q.cut_imT, h, Q.cut_kerT, m.ker]
  rw [Mono, ← h, z, im_zero]

abbrev Tight (f : B.Arr) := c.Tight (k.frame f.src) (k.frame f.tgt) (Q.arr f)

abbrev d (X) := c.d (k.frame X)

theorem tightLift {X Y g} (h : c.Tight (k.frame X) (k.frame Y) g) :
    ∃ f, (f :ₒ X ⟶ Y) ∧ Q.arr f = g ∧ k.Tight f := by
  obtain ⟨f,hf,rfl⟩ := k.lift h.toIntegral
  exact ⟨f,hf,rfl,by rwa [Tight, hf.src, hf.tgt]⟩

theorem exact' {i f : B.Arr} (h : k.Tight i) (m : i.Mono) (t : i.tgt = f.src)
    (x : (Q.arr i).im = (Q.arr f).ker) : Exact i f :=
  k.exact h (Q.mono_arrT m) t ⟨by wt,x⟩

variable (hc : c.Law)
include hc

theorem iso {f : B.Arr} (s : f.Iso) : k.d f.tgt = k.d f.src :=
  (Chart.Isom.mk (k.cover s.epi) (Q.iso_arrT s)).d_eq hc

variable (fq : c.Full q) {X : B.Ob} {U : G.Cut}
include fq

theorem prefix_cut (r : c.Reg (k.frame X) U) :
    ∃ i : B.Arr, i.tgt = X ∧ i.Mono ∧ k.Tight i ∧
      (Q.arr i).im = U ∧ c.deg (k.frame X) U = k.d i.src := by
  have h := fq.incl r
  obtain ⟨Y,e⟩ := k.onto h.ok_src
  rw [← e] at h
  obtain ⟨i,hi,g,t⟩ := k.tightLift h
  have m : (Q.arr i).Mono := by rw [g]; exact mono_incl ..
  have u : (Q.arr i).im = U := by rw [g]; exact im_incl (hc.le r)
  exact ⟨i,hi.tgt,mono m,t,u,by rw [← u, ← hi.tgt]; exact t.deg_im_mono hc m⟩

theorem suffix_cut (r : c.Reg (k.frame X) U) :
    ∃ p : B.Arr, p.src = X ∧ p.Epi ∧ (Q.arr p).ker = U := by
  have h := fq.proj r
  obtain ⟨Y,e⟩ := k.onto h.ok_tgt
  rw [← e] at h
  obtain ⟨p,hp,g,t⟩ := k.tightLift h
  exact ⟨p,hp.src,k.epi t (by rw [g]; exact epi_proj ..),by rw [g]; exact ker_proj (hc.le r)⟩

/-- Preconditions to pass to abelian category. -/
theorem seaworthy (m : c.Monoidal P I) : Seaworthy Q k.d where
  add := by
    intro i p s
    have h := k.cover s.epi
    obtain ⟨j,t,n,a,u,d⟩ := k.prefix_cut hc fq (h.ker hc)
    have w := k.iso hc (iso_into s.mono n (s.mid.trans t.symm)
      (s.eq.trans (k.exact' a n t u).eq.symm))
    rw [tgt_into, src_into] at w
    rw [s.mid, ← w, ← d, h.deg_ker_epi (Q.epi_arrT s.epi)]
    exact (sub_add_cancel _ _).symm
  mul X Y := by
    rw [add_comm, d, (k.mul X Y).d_eq hc, m.d_box hc hc (k.ok X) (k.ok Y),
      k.eta, k.eta]
  gap {f} s h := k.epi ((k.integral f).isom hc s h).toTight s.epi
  quot f := by
    obtain ⟨p,t,v,u⟩ := k.suffix_cut hc fq ((k.integral f).im hc)
    exact ⟨p,t.symm,v,by wt,u.symm⟩

end FrameModel

namespace Port

variable {W : Coh} [W.Strict] {Q : B.Map W.G} [Q.Total] [Q.PP] [Q.Faithful]
    [Q.Sym] [Q.StrictAdd] [Q.StrictMul]
    {S : Shell W.G} {c : Chart S ℝ} {P : S.Box S S} {I : S.F} {q : S.Shapes}
    {k : FrameModel c P I Q} (p : Port W Q k.d)

theorem isom {X Y g} (h : c.Isom (k.frame X) (k.frame Y) g) :
    W.Isom (p.j.ob X) (p.j.ob Y) g := by
  obtain ⟨f,hf,rfl,t⟩ := k.tightLift h.toTight
  have s : f.Iso := ⟨FrameModel.mono h.iso.mono, k.epi t h.iso.epi⟩
  exact W.isom (p.bundle _) (by wt) (p.j.iso_arrT s) (p.shadow f)

theorem eq {X Y} {Z : W.G.Ob} (h : c.Isom (k.frame X) (k.frame Y) Z.id) :
    p.j.ob X = p.j.ob Y := by
  have e := p.isom h
  have z := (src_id _).symm.trans e.on.src
  rw [z] at e
  exact e.eq

variable (hc : c.Law) (fq : c.Full q) {X : B.Ob} {U : W.G.Cut}
include hc

theorem back (r : W.Reg (p.j.ob X) U) :
    c.Reg (k.frame X) U := by
  obtain ⟨V,v,rfl⟩ := r.lift
  obtain ⟨i,rfl,_,rfl⟩ := lift_cut p.j v
  rw [W.η.cut_imT, p.shadow]
  exact (k.integral i).im hc

include fq

theorem reg (r : c.Reg (k.frame X) U) :
    W.Reg (p.j.ob X) U ∧ W.deg (p.j.ob X) U = c.deg (k.frame X) U := by
  obtain ⟨f,rfl,_,v⟩ := k.suffix_cut hc fq r
  obtain ⟨i,t,m,a,u,d⟩ := k.prefix_cut hc fq r
  have h := p.j.exact_arrT (k.exact' a m t (u.trans v.symm))
  have sat : W.Saturated (p.j.ob f.src) (p.j.arr i).im := by
    rw [h.eq]
    exact (p.bundle f.tgt).saturated_ker (by wt)
  have e : W.η.cut (p.j.arr i).im = U := by rw [W.η.cut_imT, p.shadow, u]
  constructor
  · exact ⟨⟨p.bundle _, by rw [p.eta, ← k.eta]; exact hc.le r⟩, _, by wt, e⟩
  · rw [sat.deg_eq e, W.charge.im, W.charge.arr_mono (p.j.mono_arrT m), p.j.src_arr, d]
    exact p.degree _

include p
/-- Read the realization off a presentation. -/
theorem realize : ∃ r : Realization W c P I, r.Onto := by
  have ex (A) : ∃ Y, S.Ok A → k.frame Y = A := by
    by_cases a : S.Ok A
    · obtain ⟨Y,e⟩ := k.onto a; exact ⟨Y, fun _ => e⟩
    · exact ⟨0, fun b => (a b).elim⟩
  choose s hs using ex
  have cancel (Y) : p.j.ob (s (k.frame Y)) = p.j.ob Y := by
    apply p.eq (Z := S.η (k.frame Y))
    rw [hs _ (k.ok Y)]
    exact hc.isom_id (k.ok Y)
  let r : Realization W c P I := {
    send A := p.j.ob (s A)
    bundle _ := p.bundle _
    eta a := by rw [p.eta, ← k.eta, hs _ a]
    unit := (congrArg (fun A => p.j.ob (s A)) k.one.symm).trans ((cancel _).trans p.one)
    plus a b := by
      rw [← p.plus, ← cancel (_ ⊞ _), k.plus, hs _ a, hs _ b]
    box {A B} a b := by
      rw [← p.mul]
      apply p.eq (Z := Q.ob (s A * s B))
      have e := k.mul (s A) (s B)
      rw [hs _ a, hs _ b] at e
      rwa [hs _ (P.ok a b)]
    reg a := by
      conv_rhs => rw [← hs _ a]
      exact ⟨p.back hc, fun h => (p.reg hc fq h).1⟩
    deg h := by
      conv_rhs => rw [← hs _ (hc.ok h)]
      exact (p.reg hc fq (by rwa [hs _ (hc.ok h)])).2
  }
  refine ⟨r, fun M b => ?_⟩
  obtain ⟨Y,f,hf,t⟩ := p.spans b
  have e : W.Isom (r.send (k.frame Y)) M (W.η.arr f) := by
    have h : r.send (k.frame Y) = p.j.ob Y := cancel Y
    rw [h]
    exact W.isom (p.bundle _) hf t rfl
  have s' := e.on.src.trans (r.eta (k.ok Y))
  exact ⟨_, (fq.move (k.ok Y) s' e.iso).ok_tgt,
    (r.move fq (k.ok Y) s' e.iso).trans e.transport_eq⟩

end Port

/-- The full case. -/
theorem realize_onto [AbelTheory] [Coh.Strictifier]
    [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle] [G.StrictZero] [G.Tag]
    [G.Length] [G.Ranked] [G.ProductLength]
    {S : Shell G} {c : Chart S ℝ} {P : S.Box S S} {I : S.F} {q : S.Shapes}
    (hc : c.Law) (m : c.Monoidal P I) (fq : c.Full q) :
    ∃ (O : Coh.Over G) (_ : O.coh.Strict),
      (G.Complete → c.Closed → O.coh.Metric) ∧
      ∃ r : Realization O.coh c P I, r.Onto := by
  obtain ⟨D, _, _, _, Q, _, _, _, _, _, _, ⟨k⟩⟩ := FrameModel.exists_model hc m fq
  obtain ⟨O, _, ⟨p⟩⟩ := (k.seaworthy hc fq m).port
  obtain ⟨r, h⟩ := p.realize hc fq
  exact ⟨O, inferInstance, r.metric h, r, h⟩

open Chart.FreeTheory

/-- Restrict a realization of the free chart. -/
theorem restrict [Chart.FreeTheory]
    {W : Coh} [W.Strict] {S : Shell W.G} {c : Chart S ℝ}
    {P : S.Box S S} {I : S.F} {f : P.FreeOK c.Reg c.Reg c.Reg} (hc : c.Law)
    (r : Realization W c.free (P.free f) (S.embed I)) (h : r.Onto) :
    ∃ t : Realization W c P I, t.Spans := by
  have ok {A} := (embed_ok hc (A := A)).mp
  let t : Realization W c P I := {
    send A := r.send (S.embed A)
    bundle a := r.bundle (ok a)
    eta a := r.eta (ok a)
    plus a b := by rw [S.embed_plus]; exact r.plus (ok a) (ok b)
    box a b := by rw [P.embed_box]; exact r.box (ok a) (ok b)
    unit := r.unit
    reg a := (r.reg (ok a)).trans ((embed_same hc _).iff _)
    deg w := by
      have u := ((embed_same hc _).iff _).mpr w
      exact (r.deg u).trans ((embed_same hc _).eq u)
  }
  refine ⟨t, fun M b => ?_⟩
  obtain ⟨A,a,rfl⟩ := h b
  obtain ⟨v,K,i,p⟩ := sliced hc a
  exact ⟨A.base, (embed_ok hc).mpr i.ok_tgt, r.send K, _, _,
    r.bundle i.ok_src, W.lift_on ..,
    (r.integral i.toIntegral).mono_lift.mpr v.mono, r.saturated i,
    W.lift_on .., r.epi_lift p v.epi⟩

public section

theorem available [AbelTheory] [Coh.Strictifier] [Chart.FreeTheory] : Available where
  realize_onto := realize_onto
  realize hc m := by
    obtain ⟨O, _, build, r, h⟩ :=
      realize_onto (law hc) (monoidal hc m (freeOK hc hc hc m.toBoxed)) (full hc)
    exact ⟨O, inferInstance, fun g e => build g (closed hc e), restrict hc r h⟩

end
end OAI.NumberTheory.BSD.RADCOM.Envelope
