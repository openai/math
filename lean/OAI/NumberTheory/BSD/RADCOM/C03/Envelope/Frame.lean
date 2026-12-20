module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Sym
import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.Weft
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Box
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Tight
import OAI.NumberTheory.BSD.RADCOM.Cat.Pullback.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.FactorIso
import OAI.NumberTheory.BSD.RADCOM.Cat.StrictZero
import Mathlib.Algebra.FreeMonoid.Basic

/-!
# The category of frames

We construct a regular category whose objects are (words of) valid frames
and arrows are integral arrows, with an exact generic functor. Tight,
generically epic arrows serve as covers.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Envelope
open Sheet Sheet.Arr Sheet.Ob

variable {G : Sheet} {S : Shell G}

/-- A presentation of the category of frames. -/
structure FrameModel [G.Tensor] (c : Chart S ℝ) (P : S.Box S S) (I : S.F)
    {B : Sheet} [B.Tensor] (Q : B.Map G) where
  frame : B.Ob → S.F
  ok (X) : S.Ok (frame X)
  onto {A} : S.Ok A → ∃ X, frame X = A
  eta (X) : S.η (frame X) = Q.ob X
  plus (X Y) : frame (X ⊞ Y) = S.plus (frame X) (frame Y)
  one : frame 1 = I
  mul (X Y) : c.Isom (P.box (frame X) (frame Y)) (frame (X * Y)) (Q.ob (X * Y)).id
  integral (f : B.Arr) : c.Integral (frame f.src) (frame f.tgt) (Q.arr f)
  lift {X Y g} : c.Integral (frame X) (frame Y) g → ∃ f, (f :ₒ X ⟶ Y) ∧ Q.arr f = g
  epi {f : B.Arr} : c.Tight (frame f.src) (frame f.tgt) (Q.arr f) →
    (Q.arr f).Epi → f.Epi
  cover {f : B.Arr} : f.Epi → c.Tight (frame f.src) (frame f.tgt) (Q.arr f)
  exact {i f : B.Arr} : c.Tight (frame i.src) (frame i.tgt) (Q.arr i) → (Q.arr i).Mono →
    i.tgt = f.src → Exact (Q.arr i) (Q.arr f) → Exact i f

namespace FrameModel

variable {c : Chart S ℝ}

section Covers
variable [G.Ab] {q : S.Shapes} (hc : c.Law) (fq : c.Full q)
  {A B C : S.F} {f e : G.Arr}
include hc fq

private theorem kernel (a : c.Integral A B f) :
    ∃ K i, c.Tight K A i ∧ i.Mono ∧ Exact i f :=
  ⟨_, _, fq.incl (a.ker hc), mono_incl ..,
    (tgt_incl ..).trans a.on.src.symm, im_incl (hc.le (a.ker hc))⟩

private theorem factor (a : c.Integral A B f) :
    ∃ D p i, c.Tight A D p ∧ p.Epi ∧ c.Integral D B i ∧ i.Mono ∧ i ⊚ p = f := by
  let p := (S.η A).proj f.ker
  have k : p.ker = f.ker := ker_proj (hc.le (a.ker hc))
  have b := fq.proj (a.ker hc)
  have v : p.Epi := epi_proj ..
  have s : f.src = p.src := a.on.src.trans b.on.src.symm
  have r := outOf_comp v s k.le
  refine ⟨_, p, _, b, v, ?_, mono_outOf v s k.symm, r⟩
  exact (b.integral_pre hc v ((src_outOf ..).trans b.on.tgt)).mp (r.symm ▸ a)

/-- Stability of covers. Take pullback via kernel, then the supermodular
inequalities force tightness of the pullback projection. -/
private theorem base_change (b : c.Tight A B e) (v : e.Epi) (a : c.Integral C B f) :
    ∃ D p r, c.Tight D C p ∧ p.Epi ∧ c.Integral D A r ∧ f ⊚ p = e ⊚ r := by
  have fa := a.on
  have eb := b.on
  let d := (-f).copair e
  have g : c.Integral (S.plus C A) B d := (a.neg hc).copair hc b.toIntegral
  have w : d.Epi := v.copair_right (by wt)
  obtain ⟨D,i,h,m,x⟩ := kernel hc fq g
  have it : i.tgt = S.η C ⊞ S.η A := h.on.tgt.trans (S.eta_plus ..)
  let p := (S.η C).fst (S.η A) ⊚ i
  let r := (S.η C).snd (S.η A) ⊚ i
  have u : IsPullback p r f e := by
    unfold p r
    refine ⟨by wt, by wt, by wt, by wt, ?_, ?_⟩
    · rwa [pair_eta it]
    · rwa [pair_eta it]
  have cp : c.Integral D C p := (hc.integral_fst a.ok_src b.ok_src).comp hc h.toIntegral
  have cr : c.Integral D A r := (hc.integral_snd a.ok_src b.ok_src).comp hc h.toIntegral
  refine ⟨D,p,r,cp.tight_epi hc (u.epi v) ?_, u.epi v, cr, u.comm⟩
  have h₁ : c.d C + c.d A ≤ c.d D + c.d B := by
    have z := g.deg_ker_im_ge hc
    rwa [hc.d_plus a.ok_src b.ok_src, ← x.eq, h.deg_im_mono hc m, w.im, g.on.tgt] at z
  have h₂ := cr.deg_map hc (cp.ker hc)
  rw [u.ker, hc.deg_bot h.ok_src, zero_add, u.flip.map_ker, b.deg_ker_epi v] at h₂
  linarith only [h₁, h₂]

private theorem has_zero (a : S.Ok A) : ∃ B, S.Ok B ∧ (S.η B).full = ⊥ := by
  have h := fq.incl (hc.bot a)
  refine ⟨_, h.ok_src, ?_⟩
  rw [← h.on.src, src_incl]
  exact (full_sub_eq_bot bot_le).mpr rfl

end Covers

/-! ### Tensor words -/

variable [G.Tensor] {P : S.Box S S} {I : S.F}

private abbrev Words (S : Shell G) := FreeMonoid {A // S.Ok A}

private def ev (P : S.Box S S) (I : S.F) (l : List {A // S.Ok A}) : S.F :=
  match l with
  | [] => I
  | a :: t => t.foldr (fun b f x => P.box x.1 (f b)) (fun x : {A // S.Ok A} => x.1) a

local notation "E" => ev P I

variable [G.Length] [G.Rectangle]
  (hc : c.Law) (m : c.Monoidal P I)

include m

private theorem ok_ev (l) : S.Ok (E l) := by
  induction l with
  | nil => exact m.ok
  | cons a t ih =>
    cases t with
    | nil => exact a.2
    | cons => exact P.ok a.2 ih

include hc in
private theorem ev_append (l r) :
    c.Isom (P.box (E l) (E r)) (E (l ++ r)) (S.η (E (l ++ r))).id := by
  induction l with
  | nil => exact m.left (ok_ev m r)
  | cons a t ih =>
    cases t with
    | nil =>
      cases r with
      | nil => exact m.right a.2
      | cons => exact hc.isom_id (P.ok (ok_ev m [a]) (ok_ev m _))
    | cons b s =>
      have h := m.change hc hc hc (hc.isom_id a.2) ih
      have g := m.assoc a.2 (ok_ev m (b :: s)) (ok_ev m r)
      change c.Isom _ _ (S.η (P.box a.1 (E (b :: s ++ r)))).id
      rw [P.eta_box]
      exact h.change_src hc (g.symm hc)

private abbrev letter {A : S.F} (a : S.Ok A) : Words S := [⟨A,a⟩]

variable [G.Ab] {q : S.Shapes} (fq : c.Full q)
include hc fq

private abbrev livery (hc : c.Law) (m : c.Monoidal P I) (fq : c.Full q) : Livery G where
  Obj := Words S
  η l := S.η (E l)
  plus l r := letter (S.ok_plus (ok_ev m l) (ok_ev m r))
  Adm l r := c.Integral (E l) (E r)
  Tight l r := c.Tight (E l) (E r)
  eta_plus l r := S.eta_plus (E l) (E r)
  has_zero := by
    obtain ⟨A,a,z⟩ := has_zero hc fq m.ok
    exact ⟨letter a, z⟩
  on h := h.on
  id l := hc.integral_id (ok_ev m l)
  comp h k := h.comp hc k
  zero l r := hc.integral_zero (ok_ev m l) (ok_ev m r)
  neg h := h.neg hc
  add h k := h.add hc k
  inl l r := hc.integral_inl (ok_ev m l) (ok_ev m r)
  inr l r := hc.integral_inr (ok_ev m l) (ok_ev m r)
  fst l r := hc.integral_fst (ok_ev m l) (ok_ev m r)
  snd l r := hc.integral_snd (ok_ev m l) (ok_ev m r)
  adm h := h.toIntegral
  drop_mono h u t := (h.integral_post hc u t.tgt).mp
  drop_epi h v t := (h.integral_pre hc v t.src).mp
  kernel a := by
    obtain ⟨_, i, h, u⟩ := kernel hc fq a
    exact ⟨letter h.ok_src, i, h, u⟩
  factor a := by
    obtain ⟨_, p, i, h, u⟩ := factor hc fq a
    exact ⟨letter h.ok_tgt, p, i, h, u⟩
  base_change b v a := by
    obtain ⟨_, p, r, h, u⟩ := base_change hc fq b v a
    exact ⟨letter h.ok_src, p, r, h, u⟩
  comp_cover h _ b i k := (b.isom_of_inv hc i k).comp_mono hc i.mono h

variable [G.Biexact]

private theorem weft : (livery hc m fq).Weft where
  one := m.eta
  mul l r := by
    have e := (ev_append hc m l r).on.src
    rw [src_id, P.eta_box] at e
    exact e
  adm {l l' r r' _ _} a b :=
    ((m.integral hc hc hc a b).change_src hc (ev_append hc m l r)).change_tgt hc
      (ev_append hc m l' r')
  swap l r :=
    (((m.swap (ok_ev m l) (ok_ev m r)).change_src hc
      (ev_append hc m l r)).change_tgt hc (ev_append hc m r l)).toIntegral
  tight {l l' _} a r :=
    ((m.tight hc hc hc a (hc.isom_id (ok_ev m r)).toTight).change_src hc
      (ev_append hc m l r)).change_tgt hc (ev_append hc m l' r)

theorem exists_model [G.StrictZero] :
    ∃ (B : Sheet) (_ : B.Reg) (_ : B.Tensor) (_ : B.Biexact)
      (Q : B.Map G) (_ : Q.PP) (_ : Q.Sym) (_ : Q.Total) (_ : Q.Faithful)
      (_ : Q.StrictAdd) (_ : Q.StrictMul),
      Nonempty (FrameModel c P I Q) := by
  obtain ⟨B, _, _, Q, _, _, k, _, _, _, _, _, s⟩ := (livery hc m fq).realize (weft hc m fq)
  refine ⟨B, inferInstance, inferInstance, inferInstance, Q, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ⟨{
      frame X := E (k.label X)
      ok X := ok_ev m _
      onto a := by
        obtain ⟨X,e⟩ := k.label.surjective (letter a)
        exact ⟨X, by rw [e]; rfl⟩
      eta := k.eta
      plus X Y := by rw [k.plus]; rfl
      one := by rw [s.one]; rfl
      mul X Y := by
        rw [← k.eta, s.mul]
        exact ev_append hc m (k.label X) (k.label Y)
      integral := k.adm
      lift := k.lift
      epi := k.epi
      cover v := (k.cover v).1
      exact := k.exact
    }⟩⟩

end FrameModel
end OAI.NumberTheory.BSD.RADCOM.Envelope
