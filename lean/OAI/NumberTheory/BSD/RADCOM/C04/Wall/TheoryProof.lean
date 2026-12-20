module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Theory
public import OAI.NumberTheory.BSD.RADCOM.Region.Theory
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.DetProof
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Inherit
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.StabCost
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-!
# WallTheory service

1. Strip lemma, via stabilization of the strip quotient and linear
   algebra of its length.
2. Subobjects of standard systems.
3. Their triangle incidences.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
namespace WallRep.Inheritance
open Sheet Sheet.Arr Sheet.Ob

variable {J : Type} {C : Sheet} {V W Z : WallRep C J} {D : WallDom}
  {A G H : HMat ℕ} {p q : Wall J} {ℓ : C.LocLen} {v : QRow ℕ}
  {T : Tower} {P : HMat ℕ → Prop} {n m k : MarkMap T C} {s : Finset ℕ} {rw : Bool}
  {a c t : ℝ}
  {f g : HMat ℕ → C.Arr}

open Stab DetRay HMat WallDom

namespace StripCase
variable {U : HMat ℕ → C.Cut} {r : Wall J} [RegionTheory]
variable (b : W.Strip D ℓ s c U r t) (h : W.IsDet D ℓ s c) (d : D.On s)
include b h d

/-- The strip lengths give a pair of shifted profiles, with explicit
slope. -/
private theorem pair (hA : D.Valid A) :
    ∃ a, Pair W D ℓ U r.v t A a (c * (diagId s).capacity r.v.sq A) := by
  obtain ⟨a,p⟩ := det_ray d b.step.ray A c
  refine ⟨a, fun x hx => (h.len (d.step' hA b.step.ray hx)).trans (p x), fun x hx => ?_⟩
  rw [b.len (d.step' hA b.step.ray hx), add_sub_assoc, ← sub_smul, p, add_sub_assoc]

private theorem cost : Cost W D ℓ U r t where
  dc := d.toClosed
  loc := h.isLocal
  l := h.laws
  cv := h.cover
  sub := b.toSubsys
  hr := b.step
  pos := b.pos
  comap a := b.comap a
  pair a := let ⟨_,p⟩ := pair b h d a; ⟨_,_,p⟩

private theorem regular_sub [C.Reg] :
    (W.sub U).Regular D ℓ :=
  det_translate (B := t • r.v.sq) (c := c) d
    (fun _ hA => (h.isLocal hA).sub _)
    (fun _ hA => by
      rw [sub_X, ℓ.obj_sub ((h.isLocal hA).of_le (b.le hA)) (b.le hA)]
      exact b.len hA)

variable [C.Coker] {x : ℕ → HMat ℕ → C.Arr}

private theorem regular_stab (sv : Stable (W.quot U) D r V x) :
    V.Regular D ℓ := by
  have k := cost b h d
  refine (capacity_regular (c := c*t) d (k.locV sv) (cost_sq d b.step.ray) ?_).1
  intro A hA
  obtain ⟨a,p⟩ := pair b h d hA
  rw [k.len sv hA p]
  ring

private theorem kernel [C.Reg] (sv : Stable (W.quot U) D r V x) :
    Kernel (W.sub U) W V D (W.incl U) (unit W U x) where
  incl := b.toSubsys.incl h.typed
  out := (cost b h d).hom sv
  mono _ := mono_incl ..
  exact a := (im_incl (b.le a)).trans ((cost b h d).ker sv a).symm

variable [WallDetTheory] [Nontrivial J] [ℓ.Strict]

theorem cover [C.Reg] : (W.sub U).Cover D := by
  have k := cost b h d
  obtain ⟨_,_,sv⟩ := k.exists_stable
  exact (kernel b h d sv).cover d.toClosed
    (h.laws.sub d.toClosed k.sub) h.laws (k.lv sv)
    (regular_sub b h d) (h.lex d)
    ((regular_stab b h d sv).lex d.toClosed (k.lv sv) (k.cvV sv))

variable [T.BasicLaws] (pc : D.MarkClosed P) (ps : D.MarkSteps P)
    (ml : W.MarkLaws D P m) (mc : W.MarkCover D P m) (st : m.Stable D P U)
include pc ps ml mc st

private theorem marking (sv : Stable (W.quot U) D r V x) :
    ∃ n, V.MarkLaws D P n ∧ n.Lex D P ∧ m.Intertwine D P n (unit W U x) := by
  have k := cost b h d
  obtain ⟨n,l,c,i⟩ := k.mark sv pc ml mc st
  exact ⟨_, l, (regular_stab b h d sv).markLex d.toClosed (k.lv sv) (k.cvV sv) pc ps l c, i⟩

theorem markCover [C.Reg] : (W.sub U).MarkCover D P (m.sub U) := by
  obtain ⟨_,_,sv⟩ := (cost b h d).exists_stable
  obtain ⟨_,l,lx,i⟩ := marking b h d pc ps ml mc st sv
  exact (kernel b h d sv).markCover d.toClosed pc ps
    (ml.subsys d.toClosed pc h.typed b.toSubsys st) ml l
    (ml.typed.incl st) i (regular_sub b h d) (h.markLex d pc ps ml mc) lx

theorem detection {u v : T.A}
    (hA : D.Valid A) (hH : P H) (hS : H.Step) (pen : T.Pencil H u v) :
    (m H A u).comap (U (A + H)) ⊓ (m H A v).comap (U (A + H)) = U A := by
  have k := cost b h d
  obtain ⟨_,_,sv⟩ := k.exists_stable
  obtain ⟨_,l,lx,i⟩ := marking b h d pc ps ml mc st sv
  rw [← k.ker sv hA, ← k.ker sv (pc.valid hA hH)]
  exact detect_mark (k.hom sv) i pc ml l lx hA hH hS pen

end StripCase

namespace MonoCase
open OAI.NumberTheory.HeckeWeil.AR

variable [C.Length] [C.Coker]

variable (j : V.Hom (axes s rw) W f)
    (mono : ∀ ⦃A⦄, (axes s rw).Valid A → (f A).Mono)
    (h : W.IsStd s rw c)
include j mono h

private theorem quotient_std
    (rk : ∀ ⦃A⦄, (axes s rw).Valid A → (V.X A).rk = a * (A.restr s).detP) :
    (W.quot (fun B => (f B).im)).IsStd s rw (c-a) where
  laws := h.laws.quot (axes_closed ..) j.im_subsys
  cover := h.cover.quot (axes_closed ..) h.laws.typed j.im_subsys
  rk {A} hA := by
    have e := (mono hA).len_eq
    change len (f A).im = _ at e
    rw [quot_X, rk_quot (j.im_subsys.le hA), e, (j.on hA).1, rk hA, h.rk hA]
    ring

private theorem kernel :
    Kernel V W (W.quot (fun B => (f B).im)) (axes s rw) f (W.proj (fun B => (f B).im)) where
  incl := j
  out := j.im_subsys.proj h.laws.typed
  mono a := mono a
  exact a := (ker_proj (j.im_subsys.le a)).symm

variable [C.Ranked] [Nontrivial J] [WallDetTheory]

theorem std [RegionTheory] (tv : V.Typed (axes s rw))
    (rk : ∀ ⦃A⦄, (axes s rw).Valid A → (V.X A).rk = a * (A.restr s).detP) :
    V.IsStd s rw a := by
  have d := axes_closed s rw
  have z := quotient_std j mono h rk
  have l := j.laws_mono mono d tv h.laws
  have r := det_regular (c := a) (axes_on ..) (V.isLocal (axes s rw)) rk
  exact ⟨l, (kernel j mono h).cover d l h.laws z.laws r h.lex z.lex, fun hA => rk hA⟩

variable (hv : V.IsStd s rw a)
include hv

theorem markCover [T.BasicLaws] (pc : (axes s rw).MarkClosed P) (ps : (axes s rw).MarkSteps P)
    (ml : W.MarkLaws (axes s rw) P m) (mc : W.MarkCover (axes s rw) P m)
    (t : V.MarkTyped (axes s rw) P n) (i : n.Intertwine (axes s rw) P m f) :
    V.MarkCover (axes s rw) P n := by
  have d := axes_closed s rw
  have z := quotient_std j mono h (fun _ => hv.rk)
  have l := j.markLaws_mono mono i d pc hv.laws.typed t ml
  have st := intertwine_im i
  have ql := ml.quot d pc h.laws.typed j.im_subsys st
  have qc := mc.quot pc h.laws.typed ml.typed j.im_subsys st
  exact (kernel j mono h).markCover d pc ps l ml ql i (ml.typed.proj st) hv.regular
    (h.markLex pc ps ml mc) (z.markLex pc ps ql qc)

omit j mono hv in
private theorem join_len
    (hA : (axes s rw).Valid A) (hp : (axes s rw).Step p) (hq : (axes s rw).Step q) (ha : p.Apart q) :
    len (W.im p A ⊔ W.im q A) =
      c * (((A-p.wt).restr s).detP + ((A-q.wt).restr s).detP -
        ((A-p.wt-q.wt).restr s).detP) := by
  have e := len_val (W.im p A) (W.im q A)
  rw [h.inf_len hA hp hq ha, h.im_len hA hp, h.im_len hA hq] at e
  linarith only [e]

private theorem comap_join
    (hA : (axes s rw).Valid A) (hp : (axes s rw).Step p) (hq : (axes s rw).Step q) (ha : p.Apart q) :
    (f A).comap (W.im p A ⊔ W.im q A) = V.im p A ⊔ V.im q A := by
  have d := axes_closed s rw
  have t : V.im p A ⊔ V.im q A ≤ (f A).src.full := by
    rw [(j.on hA).1]
    exact sup_le (hv.laws.im_le d hA hp) (hv.laws.im_le d hA hq)
  symm
  refine (Length.loc C).eq_of_le trivial ((map_le_iff_le_comap t).mp ?_) ?_
  · rw [map_sup]
    exact sup_le_sup (j.map_im_le d hA hp) (j.map_im_le d hA hq)
  change len _ ≤ len _
  have z := quotient_std j mono h (fun _ => hv.rk)
  have proj := j.im_subsys.proj h.laws.typed
  have u := sup_le (h.laws.im_le d hA hp) (h.laws.im_le d hA hq)
  have e := len_map_proj (j.im_subsys.le hA) u
  change len ((W.proj (fun B => (f B).im) A).map _) = _ at e
  rw [map_sup, proj.map_im d z.laws.typed hA hp (epi_proj ..),
      proj.map_im d z.laws.typed hA hq (epi_proj ..), join_len z hA hp hq ha,
      gap_eq, join_len h hA hp hq ha] at e
  rw [(mono hA).len_comap, inf_comm, join_len hv hA hp hq ha]
  linarith only [e]

end MonoCase

theorem triangle [C.Length] [C.Ranked] [C.Coker] [WallDetTheory]
    {W V : WallRep C ℤ}
    (j : V.Hom (axes s rw) W f)
    (mono : ∀ ⦃A⦄, (axes s rw).Valid A → (f A).Mono)
    (h : W.IsStd s rw c) (g : V.IsStd s rw a) (tr : W.Triangle s) :
    V.Triangle s := by
  intro i j' hi hj hij
  have d := axes_closed s rw
  have hA := valid_triWidth rw hi hj
  apply triangleAt_intro rw hi hj
  intro k b rat pos small p q r hp hq hr
  have ha : q.Apart r := Wall.apart_of_column (x := QMat.unitCol i)
    (by
      simp [q]
      intro e
      have := congrArg (fun x : QMat Unit Unit => x () ()) e
      simp [QMat.one_apply] at this) (by simp [r, QMat.unitRow_mul_unitCol, hij.symm])
  rw [← MonoCase.comap_join j mono h g hA hq hr ha, ← map_le_iff_le_comap]
  · exact (j.map_im_le d hA hp).trans (tr hi hj hij k rat pos small)
  · rw [(j.on hA).1]
    exact g.laws.im_le d hA hp

end WallRep.Inheritance

open WallRep.Inheritance HMat

public theorem wall_theory [WallDetTheory] [RegionTheory] : WallTheory where
  toWallDetTheory := inferInstance
  strip_cover b h d := StripCase.cover b h d
  strip_markCover b h d pc ps ml mc st := StripCase.markCover b h d pc ps ml mc st
  detect b h d pc ps ml mc st hA hH hS hp := StripCase.detection b h d pc ps ml mc st hA hH hS hp
  of_mono j mono h t rk := MonoCase.std j mono h t rk
  markCover_of_mono j mono h g pc ps ml mc t i := MonoCase.markCover j mono h g pc ps ml mc t i
  triangle_of_mono j mono h g tr := triangle j mono h g tr

end OAI.NumberTheory.BSD.RADCOM
