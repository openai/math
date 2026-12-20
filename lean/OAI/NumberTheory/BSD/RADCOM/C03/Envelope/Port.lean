module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Spec
public import OAI.NumberTheory.BSD.RADCOM.C03.Strict.Signature
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalReflection
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Build
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral
import OAI.NumberTheory.BSD.RADCOM.Cat.SubMap
import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd

/-!
# Passing to the abelian category

We start with the regular category modeling a livery, with faithful
exact monoidal generic functor `Q` and degree function `d`. For this
file we need only elementary properties (see `Seaworthy` below).

First extend `d` to a charge (variant of `Charge.ofSES`). Abelize,
extending charge and generic functor. Verify Coh axioms. Then strictify.

The output is a `Port`, i.e. a PP embedding into a strict Coh over the
generic, with as essential image exactly the bundles.
-/

-- Uniform hypotheses, mostly for typeclass parameters of the core structures.
set_option linter.unusedSectionVars false

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Envelope
open Sheet Sheet.Ob Sheet.Arr

variable {B G : Sheet}

@[expose] public section

/-- Additive on short exact sequences. -/
def SesLaw (d : B.Ob → ℝ) : Prop :=
  ∀ ⦃i p⦄, ShortExact i p → d i.tgt = d i.src + d p.tgt

/-- The needed properties of d on B. `quot` gives a saturated quotient
for the generic image of any arrow. -/
structure Seaworthy [B.Tensor] [G.Length] (Q : B.Map G) (d : B.Ob → ℝ) : Prop where
  add : SesLaw d
  mul (X Y) : d (X * Y) = (Q.ob X).rk * d Y + d X * (Q.ob Y).rk
  gap {f : B.Arr} : (Q.arr f).Iso → d f.tgt ≤ d f.src → f.Epi
  quot (f : B.Arr) : ∃ p : B.Arr, f.tgt = p.src ∧ p.Epi ∧ Exact (Q.arr f) (Q.arr p)

/-- Embedding realizing the source as the bundles, over Q. -/
structure Port (W : Coh) [B.Tensor] (Q : B.Map W.G) [Q.Sym] (d : B.Ob → ℝ) where
  j : B.Map W.C
  [total : j.Total]
  [pp : j.PP]
  [sym : j.Sym]
  [emb : j.Embeds]
  eta (X) : W.η.ob (j.ob X) = Q.ob X
  shadow (f) : W.η.arr (j.arr f) = Q.arr f
  unit : W.η.unit ⊚ W.η.arr j.unit = Q.unit
  split (X Y) : W.η.split (j.ob X) (j.ob Y) ⊚ W.η.arr (j.split X Y) = Q.split X Y
  degree (X) : W.d (j.ob X) = d X
  bundle (X) : W.Bundle (j.ob X)
  spans {A} : W.Bundle A → ∃ X f, (f :ₒ j.ob X ⟶ A) ∧ f.Iso

attribute [instance] Port.total Port.pp Port.sym Port.emb

end

namespace SesLaw

variable [B.Reg] {d : B.Ob → ℝ} (h : SesLaw d)
include h

-- The next two lemmas also hold by `AdditiveOn` of LocLen.SES.
theorem d_zero : d 0 = 0 := by
  have s : ShortExact (0 : B.Ob).id (0 : B.Ob).id :=
    ⟨⟨rfl, by simp⟩, mono_id _, epi_id _⟩
  simpa using (h s).symm

theorem iso (f : B.Arr) (i : f.Iso) :
    d f.src = d f.tgt := by
  have s : ShortExact f (f.tgt.zero 0) :=
    ⟨⟨rfl, by simpa using i.epi.im⟩, i.mono, by simp [Epi]⟩
  simpa [h.d_zero] using (h s).symm

-- As in `AdditiveOn.d_map` (generalized from Ab to Reg).
theorem map (f : B.Arr) (U : B.Cut) :
    d (f.tgt.sub (f.map U)) + d (f.src.sub (U ⊓ f.ker)) = d (f.src.sub U) := by
  have le : f.src.id.map (U ⊓ f.ker) ≤ U := by
    rw [map_id]
    exact inf_le_left.trans inf_le_left
  have ses : ShortExact (f.src.id.subMap (U ⊓ f.ker) U) (f.subMap U (f.map U)) := by
    refine ⟨⟨by simp, ?_⟩, f.src.mono_id.subMap le, epi_subMap rfl⟩
    rw [im_subMap le, ker_subMap le_rfl, map_id]
    rw [inf_right_comm, ← im_incl_inf, comap_inf, tgt_id, comap_im]
    exact inf_of_le_right (comap_le_full ..)
  rw [add_comm]; simpa using (h ses).symm

theorem bot (X : B.Ob) : d (X.sub ⊥) = 0 := by
  simpa using h.map X.id ⊥

theorem exact {i p : B.Arr} (s : Exact i p) (m : i.Mono) (W : B.Cut) :
    d (p.tgt.sub (p.map W)) + d (i.src.sub (i.comap W)) =
      d (p.src.sub W) := by
  rw [← h.map i (i.comap W), map_comap, m.ker, inf_bot_eq, h.bot, add_zero,
    s.eq, inf_comm _ W, s.mid, h.map]

theorem valuation (X : B.Ob) (U V : B.Cut) (u : U ≤ X.full) (v : V ≤ X.full) :
    d (X.sub (U ⊓ V)) + d (X.sub (U ⊔ V)) = d (X.sub U) + d (X.sub V) := by
  have s : Exact (X.id.pair X.id) (X.id.copair (-X.id)) := ⟨rfl, X.id.graph_eq_ker⟩
  have m : (X.id.pair X.id).Mono := by simp [Mono, ker_pair]
  have e := h.exact s m (X.box X U V)
  have x := X.shortExact_inr_fst X
  have f := h.exact x.toExact x.mono (X.box X U V)
  rwₒ [map_copair_box, comap_pair_box, map_neg_arr,
    map_id, map_id, comap_id, comap_id, inf_eq_left.mpr u, inf_eq_left.mpr v] at e
  rw [map_fst_box, comap_inr_box, inf_eq_left.mpr u, inf_eq_left.mpr v] at f
  rw [add_comm]
  exact e.trans f.symm

public theorem charge : ∃ q : B.Charge, ∀ X, q.obj X = d X := by
  refine ⟨Charge.ofFiber (fun X U => d (X.sub U)) h.valuation (fun f U _ => h.map f U),
    fun X => ?_⟩
  rw [Charge.ofFiber_obj]
  simpa only [src_incl, tgt_incl] using h.iso _ X.iso_incl_full

end SesLaw

variable {D : Sheet}

section Generators

variable [B.Reg] (j : B.Map D) [j.Total] [j.PP]

public theorem lift_cut [j.CutSurj] {X U} (u : U ≤ (j.ob X).full) :
    ∃ f : B.Arr, f.tgt = X ∧ f.Mono ∧ (j.arr f).im = U := by
  obtain ⟨V,v,rfl⟩ := j.cut_surjT u
  exact ⟨X.incl V, by wt, by wt, by rw [← j.cut_imT, im_incl v]⟩

theorem cover [j.CutSurj] [j.Spans] (A) :
    ∃ X p, (p :ₒ j.ob X ⟶ A) ∧ p.Epi := by
  obtain ⟨Y,_,P,i,p,hi,m,hp,e⟩ := j.presents A
  obtain ⟨f,t,n,x⟩ := lift_cut j (show i.im ≤ (j.ob Y).full by wt)
  exact ⟨f.src, p ⊚ (j.arr f).into i, by wt, e.comp (epi_into m (by wt) x) (by wt)⟩

theorem present [j.CutSurj] [j.Spans] (A) :
    ∃ (f : B.Arr) (p : D.Arr), (p :ₒ j.ob f.tgt ⟶ A) ∧ ShortExact (j.arr f) p := by
  obtain ⟨X,p,hp,e⟩ := cover j A
  obtain ⟨f,rfl,m,k⟩ := lift_cut j (show p.ker ≤ (j.ob X).full by wt)
  exact ⟨_, _, hp, ⟨by wt, k⟩, j.mono_arrT m, e⟩

end Generators

variable [B.Tensor]
  [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle] [G.StrictZero] [G.Tag]
  [G.Length] [G.Ranked] [G.ProductLength]

/-- The abelization square and charge. -/
structure Launch (Q : B.Map G) [Q.Sym] (d : B.Ob → ℝ)
    (D : Sheet) [D.Tensor] where
  ready : Seaworthy Q d
  j : B.Map D
  [jt : j.Total]
  [jp : j.PP]
  [js : j.Sym]
  [je : j.Embeds]
  [jc : j.Spans]
  [jf : j.FlatImage]
  η : D.Map G
  [et : η.Total]
  [ep : η.PP]
  [es : η.Sym]
  ob (X) : η.ob (j.ob X) = Q.ob X
  arr (f) : η.arr (j.arr f) = Q.arr f
  sym : η.ExtendsSymAlong j Q
  q : D.Charge
  charge (X) : q.obj (j.ob X) = d X

namespace Launch
attribute [local instance] jt jp js je jc jf et ep es

variable [B.Reg] {Q : B.Map G} [Q.Total] [Q.PP] [Q.Faithful] [Q.Sym]
  {d : B.Ob → ℝ} [D.Ab] [D.Tensor] [D.RightExact] [D.Rectangle]
  (l : Launch Q d D)

/-- In essential image. -/
def Bundle (A : D.Ob) : Prop := ∃ X i, (i :ₒ l.j.ob X ⟶ A) ∧ i.Iso

theorem generated (X) : l.Bundle (l.j.ob X) :=
  ⟨X, (l.j.ob X).id, by wt, by wt⟩

theorem detects {X U} (u : U ≤ (l.j.ob X).full) (e : l.η.cut U = ⊥) : U = ⊥ := by
  obtain ⟨f,_,_,rfl⟩ := lift_cut l.j u
  have z : f = f.src.zero f.tgt := by
    rwₒ [← Q.arr_injT, Q.arr_zeroT, eq_zero_iff_im]
    rwa [← l.arr, ← l.η.cut_imT]
  rw [z, l.j.arr_zeroT, im_zero]

theorem no_torsion {A U} (a : l.Bundle A) (u : U ≤ A.full) (e : l.η.cut U = ⊥) :
    U = ⊥ := by
  obtain ⟨X,i,hi,s⟩ := a
  have z : i.inv.map U = ⊥ := by
    apply l.detects (X := X) (by wt)
    rwₒ [l.η.cut_mapT, e, map_bot]
  rwₒ [← s.inv.mono.comap_map (show U ≤ _ by wt), z, comap_bot, s.inv.mono.ker]

theorem positive (A) (r : (l.η.ob A).rk = 0) (n : A.full ≠ ⊥) :
    0 < l.q.obj A := by
  obtain ⟨f,p,h,s⟩ := present l.j A
  have add := l.q.shortExact s
  rw [l.j.src_arr, l.j.tgt_arr, h.tgt, l.charge, l.charge] at add
  have g := l.η.shortExact_arrT s
  rw [l.arr] at g
  have e := g.rk_eq
  rw [l.η.tgt_arr, h.tgt, r, add_zero] at e
  by_contra! z
  have v := l.j.epi_arrT (l.ready.gap (g.mono.iso_of_le e.le)
    (by rw [add]; exact add_le_of_nonpos_right z))
  apply n
  rw [← h.tgt, ← s.epi.im, im, ← s.mid, ← v.im, s.eq, map_ker]

theorem torsion_free_quotient (A : D.Ob) :
    ∃ X i, (i :ₒ A ⟶ l.j.ob X) ∧ i.Epi ∧ l.η.cut i.ker = ⊥ := by
  obtain ⟨f,p,h,s⟩ := present l.j A
  obtain ⟨g,t,v,e⟩ := l.ready.quot f
  have z : g ⊚ f = f.src.zero g.tgt := by
    rwₒ [← Q.arr_injT, Q.arr_compT, Q.arr_zeroT, e.comp, Q.src_arr, Q.tgt_arr]
  have k : p.ker ≤ (l.j.arr g).ker := by
    rwₒ [← s.eq, ← comp_eq_zero_iff, ← l.j.arr_compT, z, l.j.arr_zeroT,
      l.j.src_arr, l.j.tgt_arr]
  obtain ⟨i, hi, c⟩ := (exists_eq_comp_iff s.epi (by wt)).mpr k
  refine ⟨g.tgt, i, by wt, Epi.of_comp (c.symm ▸ l.j.epi_arrT v), ?_⟩
  have x : (l.η.arr p).comap (l.η.arr i).ker = (l.η.arr p).ker := by
    rwₒ [← ker_comp, ← l.η.arr_compT, c, l.arr, ← e.eq, ← l.arr f]
    exact (l.η.shortExact_arrT s).eq
  rwₒ [l.η.cut_kerT, ← (l.η.epi_arrT s.epi).map_comap (show (l.η.arr i).ker ≤ _ by wt), x, map_ker]

theorem bundle_iff (A) : l.Bundle A ↔ ∀ ⦃U⦄, U ≤ A.full → l.η.cut U = ⊥ → U = ⊥ := by
  refine ⟨fun a _ => l.no_torsion a, fun h => ?_⟩
  obtain ⟨X, i, _, e, z⟩ := l.torsion_free_quotient A
  have s : i.Iso := ⟨h (by wt) z, e⟩
  exact ⟨X, i.inv, by wt, s.inv⟩

theorem torsion (A : D.Ob) :
    ∃ U, U ≤ A.full ∧ l.η.cut U = ⊥ ∧ l.Bundle (A.quot U) := by
  obtain ⟨X, i, _, e, z⟩ := l.torsion_free_quotient A
  exact ⟨i.ker, by wt, z, X, (A.proj i.ker).outOf i, by wt,
    iso_outOf (by wt) e (by wt) (ker_proj (by wt))⟩

theorem bundle_mul {A A'} (a : l.Bundle A) (b : l.Bundle A') :
    l.Bundle (A * A') := by
  obtain ⟨X,i,_,s⟩ := a
  obtain ⟨Y,k,_,t⟩ := b
  exact ⟨X * Y, i * k ⊚ l.j.split X Y, by wt, by wt⟩

theorem flat {A} (a : l.Bundle A) : A.Flat := by
  obtain ⟨X,i,_,s⟩ := a
  exact Map.FlatImage.flat_sub (j := l.j) (l.j.dom_all X) (by wt) s.inv.mono

theorem mul_gen {A} (a : l.Bundle A) (Y) :
    l.q.obj (A * l.j.ob Y) =
      (l.η.ob A).rk * l.q.obj (l.j.ob Y) + l.q.obj A * (l.η.ob (l.j.ob Y)).rk := by
  obtain ⟨X,i,h,s⟩ := a
  let m := i * (l.j.ob Y).id ⊚ l.j.split X Y
  have k : m :ₒ l.j.ob (X * Y) ⟶ A * l.j.ob Y := by unfold m; wt
  have t : m.Iso := by unfold m; wt
  have d1 := l.q.obj_iso s
  have d2 := l.q.obj_iso t
  have r := (l.η.iso_arrT s).rk_eq
  rw [h.src, h.tgt] at d1
  rw [k.src, k.tgt] at d2
  rw [l.η.src_arr, l.η.tgt_arr, h.src, h.tgt] at r
  rw [← d1, ← d2, ← r, l.ob, l.ob, l.charge, l.charge, l.charge]
  exact l.ready.mul X Y

theorem mul {A} (a : l.Bundle A) (Z) :
    l.q.obj (A * Z) = (l.η.ob A).rk * l.q.obj Z + l.q.obj A * (l.η.ob Z).rk := by
  obtain ⟨f,p,h,s⟩ := present l.j Z
  have e := l.q.shortExact s
  have r := (l.η.shortExact_arrT s).rk_eq
  have q := l.q.shortExact ((l.flat a).shortExact_id_mul s)
  rw [l.j.tgt_arr, l.j.src_arr, h.tgt] at e
  rw [l.η.tgt_arr, l.η.src_arr, l.η.tgt_arr, l.j.tgt_arr, l.j.src_arr, h.tgt] at r
  rw [tgt_mul, src_mul, tgt_mul, src_id, tgt_id, l.j.tgt_arr, l.j.src_arr, h.tgt,
    l.mul_gen a, l.mul_gen a, e, r, mul_add, mul_add, add_add_add_comm] at q
  exact add_left_cancel q.symm

def over : Coh.Over G where
  C := D
  η := l.η
  charge := l.q
  Bundle := l.Bundle
  bundle_iff := l.bundle_iff
  pos := l.positive
  torsion := l.torsion
  cover A := by
    obtain ⟨X,p,h,e⟩ := cover l.j A
    exact ⟨p, h.tgt, h.src.symm ▸ l.generated X, e⟩
  one := ⟨1, l.j.unit, by wt, by wt⟩
  mul := l.bundle_mul
  flat := l.flat
  d_mul := l.mul

def port : Port l.over.coh Q d where
  j := l.j
  total := l.jt
  pp := l.jp
  sym := l.js
  emb := l.je
  eta := l.ob
  shadow := l.arr
  unit := l.sym.unit
  split X Y := l.sym.split X Y (l.j.dom_all _) (l.j.dom_all _)
  degree := l.charge
  bundle := l.generated
  spans b := b

end Launch

def replace {W : Coh} {Q : B.Map W.G} [Q.Sym] {d : B.Ob → ℝ}
    (p : Port W Q d) (r : W.Replacement) : Port r.o.coh Q d where
  j := r.c.comp p.j
  eta X := (r.eta_ob _).trans (p.eta X)
  shadow f := (r.eta_arr _).trans (p.shadow f)
  unit := by
    rwₒ [Map.unit_eq_one, ← id_one, id_comp, Map.comp_unit, Map.arr_compT,
      r.eta_unit, r.eta_arr, p.unit]
  split X Y := by
    rwₒ [Map.split_idT, id_comp, Map.comp_split, Map.arr_compT, r.eta_split,
      r.eta_arr, p.split]
  degree X := (r.d _).trans (p.degree X)
  bundle X := (r.bundle _).mpr (p.bundle X)
  spans {A} b := by
    obtain ⟨l,rfl⟩ := Map.EssSurj.ess_surj (F := r.c) A
    obtain ⟨X,i,h,s⟩ := p.spans ((r.bundle _).mp (b.of_mono l.iso_on l.isIso.mono))
    exact ⟨X, l.iso ⊚ r.c.arr i, by wt, by wt⟩

public theorem Seaworthy.port
    [B.Reg] [B.Biexact]
    {Q : B.Map G} [Q.Total] [Q.PP] [Q.Sym] [Q.Faithful]
    {d : B.Ob → ℝ} (h : Seaworthy Q d)
    [AbelTheory] [Coh.Strictifier] :
    ∃ (O : Coh.Over G) (_ : O.coh.Strict), Nonempty (Port O.coh Q d) := by
  let := regRectangle B
  obtain ⟨D, _, _, _, _, j, _, _, _, _, _, _, _, _, _, inj, -⟩ :=
    AbelTheory.tensor B
  obtain ⟨η, _, _, e⟩ := AbelTheory.extend j Q inj.injOn (by intros; wt)
  obtain ⟨_, s⟩ := AbelTheory.extend_sym e
  obtain ⟨q, qd⟩ := h.add.charge
  obtain ⟨w,v,-⟩ := AbelTheory.charge j q
  let l : Launch Q d D := {
    ready := h
    j := j
    η := η
    ob X := e.ob X (by wt)
    arr f := e.arr f (by wt) (by wt)
    sym := s
    q := w
    charge X := by
      rw [← qd, Charge.obj, ← j.cut_fullT]
      exact v (j.dom_all X) le_rfl
  }
  obtain ⟨r⟩ := Coh.Strictifier.present l.over.coh
  exact ⟨r.o, r.strict, ⟨replace l.port r⟩⟩

public section

namespace Port

variable {W : Coh} [W.Strict] {Q : B.Map W.G} [Q.Total] [Q.Sym] {d : B.Ob → ℝ}
  (p : Port W Q d)

theorem one [Q.StrictMul] : p.j.ob 1 = 1 := by
  have e := p.unit
  rwₒ [Q.unit_eq_one, W.η.unit_eq_one, ← id_one, id_comp] at e
  exact (W.isom (p.bundle _) (by wt) p.j.iso_unit
    (by rw [p.eta, Q.ob_one]; exact e)).eq

theorem mul [Q.StrictMul] (X Y) :
    p.j.ob (X * Y) = p.j.ob X * p.j.ob Y := by
  have e := p.split X Y
  rwₒ [Q.split_idT, W.η.split_idT, id_comp] at e
  exact (W.isom (p.bundle _) (by wt) (p.j.iso_splitT X Y)
    (by rw [p.eta, Q.ob_mulT]; exact e)).eq

theorem plus [Q.StrictAdd] (X Y) :
    p.j.ob (X ⊞ Y) = p.j.ob X ⊞ p.j.ob Y := by
  apply Coh.Isom.eq
  apply W.isom (p.bundle _) (by wt) (p.j.iso_addatorT X Y)
  rwₒ [Map.addator, W.η.arr_pairT, p.shadow, p.shadow, p.eta, Q.ob_plusT]
  exact Q.addator_eq_idT X Y

end Port
end
end OAI.NumberTheory.BSD.RADCOM.Envelope
