module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Morphism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Advection

/-!
# Summing charges

Assuming existence of sufficiently many finite-support bridges,
the pairing is well-defined and biadditive.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common
open _root_.CategoryTheory CategoryTheory

variable {K L : Type} [Field K] [NumberField K] [Places K] [Field L]
local notation "Ω" => AlgebraicClosure

namespace Biext
open GS

variable {G H : GS K}
variable [G.LocallyFiniteType] [H.LocallyFiniteType]
    {P : Biext G H} {x : G.galPts.Z1} {y : H.galPts.Z1}
open CRep Function

lemma loc_zero (hx : H1.mk x ∈ G.sha) (v : Place K)
    (j : Ω K →ₐ[K] Ω v.Completion) : H1.mk (G.galResZ1 j x) = 0 := by
  change G.galResH1 j (H1.mk x) = _
  rw [G.galResH1_indep j v.prolong]
  exact (G.mem_sha_iff _).mp hx v

namespace Bridge

variable (F D : P.Bridge x y) (hx : H1.mk x ∈ G.sha) (hy : H1.mk y ∈ H.sha)
include hx hy

lemma cost_eq' (v : Place K) (w : Br.Char v.Completion) {a : v.Completionˣ}
    {j : Ω K →ₐ[K] Ω v.Completion} {t : G.pts (Ω v.Completion)}
    (h : F.Gauge j t w.val a) :
    F.cost v = Br.bhn.inv v.Completion (w.symbol a) := by
  rw [cost,F.evalOver_independent _ j,
    (F.gauge_iff_eval j (loc_zero hx _ j) (loc_zero hy _ j) w a h.1).mp h]

lemma cost_hadd {x' : G.galPts.Z1} (F' : P.Bridge x' y) (hx' : H1.mk x' ∈ G.sha) (v : Place K) :
    (F.hadd F').cost v = F.cost v + F'.cost v := by
  simp only [cost,evalOver_eq,← map_add]
  apply congrArg
  apply eval_hadd _ (loc_zero hx v _) (loc_zero hy v _) _ _ (loc_zero hx' v _) (map_add ..)
  intro σ τ
  rw [res_app,res_app,res_app,hadd_app,lift_h]; simp

lemma cost_vadd {y' : H.galPts.Z1} (F' : P.Bridge x y') (hy' : H1.mk y' ∈ H.sha) (v : Place K) :
    (F.vadd F').cost v = F.cost v + F'.cost v := by
  simp only [cost,evalOver_eq,← map_add]
  apply congrArg
  apply eval_vadd _ (loc_zero hx v _) (loc_zero hy v _) _ _ (loc_zero hy' v _) (map_add ..)
  intro σ τ
  rw [res_app,res_app,res_app,vadd_app,lift_v]; simp

end Bridge

/-- Sum with finite support. -/
def Totals (f : Place K → QModZ) (c : QModZ) : Prop :=
  (support f).Finite ∧ ∑ᶠ v, f v = c

lemma Totals.zero {f : Place K → QModZ} (h : ∀ v, f v = 0) : Totals f 0 := by
  rw [funext h]; simp [Totals]

lemma Totals.add {f g h : Place K → QModZ} {a b}
    (hf : Totals f a) (hg : Totals g b) (e : ∀ v, h v = f v + g v) : Totals h (a+b) := by
  rw [funext e,← hf.2,← hg.2]
  exact ⟨(hf.1.union hg.1).subset (support_add ..), finsum_add_distrib hf.1 hg.1⟩

lemma Totals.reciprocity (b : Br K) (r : Ref K) :
    Totals (fun v => Br.bhn.inv v.Completion (Br.res (r v) b)) 0 := by
  have h := Br.bhn.finite_support r b
  refine ⟨h.subset (fun v hv e => hv ?_),
    (Br.bhn.exact_global r _ h).mp ⟨b,fun _ => rfl⟩⟩
  exact (congrArg _ e).trans (map_zero _)

variable (P x y) in
structure HasTotal (c : QModZ) : Prop where
  left : H1.mk x ∈ G.sha
  right : H1.mk y ∈ H.sha
  witness : ∃ F : P.Bridge x y, Totals F.cost c

namespace HasTotal
variable {x' : G.galPts.Z1} {y' : H.galPts.Z1} {c c' : QModZ} (h : P.HasTotal x y c)
include h

lemma any (F : P.Bridge x y) : Totals F.cost c := by
  obtain ⟨D,hd⟩ := h.witness
  rw [← zero_add c]
  apply (Totals.reciprocity (F.delta D) Place.prolong).add hd
  intro v
  simp only [Bridge.cost,Bridge.evalOver_eq,← map_add,← Bridge.delta_res,
    ← Bridge.eval_sub _ _ (loc_zero h.left v _) (loc_zero h.right v _),sub_add_cancel]

lemma unique (h' : P.HasTotal x y c') : c = c' := by
  obtain ⟨F,hf⟩ := h.witness
  exact hf.2.symm.trans (h'.any F).2

lemma hadd (h' : P.HasTotal x' y c') : P.HasTotal (x+x') y (c+c') := by
  obtain ⟨F,hf⟩ := h.witness
  obtain ⟨D,hd⟩ := h'.witness
  refine ⟨?_,h.right,F.hadd D,hf.add hd (F.cost_hadd h.left h.right D h'.left)⟩
  rw [map_add]
  exact add_mem h.left h'.left

lemma vadd (h' : P.HasTotal x y' c') : P.HasTotal x (y+y') (c+c') := by
  obtain ⟨F,hf⟩ := h.witness
  obtain ⟨D,hd⟩ := h'.witness
  refine ⟨h.left,?_,F.vadd D,hf.add hd (F.cost_vadd h.left h.right D h'.right)⟩
  rw [map_add]
  exact add_mem h.right h'.right

omit h
lemma of_origin (hx : H1.mk x = 0) (hy : H1.mk y ∈ H.sha) : P.HasTotal x y 0 := by
  obtain ⟨t,ht⟩ := exists_origin hx
  let u := LData.pick P y ht
  refine ⟨by rw [hx]; exact zero_mem _,hy,u.d,Totals.zero fun v => ?_⟩
  rw [Bridge.cost,Bridge.evalOver_eq,u.res_d,
    Bridge.eval_left _ (u.res _) (Bridge.mk_res_zero hx _) (loc_zero hy v _),
    Bridge.delta_self,map_zero]

lemma of_primitive (hx : H1.mk x ∈ G.sha) (hy : H1.mk y = 0) : P.HasTotal x y 0 := by
  obtain ⟨b,hb⟩ := exists_primitive hy
  let w := RData.pick P x hb
  refine ⟨hx,by rw [hy]; exact zero_mem _,w.d,Totals.zero fun v => ?_⟩
  rw [Bridge.cost,Bridge.evalOver_eq,w.res_d,
    Bridge.eval_right _ (w.res _) (loc_zero hx v _),Bridge.delta_self,map_zero]

include h
lemma congr (ex : H1.mk x = H1.mk x') (ey : H1.mk y = H1.mk y') :
    P.HasTotal x' y' c := by
  have hx : P.HasTotal (x'-x) y 0 := of_origin (by rw [map_sub,ex,sub_self]) h.right
  have h1 := hx.hadd h
  rw [sub_add_cancel,zero_add] at h1
  have hy : P.HasTotal x' (y'-y) 0 := of_primitive h1.left (by rw [map_sub,ey,sub_self])
  have h2 := hy.vadd h1
  rwa [sub_add_cancel,zero_add] at h2

end HasTotal

/-- The pending existence statement. -/
def HasTotals (P : Biext G H) : Prop :=
  ∀ x y, H1.mk x ∈ G.sha → H1.mk y ∈ H.sha → ∃ c, P.HasTotal x y c

namespace HasTotals
variable (ok : P.HasTotals)

include ok

lemma exists_form :
    ∃ c : G.Sha →+ H.Sha →+ QModZ, ∀ x y (hx : H1.mk x ∈ G.sha) (hy : H1.mk y ∈ H.sha),
      P.HasTotal x y (c ⟨_,hx⟩ ⟨_,hy⟩) := by
  choose α eα using show ∀ a : G.Sha, ∃ x, H1.mk x = a.val from fun _ => H1.mk_surjective _
  choose β eβ using show ∀ b : H.Sha, ∃ y, H1.mk y = b.val from fun _ => H1.mk_surjective _
  choose c hc using fun a b => ok (α a) (β b) (by rw [eα]; exact a.prop) (by rw [eβ]; exact b.prop)
  have addR (a b b') : c a (b+b') = c a b + c a b' :=
    (hc ..).unique (((hc a b).vadd (hc a b')).congr rfl (by rw [map_add,eβ,eβ,eβ]; rfl))
  let d (a) : H.Sha →+ QModZ := .mk' (c a) (addR a)
  have addL (a a') : d (a+a') = d a + d a' :=
    AddMonoidHom.ext fun b =>
      (hc (a+a') b).unique (((hc a b).hadd (hc a' b)).congr (by rw [map_add,eα,eα,eα]; rfl) rfl)
  refine ⟨.mk' d addL, fun x y hx hy => ?_⟩
  exact (hc ⟨_,hx⟩ ⟨_,hy⟩).congr (eα _) (eβ _)

lemma bridge_nonempty (hx : H1.mk x ∈ G.sha) (hy : H1.mk y ∈ H.sha) :
    Nonempty (P.Bridge x y) :=
  ⟨(ok x y hx hy).choose_spec.witness.choose⟩

lemma cost_support (F : P.Bridge x y) (hx : H1.mk x ∈ G.sha) (hy : H1.mk y ∈ H.sha) :
    (support F.cost).Finite :=
  ((ok x y hx hy).choose_spec.any F).1

end Biext.HasTotals

namespace Biext
open GS CRep

variable {A B : AV K}
variable {P : Biext A.toGS B.toGS} {x : A.galPts.Z1} {y : B.galPts.Z1}

namespace HasTotals

variable (ok : P.HasTotals)
include ok

lemma cost_sum (F : P.Bridge x y) (hx : H1.mk x ∈ A.sha) (hy : H1.mk y ∈ B.sha) :
    ∑ᶠ v, F.cost v = P.ct ⟨_,hx⟩ ⟨_,hy⟩ := by
  let goal (c : A.Sha →+ B.Sha →+ QModZ) :=
    ∀ x y (D : P.Bridge x y) (ex : H1.mk x ∈ A.sha) (ey : H1.mk y ∈ B.sha),
      ∑ᶠ v, D.cost v = c ⟨_,ex⟩ ⟨_,ey⟩
  have hex : ∃ c, goal c := by
    obtain ⟨c,hc⟩ := ok.exists_form
    exact ⟨c,fun x y D ex ey => ((hc x y ex ey).any D).2⟩
  exact Classical.epsilon_spec hex x y F hx hy

lemma ct_eq {c} (h : P.HasTotal x y c) : P.ct ⟨_,h.left⟩ ⟨_,h.right⟩ = c := by
  obtain ⟨F,hf⟩ := h.witness
  exact (ok.cost_sum F h.left h.right).symm.trans hf.2

end BSD.Common.Biext.HasTotals

/-! ## Morphisms -/

namespace BSD.Common
open _root_.CategoryTheory CategoryTheory

variable {K L : Type} [Field K] [Field L]
local notation "Ω" => AlgebraicClosure

namespace Biext
open GS

variable {G H : GS K}
variable [G.LocallyFiniteType] [H.LocallyFiniteType]
    {P : Biext G H} {x : G.galPts.Z1} {y : H.galPts.Z1}

lemma atZ_push {G' : GS K} [G'.LocallyFiniteType] (f : G ⟶ G') (x : G.galPts.Z1) (σ) :
    atZ (f.onGalPts.Z1 x) σ = f.onPts (Ω K) (atZ x σ) := rfl

namespace Morphism

variable {G' H' : GS K} {Q : Biext G' H'} {f : G ⟶ G'} {g : H ⟶ H'}
variable (m : P.Morphism Q f g)

omit [G.LocallyFiniteType] [H.LocallyFiniteType] in
lemma app_act (σ : GalAbs K) (e) : m.app _ (P.act σ e) = Q.act σ (m.app _ e) :=
  m.naturality ..

omit [G.LocallyFiniteType] [H.LocallyFiniteType] in
lemma app_hd {e d} (h : P.geom.snd e = P.geom.snd d) :
    m.app _ (P.geom.h.diff e d) = Q.geom.h.diff (m.app _ e) (m.app _ d) := by
  rw [FrameGrid.Side.diff,m.app_h _ (by simp [h]),m.app_h_neg]; rfl

omit [G.LocallyFiniteType] [H.LocallyFiniteType] in
lemma app_vd {e d} (h : P.geom.fst e = P.geom.fst d) :
    m.app _ (P.geom.v.diff e d) = Q.geom.v.diff (m.app _ e) (m.app _ d) :=
  m.flip.app_hd h

variable [G'.LocallyFiniteType] [H'.LocallyFiniteType]
variable (F D : P.Bridge x y)

def pushBridge : Q.Bridge (f.onGalPts.Z1 x) (g.onGalPts.Z1 y) where
  app σ τ := m.app _ (F.app σ τ)
  fst := by intro σ τ; rw [m.fst_app,F.fst_app]; rfl
  snd := by intro σ τ; rw [m.snd_app,F.snd_app]; exact g.onPts_smul ..
  lc := F.lc.comp _
  closed := by
    intro σ τ ρ
    rw [← m.app_act,← m.app_hd,← m.app_vd,F.closed] <;> simp [mul_smul]

lemma push_app (σ τ) : (m.pushBridge F).app σ τ = m.app _ (F.app σ τ) := rfl

lemma delta_push : (m.pushBridge F).delta (m.pushBridge D) = F.delta D := by
  apply Bridge.delta_eq
  intro σ τ
  rw [push_app,push_app,← m.app_smul,F.ratioZ_smul]

variable {b : H.pts (Ω K)} (v : P.RData x y b)

def pushR : Q.RData (f.onGalPts.Z1 x) (g.onGalPts.Z1 y) (g.onPts _ b) where
  app σ := m.app _ (v.app σ)
  lc := v.lc.comp _
  fst := by intro σ; rw [m.fst_app,v.fst]; rfl
  snd := by intro σ; rw [m.snd_app,v.snd]; exact g.onPts_smul ..
  cob σ := by rw [atZ_push,v.cob,map_sub,g.onPts_smul]

lemma push_d : m.pushBridge v.d = (m.pushR v).d := by
  ext σ τ
  rw [push_app,RData.d_app,m.app_vd,m.app_hd,m.app_act]
  · rfl
  all_goals simp [atZ_mul,mul_smul]

lemma eval_push (hx : CRep.H1.mk x = 0) (hy : CRep.H1.mk y = 0) :
    (m.pushBridge F).eval = F.eval := by
  obtain ⟨b,hb⟩ := exists_primitive hy
  let w := RData.pick P x hb
  have e : CRep.H1.mk (f.onGalPts.Z1 x) = 0 := by
    rw [← CRep.Hom.H1_mk,hx,map_zero]
  rw [Bridge.eval_right _ (m.pushR w) e, F.eval_right w hx,← m.push_d,delta_push]

lemma cost_push [NumberField K] [Places K]
    (hx : CRep.H1.mk x ∈ G.sha) (hy : CRep.H1.mk y ∈ H.sha) :
    (m.pushBridge F).cost = F.cost := by
  funext v
  simp only [Bridge.cost,Bridge.evalOver_eq]
  rw [← (m.bc _).eval_push (F.res v.prolong) (loc_zero hx v _) (loc_zero hy v _)]
  apply congrArg
  apply Bridge.eval_congr
  intro σ τ
  rw [Bridge.res_app,push_app,push_app,Bridge.res_app]
  exact (m.naturality ..).symm

end Biext.Morphism

variable [NumberField K] [Places K]

namespace Biext
open GS CRep

variable {A B : AV K}
variable {P : Biext A.toGS B.toGS} {x : A.galPts.Z1} {y : B.galPts.Z1}

/-- Abundance of bridges for all pairs; the outstanding existence claim. -/
def Abundance (K : Type) [Field K] [NumberField K] [Places K] : Prop :=
  ∀ {A B : AV K} (P : Biext A.toGS B.toGS), P.HasTotals

namespace Abundance

lemma ct_push (ok : Abundance K) {A' B' : AV K} {Q : Biext A'.toGS B'.toGS}
    {f : A.Hom A'} {g : B.Hom B'} (m : P.Morphism Q f g)
    (a : A.Sha) (b : B.Sha) : Q.ct (f.onSha a) (g.onSha b) = P.ct a b := by
  rcases a with ⟨a,hx⟩
  rcases b with ⟨b,hy⟩
  cases a with | mk x =>
  cases b with | mk y =>
  obtain ⟨F⟩ := (ok P).bridge_nonempty hx hy
  exact ((ok Q).cost_sum (m.pushBridge F) (f.maps_sha hx) (g.maps_sha hy)).symm.trans (by
    rw [m.cost_push F hx hy]
    exact (ok P).cost_sum F hx hy)

end BSD.Common.Biext.Abundance

end OAI.NumberTheory.BirchSwinnertonDyer
