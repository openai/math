module
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.PDClosure
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.SingleClosure
import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Single
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Transport
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.UL
import OAI.NumberTheory.BSD.RADCOM.Cat.Saturation.Linear

/-! Rank limits for PD pens, simultaneously with products.

Take literal UL on the PD domain, then return internally. Product
convergence is by Conv.prod (identification on a grid, then
extension) and transport through the monoidal return. -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Ori
open Sheet Pen Filter Topology

namespace ClosureProof

variable {T : Tower} {C : Sheet} {s t : Finset ℕ} {U : Ultrafilter ℕ}
  {F G : ℕ → Pen T C} {e f : Face}

lemma pen_ext {X Y : Pen T C} (s : X.supp = Y.supp) (d : X.dom = Y.dom)
    (o : ∀ u, X.obj u = Y.obj u) (a : ∀ u v t, X.map u v t = Y.map u v t) : X = Y := by
  cases X; cases Y
  exact Pen.mk.injEq .. |>.mpr ⟨s, d, funext o, by funext; apply a⟩

variable [C.Length] [C.Linear KB]

structure Good (U : Ultrafilter ℕ) (s : Finset ℕ) (F : ℕ → Pen T C) : Prop where
  pd (i) : (F i).PD s
  fits {W} : W.PD s → UP.Fits U (fun i => (F i).obj W)

namespace Good

lemma const (U : Ultrafilter ℕ) {X : Pen T C} (h : X.PD s) :
    Good U s (fun _ => X) :=
  ⟨fun _ => h, fun _ => .const ..⟩

lemma fit (h : Good U s F) : ULFits U F (pdDom s) :=
  ⟨fun hw => .of_forall fun i => (h.pd i).mem hw, fun hw => h.fits hw⟩

lemma of_limit [T.Laws] (hf : ∀ i, (F i).PD s)
    (h : ∀ W, W.PD s → ∃ x, Tendsto (fun i => (F i).ep Ob.rk W) U (𝓝 x)) :
    Good U s F where
  pd := hf
  fits {W} hw := by
    obtain ⟨x, hx⟩ := h W hw
    obtain ⟨b, hb⟩ := exists_gt x
    refine ⟨b, ?_⟩
    filter_upwards [hx.eventually (gt_mem_nhds hb)] with i hi
    rw [← (hf i).ep hw]
    exact le_of_lt hi

lemma of_single [T.Laws] (U : Ultrafilter ℕ) (h : ∀ i, Single e (F i)) :
    Good U e.supp F where
  pd i := (h i).toPD
  fits {W} hw := by
    obtain ⟨q, hq, hle⟩ := (HMat.PD.diagId _).exists_le_rat_smul hw.on
    rw [← e.pair_supp, HMat.diagId_union e.pair_disjoint, smul_add, ← e.diag_rat] at hle
    refine ⟨q+q, .of_forall fun i => ?_⟩
    rw [← (h i).diag hq hq]
    exact (h i).ex.rk_mono ((h i).mem hw) ((h i).mem (e.pd_diag hq hq)) hle

end Good

variable [UPTheory]

omit [C.Linear KB] in
def middle (U : Ultrafilter ℕ) (s : Finset ℕ) (F : ℕ → Pen T C) :=
  ul U F s (pdDom s)

lemma Good.conv (h : Good U s F) : Conv U F (middle U s F) where
  supp := .of_forall fun i => (h.pd i).supp
  grid := ⟨pdDom s, (pd_domain s).grid, ⟨_, mem_pdDom.mpr (.diagId _)⟩,
    subset_rfl, h.fit, _, IsoOn.refl _ _⟩

variable [C.Reg]

lemma Good.middlePD (h : Good U s F) : (middle U s F).PD s :=
  ⟨h.fit.ex (pd_domain _) (.of_forall fun i => (h.pd i).ex),
    h.fit.linear (.of_forall fun i => (h.pd i).linear), rfl, rfl⟩

variable [C.Tensor] [C.Rectangle] [C.ProductLength]

def here (r : C.Ret U) (s : Finset ℕ) (F : ℕ → Pen T C) :=
  (middle U s F).push r.φ

lemma pin (U : Ultrafilter ℕ) {X : Pen T C} (h : X.PD s) :
    ∀ᶠ r in C.returns U, here r s (fun _ => X) = X := by
  have h₁ : ∀ᶠ r in C.returns U, ∀ u, r.Fixed (X.obj u) :=
    returns_all fun _ => eventually_fixed ..
  have h₂ : ∀ᶠ r in C.returns U, ∀ u v t, r.Keeps (X.map u v t) :=
    returns_all fun _ => returns_all fun _ => returns_all fun _ => eventually_keeps ..
  filter_upwards [h₁,h₂] with r h₁ h₂
  exact pen_ext h.supp.symm h.dom.symm
    (fun u => r.ob_eq (h₁ u)) (fun u v t => (h₂ u v t).arr_eq)

variable (r : C.Ret U) [r.φ.Linear KB]

namespace Good

lemma herePD (h : Good U s F) : (here r s F).PD s :=
  h.middlePD.pushT r.φ

lemma place_eq [T.BasicLaws] (h : Good U e.supp F) (s : f.shape = e.shape) :
    here r f.supp (fun i => place (F i) e f) = place (here r e.supp F) e f :=
  pen_ext rfl (place_pd (h.herePD r) s).dom.symm (fun _ => rfl) (fun _ _ _ => rfl)

variable [T.Laws] [Laws]

omit [r.φ.Linear KB] in
lemma ep (h : Good U s F) (W) :
    Tendsto (fun i => (F i).ep Ob.rk W) U (𝓝 ((here r s F).ep Ob.rk W)) := by
  rw [here, ep_rank_pushT]
  simpa only [one_smul] using
    h.conv.tendsto_ep (.of_forall fun i => (h.pd i).ex) h.middlePD.ex
      1 (tendsto_const_nhds (x := W))

variable [C.Compatible KB] [C.Biexact]

lemma ep_prod (h : Good U s F) (k : Good U t G) (d : Disjoint s t) (W) :
    Tendsto (fun i => ((F i).prod (G i)).ep Ob.rk W) U
      (𝓝 (((here r s F).prod (here r t G)).ep Ob.rk W)) := by
  unfold here
  have e := h.middlePD
  have e' := k.middlePD
  rw [prod_ep_rank_pushT _ e.fine e'.fine d]
  have p := h.conv.prod k.conv (.of_forall fun i => (h.pd i).ready (k.pd i) d)
    (e.ready e' d)
  simpa only [one_smul] using p.tendsto_ep
    (.of_forall fun i => ((h.pd i).prod (k.pd i) d).ex) (e.prod e' d).ex
    1 (tendsto_const_nhds (x := W))

end Good

end ClosureProof

open ClosureProof

public theorem pdClosure [Laws] : PDClosure where
  realize := by
    intro _ T _ C _ _ _ _ _ _ _ _ _ s t F G hf hg d p q h k
    let U := hyperfilter ℕ
    obtain ⟨r, lin, keep⟩ := ((eventually_returns_linear U C KB).and (pin U hg)).exists
    have u := FreeUl.le_atTop U
    have a := Good.of_limit hf fun W hw => ⟨_, (h W hw.on).mono_left u⟩
    refine ⟨_, a.herePD r, fun W hw => tendsto_nhds_unique (a.ep r W)
      ((h W hw).mono_left u), fun W hw => ?_⟩
    have b := a.ep_prod r (Good.const U hg) d W
    rw [keep] at b
    exact tendsto_nhds_unique b ((k W hw).mono_left u)

public theorem singleClosure [Laws] : SingleClosure where
  realize := by
    intro _ T _ C _ _ _ _ _ _ _ _ _ U e f s d F h
    rcases U.le_cofinite_or_eq_pure with u|⟨i,rfl⟩
    · have : FreeUl U := FreeUl.of_nat (u.trans_eq Nat.cofinite_eq_atTop)
      obtain ⟨r,lin⟩ := (eventually_returns_linear U C KB).exists
      have a := Good.of_single U h
      have A := a.herePD r
      refine ⟨_, ⟨A, ?_⟩, fun W hw => ?_⟩
      · intro x y hx hy
        rw [← A.ep (e.pd_diag hx hy)]
        exact tendsto_nhds_unique (a.ep r _) (tendsto_const_nhds.congr
          (fun i => ((h i).ep_diag _ _).symm))
      · have b := Good.of_single U (fun i => (h i).placed s)
        rw [← a.place_eq r s, ← (A.prod (b.herePD r) d).ep hw]
        exact (a.ep_prod r b d W).congr (fun i => ((a.pd i).prod (b.pd i) d).ep hw)
    · refine ⟨_, h i, fun _ _ => ?_⟩
      rw [Tendsto, Ultrafilter.coe_pure, map_pure]
      exact pure_le_nhds _

end OAI.NumberTheory.BSD.RADCOM.Ori
