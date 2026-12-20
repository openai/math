module

public import OAI.NumberTheory.BSD.RADCOM.C07.D.Carrier
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Here
public import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Defs
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Projector

/-!
# Trial masks: specialization and local carriage

Assume lattice operations on observation kernels are respected by
specialization. Then mask projectors specialize, and kernel carriage
extends to mask carriage after specializing.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Trials.Carrier

open Sheet Arr Cut Set

noncomputable section

variable {W : Coh} [W.Here] {p : Nat.Primes} {d : ℝ} {Q Q' : W.C.Ob}
  {c c' : Cell W.G}

/-- A cell on a bundle with exact specialization of observation kernels. -/
public structure Exact (c : Cell W.G) (Q : W.C.Ob) (p : Nat.Primes) (d : ℝ) : Prop where
  nonneg : 0 ≤ d
  good : c.Good
  bundle : W.Bundle Q
  host : c.host = W.η.ob Q
  expr (e : Expr) : (W.place p).spec d Q (c.kern e) =
    e.kern ((W.place p).red d Q).full ⊥ (fun i => (W.place p).spec d Q (c.gen i))

namespace Exact

local notation "v" => W.place p

variable (h : Exact c Q p d)
include h

lemma kern (e : Expr) : c.kern e ≤ (W.η.ob Q).full :=
  h.host ▸ bounded h.good e

lemma dom {U} (hu : U ≤ (W.η.ob Q).full) : (v).Dom Q U :=
  (W.extended _).dom ⟨h.bundle, hu⟩

lemma local_spec {U} (hu : U ≤ (W.η.ob Q).full) :
    W.charge.loc.Local ((v).spec d Q U) :=
  ((v).tor_red h.nonneg Q).strict.of_le ((h.dom hu).spec_le h.nonneg)

/-! ## Continuous specialization -/

def screen (h : Exact c Q p d) (X : W.G.Cut) : W.charge.loc.Dom :=
  ⟨(v).spec d Q (X ⊓ (W.η.ob Q).full), h.local_spec inf_le_right⟩

lemma screen_eq {X} (hx : X ≤ (W.η.ob Q).full) :
    (h.screen X).val = (v).spec d Q X := by
  unfold screen
  simp only [inf_eq_left.mpr hx]

lemma continuous_screen : Continuous h.screen := by
  refine LipschitzWith.continuous (K := ⟨_, mul_nonneg (v).pos.le h.nonneg⟩)
    (LipschitzWith.of_dist_le_mul fun X Y => ?_)
  rw [LocLen.Dom.dist_eq]
  refine ((h.dom inf_le_right).d1_spec_le h.nonneg (h.dom inf_le_right)).trans ?_
  exact mul_le_mul_of_nonneg_left (OAI.NumberTheory.HeckeWeil.AR.d1_inf_right_le ..)
    (mul_nonneg (v).pos.le h.nonneg)

lemma expr_sup (a b : Expr) :
    (v).spec d Q (c.kern a ⊔ c.kern b) =
      (v).spec d Q (c.kern a) ⊔ (v).spec d Q (c.kern b) := by
  change (v).spec d Q (c.kern (.inf a b)) = _
  rw [h.expr, h.expr, h.expr]
  rfl

lemma expr_inf (a b : Expr) :
    (v).spec d Q (c.kern a ⊓ c.kern b) =
      (v).spec d Q (c.kern a) ⊓ (v).spec d Q (c.kern b) := by
  change (v).spec d Q (c.kern (.sup a b)) = _
  rw [h.expr, h.expr, h.expr]
  rfl

lemma screen_sup {X Y} (hx : X ∈ closure (range c.kern)) (hy : Y ∈ closure (range c.kern)) :
    h.screen (X ⊔ Y) = h.screen X ⊔ h.screen Y := by
  have hp : (X,Y) ∈ closure (range c.kern ×ˢ range c.kern) := by
    rw [closure_prod_eq]; exact ⟨hx, hy⟩
  let : TopologicalLattice W.charge.loc.Dom := OAI.NumberTheory.HeckeWeil.AR.SortMetric.topo
  have closed : IsClosed {r : W.G.Cut × W.G.Cut |
      h.screen (r.1 ⊔ r.2) = h.screen r.1 ⊔ h.screen r.2} :=
    isClosed_eq (h.continuous_screen.comp (continuous_fst.sup continuous_snd))
      ((h.continuous_screen.comp continuous_fst).sup (h.continuous_screen.comp continuous_snd))
  have res := fun hh => closure_minimal hh closed hp
  refine res ?_
  rintro ⟨U,V⟩ ⟨⟨a, ha⟩, ⟨b,hb⟩⟩
  dsimp at ha hb
  subst U V
  change h.screen (c.kern a ⊔ c.kern b) = _
  apply LocLen.Dom.ext
  rw [LocLen.Dom.val_sup, h.screen_eq (sup_le (h.kern a) (h.kern b)),
    h.screen_eq (h.kern a), h.screen_eq (h.kern b)]
  exact h.expr_sup a b

variable [Decoder]

lemma proj {M} (hm : MeasurableSet M) : (c.proj M).Proj (W.η.ob Q) := by
  rw [← h.host]
  exact ((Decoder.decoded h.good).proj_spec hm).toProj

lemma sup {M} (hm : MeasurableSet M) :
    (v).spec d Q (c.proj M).im ⊔ (v).spec d Q (c.proj M).ker =
      ((v).red d Q).full := by
  have s := Decoder.decoded h.good
  have hi := s.mask_limit hm.compl
  have hk := s.mask_limit hm
  rw [← (s.proj_spec hm).im] at hi
  rw [← s.ker_proj hm] at hk
  have e := congrArg LocLen.Dom.val (h.screen_sup hi hk)
  have hp := h.proj hm
  rwₒ [hp.sup, LocLen.Dom.val_sup, h.screen_eq, h.screen_eq, h.screen_eq,
    (v).spec_full h.nonneg h.bundle] at e
  exact e.symm

/-! ## Projectors specialize -/

open Coh.Place Ob

public theorem specializable {M} (hm : MeasurableSet M) :
    (v).Specializable d Q Q (c.proj M) := by
  have hp := h.proj hm
  have e := W.extended p
  apply e.specializable_of_total h.nonneg h.bundle h.bundle hp.toOn
  apply le_antisymm (by wt)
  rw [← h.sup hm]
  have sid := (v).specializes_id h.nonneg h.bundle
  have sz := (v).specializes_zero h.nonneg h.bundle h.bundle
  have part {f f'} (s : (v).Specializes d Q Q f f')
      (U : W.G.Cut) (hu : U ≤ (W.η.ob Q).full)
      (hf : ∀ x ∈ U, c.proj M x = f x) :
      (v).spec d Q U ≤
        (((v).red d Q).fst ((v).red d Q)).map
          ((v).spec d (Q ⊞ Q) (c.proj M).graph) := by
    have le := (sid.pair s e).map_spec e hu (Y := (c.proj M).graph) (by wt)
      (by
        rintro _ ⟨x,hx,rfl⟩
        rwₒ [pair_apply, id_apply (hu hx), s.on.tgt, tgt_id]
        exact (hp.toOn.zip_mem_graph (s.on.apply_mem x)).mpr (hf x hx))
    have k := (((v).red d Q).fst ((v).red d Q)).map_mono le
    rwₒ [← map_comp, fst_comp_pair, map_id,
      inf_eq_left.mpr ((h.dom hu).spec_le h.nonneg)] at k
    exact k
  apply sup_le
  · refine part sid _ (by wt) (fun x hx => ?_)
    have hx' : x ∈ (W.η.ob Q).full := hp.tgt ▸ (c.proj M).im_le_full hx
    rw [hp.fix hx, id_apply hx']
  · refine part sz _ (by wt) (fun x hx => ?_)
    exact hx.2.trans (zero_apply _ _ _).symm

end Exact

/-! ## Local carriage -/

def onCharge (f : W.C.Arr) (x : W.charge.loc.Dom) : W.charge.loc.Dom :=
  ⟨f.map x.val, W.charge.loc.local_map _ x.isLocal⟩

omit [W.Here] in
lemma continuous_onCharge (f : W.C.Arr) : Continuous (onCharge f) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun X Y => ?_)
  rw [LocLen.Dom.dist_eq, NNReal.coe_one, one_mul]
  exact W.charge.loc.d1_map_le _ X.isLocal Y.isLocal

variable {f : W.C.Arr}
local notation "v" => W.place p

/-- Carriage of specialized kernels. -/
@[expose] public def sends (p : Nat.Primes) (d : ℝ) (Q Q' : W.C.Ob) (f : W.C.Arr)
    (X Y : W.G.Cut) : Prop :=
  f.map ((W.place p).spec d Q X) ≤ (W.place p).spec d Q' Y

lemma endures (h : Exact c Q p d) (h' : Exact c' Q' p d)
    (hf : f :ₒ (v).red d Q ⟶ (v).red d Q') :
    Endures c c' (sends p d Q Q' f) where
  bot := by
    rw [sends, (v).spec_bot h.nonneg h.bundle, map_bot]
    exact bot_le
  full := by
    rw [sends, h'.host, (v).spec_full h'.nonneg h'.bundle, ← hf.tgt]
    exact map_le_full ..
  mono_left le a :=
    (f.map_mono ((h.dom (h.kern _)).mono h.nonneg (h.dom (h.kern _)) le)).trans a
  sup a b := by
    rw [sends, h.expr_sup, map_sup, h'.expr_sup]
    exact sup_le_sup a b
  inf a b := by
    rw [sends, h.expr_inf, h'.expr_inf]
    exact le_inf ((f.map_mono inf_le_left).trans a) ((f.map_mono inf_le_right).trans b)

public theorem Observes.mask [Decoder] {k g}
    (hg : Observes c c' k g (sends p d Q Q' f))
    (h : Exact c Q p d) (h' : Exact c' Q' p d)
    (hf : f :ₒ (v).red d Q ⟶ (v).red d Q')
    {M} (hm : MeasurableSet M) :
    sends p d Q Q' f (c.mask M) (c'.mask M) := by
  have hx := hg.in_closure h.good h'.good (endures h h' hf) hm
  have equiv {X Y} (hx : X ≤ c.host.full) (hy : Y ≤ c'.host.full) :
      onCharge f (h.screen X) ≤ h'.screen Y ↔ sends p d Q Q' f X Y := by
    rw [h.host] at hx; rw [h'.host] at hy
    change f.map (h.screen X).val ≤ (h'.screen Y).val ↔ _
    rw [h.screen_eq hx, h'.screen_eq hy]
    exact .rfl
  have closed : IsClosed {r : W.G.Cut × W.G.Cut | onCharge f (h.screen r.1) ≤ h'.screen r.2} :=
    isClosed_le ((continuous_onCharge f).comp (h.continuous_screen.comp continuous_fst))
      (h'.continuous_screen.comp continuous_snd)
  have hh := closure_minimal (fun _ a => (equiv a.1 a.2.1).mpr a.2.2) closed hx
  apply (equiv _ _).mp hh
  · rw [← (Decoder.decoded h.good).ker_proj hm]
    exact (c.proj_on M).src ▸ (c.proj M).ker_le_full
  · rw [← (Decoder.decoded h'.good).ker_proj hm]
    exact (c'.proj_on M).src ▸ (c'.proj M).ker_le_full

end
end OAI.NumberTheory.BSD.RADCOM.Trials.Carrier
