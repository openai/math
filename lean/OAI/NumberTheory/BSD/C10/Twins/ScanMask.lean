module
public import OAI.NumberTheory.BSD.C10.Scan.Basic
public import OAI.NumberTheory.BSD.C10.Twins.Raw
public import OAI.NumberTheory.BSD.C10.Twins.Device.MaskOps
import OAI.NumberTheory.BSD.Cat.Ultra.LimitMore
import OAI.NumberTheory.BSD.Cat.NVol

/-!
# Scan masks

We use the mask without coefficient (`powerMask`) for reactor compatibility,
and the full mask (`wordMask`) to apply all the estimates and
pure-picture lifting theorems with arbitrary external coefficients.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10

open ShaFiniteness Stage Filter
open scoped Topology

variable {G : PhaseGroup} {ι : Type}
variable {A : Deck G} {L M : Stage} [L.Tensor] [M.Tensor]
  {P : Carrier L M} {T : Transport (fun _ : Ind => A.A.N) L}
  {U : Transport (fun _ : ι => A.A.N) M} {forget : ι → Ind}
variable {I J : Idx}

theorem probes_sum (c : I → Pick G ι) (d : J → Pick G ι) (u : Ultrafilter ι) :
    probes (Sum.elim c d) u = Matrix.fromRows (probes c u) (probes d u) := by
  ext k : 1; cases k <;> rfl

theorem plains_fromRows (f : Facet) (x : QCol I) (y : QCol J) :
    plains (G := G) (ι := ι) f (Matrix.fromRows x y) =
      Sum.elim (plains f x) (plains f y) :=
  funext fun k => by cases k <;> rfl

namespace Scan

variable (S : Spool forget T P U) (σ : Scan A S.piece)
variable (c : I → Pick G ι)

def powerMask : Mask A (S.pow I) := σ.many c
def wordMask (E : T.External) : Mask A (S.raw I E) := σ.word S c E

theorem powerMask_apply (i j) : σ.powerMask S c i j = σ.many c i j := rfl
theorem wordMask_apply (E : T.External) (i j) :
    σ.wordMask S c E i j = σ.word S c E i j := rfl

theorem wordMask_eq (E : T.External) :
    σ.wordMask S c E =
      (σ.powerMask S c).tens (.blank A (fun i => E.fin (forget i))) := rfl

namespace Basic

variable {σ} {u : Ultrafilter ι}
variable (h : σ.Basic u)
include h

theorem vol_pow (I : Idx) :
    Tendsto (fun i => (S.pow I i).vol) u (𝓝 1) := by
  simpa [Spool.pow] using h.vol.pow (Fintype.card I)

theorem light_powerMask :
    (σ.powerMask S c).Light u where
  good := h.good_many c
  full := by
    have ht : Tendsto (fun p => (S.pow I p.1).vol) (plusJ u).toFilter (𝓝 1) :=
      (h.vol_pow S I).comp tendsto_uSum_fst
    have hl := ht.sub (h.len_many c)
    rw [sub_self] at hl
    exact hl
  mom := h.mom_many c

variable (E : T.External)

theorem good_wordMask : (σ.wordMask S c E).Good :=
  fun i j => h.good_run c _ i j

theorem tr_wordMask (z) :
    (σ.wordMask S c E).tr z = σ.wordMask S (fun k => (c k).tr z) E :=
  Mask.ext fun i j => h.tr_run c _ z i j

theorem pure_wordMask {f : Facet} (hc : ∀ k, (c k).mode = f) :
    (σ.wordMask S c E).Pure f where
  ver hf i j := h.ver_run c _ (hf ▸ hc) i j
  hor hf i := by
    have ht := tendsto_const_nhds.sub (h.hor_run c (E.fin (forget i)) (hf ▸ hc) i)
      (a := (S.raw I E i).vol)
    change Tendsto _ _ (𝓝 ((S.raw I E i).vol - (S.raw I E i).vol)) at ht
    rw [sub_self] at ht
    exact ht

theorem zero_wordMask (f : Facet) :
    σ.wordMask S (plains f (0 : QCol I)) E = .blank A _ :=
  Mask.ext fun i j => h.zero_run _ _ (fun _ => rfl) i j

theorem light_wordMask [Mold.Laws] [U.Exact] (hu : U.Ultra u) :
    (σ.wordMask S c E).Light u := by
  have he := hu.tendsto_vol_one (S.externalLink E)
  refine ⟨h.good_wordMask S c E, ?_, h.mom_run c (Y := fun i => E.fin (forget i)) he⟩
  have ht : Tendsto (fun p => (S.raw I E p.1).vol) (plusJ u).toFilter (𝓝 (P.F.obj E.lim).vol) := by
    have hp := (h.vol_pow S I).mul he
    rw [one_mul] at hp
    simp only [Spool.raw, TensorVol.vol_tens]
    exact hp.comp tendsto_uSum_fst
  have hl := ht.sub (h.len_run c (Y := fun i => E.fin (forget i)) he)
  rw [sub_self] at hl
  exact hl

end Basic
end Scan
end OAI.NumberTheory.BSD.C10
