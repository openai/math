module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.Link
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Ribbon

/-!
# Identification of the central relation from pairwise incidence

In an exact ribbon with a lace to auxiliary X of the same rank as Y.
Two routes to a central relation (a cut on Y⊞X):

* path +p: come back along a then push forward by f;
* path -n: push forward by b then come back along g.

Incidence forces inclusion of the first result into the second. But
length along the path can only increase (accounting also for kernels).
The imposed ranks then force equality, and exactness of each step, which
allows transporting degree bounds.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open Sheet OAI.NumberTheory.HeckeWeil.AR
namespace Ribbon
variable {C : Sheet} [C.Length] {S : Shell C}

structure Patch (R : Ribbon C S.F) (d : Chart S ℝ) (X : S.F)
    (RP RN : Bool → C.Cut) : Prop where
  law : d.Law
  exact : R.Exact d
  ok : S.Ok X
  rank : (S.η R.Y).rk = (S.η X).rk
  pos (p) : Lace.Pos (S.η (R.P p)) (S.η X) (R.a p).im (RP p)
  neg (n) : Lace.Neg (S.η (R.N n)) (S.η X) (R.b n).ker (RN n)
  link (p n) : Lace.Link (S.η X) (R.c p n) (RP p) (RN n)
  regP (p) : d.Reg (S.plus (R.P p) X) (RP p)
  regN (n) : d.Reg (S.plus (R.N n) X) (RN n)
  degP (p) : 0 ≤ d.deg (S.plus (R.P p) X) (RP p)
  degN (n) : 0 ≤ d.deg (S.plus (R.N n) X) (RN n)

section Ops
-- Avoid inferring shell from R.X.
variable {F : Type 1} (R : Ribbon C F)

def posBackward (X : C.Ob) (RP : Bool → C.Cut) (p : Bool) : C.Cut :=
  (R.a p ⊞ X.id).comap (RP p)

def negForward (X : C.Ob) (RN : Bool → C.Cut) (n : Bool) : C.Cut :=
  (R.b n ⊞ X.id).map (RN n)

def central (X : C.Ob) (RP : Bool → C.Cut) (p : Bool) : C.Cut :=
  (R.f p ⊞ X.id).map (R.posBackward X RP p)

end Ops

namespace Patch
variable {R : Ribbon C S.F} {d : Chart S ℝ} {X : S.F}
  {RP RN : Bool → C.Cut}
  (h : R.Patch d X RP RN) (p n : Bool)

local notation "x" => S.η X
local notation "α" => R.posBackward x RP
local notation "β" => R.negForward x RN
local notation "Γ" => R.central x RP

include h

theorem exact_a : Lace.ExactLink x (R.a p) (α p) (RP p) :=
  (h.pos p).exact (h.exact.tight_a p).on.tgt

theorem exact_b : Lace.ExactLink x (R.b n) (RN n) (β n) :=
  (h.neg n).exact (h.exact.tight_b n).on.src

theorem reg_a : d.Reg (S.plus (R.S p) X) (α p) :=
  ((h.exact_a p).reg_iff h.law h.ok (h.exact.tight_a p)).mpr (h.regP p)

theorem reg : d.Reg (S.plus R.Y X) (Γ p) :=
  (Lace.tight h.law h.ok (h.exact.tight_f p)).map h.law (h.reg_a p)

theorem link_g : Lace.Link x (R.g n) (Γ p) (β n) := by
  have aux {A B D} {f g : C.Arr} (hg : g :ₒ B ⟶ D) (hf : f :ₒ A ⟶ B) (U : C.Cut) :
      ((g ⊚ f) ⊞ (x).id).map U = (g ⊞ (x).id).map ((f ⊞ (x).id).map U) := by
    rw [← Arr.map_comp, Arr.plus_comp_plus (hf.tgt.trans hg.src.symm), Arr.id_comp] <;> rfl
  have ha := (h.exact.tight_a p).on
  have hc := h.exact.on_c p n
  rw [Lace.Link, central, ← aux (h.exact.tight_g n).on (h.exact.tight_f p).on,
    h.exact.eq, aux (h.exact.tight_b n).on (hc.comp ha), aux hc ha, (h.exact_a p).map]
  exact Arr.map_mono _ (h.link p n)

private theorem host_a : α p ≤ ((R.f p).src ⊞ x).full := by
  rw [(h.exact.tight_f p).on.src, ← S.eta_plus]
  exact h.law.le (h.reg_a p)

private theorem host : Γ p ≤ ((R.g n).src ⊞ x).full := by
  rw [(h.exact.tight_g n).on.src, ← S.eta_plus]
  exact h.law.le (h.reg p)

private theorem len_a : len (α p) = (x).rk + len (R.f p).ker := by
  have hf := (h.exact.tight_f p).on
  rw [← h.rank, ← hf.tgt, ← (h.exact.epi_f p).len_eq, Arr.len_add_ker, hf.src]
  exact (h.pos p).len_comap (h.exact.tight_a p).on

private theorem len_b : len (β n) + len (R.g n).ker = (x).rk := by
  rw [(h.exact.mono_g n).ker, Cut.len_bot, add_zero]
  exact (h.neg n).len_map (h.exact.tight_b n).on.src

theorem len_central : len (Γ p) = (x).rk := by
  have hf : Lace.Link x (R.f p) (α p) (Γ p) := le_rfl
  refine le_antisymm (((h.link_g p false).debt (h.host p _)).trans (h.len_b _).le) ?_
  exact (add_le_add_iff_right _).mp ((h.len_a p).ge.trans (hf.debt (h.host_a p)))

variable [C.Ranked]

theorem exact_f : Lace.ExactLink x (R.f p) (α p) (Γ p) := by
  refine Lace.Link.exact le_rfl (h.host_a p) ?_
  rw [h.len_central, h.len_a]

theorem exact_g : Lace.ExactLink x (R.g n) (Γ p) (β n) := by
  refine (h.link_g p n).exact (h.host p n) ?_
  rw [h.len_b, h.len_central]

theorem central_eq : Γ false = Γ p :=
  (h.exact_g false false).comap.symm.trans (h.exact_g p false).comap

theorem ker_eq :
    Lace.ker (S.η R.Y) x (Γ p) = Lace.ker (S.η (R.P p)) x (RP p) :=
  ((h.exact_f p).ker_eq (h.exact.tight_f p).on).symm.trans
    ((h.exact_a p).ker_eq (h.exact.tight_a p).on)

theorem ran_eq :
    Lace.ran (S.η R.Y) x (Γ p) = Lace.ran (S.η (R.P p)) x (RP p) :=
  ((h.exact_f p).ran_eq (h.exact.tight_f p).on).symm.trans
    ((h.exact_a p).ran_eq (h.exact.tight_a p).on)

theorem pos_bound (hp : d.deg (R.P p) (R.a p).im = 0) :
    d.d R.Y ≤ d.deg (S.plus R.Y X) (Γ false) := by
  rw [h.central_eq p]
  have hf := h.exact.tight_f p
  have ha := h.exact.tight_a p
  have h₁ := (h.exact_a p).deg h.law h.ok ha (h.reg_a p)
  have h₂ := (h.exact_f p).deg h.law h.ok hf (h.reg_a p)
  rw [ha.deg_im_mono h.law (h.exact.mono_a p)] at hp
  rw [(h.exact.mono_a p).ker, h.law.deg_bot ha.ok_src, add_zero] at h₁
  rw [h₁, hf.deg_ker_epi (h.exact.epi_f p), hp, zero_sub, ← sub_eq_add_neg] at h₂
  exact sub_nonneg.mp (h₂ ▸ h.degP p)

theorem neg_bound (hn : d.deg (R.N n) (R.b n).ker = 0) :
    0 ≤ d.deg (S.plus R.Y X) (Γ false) := by
  have hb := h.exact.tight_b n
  have hg := h.exact.tight_g n
  have h₁ := (h.exact_b n).deg h.law h.ok hb (h.regN n)
  rw [hn, add_zero] at h₁
  rw [(h.exact_g false n).deg h.law h.ok hg (h.reg false),
      (h.exact.mono_g n).ker, h.law.deg_bot hg.ok_src,
      add_zero, ← h₁]
  exact h.degN n

end Patch
end Ribbon
end OAI.NumberTheory.BSD.RADCOM.C11.Moment
