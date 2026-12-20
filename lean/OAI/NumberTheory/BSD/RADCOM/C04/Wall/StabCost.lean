module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Ray
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.StabBuild
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Subsys

/-!
# Stabilization of a strip quotient
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WallRep
open Sheet Sheet.Arr Sheet.Ob Filter
namespace Stab

variable {J : Type} {C : Sheet} {W V Z : WallRep C J} {D : WallDom}
  {A B H : HMat ℕ} {p q r : Wall J} {f g : HMat ℕ → C.Arr}
  {x z : ℕ → HMat ℕ → C.Arr} {Y : HMat ℕ → C.Ob}
  {T : Tower} {P : HMat ℕ → Prop} {m : MarkMap T C}
variable {ℓ : C.LocLen} {U : HMat ℕ → C.Cut}
  {v : QRow ℕ} {a c t b : ℝ}

/-- Along a ray, length profiles of the object and a cut. -/
structure Pair (W : WallRep C J) (D : WallDom) (ℓ : C.LocLen)
    (U : HMat ℕ → C.Cut) (v : QRow ℕ) (t : ℝ) (A : HMat ℕ) (a c : ℝ) : Prop where
  profile : W.Profile D ℓ A v a c
  len (b : ℝ) : D.Scalar b → ℓ (U (A+b • v.sq)) = c * max (a+b-t) 0

theorem Pair.shift (g : Pair W D ℓ U v t A a c) (dc : D.Closed) (hb : D.Scalar b) :
    Pair W D ℓ U v t (A+b • v.sq) (a+b) c where
  profile := g.profile.add dc hb
  len _ h := by rw [add_assoc, ← add_smul, g.len _ (dc.add hb h), add_assoc]

/-- Cost assumptions for a strip quotient. -/
structure Cost (W : WallRep C J) (D : WallDom) (ℓ : C.LocLen)
    (U : HMat ℕ → C.Cut) (r : Wall J) (t : ℝ) : Prop where
  dc : D.Closed
  loc : W.IsLocal D ℓ
  l : W.Laws D
  cv : W.Cover D
  sub : W.Subsys D U
  hr : D.Step r
  pos : 0 < r.t
  comap {A : HMat ℕ} : D.Valid A → (W.d r A).comap (U (A+r.wt)) = U A
  pair {A : HMat ℕ} : D.Valid A → ∃ a c, Pair W D ℓ U r.v t A a c

variable [C.Coker]

namespace Cost
variable (h : Cost W D ℓ U r t)
include h

theorem locQ : (W.quot U).IsLocal D ℓ :=
  fun _ hA => (h.loc hA).quot _

theorem lQ : (W.quot U).Laws D := h.l.quot h.dc h.sub

theorem cvQ : (W.quot U).Cover D := h.cv.quot h.dc h.l.typed h.sub

theorem monoQ (hA : D.Valid A) : ((W.quot U).d r A).Mono :=
  mono_quotMap (h.comap hA)

theorem late (hA : D.Valid A) (g : Pair W D ℓ U r.v t A a c) :
    ∀ᶠ n in atTop, ℓ.obj ((W.quot U).X (stage r A n)) = c * t := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ((max t 0 - a) / r.t))] with n hn
  have a0 := valid h.dc h.hr hA n
  have le : max t 0 ≤ a + n • r.t := by
    rw [nsmul_eq_mul]
    exact sub_le_iff_le_add'.mp ((div_le_iff₀ h.pos).mp hn)
  obtain ⟨u,w⟩ := max_le_iff.mp le
  have sn := h.dc.nsmul h.hr.scalar n
  rw [quot_X, ℓ.obj_quot (h.loc a0) (h.sub.le a0), stage, add_comm, Wall.wt, ← smul_assoc,
      g.profile _ sn, g.len _ sn, max_eq_left w, max_eq_left (sub_nonneg.mpr u)]
  ring

theorem exists_stable [ℓ.Strict] : ∃ V x, Stable (W.quot U) D r V x :=
  exists_of_len h.dc h.hr h.locQ h.lQ (fun _ => h.monoQ)
    (fun _ hA => let ⟨_,_,g⟩ := h.pair hA; ⟨_, h.late hA g⟩)

end Cost

def unit (W : WallRep C J) (U : HMat ℕ → C.Cut)
    (x : ℕ → HMat ℕ → C.Arr) (A : HMat ℕ) : C.Arr :=
  x 0 A ⊚ W.proj U A

namespace Cost

variable (h : Cost W D ℓ U r t) (sv : Stable (W.quot U) D r V x)
include h sv

theorem locV : V.IsLocal D ℓ := sv.isLocal h.locQ

theorem lv : V.Laws D := sv.laws h.lQ

theorem cvV : V.Cover D := sv.cover h.cvQ

theorem len (hA : D.Valid A) (g : Pair W D ℓ U r.v t A a c) :
    ℓ.obj (V.X A) = c * t :=
  sv.len h.locQ hA (h.late hA g)

theorem hom : W.Hom D V (unit W U x) :=
  (h.sub.proj h.l.typed).trans sv.initial

theorem ker (hA : D.Valid A) : (unit W U x A).ker = U A := by
  have := (h.sub.proj h.l.typed).on hA
  have := sv.initial.on hA
  have m := sv.mono h.lQ.typed (fun _ => h.monoQ) hA 0
  rwₒ [unit, m.ker_comp, WallRep.proj, ker_proj (h.sub.le hA)]

theorem epi (hA : D.Valid A) :
    ∀ᶠ n : ℕ in atTop, (unit W U x (A + n • r.wt)).Epi := by
  filter_upwards [sv.stabilize.iso hA] with n i
  have b : D.Valid (A + n • r.wt) := by rw [add_comm]; exact sv.valid hA n
  have := sv.initial.on b
  have := (h.sub.proj h.l.typed).on b
  unfold unit
  refine i.epi.comp ?_ (by wt)
  exact epi_proj ..

theorem mark [T.BasicLaws] (pc : D.MarkClosed P)
    (ml : W.MarkLaws D P m) (mc : W.MarkCover D P m) (st : m.Stable D P U) :
    ∃ m', V.MarkLaws D P m' ∧ V.MarkCover D P m' ∧ m.Intertwine D P m' (unit W U x) := by
  obtain ⟨m',l',i,c,-⟩ := sv.marker pc (ml.quot h.dc pc h.l.typed h.sub st)
  exact ⟨m', l', c (mc.quot pc h.l.typed ml.typed h.sub st),
    (ml.typed.proj st).trans i⟩

theorem inverts [ℓ.Strict] (hp : D.Step p) (e : p.v = r.v)
    (clean : ∀ ⦃A⦄, D.Valid A → (W.d p A).comap (U (A+p.wt)) = U A) :
    V.Inverts D p := by
  intro A hA
  apply sv.iso_step h.lQ.typed hp hA
  apply late_iso h.dc h.hr h.locQ h.lQ.typed hp (fun _ a => mono_quotMap (clean a)) hA
  obtain ⟨a,c,g⟩ := h.pair hA

  have g' : Pair W D ℓ U r.v t (A+p.wt) (a+p.t) c := by
    rw [Wall.wt, e]; exact g.shift h.dc hp.scalar
  filter_upwards [h.late hA g, h.late (h.dc.step hA hp) g'] with _ e e'
  exact e.trans e'.symm

theorem zero (hp : D.Step p) (le : ∀ ⦃A⦄, D.Valid A → W.im p A ≤ U A)
    (hA : D.Valid A) :
    V.d p A = (V.X A).zero (V.X (A+p.wt)) := by
  apply sv.zero hp _ hA
  intro B b
  have d := h.dc.step b hp
  have j := h.sub.proj h.l.typed
  rw [eq_zero_iff_im (h.lQ.on b hp), ← im_at,
      ← j.map_im h.dc h.lQ.typed d hp (epi_proj ..)]
  have := j.on d
  have := h.l.im_le h.dc d hp
  rwₒ [Arr.map_eq_bot_iff, WallRep.proj, ker_proj (h.sub.le d)]
  exact le d

end Cost
end Stab
end OAI.NumberTheory.BSD.RADCOM.WallRep
