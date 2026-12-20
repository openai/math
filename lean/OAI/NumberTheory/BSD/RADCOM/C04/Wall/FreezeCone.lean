module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Freeze
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.StabCone

/-!
# The padding resolution of a freeze
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WallRep
open Sheet Sheet.Arr Sheet.Ob Filter
namespace Stab

variable {J : Type} {C : Sheet} {W V Z : WallRep C J} {D : WallDom}
  {A B H : HMat ℕ} {p q r : Wall J} {f g : HMat ℕ → C.Arr}
  {x z : ℕ → HMat ℕ → C.Arr} {Y : HMat ℕ → C.Ob}
  {T : Tower} {P : HMat ℕ → Prop} {m : MarkMap T C}

/-- An arrow to a target killing the given wall, with choice of alternate. -/
structure Target (W : WallRep C J) (D : WallDom) (p r : Wall J)
    (V : WallRep C J) (f : HMat ℕ → C.Arr) : Prop extends W.Hom D V f where
  dc : D.Closed
  hp : D.Step p
  hr : D.Step r
  alt : p.Alt r
  l : W.Laws D
  lv : V.Laws D
  k : V.Kills D p

/-- A freeze with choice of unit alternate. -/
structure FT (W : WallRep C J) (D : WallDom) (p r : Wall J)
    (V : WallRep C J) (f : HMat ℕ → C.Arr) : Prop extends Target W D p r V f where
  fz : W.Freeze D p V f
  unit : r.wt = p.v.sq

theorem with_freeze [Nontrivial J] (fz : W.Freeze D p V f)
    (dc : D.Closed) (hp : D.Step p) (l : W.Laws D) (lv : V.Laws D) :
    ∃ r, FT W D p r V f := by
  obtain ⟨r,hr,alt,e⟩ := hp.exists_alt dc.one zero_le_one
  exact ⟨r, ⟨fz.toHom, dc, hp, hr, alt, l, lv, fz.kills⟩, fz, by simp [Wall.wt, e, alt.1]⟩

def padded (V : WallRep C J) (f : HMat ℕ → C.Arr) (r : Wall J) (n : ℕ) (A : HMat ℕ) : C.Arr :=
  (V.d (n • r) A).inv ⊚ f (stage r A n)

namespace Target
variable (h : Target W D p r V f)
include h

theorem stage_valid (hA : D.Valid A) (n : ℕ) :
    D.Valid (stage r A n) :=
  valid h.dc h.hr hA n

theorem raise_iso (n : ℕ) :
    V.Iso D (V.shift (n • r.wt)) (V.d (n • r)) := by
  rw [← Wall.wt_smul]
  have hs := h.dc.step_nsmul h.hr n
  exact ⟨h.lv.dHom hs, fun a => h.k.alt hs h.alt a⟩

theorem raise_t (n : ℕ) (hA : D.Valid A) :
    V.d (n • r) A :ₒ V.X A ⟶ V.X (stage r A n) :=
  (h.raise_iso n).on hA

theorem pad_hom (n : ℕ) :
    (W.shift (n • r.wt)).Hom D V (padded V f r n) :=
  (h.toHom.shift (Stab.shift h.dc h.hr n)).trans
    ((h.raise_iso n).symm h.dc h.lv.typed
      (h.lv.typed.shift (Stab.shift h.dc h.hr n))).toHom

theorem padded_ker (hA : D.Valid A) (n : ℕ) :
    (padded V f r n A).ker = (f (stage r A n)).ker := by
  have := h.raise_t n hA
  have := h.on (h.stage_valid hA n)
  exact ((h.raise_iso n).iso hA).inv.mono.ker_comp (by wt)

theorem padded_raise (hA : D.Valid A) (n : ℕ) :
    V.d (n • r) A ⊚ padded V f r n A = f (stage r A n) := by
  have := h.raise_t n hA
  have := h.on (h.stage_valid hA n)
  rwₒ [padded, ← comp_assoc, ((h.raise_iso n).iso hA).comp_inv, id_comp]

theorem padded_initial (hA : D.Valid A) :
    padded V f r 0 A = f A := by
  have e := h.padded_raise hA 0
  rw [h.lv.zero hA (h.dc.step_nsmul h.hr 0) (by simp),
    id_comp ((h.pad_hom 0).on hA).2, stage_zero] at e
  exact e

theorem natural :
    Natural W D r V (padded V f r) where
  typed := h.lv.typed
  comm a b n := (h.pad_hom n).comm a b
  cone {A} hA := by
    refine ⟨fun n => (h.pad_hom n).on hA, fun n => ?_⟩
    have := (h.pad_hom n).on hA
    have := (h.pad_hom (n+1)).on hA
    have := h.raise_t (n+1) hA
    apply ((h.raise_iso (n+1)).iso hA).mono.cancel (by wt) (by wt)
    have s : (n+1) • r = n • r + r := Wall.ext rfl rfl (succ_nsmul r.t n)
    rw [← comp_assoc, h.padded_raise hA, stage_succ, h.comm (h.stage_valid hA n) h.hr,
      s, h.lv.add hA (h.dc.step_nsmul h.hr n) h.hr ⟨rfl,rfl⟩,
      comp_assoc, h.padded_raise hA, Wall.wt_smul, add_comm A]
    rfl

theorem padded_le (hA : D.Valid A) (n : ℕ) :
    W.im p (stage r A n) ≤ (padded V f r n A).ker := by
  have a := h.stage_valid hA n
  have := h.on a
  have := h.l.im_le h.dc a h.hp
  rwₒ [h.padded_ker hA, ← Arr.map_eq_bot_iff]
  exact bot_unique ((h.toHom.map_im_le h.dc a h.hp).trans_eq (h.k.im_bot h.dc h.hp a))

end Target

namespace FT
variable (h : FT W D p r V f)
include h

theorem resolution : Resolution W D r V (padded V f r) where
  toNatural := h.natural
  dc := h.dc
  hr := h.hr
  epi {A} hA := by
    filter_upwards [h.fz.epi hA] with n en
    have e : (f (stage r A n)).Epi := by
      rw [stage, add_comm, h.unit]; exact en
    have := h.raise_t n hA
    have := h.on (h.stage_valid hA n)
    exact ((h.raise_iso n).iso hA).inv.epi.comp e (by wt)

theorem ker (hA : D.Valid A) (n : ℕ) :
    (padded V f r n A).ker = W.im p (stage r A n) :=
  (h.padded_ker hA n).trans (h.fz.ker (h.stage_valid hA n))

theorem lift (lz : Z.Laws D) (kz : Z.Kills D p) (g0 : W.Hom D Z g) :
    ∃ a, V.Hom D Z a ∧ ∀ ⦃A⦄, D.Valid A → a A ⊚ f A = g A := by
  have z : Target W D p r Z g := ⟨g0, h.dc, h.hp, h.hr, h.alt, h.l, lz, kz⟩
  obtain ⟨a,t,e⟩ := h.resolution.factor z.natural fun _ hA =>
    Eventually.of_forall fun n => (h.ker hA n).le.trans (z.padded_le hA n)
  exact ⟨a,t,fun _ hA => by rw [← h.padded_initial hA, e hA, z.padded_initial hA]⟩

theorem uniq {i j : HMat ℕ → C.Arr}
    (lz : Z.Laws D) (kz : Z.Kills D p)
    (hi : V.Hom D Z i) (hj : V.Hom D Z j)
    (e : ∀ ⦃A⦄, D.Valid A → i A ⊚ f A = j A ⊚ f A) :
    ∀ ⦃A⦄, D.Valid A → i A = j A :=
  h.resolution.uniq lz.typed (kz.alt h.hr h.alt) hi hj
    (fun _ hA => by rw [h.padded_initial hA, e hA])

theorem inverts (hq : D.Step q) (i : W.Inverts D q) :
    V.Inverts D q := by
  intro A hA
  apply h.resolution.iso_of_kernel h.l.typed hq hA
  refine Eventually.of_forall fun n => ?_
  have b := h.stage_valid hA n
  refine ⟨i b, ?_⟩
  have t := h.l.typed.shift (h.dc.shift hq)
  rw [h.ker hA, h.ker (h.dc.step hA hq),
    (h.l.dHom hq).map_im h.dc t b h.hp (i (h.dc.back b h.hp)).epi,
    shift_im, stage_add, add_comm]

theorem keeps (hq : D.Step q) (k : W.Kills D q) :
    V.Kills D q where
  zero hA := h.resolution.zero hq (fun _ => k.zero) hA
  alt hp alt := h.inverts hp (k.alt hp alt)

theorem mark [T.BasicLaws]
    (pc : D.MarkClosed P) (ml : W.MarkLaws D P m) :
    ∃ m', V.MarkLaws D P m' ∧ m.Intertwine D P m' f ∧
      (W.MarkCover D P m → V.MarkCover D P m') ∧
      (∀ [C.Linear KB], W.MarkLinear D m → V.MarkLinear D m') := by
  obtain ⟨m',l,c,rest⟩ := h.resolution.mark pc ml (by
    intro A H s hA hH hs
    refine Eventually.of_forall fun n => ?_
    rw [h.ker hA, h.ker (pc.valid hA hH), stage_add, add_comm, ← shift_im]
    exact (ml.markHom hH hs).map_im_le h.dc (h.stage_valid hA n) h.hp)
  refine ⟨m', l, ?_, rest⟩
  intro A H s hA hH hs
  rw [← h.padded_initial hA, ← h.padded_initial (pc.valid hA hH)]
  exact c hA hH hs

end FT
end Stab
end OAI.NumberTheory.BSD.RADCOM.WallRep
