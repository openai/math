module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Zonal
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.ZoneOps
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Subdivision
public import OAI.NumberTheory.BSD.RADCOM.Cat.Projector
import OAI.NumberTheory.BSD.RADCOM.Tactic.Chase

/-! # Zonal structure from a system of cuts on tapes

Given additive cuts of the right charges preserved by down, first
build projectors on the tapes. These commute down the tower,
so act centrally on all local objects.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

structure TapeCuts (W : Coh) [W.Here] where
  cut {r : RP} (S : Zone r) (h : ℝ) : W.C.Cut
  le {r h} : 0 ≤ h → ∀ S : Zone r, cut S h ≤ ((W.place r).tape h).full
  sup {r h} : 0 ≤ h → ∀ S T : Zone r, cut (S ⊔ T) h = cut S h ⊔ cut T h
  charge {r h} : 0 ≤ h → ∀ S : Zone r, W.charge (cut S h) = S.weight * h
  down {r h k} : 0 ≤ h → h ≤ k → ∀ S : Zone r,
    ((W.place r).down k h 1).map (cut S k) ≤ cut S h

namespace TapeCuts

variable {W : Coh} [W.Here] (C : W.TapeCuts) {r : RP}
variable {h k : ℝ}

lemma mono (p : 0 ≤ h) {S T : Zone r} (e : S ≤ T) :
    C.cut S h ≤ C.cut T h := by
  have k := C.sup p S T
  rw [sup_eq_right.mpr e] at k
  exact sup_eq_right.mp k.symm

private lemma eq_of_charge (p : 0 ≤ h) {U V : W.C.Cut}
    (v : V ≤ ((W.place r).tape h).full) (h : U ≤ V)
    (e : W.charge U = W.charge V) : U = V := by
  have t := (W.place r).tor_tape p
  exact W.eq_of_charge_le h v (by rw [t.cut v, t.cut (h.trans v)]) e.ge

lemma inf (p : 0 ≤ h) (S T : Zone r) :
    C.cut (S ⊓ T) h = C.cut S h ⊓ C.cut T h := by
  apply eq_of_charge p (inf_le_left.trans (C.le p S))
    (le_inf (C.mono p inf_le_left) (C.mono p inf_le_right))
  have val := W.charge.val (C.cut S h) (C.cut T h)
  rw [← C.sup p, C.charge p, C.charge p, C.charge p,
    ← add_mul, ← Zone.weight_val, add_mul] at val
  rw [C.charge p]
  exact add_right_cancel val.symm

lemma bot (p : 0 ≤ h) : C.cut (⊥ : Zone r) h = ⊥ :=
  (eq_of_charge p (C.le p _) bot_le (by simp [C.charge p])).symm

lemma top (p : 0 ≤ h) : C.cut (⊤ : Zone r) h = ((W.place r).tape h).full :=
  eq_of_charge p le_rfl (C.le p _) (by simp [C.charge p, (W.place r).d_tape p])

lemma disjoint (p : 0 ≤ h) (S : Zone r) :
    Disjoint (C.cut S h) (C.cut Sᶜ h) := by
  rw [disjoint_iff, ← C.inf p, inf_compl_eq_bot, C.bot p]

lemma total (p : 0 ≤ h) (S : Zone r) :
    C.cut S h ⊔ C.cut Sᶜ h = ((W.place r).tape h).full := by
  rw [← C.sup p, sup_compl_eq_top, C.top p]

def proj (S : Zone r) (h : ℝ) : W.C.Arr :=
  ((W.place r).tape h).project (C.cut S h) (C.cut Sᶜ h)

lemma proj_on (S : Zone r) (h : ℝ) :
    C.proj S h :ₒ (W.place r).tape h ⟶ (W.place r).tape h := by
  unfold proj; wt

lemma projOn (p : 0 ≤ h) (S : Zone r) :
    (C.proj S h).ProjOn ((W.place r).tape h) (C.cut S h) :=
  Ob.projOn_project (C.disjoint p S) (C.total p S)

lemma ker (p : 0 ≤ h) (S : Zone r) :
    (C.proj S h).ker = C.cut Sᶜ h :=
  Ob.ker_project (C.disjoint p S) (C.total p S)

end TapeCuts

namespace Place
variable {W : Coh} [W.Strict] (v : W.Place) {h : ℝ}
variable {f g : W.C.Arr}

lemma tape_endo_mul_comm (hf : f :ₒ v.tape h ⟶ v.tape h) (a : W.C.Arr) :
    f * a = a * f :=
  Arr.mul_comm_of_central (by rw [hf.src]; exact v.central_tape _)
    (by rw [hf.tgt]; exact v.central_tape _) _

lemma tape_endo_mul_id (p : 0 ≤ h) (hf : f :ₒ v.tape h ⟶ v.tape h) :
    f * (v.tape h).id = f := by
  rw [v.tape_endo_mul_comm hf]
  exact (v.killed_tape p).redArr_eq (v.killed_tape p) hf

lemma tape_comp (p : 0 ≤ h) (hf : f :ₒ v.tape h ⟶ v.tape h)
    (hg : g :ₒ v.tape h ⟶ v.tape h) :
    f ⊚ g = f * g := by
  rw [Arr.mul_eq_comp,hg.tgt,hf.src,v.tape_endo_mul_id p hf,
    ← v.tape_endo_mul_comm hg,v.tape_endo_mul_id p hg]

lemma tape_comm (p : 0 ≤ h) (hf : f :ₒ v.tape h ⟶ v.tape h)
    (hg : g :ₒ v.tape h ⟶ v.tape h) :
    f ⊚ g = g ⊚ f := by
  rw [v.tape_comp p hf hg,v.tape_comp p hg hf,v.tape_endo_mul_comm hf]

lemma tape_proj_unique (p : 0 ≤ h) {U}
    (hf : f.ProjOn (v.tape h) U) (hg : g.ProjOn (v.tape h) U) : f = g :=
  (hg.absorb hf le_rfl).symm.trans
    ((v.tape_comm p hg.toOn hf.toOn).trans (hf.absorb hg le_rfl))

end Place

namespace TapeCuts

variable {W : Coh} [W.Here] (C : W.TapeCuts) {r : RP}
variable {h k : ℝ}

lemma proj_top (p : 0 ≤ h) :
    C.proj (⊤ : Zone r) h = ((W.place r).tape h).id :=
  (W.place r).tape_proj_unique p (C.projOn p _) (by rw [C.top p]; exact Ob.projOn_id _)

lemma proj_bot (p : 0 ≤ h) :
    C.proj (⊥ : Zone r) h = ((W.place r).tape h).zero ((W.place r).tape h) :=
  (W.place r).tape_proj_unique p (C.projOn p _) (by rw [C.bot p]; exact Ob.projOn_zero _)

lemma proj_inf (p : 0 ≤ h) (S T : Zone r) :
    C.proj (S ⊓ T) h = C.proj S h ⊚ C.proj T h := by
  apply (W.place r).tape_proj_unique p (C.projOn p _)
  rw [C.inf p]
  apply (C.projOn p S).comp (C.projOn p T)
  have t := (C.projOn p T).toProj
  rw [← (C.projOn p T).im]
  exact ((t.intertwine_iff t (C.proj_on S h)).mp
    ((W.place r).tape_comm p (C.proj_on S h) (C.proj_on T h))).1

lemma proj_sup (p : 0 ≤ h) {S T : Zone r} (d : Disjoint S T) :
    C.proj (S ⊔ T) h = C.proj S h + C.proj T h := by
  apply (W.place r).tape_proj_unique p (C.projOn p _)
  rw [C.sup p]
  apply (C.projOn p S).add (C.projOn p T)
  · rw [C.ker p]
    exact C.mono p (le_compl_iff_disjoint_right.mpr d.symm)
  · rw [C.ker p]
    exact C.mono p (le_compl_iff_disjoint_right.mpr d)

lemma down_proj (p : 0 ≤ h) (le : h ≤ k) (S : Zone r) :
    (W.place r).down k h 1 ⊚ C.proj S k = C.proj S h ⊚ (W.place r).down k h 1 := by
  have t := (W.place r).down_on p le 1
  rw [Place.red_one, Place.red_one] at t
  have q := p.trans le
  rw [(C.projOn q S).intertwine_iff (C.projOn p S).toProj t,
    (C.projOn q S).im,(C.projOn p S).im,C.ker p,C.ker q]

  exact ⟨C.down p le _, C.down p le _⟩

variable {A B : W.C.Ob}

lemma proj_mul_on (a : (W.place r).Killed h A) (S : Zone r) :
    C.proj S h * A.id :ₒ A ⟶ A := by
  have o := (C.proj_on S h).mul (show A.id :ₒ A ⟶ A from by wt)
  rw [show (W.place r).tape h * A = A from a.red_eq] at o
  exact o

lemma proj_mul_eq (a : (W.place r).Killed h A) (le : h ≤ k) (S : Zone r) :
    C.proj S k * A.id = C.proj S h * A.id := by
  have t := (W.place r).down_on a.nonneg le 1
  rw [Place.red_one, Place.red_one] at t
  have d : (W.place r).down k h 1 * A.id = A.id := by
    rw [Place.down,a.reduce_mul_id,(a.of_le le).red_mul_eq,one_mul]
  have ok := C.proj_on S k
  have oh := C.proj_on S h
  have eq := congrArg (· * A.id) (C.down_proj a.nonneg le S)
  rwₒ [Arr.comp_mul_id,Arr.comp_mul_id,d] at eq
  chase only [eq,C.proj_mul_on a S,C.proj_mul_on (a.of_le le) S]

open Classical in
def action (S : Zone r) (A : W.C.Ob) : W.C.Arr :=
  if a : (W.place r).Local A then C.proj S a.choose * A.id else A.id

lemma action_on (S : Zone r) (A : W.C.Ob) : C.action S A :ₒ A ⟶ A := by
  unfold action
  split
  · rename_i a
    exact C.proj_mul_on a.choose_spec S
  · wt

lemma action_eq (a : (W.place r).Killed h A) (S : Zone r) :
    C.action S A = C.proj S h * A.id := by
  rw [action, dite_eq_left a.isLocal]
  rcases le_total h a.isLocal.choose with e|e
  · exact C.proj_mul_eq a e S
  · exact (C.proj_mul_eq a.isLocal.choose_spec e S).symm

lemma action_tape (p : 0 ≤ h) (S : Zone r) :
    C.action S ((W.place r).tape h) = C.proj S h := by
  rw [C.action_eq ((W.place r).killed_tape p)]
  exact (W.place r).tape_endo_mul_id p (C.proj_on S h)

lemma action_natural {f : W.C.Arr} (S : Zone r) (a : (W.place r).Local A)
    (b : (W.place r).Local B) (hf : f :ₒ A ⟶ B) :
    C.action S B ⊚ f = f ⊚ C.action S A := by
  obtain ⟨h,a,b⟩ := a.common b
  rw [C.action_eq a,C.action_eq b]
  have o := C.proj_on S h
  have k : ((W.place r).tape h).id * f = f := a.redArr_eq b hf
  refine Eq.trans (b := C.proj S h * f) ?_ ?_
  · conv_rhs => rw [Arr.mul_eq_comp, hf.tgt, o.src, k]
  · conv_lhs => rw [Arr.mul_eq_comp', hf.src, o.tgt, k]

def kit : W.ZoneKit where
  pr := C.action
  on := C.action_on
  natural := C.action_natural
  left S a B := by
    obtain ⟨h,a⟩ := a
    rw [C.action_eq (a.mul_right B), C.action_eq a, Tensor.id_mul, mul_assoc]
  right {r _} S b A := by
    obtain ⟨h,b⟩ := b
    rw [C.action_eq (b.mul_left A), C.action_eq b, Tensor.id_mul, ← mul_assoc,
      (W.place r).tape_endo_mul_comm (C.proj_on S h), mul_assoc]
  top {r A} a := by
    obtain ⟨h,a⟩ := a
    rw [C.action_eq a, C.proj_top a.nonneg, ← Tensor.id_mul]
    exact congrArg Ob.id a.red_eq
  bot {r A} a := by
    obtain ⟨h,a⟩ := a
    rw [C.action_eq a, C.proj_bot a.nonneg, Arr.zero_mul_arr]
    simp [show (W.place r).tape h * A = A from a.red_eq]
  inf S T a := by
    obtain ⟨h,a⟩ := a
    rw [C.action_eq a, C.action_eq a, C.action_eq a, C.proj_inf a.nonneg]
    exact Arr.comp_mul_id ((C.proj_on T h).tgt.trans (C.proj_on S h).src.symm) _
  sup {_ _ S T} a d := by
    obtain ⟨h,a⟩ := a
    have s := C.proj_on S h
    have t := C.proj_on T h
    rwₒ [C.action_eq a, C.action_eq a, C.action_eq a, C.proj_sup a.nonneg d, Arr.add_mul_arr]
  charge_tape S _ p := by rw [C.action_tape p,(C.projOn p S).im,C.charge p]

lemma kit_tape_im (p : 0 ≤ h) (S : Zone r) :
    (C.kit.pr S ((W.place r).tape h)).im = C.cut S h := by
  change (C.action _ _).im = _
  rw [C.action_tape p,(C.projOn p S).im]

end TapeCuts
end OAI.NumberTheory.BSD.RADCOM.Coh
