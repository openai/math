module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Period
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Subdivision
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.DepthBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.LawMap

/-!
# Crossing maps

At every good prime and nonnegative duration the allowed crossings on
slots give a system of quotients in reduction. These maps are determined
by commutation with evaluation and radices. The RF axiom gives existence
on a tail; extend backwards via an other-prime radix. Natural even with
respect to morphisms of the reduced diagrams only.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table

open Arr Filter

variable {W : Coh} [W.Here] {F F' : W.C.RF} {P : GoodSet}
  {p : Nat.Primes} {d e : ℝ} {A B C : Box} {m m' : ℝ → W.C.Arr}

local notation "v" => W.place p
local notation "R" => Ob.tensorLeft (Coh.Place.tape v d)

namespace IsCross

theorem hom (h : F.IsCross p d B A m) :
    ((R).table (F.slot B)).IsHom ((R).table (F.slot A)) m :=
  isHom_radial h.on h.rad

theorem comp (h : F.IsCross p d B A m) (h' : F.IsCross p d C B m') :
    F.IsCross p d C A (fun w ↦ m w ⊚ m' w) where
  on w := by wt
  eval w := by rw [comp_assoc, h'.eval, h.eval]
  rad := (h.hom.comp h'.hom).rad

theorem ker (h : F.IsCross p d B A m) (w : ℝ) :
    ((v).redArr d (F.eval B w)).ker ≤ ((v).redArr d (F.eval A w)).ker := by
  rw [← h.eval]; exact ker_le_ker_comp ..

theorem red (h : F.IsCross p d B A m) (hv : F.Valid) (he : 0 ≤ e) (le : e ≤ d) :
    F.IsCross p e B A (fun w ↦ (v).redArr e (m w)) where
  on w := by
    have := (v).redArr_on e (h.on w)
    rwa [(v).red_red_of_le he le, (v).red_red_of_le he le] at this
  eval w := by
    rwₒ [← (v).redArr_redArr_of_le he le (F.eval B w), ← (v).redArr_comp,
      h.eval, (v).redArr_redArr_of_le he le]
  rad q s t := by
    rwₒ [← (v).redArr_redArr_of_le he le ((F.slot B).rad ..), ← (v).redArr_comp,
      h.rad, (v).redArr_comp, (v).redArr_redArr_of_le he le]

end IsCross

theorem RFLaws.isCross_res (h : F.RFLaws P) (p : Nat.Primes) (d : ℝ) (a : A ≤ B) :
    F.IsCross p d B A (fun w ↦ (W.place p).redArr d (F.res B A w)) where
  on w := by wt
  eval w := by rwₒ [← (W.place p).redArr_comp, h.res_eval a]
  rad q s t := by rwₒ [← (W.place p).redArr_comp, (h.res_hom B A).rad, (W.place p).redArr_comp]

namespace PeriodRF
variable (h : F.PeriodRF P)
include h

theorem eval_red_hom (B : Box) :
    ((R).table F.tape).IsHom ((R).table (F.slot B)) (fun w ↦ (v).redArr d (F.eval B w)) :=
  (h.eval_hom B).map R h.valid.tape (h.valid.slot B)

variable (hp : p ∈ P) (hd : 0 ≤ d)
include hp hd

theorem exists_isCross
    (k : ∀ᶠ w in atTop, ((v).redArr d (F.eval B w)).ker ≤ ((v).redArr d (F.eval A w)).ker) :
    ∃ m, F.IsCross p d B A m := by
  obtain ⟨q,hq,ne⟩ := P.exists_mem_ne p
  obtain ⟨m,hm,ev⟩ := (h.isoRad hp A hq ne.symm hd).factor
    ((h.slot_laws B).map R) ((h.slot_laws A).map R)
    (h.eval_red_hom B) (h.eval_red_hom A) (h.eventually_epi_red_eval hp B hd) k
  exact ⟨m,hm.on,ev,hm.rad⟩

theorem cross_unique (hm : F.IsCross p d B A m) : F.cross p d B A = m := by
  have ex : ∃ m, F.IsCross p d B A m := ⟨m,hm⟩
  rw [cross, dite_eq_left ex]
  exact (h.tailSep hp A hd).ext_cancel ex.choose_spec.hom hm.hom
    (h.eval_red_hom B) (h.eventually_epi_red_eval hp B hd)
    (fun w ↦ (ex.choose_spec.eval w).trans (hm.eval w).symm)

theorem cross_of_le (a : A ≤ B) (w) :
    F.cross p d B A w = (v).redArr d (F.res B A w) :=
  congrFun (h.cross_unique hp hd (h.isCross_res p d a)) _

theorem cross_self (B) (w) : F.cross p d B B w = ((v).red d (F.S B w)).id := by
  rw [h.cross_of_le hp hd le_rfl, h.res_self, (v).redArr_id]

end PeriodRF

namespace WeakRF
variable (h : F.WeakRF P) (hp : p ∈ P) (hd : 0 ≤ d) (x : Box.Cross p d B A)
include h hp hd x

theorem isCross : F.IsCross p d B A (F.cross p d B A) := by
  have ex : ∃ m, F.IsCross p d B A m := by
    rcases x.factor with le | ⟨C,le,a⟩
    · exact ⟨_,h.isCross_res p d le⟩
    · obtain ⟨_,hm⟩ := h.exists_isCross hp hd (h.crossing hp hd a)
      exact ⟨_,hm.comp (h.isCross_res p d le)⟩
  exact h.cross_unique hp hd ex.choose_spec ▸ ex.choose_spec

theorem epi_cross (w : ℝ) : (F.cross p d B A w).Epi := by
  obtain ⟨q,hq,ne⟩ := P.exists_mem_ne p
  have hx := h.isCross hp hd x
  refine hx.hom.epi_of_tail ((h.valid.slot B).map _) ((h.valid.slot A).map _)
    (h.isoRad hp B hq ne.symm hd) (h.isoRad hp A hq ne.symm hd) ?_ w
  exact (h.eventually_epi_red_eval hp A hd).mono fun u he ↦ Epi.of_comp ((hx.eval u).symm ▸ he)

theorem cross_comp (y : Box.Cross p d C B) (w : ℝ) :
    F.cross p d B A w ⊚ F.cross p d C B w = F.cross p d C A w :=
  congrFun (h.cross_unique hp hd ((h.isCross hp hd x).comp (h.isCross hp hd y))).symm _

/-- Naturality even for morphisms of the reduced diagrams. -/
theorem cross_nat_red
    {P' : GoodSet} (h' : F'.WeakRF P') (hp' : p ∈ P') {g : SlotV → W.C.Arr}
    (hg : ((R).table F).IsHom ((R).table F') g) (w : ℝ) :
    g (.slot A w) ⊚ F.cross p d B A w = F'.cross p d B A w ⊚ g (.slot B w) := by
  have hx := h.isCross hp hd x
  have hx' := h'.isCross hp' hd x
  refine congrFun ((h'.tailSep hp' A hd).ext_cancel
    ((hg.slot A).comp hx.hom) (hx'.hom.comp (hg.slot B))
    (h.eval_red_hom B) (h.eventually_epi_red_eval hp B hd) ?_) w
  intro u
  have ev (J) : g (.slot J u) ⊚ (v).redArr d (F.eval J u) =
      (v).redArr d (F'.eval J u) ⊚ g (.tape u) := hg.eval J u
  rw [comp_assoc, hx.eval, ev, comp_assoc, ev, ← comp_assoc, hx'.eval]

theorem cross_nat (h' : F'.WeakRF P) {g : SlotV → W.C.Arr}
    (hg : F.IsHom F' g) (w : ℝ) :
    (v).redArr d (g (.slot A w)) ⊚ F.cross p d B A w =
      F'.cross p d B A w ⊚ (v).redArr d (g (.slot B w)) :=
  h.cross_nat_red hp hd x h' hp (hg.map R h.valid h'.valid) w

omit hd

theorem red_cross (he : 0 ≤ e) (le : e ≤ d) (w : ℝ) :
    (v).redArr e (F.cross p d B A w) = F.cross p e B A w :=
  congrFun (h.cross_unique hp he
    ((h.isCross hp (he.trans le) x).red h.valid he le)).symm _

theorem down_cross (he : 0 ≤ e) (le : e ≤ d) (w : ℝ) :
    (v).down d e (F.S A w) ⊚ F.cross p d B A w =
      F.cross p e B A w ⊚ (v).down d e (F.S B w) := by
  rwₒ [(v).down_nat (A := F.S B w), h.red_cross hp x he le]

theorem up_cross (he : 0 ≤ e) (le : e ≤ d) (w : ℝ) :
    (v).up e d (F.S A w) ⊚ (v).shiftArr (e-d) (F.cross p e B A w) =
      F.cross p d B A w ⊚ (v).up e d (F.S B w) := by
  rwₒ [← h.red_cross hp x he le, (v).up_nat (A := F.S B w) he le]

end WeakRF
end OAI.NumberTheory.BSD.RADCOM.Sheet.Table
