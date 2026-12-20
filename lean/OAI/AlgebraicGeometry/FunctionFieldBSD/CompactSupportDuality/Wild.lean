module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Cotype
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Grids
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Watch

/-! # The single F- and V-steps -/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence AGp OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Flat

open La Sel

variable {p : ℕ} [Fact p.Prime] {X Y X' Y' : AGp (Sp (G p))}
  {U : X.UVE} {B : Biext X Y} (P : Pulse p B U)

variable (c : Cart (baseFr p) X' X) (d : Cart (baseFr p) Y' Y)

local notation "B'" => B.base c d

open Column

variable [Syn.Cartier] [QCEt] [Crystal.AS]
  {tr : Trace p} (h : Rich tr)

include h

section

variable (e : Pocket.ExactFour d.fr.pocket (uLaw P d).pocket (cLaw P).pocket)

include e

lemma find_fr (χ : X.ratPt →+ Circ) (hχ : ∀ x, χ (c.versch.pt _ x) = 0) :
    ∃ y : HC Y 2, HCmap d.fr 2 y = 0 ∧ cap tr B.flip y = χ := by
  obtain ⟨ψ,hψ⟩ := Circ.factor (basePC U) (-χ.comp (U.p.pt _)) (by
    intro x hx
    obtain ⟨x,rfl⟩ := (exact_vup U c x).mp hx
    rw [AddMonoidHom.neg_apply, AddMonoidHom.comp_apply, vup_proj, hχ, neg_zero])
  have eval x : ψ (basePC U x) = -χ (U.p.pt _ x) := DFunLike.congr_fun hψ x
  obtain ⟨w,hw⟩ := source h ψ
  have hw' : (cLaw P).compact 1 w = 0 :=
    detect h _ (fun z => by
      rw [transpose,hw,asOp_def,eval,(U.exact _).apply_apply_eq_zero,map_zero,neg_zero])
  obtain ⟨w,rfl⟩ := (e.snd.C.exact_mid 1 w).mp hw'
  refine ⟨e.fst.C.δ (j := 2) rfl w,
    (e.fst.C.exact_left _).apply_apply_eq_zero w, AddMonoidHom.ext fun x => ?_⟩
  obtain ⟨x,rfl⟩ := U.surj _ x
  refine ((loomF P c d x).formula tr e.fst _ e.ι_lift w).trans ?_
  unfold hc
  rw [hw,eval,neg_neg]

lemma of_f_grid (σ : SBend B' B c.versch d.fr) :
    Watch tr B.flip (B').flip d.fr c.versch where
  lock := Lock.of_ker (cap_nat tr σ.flip)
    (cotype_zero P σ e h)
    (find_fr P c d h e)
  high hs i hi := by
    rcases hi.eq_or_lt with rfl | hi
    · refine (injective_iff_map_eq_zero _).mpr (fun x hx => ?_)
      obtain ⟨y,rfl⟩ := (e.fst.C.exact_left (i := 2) (j := 3) rfl x).mp hx
      obtain ⟨y,rfl⟩ := cotype_surj P σ e h hs y
      exact (e.fst.C.exact_right _).apply_apply_eq_zero y
    · exact Cx.inj_of_exact_zero (e.fst.C.exact_left (sub_add_cancel i 1))
        (Cx.zero_of_exact_zero (e.snd.C.exact_left (sub_add_cancel (i-1) 1))
          (high (by omega)) (high (by omega)))

end

variable {c d} (σ : SBend (B.base c d) B c.versch d.fr)


include P σ

lemma watch_f [RestrictedV] (dual : DualPair Y X B.flip.pic) :
    Watch tr B.flip (B').flip d.fr c.versch :=
  of_f_grid P c d h (Law.Four.pocket (four_u P d dual)) σ

lemma find_versch (χ : Y'.ratPt →+ Circ) (hχ : ∀ y, χ (d.fr.pt _ y) = 0) :
    ∃ x : HC X' 2, HCmap c.versch 2 x = 0 ∧ cap tr B' x = χ := by
  obtain ⟨ψ,hψ⟩ := Circ.factor (u P d (seed_id p)) (-χ) (by
    intro y hy
    obtain ⟨y,rfl⟩ := (exact_u P d (seed_id p) y).mp hy
    rw [AddMonoidHom.neg_apply,hχ,neg_zero])
  obtain ⟨w,hw⟩ := source h ψ
  let e := Law.Short.pocket (short_pc U c)
  refine ⟨e.C.δ (j := 2) rfl w, ?_, AddMonoidHom.ext (fun y => ?_)⟩
  · rw [vLift_compact U, AddMonoidHom.comp_apply]
    unfold Law.compact hc
    rw [(e.C.exact_left _).apply_apply_eq_zero,map_zero]
  · have eq := (loomV P σ y).formula tr e (.id _) (Pocket.Hom.id_comp _) w
    rw [Biext.flip_flip,hc_id,AddMonoidHom.id_apply,hw,← AddMonoidHom.comp_apply ψ,
        hψ, AddMonoidHom.neg_apply,neg_neg] at eq
    exact eq


lemma watch_v : Watch tr B' B c.versch d.fr := by
  let e := (Law.Short.pocket (short_pc U c)).C
  let k := (Law.Short.pocket (short_vector U)).C
  have hs : Surjective (HCmap c.versch 2) := by
    simp only [vLift_compact U, Law.compact,hc,AddMonoidHom.coe_comp]
    exact (Cx.surj_of_exact_zero (k.exact_right (i := 2) rfl) (high (by decide))).comp
      (Cx.surj_of_exact_zero (e.exact_mid 2) (high (by decide)))
  refine ⟨Lock.of_ker (cap_nat tr σ) (fun x _ => hs x) (find_versch P h σ),
    fun _ i hi => ?_⟩
  simp only [vLift_compact U, Law.compact,hc,AddMonoidHom.coe_comp]
  exact (Cx.inj_of_exact_zero (k.exact_mid i) (high (by omega))).comp
    (Cx.inj_of_exact_zero (e.exact_left (sub_add_cancel i 1)) (high (by omega)))

end OAI.AlgebraicGeometry.FunctionFieldBSD.Flat
