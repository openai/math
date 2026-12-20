module

public import OAI.NumberTheory.BSD.C11.C.Lift.TL.Geometry
import OAI.NumberTheory.BSD.C06.LexCut.Exact

/-!
# Cut lifting and inheritance for transverse reps

We give the `cuts` part of `TransverseLift`.

* Exactness and rank on Lex subquotients gives compatibility of
  denominator hypotheses with cuts.
* Local shears of the rep descend separately to its restrictions to
  regular cuts and induced reps on their quotients.
* Transversality of degrees for these two then follows immediately
  from that for the original rep.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C11.TL

open ShaFiniteness Stage Obj Function Filter AG AuxGeom
open scoped AuxFast

set_option autoImplicit false
variable {G : Stage} [G.Full]

section Exact

variable {S : LexChart} {F : LexMod S G} (hl : S.X.HasLines)
include hl

omit [G.Full] in
lemma vol_twist (h : F.Exact) (V : VB S.X) (L : Line S.X) :
    (F.on (V.twist L)).vol = (F.on V).vol := by
  rw [h.vol_on hl,h.vol_on hl V,VB.rank_twist]

variable (h : F.Exact) (X : F.Cut)
include h

variable {H : Line S.X} {d : Val S.X} (hd : F.RegularUnit H d)
include hd

lemma unit_sub : X.sub.RegularUnit H d := by
  refine ⟨hd.isSection, fun V => ?_⟩
  have hi : Injective ((X.incl.on _).comp (X.sub.hom (hd.isSection.act V))) := by
    rw [LexMod.Hom.naturality_hom]
    exact (hd.bijective V).1.comp (X.on V).incl_injective
  have i := Injective.of_comp (g := X.sub.hom _) (f := X.incl.on _) hi
  refine ⟨i,Hom.rk_eq_tgt.mp ?_⟩
  rw [Hom.rk_eq_src.mpr i,vol_twist hl (h.cut hl X)]

lemma unit_quot (he : X.Exact) : (X.quotStrict he).RegularUnit H d := by
  refine ⟨hd.isSection, fun V => ?_⟩
  have hs : Surjective (((X.quotStrict he).hom (hd.isSection.act V)).comp
      ((X.projStrict he).on V)) := by
    rw [← LexMod.Hom.naturality_hom]
    exact (X.on _).proj_surjective.comp (hd.bijective V).2
  have s := Surjective.of_comp (f := (X.quotStrict he).hom _) (g := (X.projStrict he).on _) hs
  refine ⟨Hom.rk_eq_src.mp ?_,s⟩
  rw [Hom.rk_eq_tgt.mpr s,vol_twist hl (X.quotStrict_exact he h)]

lemma preserve (V : VB S.X) {s} (hs : H.Section s) :
    (F.ratio s d V).map (X.on V) ≤ X.on V := by
  have e : (X.incl.on V).map ⊤ = X.on V := (X.on V).range_incl
  rw [← e,← Hom.comp_map,
    ← (unit_sub hl h X hd).naturality_hom hs hd,Hom.comp_map]
  exact (X.incl.on V).map_mono le_top

end Exact

variable {ι : Type} [Fintype ι] [Serre]
    {F F' : LexMod (powChart (ι × Fin 2)) G}

omit [G.Full] in
lemma frac_square (a : UnitsOK F) (a' : UnitsOK F') (η : F.Hom F') (b : Basis)
    (n U V f) :
    (η.app V).comp ((twists a b).frac n U V f) =
      ((twists a' b).frac n U V f).comp (η.app U) := by
  have eq : (η.app _).comp ((twists a b).iso n V).hom =
      ((twists a' b).iso n V).hom.comp (η.app V) :=
    η.naturality V _ _
  suffices ∀ x y : F.obj U ⟶ₒ F'.obj V,
      ((twists a' b).iso n V).hom.comp x = ((twists a' b).iso n V).hom.comp y → x = y by
    apply this
    erw [← Hom.assoc, ← eq, Hom.assoc, ← Hom.assoc _ _ (η.app U),
      ← ((twists a b).frac_iff ..).mp rfl, ← ((twists a' b).frac_iff ..).mp rfl]
    exact η.naturality ..
  intro x y e
  ext z
  exact ((twists a' b).iso n V).injective (DFunLike.congr_fun e z)

variable [Nonempty ι]
    {P : Palette G}
    {D : QChart (ι × Fin 2) P}
    {A : F.Rep D.domain}
    (h : TransverseRep D.win A)
    (X : F.Cut) (hr : A.Reg X) (he : X.Exact)
include h

lemma our_local : LocalShears D.win A (fun b => loc h.regularUnit b) :=
  local_valid D (hasLines _) 0 _ _ h.valid fun b => seed b 0 D _ (h.liftsAt 0)

omit [Nonempty ι] in
lemma units_sub : UnitsOK X.sub :=
  fun i w hw => unit_sub (hasLines _) h.exact X (h.regularUnit i w hw)

omit [Nonempty ι] in
lemma units_quot : UnitsOK (X.quotStrict he) :=
  fun i w hw => unit_quot (hasLines _) h.exact X (h.regularUnit i w hw) he

lemma valid_sub : (A.sub X hr).QValid D.win := by
  have hi (U) (z) : (D.win.probe z).SatMono ((A.sub X hr).obj U).expr (A.obj U).expr
      (X.incl.app U) := by rw [QChart.probe_win]; exact A.satMono_incl ..
  apply LocalShears.valid (L := fun b => loc (units_sub h X) b)
  intro b U V
  have p := our_local h b U V
  rw [LexMod.Twists.eventually_loc] at p ⊢
  exact p.mono fun _ h' f => (h' f).restrict (hi U) (hi V)
    (frac_square (units_sub h X) h.regularUnit X.incl b _ U V f)

lemma valid_quot : (A.quot X hr he).QValid D.win := by
  have hp (U) (z) : (D.win.probe z).StrictEpi (A.obj U).expr ((A.quot X hr he).obj U).expr
      ((X.projStrict he).app U) := by rw [QChart.probe_win]; exact A.strictEpi_proj ..
  apply LocalShears.valid (L := fun b => loc (units_quot h X he) b)
  intro b U V
  have p := our_local h b U V
  rw [LexMod.Twists.eventually_loc] at p ⊢
  exact p.mono fun _ h' f => (h' f).quotient (hp U) (hp V)
    (frac_square h.regularUnit (units_quot h X he) (X.projStrict he) b _ U V f)

local notation "deg" z:max a:max L:max => Degree.d (Chart.d (D.win.probe z)
  (Palette.Window.expr (LexMod.Rep.sec a L))) ⊤
local notation "H" i:max w:max => θ (Map.row (oneRow i w))
local notation "As" => A.sub X hr
local notation "Aq" => A.quot X hr he

open scoped Matrix in
lemma transverse_both (i w) (hw : Prim w) (z : QCol (ι × Fin 2))
    (hz : zᴴ * QCol.ofInt (oneRow i w) = 0) (L) :
    deg z As L = deg z As (L + H i w) ∧
    deg z Aq L = deg z Aq (L + H i w) := by
  have add L : deg z As L + deg z Aq L = deg z A L := by
    rw [QChart.probe_win]
    exact A.d_add (D := D.probe z) X le_rfl hr he (.ofVB L.vb)
  have hs := (units_sub h X i w hw).sec_le (valid_sub h X hr z) L
  have hq := (units_quot h X he i w hw).sec_le (valid_quot h X hr he z) L
  apply (add_eq_add_iff_eq_and_eq hs hq).mp
  rw [add,add,h.transverse i w hw z hz L]

public theorem cuts : CutLifting D A where
  extend L := extend h.regularUnit L
  preserves Y L i w hw n _ hs :=
    preserve (hasLines _) h.exact Y ((h.regularUnit i w hw).pow n) L.vb hs
  sub Y hr :=
    ⟨valid_sub h Y hr, units_sub h Y, fun i w hw z hz L =>
      (transverse_both h Y hr (h.exact.cut (hasLines _) Y) i w hw z hz L).1.symm⟩
  quot Y hr he :=
    ⟨valid_quot h Y hr he, units_quot h Y he, fun i w hw z hz L =>
      (transverse_both h Y hr he i w hw z hz L).2.symm⟩

end OAI.NumberTheory.BSD.C11.TL
