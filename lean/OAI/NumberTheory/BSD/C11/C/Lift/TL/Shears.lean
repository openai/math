module

public import OAI.NumberTheory.BSD.C11.C.Lift.Shear
public import OAI.NumberTheory.BSD.C11.C.Lift.Rep
public import OAI.NumberTheory.BSD.C11.C.Lift.Loc
import OAI.NumberTheory.BSD.Cat.Form.ChartCancel

/-!
# Shears: descent and saturation

We isolate a weaker condition than `Shearable`: this will hold for
locally all maps in the chosen localization, without having to extend
auxiliary integral arrows. It still suffices both for integrality
(by moving an axis to a graph) and for strictness of the comparison
(by moving a range-times-kernel to the reversed graph).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.QChart

open ShaFiniteness Stage Obj Function C11 Lift
set_option autoImplicit false
local infixr:80 " ⊚ " => Hom.comp

variable {G : Stage} [G.Full] {P : Palette G}
    {ι : Type} [Fintype ι]

/-- The ordinary shear with this off-diagonal entry respects degree
modulo Δ on all regular cuts. -/
def Shears (D : QChart ι P) (Δ : Submodule ℝ (QHerm ι))
    (x y : P.Expr) (f : P.obj x ⟶ₒ P.obj y) : Prop :=
  D.Respects Δ (P.pair x y) (P.pair x y) (shear f (P.fst x y) (P.inr x y))

variable {D : QChart ι P} {Δ : Submodule ℝ (QHerm ι)}
    {x y : P.Expr} {f : P.obj x ⟶ₒ P.obj y}

lemma Shearable.shears (hf : D.Shearable Δ x y f) :
    D.Shears Δ x y f :=
  hf.respects _ (fun _ => Chart.integral_fst ..) (fun _ => Chart.integral_inr ..)
    (fun _ => by simp)

section Descent

/-- Transport respects around a quotient square with bijective horizontal arrows. -/
lemma Respects.by_epi {p : P.obj x ⟶ₒ P.obj y}
    {a : (P.obj x).End} {b : (P.obj y).End} (ha : D.Respects Δ x x a)
    (hp : ∀ z, (D.probe z).StrictEpi x y p)
    (e : p ⊚ a = b ⊚ p) (sa : Surjective a) (ib : Injective b) :
    D.Respects Δ y y b := by
  have comm i : p (a i) = b (p i) := congrArg (fun g : P.obj x ⟶ₒ P.obj y => g i) e
  intro U hU
  have he : a.map (p.comap U) = p.comap (b.map U) := by
    apply le_antisymm
    · rw [Hom.map_le]
      intro i hi
      rw [Hom.mem_comap, comm]
      exact Hom.mem_map.mpr ⟨_, Hom.mem_comap.mp hi, rfl⟩
    · intro i
      obtain ⟨i,rfl⟩ := sa i
      rw [Hom.mem_comap, comm, Hom.mem_map]
      rintro ⟨j,hj,h⟩
      exact Hom.mem_map.mpr ⟨i, Hom.mem_comap.mpr (ib h ▸ hj), rfl⟩
  have h := ha _ ((hp 0).reg_comap.mpr hU)
  rw [he] at h
  have hV : (D.d y).reg (b.map U) := (hp 0).reg_comap.mp h.1
  have e' : (D.d x).d (p.comap (b.map U)) - (D.d x).d (p.comap U)
      = (D.d y).d (b.map U) - (D.d y).d U := by
    apply QHerm.ext_eval
    intro z
    rw [QHerm.eval_sub, QHerm.eval_sub]
    simp only [← QDegree.d_probe]
    change ((D.probe z).d x).d _ - ((D.probe z).d x).d _ =
      ((D.probe z).d y).d _ - ((D.probe z).d y).d _
    rw [(hp z).d_comap hV, (hp z).d_comap hU]
    abel
  exact ⟨hV, e' ▸ h.2⟩

variable {x' y' : P.Expr} {g : P.obj x' ⟶ₒ P.obj y'}
    {p : P.obj x ⟶ₒ P.obj x'} {q : P.obj y ⟶ₒ P.obj y'}

omit [G.Full] in
private lemma shear_square (e : q ⊚ f = g ⊚ p) :
    P.pairMap x y x' y' p q ⊚ shear f (P.fst x y) (P.inr x y) =
      shear g (P.fst x' y') (P.inr x' y') ⊚ P.pairMap x y x' y' p q := by
  have h i : q (f i) = g (p i) := congrArg (fun u : P.obj x ⟶ₒ P.obj y' => u i) e
  ext
  simp [Hom.comp_apply, Palette.pairMap_apply, h]

lemma Shears.quotient (hf : D.Shears Δ x y f)
    (hp : ∀ z, (D.probe z).StrictEpi x x' p)
    (hq : ∀ z, (D.probe z).StrictEpi y y' q) (e : q ⊚ f = g ⊚ p) :
    D.Shears Δ x' y' g :=
  Respects.by_epi hf (fun z => (hp z).pairMap (hq z)) (shear_square e)
    (shear_bijective f (by simp)).surjective (shear_bijective g (by simp)).injective

lemma Shears.restrict (hg : D.Shears Δ x' y' g)
    (hp : ∀ z, (D.probe z).SatMono x x' p)
    (hq : ∀ z, (D.probe z).SatMono y y' q) (e : q ⊚ f = g ⊚ p) :
    D.Shears Δ x y f := by
  have h := fun z => (hp z).pairMap (hq z)
  rw [Shears, ← respects_comp_satMono_iff h, shear_square e]
  exact Respects.comp hg (respects_of_satMono h)

end Descent

lemma Shears.pole (hf : D.Shears Δ x y f) :
    D.Rational x y f ∧ D.pole x y f ∈ Δ := by
  have h := (Respects.comp hf
    (respects_of_satMono (fun _ => Chart.satMono_inl ..))) _ (D.d x).reg_top
  have e : (shear f (P.fst x y) (P.inr x y) ⊚ P.inl x y).map ⊤ = P.graph x y f := by
    apply le_antisymm
    · rw [Hom.map_le]; simp [Hom.comp_apply]
    · intro p
      induction p using P.pairInduction with | mk a b =>
        rw [Palette.mem_graph, Palette.fst_pack, Palette.snd_pack]
        rintro rfl
        exact Hom.mem_map.mpr ⟨a, trivial, by simp [Hom.comp_apply]⟩
  rw [e] at h
  exact ⟨h.1, by simpa [QChart.pole] using Δ.neg_mem h.2⟩

omit [G.Full] in
private lemma reversed_graph {g : P.obj y ⟶ₒ P.obj x}
    (h : f ⊚ g ⊚ f = f) :
    (shear g (P.fst y x) (P.inr y x)).map (P.pairCut y x f.range f.ker) =
      (P.lift y x f (P.obj x).id).range := by
  have H a : f (g (f a)) = f a := DFunLike.congr_fun h a
  apply le_antisymm
  · rw [Hom.map_le]
    intro p
    induction p using P.pairInduction with | mk a b =>
      simp only [Palette.mem_pairCut, Palette.fst_pack, Palette.snd_pack,
        Hom.mem_range, Hom.mem_ker]
      rintro ⟨⟨c,rfl⟩,hb⟩
      exact ⟨b + g (f c), by simp [hb,H]⟩
  · intro p hp
    obtain ⟨a,rfl⟩ := Hom.mem_range.mp hp
    exact Hom.mem_map.mpr ⟨P.pack y x (f a) (a - g (f a)), by simp [H], by simp⟩

/-- If a pseudo-inverse shears, the map is strict in degree modulo Δ. -/
lemma Shears.strict {g : P.obj y ⟶ₒ P.obj x}
    (hg : D.Shears Δ y x g) (hf : D.Integral x y f) (h : f ⊚ g ⊚ f = f) :
    (D.d x).d ⊤ - ((D.d y).d f.range + (D.d x).d f.ker) ∈ Δ := by
  have hadd := D.add y x f.range f.ker
  rw [QDegree.extd_eq _ (hf 0).reg_range, QDegree.extd_eq _ (hf 0).reg_ker,
    ← WithBot.coe_add] at hadd
  have hr : (D.d (P.pair y x)).reg (P.pairCut y x f.range f.ker) := by
    rw [← QDegree.extd_ne_bot,hadd]; simp
  have eq := satMono_eq fun z => ((hf z).lift (Chart.integral_id ..)).satMono_of_split
    (Chart.integral_snd ..) (by ext; simp [Hom.comp_apply])
  have G' := hg _ hr
  rw [reversed_graph h] at G'
  rw [QDegree.extd_eq _ G'.1, QDegree.extd_eq _ (D.d x).reg_top,
    WithBot.coe_eq_coe] at eq
  rw [QDegree.extd_eq _ hr, WithBot.coe_eq_coe] at hadd
  rw [eq, ← hadd]
  exact G'.2

end OAI.NumberTheory.BSD.QChart
namespace OAI.NumberTheory.BSD.C11.TL

open ShaFiniteness Stage Obj Function Filter Lift AG
set_option autoImplicit false

/-- Unimodular row directions. -/
structure Basis where
  rows : Fin 2 → Fin 2 → ℤ
  det : IsUnit (rows 0 0 * rows 1 1 - rows 0 1 * rows 1 0)

instance : Inhabited Basis :=
  ⟨⟨fun i => Pi.single i 1, by simp⟩⟩

variable {S : LexChart} {G : Stage} [G.Full] {P : Palette G}
    {R : P.Domain} {F : LexMod S G}
    {ι : Type} [Fintype ι]

omit [Fintype ι] in
private lemma rigidity (a : QHerm (ι × Fin 2))
    (h : ∀ b : Basis, a ∈ diagSpan ι b.rows) : a = 0 :=
  eq_zero_of_mem_diagSpan fun b hb => h ⟨b,hb⟩

omit [G.Full] in
lemma loc_inj (L : F.Loc) (U V : S.Obj) {f} (hf : VB.Hom.Inj f) :
    Injective (F.map U V f) := by
  obtain ⟨g,-,hg⟩ := L.event_id (L.extend_arrow V (U := U) hf (eventually_true _))
  exact LeftInverse.injective (g := g) (fun x => DFunLike.congr_fun hg x)

omit [G.Full] in
lemma loc_surj (L : F.Loc) (U V : S.Obj) {f} (hf : VB.Hom.Surj f) :
    Surjective (F.map U V f) := by
  obtain ⟨g,-,hg⟩ := L.event_id (L.lift_arrow U (W := V) hf (eventually_true _))
  exact fun x => ⟨g x, DFunLike.congr_fun hg x⟩

section
variable (D : QChart (ι × Fin 2) R.palette) (A : F.Rep R)
    (L : Basis → F.Loc)

def LocalShears : Prop :=
  ∀ b U V, ∀ᶠ f in (L b).arrows U V,
    D.Shears (diagSpan ι b.rows) (A.obj U).expr (A.obj V).expr f

namespace LocalShears

variable {D A L} (h : LocalShears D A L) (U V : S.Obj)
include h

lemma integral (f : U.vb ⟶ᵥ V.vb) :
    D.Integral (A.obj U).expr (A.obj V).expr (F.map U V f) := by
  have k b := ((L b).event_actual (h b U V) f).pole
  exact (k default).1.integral_iff.mpr (rigidity _ fun b => (k b).2)

lemma strict (f : U.vb ⟶ᵥ V.vb) (hf : f.Inj ∨ f.Surj) (z) :
    (((D.probe z).d (A.obj U).expr).d ⊤) =
      ((D.probe z).d (A.obj V).expr).d (F.map U V f).range +
      ((D.probe z).d (A.obj U).expr).d (F.map U V f).ker := by
  suffices (D.d (A.obj U).expr).d ⊤ =
      (D.d (A.obj V).expr).d (F.map U V f).range +
      (D.d (A.obj U).expr).d (F.map U V f).ker by
    simpa only [QHerm.eval_add, ← QDegree.d_probe] using! congrArg (fun d => d.eval z) this
  apply sub_eq_zero.mp
  refine rigidity _ fun b => ?_
  rcases hf with hf|hf
  · obtain ⟨g,hg,e⟩ := (L b).event_id ((L b).extend_arrow V (U := U) hf (h b V U))
    exact hg.strict (h.integral U V f) (by rw [e]; rfl)
  · obtain ⟨g,hg,e⟩ := (L b).event_id ((L b).lift_arrow U (W := V) hf (h b V U))
    exact hg.strict (h.integral U V f) (by rw [← Hom.assoc,e]; rfl)

lemma valid : A.QValid D := fun z =>
  { integral := fun U V f => h.integral U V f z
    satMono U V f hf := by
      have i := loc_inj (L default) U V hf
      refine (h.integral U V f z).satMono_of_le i ?_
      rw [h.strict U V f (.inl hf) z, Hom.ker_eq_bot.mpr i, Degree.d_bot, add_zero]
    strictEpi U V f hf := by
      have s := loc_surj (L default) U V hf
      refine (h.integral U V f z).strictEpi_of_le s ?_
      rw [h.strict U V f (.inr hf) z, Hom.range_eq_top.mpr s, add_comm] }

end LocalShears
end
end OAI.NumberTheory.BSD.C11.TL
