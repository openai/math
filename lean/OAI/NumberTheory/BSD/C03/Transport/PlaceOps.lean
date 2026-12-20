module
public import OAI.NumberTheory.BSD.C03.Transport.Place
public import OAI.NumberTheory.BSD.C03.Transport.Fraction
public import OAI.NumberTheory.BSD.C03.Transport.Form
public import OAI.NumberTheory.BSD.C03.Place.Tensor
public import OAI.NumberTheory.BSD.C03.Place.Prefix
import OAI.NumberTheory.BSD.C03.Place.Coprime

/-!
# Properties of linked places

* In a limit, reduction cut lattices are ultraproducts.
* Twist links (`tw`) even for varying durations.
* Coprimality passes.
* Tensor reductions and prefix maps.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR Function Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.AC

namespace Transport

variable {ι : Type*} {u : Ultrafilter ι}
variable {A : ι → AC} {B : AC} [∀ i, (A i).Tensor] [B.Tensor]
variable (P : Transport u A B)

section
variable {P} {v : ∀ i, (A i).BarePlace} {w : B.BarePlace}
variable {X Y Z : ∀ i, (A i).Bundle} {x y z : B.Bundle}
variable (l : P.Link X x) (m : P.Link Y y)
variable (hv : P.BarePlaceLink v w) (t : ℝ)

namespace Link

/-- Naive specialization passes on recovering cuts. -/
@[xfer]
theorem rel_sp {U : ∀ i, (X i).Cut} {u₀ : x.Cut} (r : l.Recover U u₀) :
    (l.red hv t).relCut (fun i => (v i).sp t (X i) (U i)) (w.sp t x u₀) :=
  ((l.rel_incl r).red hv t).range

/-- The lattices of local reductions in the limit are metric ultraproducts.
Here is surjectivity; for distances see `tendsto_ddist`. -/
theorem red_cut_surj [P.IsOnto] : Surjective (l.red hv t).cut := by
  intro U
  -- U arises as the reduction of a map into x
  let V := (w.proj t x.obj).comap U
  let z := Bundle.mkObj B V.sub (x.free.sub V)
  let f := z.ofObj x V.incl
  have hr : ((w.red t).map f.obj).range = U :=
    (w.red_cut t V).trans ((w.proj t x.obj).map_comap_of_surjective (w.proj_surjective _ _) U)
  -- Lift with flexible source, then take the image in reduction
  obtain ⟨_, ⟨k⟩⟩ := P.lift z
  obtain ⟨_,_,_,_,_,h⟩ := k.fraction l f
  rw [← hr]
  exact ⟨_, (h.red hv t).range⟩

end Link

variable {V : ∀ i, (A i).G.Obj} {z₀ : B.G.Obj} {g : P.G.Link V z₀}
variable {L : ∀ i, (A i).Form (V i)} {M : B.Form z₀}

include hv
@[xfer]
theorem relForm.shift (h : P.relForm g L M) :
    P.relForm g (fun i => (v i).shift t (L i)) (w.shift t M) := by
  simpa only [Link.tw_fiber, BarePlace.form_tw, Form.bundle_form]
    using! (h.link.tw hv t).form

theorem relForm.shiftLim {T : ι → ℝ} {t : ℝ} (ht : Tendsto T u (𝓝 t)) (h : P.relForm g L M) :
    P.relForm g (fun i => (v i).shift (T i) (L i)) (w.shift t M) := by
  obtain ⟨a,ha⟩ := exists_lt t
  obtain ⟨b,hb⟩ := exists_gt t
  have hui : UI u (fun i => ((v i).shift (T i) (L i)).bundle) := by
    refine P.stable.sandwich_eventually (h.shift hv a).link.ui (h.shift hv b).link.ui ?_
    filter_upwards [ht.eventually (Icc_mem_nhds ha hb)] with i hi
    exact ⟨Bundle.Integral.lift ((v i).monotone_shift (L i) hi.1),
      Bundle.Integral.lift ((v i).monotone_shift (L i) hi.2), surjective_id, injective_id⟩
  obtain ⟨M',h'⟩ := P.has_form g hui
  have e : M'.mass = (w.shift t M).mass := by
    apply tendsto_nhds_unique h'.tendsto_mass
    rw [w.mass_shift]
    exact (h.tendsto_mass.add ((hv.tendsto_n.mul ht).mul h.link.tendsto_rank)).congr
      (fun i => ((v i).mass_shift (T i) (L i)).symm)
  have eq : M' = w.shift t M := by
    rcases (@Ultrafilter.eventually_or _ u _ _).mp (Eventually.of_forall fun i => le_total (T i) t) with hle | hle
    · exact Form.eq_of_le_of_mass_le (h'.le_eventually (h.shift hv t)
        (hle.mono fun i h => (v i).monotone_shift _ h)) e.ge
    · exact (Form.eq_of_le_of_mass_le ((h.shift hv t).le_eventually h'
        (hle.mono fun i h => (v i).monotone_shift _ h)) e.le).symm
  rwa [← eq]

/-- Link for twists at convergent durations, preserving the fiber link. -/
@[implicit_reducible]
def Link.twLim {T : ι → ℝ} {t : ℝ} (ht : Tendsto T u (𝓝 t)) :
    P.Link (fun i => (v i).tw (T i) (X i)) (w.tw t x) :=
  P.ofForm _ _ l.fiber (by simpa only [BarePlace.form_tw] using! l.form.shiftLim hv ht)

@[acproj] theorem Link.twLim_fiber {T : ι → ℝ} {t : ℝ} (ht : Tendsto T u (𝓝 t)) :
    (l.twLim hv ht).fiber = l.fiber := rfl

namespace BarePlaceLink

variable {v' : ∀ i, (A i).BarePlace} {w' : B.BarePlace}
variable (hv' : P.BarePlaceLink v' w')

omit hv in
private theorem sup_test {D : AC} (v w : D.BarePlace) (s t : ℝ) (X : D.C.Obj) :
    v.ideal s X ⊔ w.ideal t X = ⊤ ↔
    ((w.red t).map (v.enter (neg_nonpos.mpr (le_max_right s 0)) X)).range = ⊤ := by
  have e := congrArg Hom.range (w.red_map_comp_proj t
    (v.enter (neg_nonpos.mpr (le_max_right s 0)) X))
  rw [Hom.range_comp, Hom.range_eq_top.mpr (w.proj_surjective _ _), Hom.map_top,
    Hom.range_comp] at e
  rw [e, v.sup_ideal_iff, ← v.map_ideal s (w.proj_surjective t X)]
  rfl

include l hv' in
theorem sup_ideal (s t : ℝ) (h : ∀ᶠ i in (u : Filter ι),
    (v i).ideal s (X i).obj ⊔ (v' i).ideal t (X i).obj = ⊤) :
    w.ideal s x.obj ⊔ w'.ideal t x.obj = ⊤ := by
  have r := ((l.rel_enterHom hv (neg_nonpos.mpr (le_max_right s 0))).red hv' t).range
  simp only [BarePlace.enterHom_obj] at r
  rw [sup_test, ← r.eq, ← (l.red hv' t).cut_top]
  exact P.T_cut_congr _ (h.mono fun i hi => (sup_test _ _ _ _ _).mp hi)

include hv' in
/-- Coprimality passes. -/
theorem coprime [P.IsOnto] (h : ∀ᶠ i in (u : Filter ι), (v i).coprime (v' i)) :
    w.coprime w' := by
  apply w.coprime_of_test w'
  · intro s t _ F
    obtain ⟨X,⟨l⟩⟩ := P.lift F.bundle
    rw [← F.bundle_form]
    have a := (l.form.shift hv' t).shift hv s
    have b := (l.form.shift hv s).shift hv' t
    exact (a.le_eventually b (h.mono fun _ hi => (hi.commute _ _ _).le)).antisymm
      (b.le_eventually a (h.mono fun _ hi => (hi.commute _ _ _).ge))
  · intro s _ t _ x
    obtain ⟨X,⟨l⟩⟩ := P.lift x
    exact hv.sup_ideal l hv' s t (h.mono fun _ hi => hi.sup_ideal s t _)

end BarePlaceLink

namespace Link

@[xfer] theorem rel_twZero :
    (l.tw hv 0).relIso l (fun i => (v i).twZero (X i)) (w.twZero x) :=
  relIso_iff_fiber.mpr l.fiber.rel_refl

@[xfer] theorem rel_twAdd {r s t : ℝ} (e : t = r + s) :
    (l.tw hv t).relIso ((l.tw hv s).tw hv r)
      (fun i => (v i).twAdd e (X i)) (w.twAdd e x) :=
  relIso_iff_fiber.mpr l.fiber.rel_refl

@[xfer] theorem rel_transHom {s t : ℝ} (h : s ≤ t) :
    (l.tw hv s).relHom (l.tw hv t) (fun i => (v i).transHom h (X i)) (w.transHom h x) :=
  relHom_iff_fiber.mpr l.fiber.rel_id

theorem red_desc {Z : ∀ i, (A i).C.Obj} {z : B.C.Obj} {n : P.T.Link Z z}
    {f : ∀ i, (v i).R t (X i) ⟶ₒ Z i} {g : w.R t x ⟶ₒ z}
    {F : ∀ i, (X i).obj ⟶ₒ Z i} {G : x.obj ⟶ₒ z}
    (h : l.obj.relHom (P.up n) F G)
    (hf : ∀ i, f i ∘ₒ (v i).proj t (X i).obj = F i)
    (hg : g ∘ₒ w.proj t x.obj = G) :
    (l.red hv t).relHom n f g := by
  apply P.up_relHom.mp
  apply (l.rel_red_proj hv t).of_comp_surjective (w.proj_surjective _ _)
  rw [hg]
  exact h.congr (fun i => (hf i).symm)

@[xfer]
theorem rel_initial {s r t : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (e : t = s + r) :
    ((l.tw hv (-s)).red hv r).relHom (l.red hv t)
      (fun i => (v i).initial hs hr e (X i).obj) (w.initial hs hr e x.obj) :=
  (l.tw hv _).red_desc hv r ((l.rel_red_proj hv t).comp (l.rel_enter hv (neg_nonpos.mpr hs)))
    (fun i => (v i).initial_comp_proj hs hr e _) (w.initial_comp_proj hs hr e _)

variable [∀ i, (v i).IsMonoidal] [w.IsMonoidal]

@[xfer]
theorem rel_twTens :
    ((l.tens m).tw hv t).relIso ((l.tw hv t).tens m)
      (fun i => (v i).twTens t (X i) (Y i)) (w.twTens t x y) :=
  relIso_iff_fiber.mpr (l.fiber.tens m.fiber).rel_refl

@[xfer]
theorem rel_redLeft :
    ((l.tens m).red hv t).relIso (P.tensTC (l.red hv t) m.obj)
      (fun i => (v i).redLeft t (X i).obj (Y i).obj) (w.redLeft t x.obj y.obj) :=
  (l.tens m).red_desc hv t
    ((l.rel_red_proj hv t).tens m.obj.rel_id)
    (fun i => (v i).redLeft_comp_proj t _ _) (w.redLeft_comp_proj t _ _)

@[xfer]
theorem rel_redRight :
    ((l.tens m).red hv t).relIso (P.tensCT l.obj (m.red hv t))
      (fun i => (v i).redRight t (X i).obj (Y i).obj) (w.redRight t x.obj y.obj) :=
  (l.tens m).red_desc hv t
    (l.obj.rel_id.tens (m.rel_red_proj hv t))
    (fun i => (v i).redRight_comp_proj t _ _) (w.redRight_comp_proj t _ _)

@[xfer]
theorem rel_redTens :
    ((l.tens m).red hv t).relIso (P.tensT (l.red hv t) (m.red hv t))
      (fun i => (v i).redTens t (X i).obj (Y i).obj) (w.redTens t x.obj y.obj) :=
  (l.tens m).red_desc hv t
    ((l.rel_red_proj hv t).tens (m.rel_red_proj hv t))
    (fun i => (v i).redTens_comp_proj t _ _) (w.redTens_comp_proj t _ _)

end Link

end

section
variable {X Y Z : ∀ i, (A i).C.Obj} {x y z : B.C.Obj}

theorem rel_tensRight {l : P.T.Link X x} (m : P.C.Link Y y)
    {U : ∀ i, (X i).Cut} {u₀ : x.Cut} (h : l.relCut U u₀) :
    (P.tensTC l m).relCut (fun i => (Y i).tensRight.cut (U i)) (y.tensRight.cut u₀) :=
  (P.rel_tensTC (l.rel_incl h) m.rel_id).range

theorem rel_tensLeft (l : P.C.Link X x) {m : P.T.Link Y y}
    {V : ∀ i, (Y i).Cut} {v : y.Cut} (h : m.relCut V v) :
    (P.tensCT l m).relCut (fun i => (X i).tensLeft.cut (V i)) (x.tensLeft.cut v) :=
  (P.rel_tensCT l.rel_id (m.rel_incl h)).range

end

namespace Link
variable {P} {v : ∀ i, (A i).BarePlace} {w : B.BarePlace}
variable {X Y Z : ∀ i, (A i).Bundle} {x y z : B.Bundle}
variable (l : P.Link X x) (m : P.Link Y y)
variable (hv : P.BarePlaceLink v w) (t : ℝ)

variable [∀ i, (v i).IsMonoidal] [w.IsMonoidal]

@[xfer]
theorem rel_cyl {U : ∀ i, ((v i).R t (X i)).Cut} {u₀ : (w.R t x).Cut}
    (h : (l.red hv t).relCut U u₀) :
    ((l.tens m).red hv t).relCut
      (fun i => (v i).cyl t (X i) (Y i) (U i)) (w.cyl t x y u₀) := by
  have r := (l.rel_redLeft m hv t).hom.comap (P.rel_tensRight m.obj h)
  rw [← w.redLeft_cyl t x y, Hom.comap_map_of_injective (Iso.injective _)] at r
  exact r.congr (fun i => by
    rw [← (v i).redLeft_cyl t (X i) (Y i)]
    exact Hom.comap_map_of_injective (Iso.injective _) _)

@[xfer]
theorem rel_cyl' {U : ∀ i, ((v i).R t (Y i)).Cut} {u₀ : (w.R t y).Cut}
    (h : (m.red hv t).relCut U u₀) :
    ((l.tens m).red hv t).relCut
      (fun i => (v i).cyl' t (X i) (Y i) (U i)) (w.cyl' t x y u₀) := by
  have r := (l.rel_redRight m hv t).hom.comap (P.rel_tensLeft l.obj h)
  rw [← w.redRight_cyl' t x y, Hom.comap_map_of_injective (Iso.injective _)] at r
  exact r.congr (fun i => by
    rw [← (v i).redRight_cyl' t (X i) (Y i)]
    exact Hom.comap_map_of_injective (Iso.injective _) _)

end Link
end Transport
end OAI.NumberTheory.BSD.AC
