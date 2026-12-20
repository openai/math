module
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkCut
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Outer
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Neutral
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawUI
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.MapTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.LinkComp
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-! Construction of the Outer functor and link correspondence. -/

noncomputable section
universe u
namespace OAI.NumberTheory.BSD.RADCOM.Diag
open Sheet Coh Filter

variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
  {W V D : Coh} [W.Here] [V.Here] [D.Here]
  {F : W.Strong V} {L : Joint U V D} [FreeUl U] [Pack.Theory.{u}]

namespace OuterBuild

variable (P Q : Pack F L)

private abbrev hs (F : W.Strong V) (_ : ι) : W.N.Map V.G :=
  F.g.comp W.νη

private abbrev H (U : Ultrafilter ι) (F : W.Strong V) :=
  UP.map U (hs F)

private theorem exists_reps : ∃ X : ι → W.N.Ob, P.n =ᶠ[U] fun i => (X i).widen := by
  classical
  refine ⟨fun i => if h : W.Neutral (P.n i) then (P.n i).narrow h else 0, ?_⟩
  filter_upwards [P.ae] with i hi
  rw [dite_eq_left hi.1]
  rfl

private def A : (UP U (fun _ => W.N)).Ob :=
  UP.ob U (exists_reps P).choose

private theorem src_ae {X : ι → W.N.Ob} (e : P.n =ᶠ[U] fun i => (X i).widen) :
    (fun i => (hs F i).ob (X i)) =ᶠ[U] P.g.src := by
  filter_upwards [P.ae,e,P.b.eta_src] with i hi he k
  rw [hi.2, he] at k
  rwₒ [hs, Map.comp_ob]
  exact k


private theorem fits_of {X : ι → W.N.Ob} (e : P.n =ᶠ[U] fun i => (X i).widen) :
    UP.Fits U X :=
  (UP.fits_ob_iff (hs F)).mp (P.g.fits.congr (src_ae P e).symm)

private theorem spec {X : ι → W.N.Ob} :
    (P.n =ᶠ[U] fun i => (X i).widen) ↔ UP.Fits U X ∧ UP.ob U X = A P := by
  have e := (exists_reps P).choose_spec
  constructor
  · intro h
    refine ⟨fits_of P h, UP.ob_congr ?_⟩
    filter_upwards [e,h] with i hi k
    exact Ob.widen_injective (k.symm.trans hi)
  · rintro ⟨hx,h⟩
    filter_upwards [e,(UP.ob_eq hx (fits_of P e)).mp h] with i hi k
    rwa [k]

private theorem A_inj : A P = A Q ↔ P.n =ᶠ[U] Q.n := by
  obtain ⟨X,hX⟩ := exists_reps P
  obtain ⟨hx,h⟩ := (spec P).mp hX
  rw [← h]
  constructor
  · intro e
    exact hX.trans ((spec Q).mpr ⟨hx,e⟩).symm
  · intro e
    exact ((spec Q).mp (e.symm.trans hX)).2

private theorem A_zero : A (0 : Pack F L) = 0 := by
  rw [← UP.ob_zero]
  exact ((spec _).mp (.of_forall fun i => rfl)).2.symm

private theorem A_one : A (1 : Pack F L) = 1 := by
  rw [← UP.ob_one]
  exact ((spec _).mp (.of_forall fun i => rfl)).2.symm

private theorem A_plus : A (P + Q) = A P ⊞ A Q := by
  obtain ⟨X,hX⟩ := exists_reps P
  obtain ⟨Y,hY⟩ := exists_reps Q
  obtain ⟨hx,h⟩ := (spec P).mp hX
  obtain ⟨hy,k⟩ := (spec Q).mp hY
  rw [← h, ← k, ← UP.ob_plus hx hy]
  refine ((spec _).mp ?_).2.symm
  filter_upwards [hX,hY] with i hi hj
  exact congrArg₂ (· ⊞ ·) hi hj

private theorem A_mul : A (P * Q) = A P * A Q := by
  obtain ⟨X,hX⟩ := exists_reps P
  obtain ⟨Y,hY⟩ := exists_reps Q
  obtain ⟨hx,h⟩ := (spec P).mp hX
  obtain ⟨hy,k⟩ := (spec Q).mp hY
  rw [← h, ← k, ← UP.ob_mul hx hy]
  refine ((spec _).mp ?_).2.symm
  filter_upwards [hX,hY] with i hi hj
  exact congrArg₂ (· * ·) hi hj

private def link : (L.g.comp (H U F)).Link :=
  P.g.toLink.comp ((H U F).link (A P))

private theorem seq : ((H U F).link (A P)).Seq P.g.toLink (link P) := by
  obtain ⟨X,hX⟩ := exists_reps P
  obtain ⟨hx,h⟩ := (spec P).mp hX
  refine Map.Link.seq ?_
  rwₒ [Map.tgt_link, ← h, H, UP.map_ob _ hx]
  exact UP.ob_congr (src_ae P hX)

private theorem src_link : (link P).src = A P := by
  rwₒ [(seq P).src, Map.src_link]

private theorem iso_link : (link P).iso = P.g.iso := by
  rwₒ [(seq P).iso, Map.iso_link, Map.arr_idT,
    ← (H U F).tgt_link, (seq P).mid]
  rwₒ [Arr.comp_id]
  rfl

private theorem cut_link {X : ι → W.N.Ob} {x : ι → W.N.Cut}
    (e : P.n =ᶠ[U] fun i => (X i).widen) (hx : ∀ᶠ i in U, x i ≤ (X i).full) :
    P.g.Cut (fun i => F.g.cut (W.νη.cut (x i))) ((link P).cut (UP.cut U x)) := by
  obtain ⟨hf,h⟩ := (spec P).mp e
  have he : (fun i => F.g.cut (W.νη.cut (x i))) =
      (fun i => (hs F i).cut (x i)) := by
    funext i
    exact (Map.comp_cut F.g W.νη _).symm
  rw [he]
  have hl : UP.cut U x ≤ (A P).full := by
    rw [← h]
    exact UP.cut_le hf hx
  rw [(seq P).cut, Map.link_cutT _ hl, UP.map_cut (hs F) (hf.cut hx)]
  have ht : ∀ᶠ i in U, (hs F i).cut (x i) ≤ (P.g.src i).full := by
    filter_upwards [src_ae P e,hx] with i hi hi'
    rw [← hi]
    exact (hs F i).cut_le_fullT hi'
  exact ⟨ht,P.g.cut_eq ht⟩

private theorem arr_link {X Y : ι → W.N.Ob} {f : ι → W.N.Arr}
    (e : P.n =ᶠ[U] fun i => (X i).widen) (k : Q.n =ᶠ[U] fun i => (Y i).widen)
    (h : ∀ᶠ i in U, f i :ₒ X i ⟶ Y i) :
    P.g.Arr Q.g (fun i => F.g.arr (W.νη.arr (f i))) ((link P).arr (link Q) (UP.arr U f)) := by
  obtain ⟨hx,x⟩ := (spec P).mp e
  obtain ⟨hy,y⟩ := (spec Q).mp k
  have he : (fun i => F.g.arr (W.νη.arr (f i))) =
      (fun i => (hs F i).arr (f i)) := by
    funext i
    exact (Map.comp_arr F.g W.νη _).symm
  have hon := UP.arr_on h
  rw [x, y] at hon
  rwₒ [he, (seq P).arr (seq Q), Map.link_arr _ hon,
    UP.map_arr (hs F) (.of_on hx hy h)]
  refine ⟨?_, rfl⟩
  filter_upwards [src_ae P e,src_ae Q k,h] with i ex ey t
  wt

private theorem surj (l : (L.g.comp (H U F)).Link)
    {X : ι → W.N.Ob} (hx : UP.Fits U X) (he : UP.ob U X = l.src) :
    ∃ P, link P = l ∧ P.NL ∧ P.n = (fun i => (X i).widen) ∧
      P.src = fun i => F.c.ob (X i).widen := by
  let m : L.g.UPLink :=
    ⟨_, l.tgt, hx.ob (hs F), L.g.dom_all _, l.iso, by
      rw [← UP.map_ob (hs F) hx, he]
      have h := l.iso_on
      rwₒ [Map.comp_ob] at h
      exact h, l.isIso⟩
  have hadm : Adm U (fun _ => V) (fun i => F.c.ob (X i).widen) := by
    refine ⟨.of_forall fun i => F.bundle (W.bundle_widen _), ?_⟩
    obtain ⟨_,h⟩ := hx
    refine ((SLaw.UI.const 1 (U : Filter ι)).scale (x := fun i => (X i).rk) h).congr (.of_forall fun i => ?_)
    dsimp only
    rw [F.slope (W.bundle_widen _), (W.neutral_widen _).slope_eq, W.r_widen]
  let b : L.BLink := L.mkBLink hadm m (.of_forall fun i => by
    change _ = (F.g.comp W.νη).ob (X i)
    rwₒ [F.eta_ob, Map.comp_ob, W.νη_ob])
  let P : Pack F L :=
    ⟨b, _, .of_ae (.of_forall fun i => ⟨W.neutral_widen (X i), F.eta_ob _⟩)⟩
  refine ⟨P, ?_, ⟨.of_forall fun _ => rfl⟩, rfl, rfl⟩
  apply Map.Link.ext
  · rw [src_link, ← he]
    exact ((spec P).mp (.of_forall fun _ => rfl)).2.symm
  · exact iso_link P

private theorem inj :
    link P = link Q ↔ P.n =ᶠ[U] Q.n ∧ P.g.toLink = Q.g.toLink := by
  rw [← A_inj]
  constructor
  · intro h
    have e : A P = A Q := by rw [← src_link, ← src_link, h]
    have s := seq P
    rw [e,h] at s
    exact ⟨e, s.uniq_right (seq Q)⟩
  · rintro ⟨h,k⟩
    rw [link, link, k, h]

public theorem exists_data (F : W.Strong V) (L : Joint U V D) :
    Nonempty (OuterData F L) := ⟨{
  g := L.g.comp (H U F)
  link := link
  tgt_link P := ((seq P).tgt).trans P.b.eta_tgt.symm
  src_link P X := by rw [src_link]; exact spec P
  iso_link := iso_link
  cut_link := cut_link
  arr_link := arr_link
  link_inj := inj _ _
  link_zero := by
    unfold link
    rw [A_zero, Map.link_zero]
    rw [show (0 : Pack F L).g.toLink = 0 from Map.UPLink.toLink_zero, Map.Link.comp_zero]
  link_one := by
    unfold link
    rw [A_one, Map.link_one]
    rw [show (1 : Pack F L).g.toLink = 1 from Map.UPLink.toLink_one, Map.Link.comp_one]
  link_plus P Q := by
    unfold link
    rw [A_plus, Map.link_plusT,
      show (P + Q).g.toLink = _ from Map.UPLink.toLink_plus P.g Q.g]
    exact Map.Link.comp_plus (seq P).mid (seq Q).mid
  link_mul P Q := by
    unfold link
    rw [A_mul, Map.link_mulT,
      show (P * Q).g.toLink = _ from Map.UPLink.toLink_mul P.g Q.g]
    exact Map.Link.comp_mul (seq P).mid (seq Q).mid
  surj := surj
}⟩

end OuterBuild
end OAI.NumberTheory.BSD.RADCOM.Diag
