module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Ext
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralTensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.MapTensor
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.FaithfulLift
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Admissible
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.BArr
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalReflection
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map

/-!
# Neutral ultraproduct map

An exact symmetric tensor functor from the ultraproduct of
the neutral categories. Strict compatibility with the generic
ultraproduct. Not claiming fullness/distinct-target cut surjectivity.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter

public theorem _root_.OAI.NumberTheory.BSD.RADCOM.Coh.lift_νη (V : Coh) {X Y : V.N.Ob} {f : V.G.Arr}
    (h : V.Integral X.widen Y.widen f) :
    ∃ a, (a :ₒ X ⟶ Y) ∧ V.νη.arr a = f := by
  rcases h with ⟨_,_,_,g,on,e⟩
  obtain ⟨a,ha,rfl⟩ := V.NIncl.arr_surjT (X := X) (Y := Y) on
  exact ⟨a,ha,e⟩

variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} (L : Ultra U W V)
variable [∀ i, (W i).Core] [V.Core] [L.BundleLaws]
variable {A B : ∀ i, (W i).N.Ob}

local notation "NUP" => UP U (fun i => Coh.N (W i))
local notation "S" => (fun i => Coh.νη (W i))
local notation "T" => (UP.map U S)
local notation "F" => (L.g.comp T)

namespace BuildNeutral

def b (h : UP.Fits U A) : L.BLink :=
  L.mkBLink (A := fun i => (A i).widen)
    (.of_neutral (.of_forall fun i => (A i).widen_property) (h.ob S))
    (L.g.upLink (h.ob S)) (.of_forall fun _ => rfl)

theorem neutral_b (h : UP.Fits U A) : V.Neutral (b L h).tgt :=
  (b L h).neutral (.of_forall fun i => (A i).widen_property)

def n (X : (NUP).Ob) : V.N.Ob :=
  (b L (UP.fits_rep X)).tgt.narrow (neutral_b L _)

open Sheet.Map.UPLink

theorem n_widen (h : UP.Fits U A) :
    (n L (UP.ob U A)).widen = (b L h).tgt := by
  let B := UP.rep (UP.ob U A)
  have k : UP.Fits U B := UP.fits_rep _
  change (b L k).tgt = _
  have e : ∀ᶠ i in U, B i = A i := UP.rep_ob h
  suffices (b L k).Same (b L h) from this.tgt
  refine .of_g (e.mono fun _ hi => congrArg Ob.widen hi) ?_
  let e' : ∀ᶠ i in U, (S i).ob (B i) = (S i).ob (A i) :=
    e.mono fun _ hi => congrArg _ hi
  change (L.g.upLink (k.ob S)).Same (L.g.upLink (h.ob S))
  refine Sheet.Map.Link.ext (UP.ob_congr e') ?_
  simp only [iso_toLink,iso_upLink,UP.ob_congr e']

theorem image (X : (NUP).Ob) : V.νη.ob (n L X) = (F).ob X := by
  obtain ⟨A,h,rfl⟩ := UP.ob_lift X
  rw [νη_ob,n_widen L h,(b L h).eta_tgt,
    Sheet.Map.comp_ob,UP.map_ob S h]
  rfl

theorem arr_family {f : ∀ i, (W i).N.Arr} (h : UP.FitsArr U f) :
    ∃ a, (a :ₒ n L (UP.arr U f).src ⟶ n L (UP.arr U f).tgt) ∧
      V.νη.arr a = (F).arr (UP.arr U f) := by
  apply V.lift_νη
  rw [UP.src_arr, UP.tgt_arr, n_widen L h.src, n_widen L h.tgt,
    Sheet.Map.comp_arr, UP.map_arr S h]
  refine (b L h.src).integral (b L h.tgt) (s := fun i => (S i).arr (f i)) ?_ ?_
  · change (L.g.upLink (h.src.ob S)).Arr (L.g.upLink (h.tgt.ob S)) _ _
    have on : ∀ᶠ i in U, (S i).arr (f i) :ₒ (S i).ob (f i).src ⟶ (S i).ob (f i).tgt :=
      .of_forall fun i => by wt
    have t := L.g.arr_on (UP.arr_on on)
    exact arr_of_square on t.src (by rwₒ [iso_upLink,iso_upLink,Sheet.Arr.comp_id,Sheet.Arr.id_comp])
  · exact .of_forall fun i => (W i).integral_eta (bundle_widen ..)
      (bundle_widen ..) ((W i).NIncl.arr_on (f := f i) ⟨rfl,rfl⟩)

theorem arr (g : (NUP).Arr) :
    ∃ a, (a :ₒ n L g.src ⟶ n L g.tgt) ∧ V.νη.arr a = (F).arr g := by
  obtain ⟨s,f,hs,hf,m,e⟩ := UP.exists_fraction g
  obtain ⟨r,r_on,er⟩ := arr_family L hs.fits
  obtain ⟨a,a_on,ea⟩ := arr_family L hf
  rw [← e] at a_on ea
  have iso : r.Iso := by
    rw [← V.νη.iso_arr_iffT, er]
    exact (F).iso_arrT hs.iso
  refine ⟨a ⊚ r.inv, by wt, ?_⟩
  rwₒ [V.νη.arr_compT, V.νη.arr_invT iso, ea, er, (F).arr_compT m,
    Sheet.Arr.comp_assoc, ((F).iso_arrT hs.iso).comp_inv, Sheet.Arr.comp_id]

theorem compare (h : UP.Fits U A) (c : L.BLink)
    (e : ∀ᶠ i in U, c.src i = (A i).widen) :
    V.Isom (n L (UP.ob U A)).widen c.tgt c.g.iso := by
  rw [n_widen L h]
  have eq : ∀ᶠ i in U, (b L h).g.src i = c.g.src i := by
    filter_upwards [e,c.eta_src] with i hi k
    rw [← k,hi]; rfl
  have ib : (b L h).g.iso = (b L h).g.tgt.id := rfl
  rwₒ [← cmp_iso eq, ib, Sheet.Arr.comp_id]
  exact BLink.isom_cmp (e.mono fun _ hi => hi.symm)

theorem unit : ∃ a, (a :ₒ n L 1 ⟶ 1) ∧ V.νη.arr a = (F).unit := by
  apply V.lift_νη
  rwₒ [Sheet.Map.comp_unit, Sheet.Map.StrictMul.unit_one («F» := T),
    ← Ob.id_one, Sheet.Map.arr_idT, Sheet.Arr.comp_id]
  have i := compare L UP.fits_one 1 (.of_forall fun _ => rfl)
  rw [UP.ob_one] at i
  exact i.toIntegral

omit [V.Core] [L.BundleLaws] in
theorem b_toLink (h : UP.Fits U A) :
    (b L h).g.toLink = L.g.link (UP.ob U (fun i => (S i).ob (A i))) :=
  Sheet.Map.Link.ext (by rw [L.g.src_link (L.g.dom_all _)]; rfl)
    (by rw [L.g.iso_link (L.g.dom_all _)]; rfl)

theorem split (X Y : (NUP).Ob) :
    ∃ a, (a :ₒ n L (X * Y) ⟶ n L X * n L Y) ∧ V.νη.arr a = (F).split X Y := by
  apply V.lift_νη
  rwₒ [Sheet.Map.comp_split, (T).split_idT, Sheet.Map.arr_idT, Sheet.Arr.comp_id]
  obtain ⟨A,h,rfl⟩ := UP.ob_lift X
  obtain ⟨B,k,rfl⟩ := UP.ob_lift Y
  rw [← UP.ob_mul h k, Ob.widen_mul, n_widen L h, n_widen L k,
    UP.map_ob S h, UP.map_ob S k]
  have i := compare L (h.mul k) (b L h * b L k) (.of_forall fun _ => rfl)
  rw [BLink.g_mul, ← iso_toLink, toLink_mul, b_toLink, b_toLink] at i
  rw [← L.g.iso_mul_linkT]
  exact i.toIntegral

def data : (F).FaithfulLiftData V.νη :=
  ⟨n L, image L, arr L, unit L, split L⟩

end BuildNeutral

public section

open BuildNeutral

/-- Neutral ultraproduct map. -/
def neutral : (NUP).Map V.N := (data L).lift

instance : L.neutral.Total := inferInstanceAs (data L).lift.Total
@[no_expose] instance : L.neutral.PP := inferInstanceAs (data L).lift.PP
@[no_expose] instance : L.neutral.Sym := inferInstanceAs (data L).lift.Sym

theorem neutral_ob (X) : V.νη.ob (L.neutral.ob X) = L.g.ob ((T).ob X) :=
  (data L).image_ob X

theorem neutral_arr (f) : V.νη.arr (L.neutral.arr f) = L.g.arr ((T).arr f) :=
  (data L).image_arr f

theorem neutral_cut (A) : V.νη.cut (L.neutral.cut A) = L.g.cut ((T).cut A) := by
  change (V.νη.comp L.neutral).cut _ = (F).cut _
  exact Sheet.Map.cut_eq_of_arr L.neutral_arr A

theorem neutral_unit : V.νη.arr L.neutral.unit = L.g.unit := by
  have h := (data L).image_unit
  rwₒ [Sheet.Map.comp_unit, Sheet.Map.StrictMul.unit_one («F» := T),
    ← Ob.id_one, Sheet.Map.arr_idT, Sheet.Arr.comp_id] at h
  exact h

theorem neutral_split (X Y) :
    V.νη.arr (L.neutral.split X Y) = L.g.split ((T).ob X) ((T).ob Y) := by
  have h := (data L).image_split X Y
  rwₒ [Sheet.Map.comp_split, (T).split_idT, Sheet.Map.arr_idT, Sheet.Arr.comp_id] at h
  exact h

theorem comp_neutral : V.νη.comp L.neutral = F := by
  apply Sheet.Map.ext_total
  exact L.neutral_arr

theorem comp_neutral_unit : (V.νη.comp L.neutral).unit = (F).unit := by
  rwₒ [Sheet.Map.comp_unit, Sheet.Map.StrictMul.unit_one («F» := V.νη),
    ← Ob.id_one, Sheet.Arr.id_comp]
  exact (data L).image_unit

theorem comp_neutral_split (X Y) :
    (V.νη.comp L.neutral).split X Y = (F).split X Y := by
  rwₒ [Sheet.Map.comp_split, V.νη.split_idT, Sheet.Arr.id_comp]
  exact (data L).image_split X Y

instance : L.neutral.LengthPreserving := by
  refine .of_rk (fun X _ => ?_)
  rwₒ [← V.νη.rk_ob, neutral_ob, L.g.rk_ob, Sheet.Map.rk_ob]

theorem pass_neutral (h : UP.Fits U A) :
    L.Pass (fun i => (A i).widen) (L.g.upLink (h.ob S))
      (L.neutral.ob (UP.ob U A)).widen := by
  rw [neutral,(data L).lift_ob]
  change L.Pass _ _ (n L (UP.ob U A)).widen
  rw [n_widen L h]
  exact (b L h).pass

theorem isom_neutral (h : UP.Fits U A) (c : L.BLink)
    (e : ∀ᶠ i in U, c.src i = (A i).widen) :
    V.Isom (L.neutral.ob (UP.ob U A)).widen c.tgt c.g.iso := by
  rw [neutral, (data L).lift_ob]
  exact compare L h c e

end
end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
