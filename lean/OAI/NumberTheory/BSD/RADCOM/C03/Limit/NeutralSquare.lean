module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Neutral
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.SquareBasic
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalReflection
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-!
# Neutral and bundle links

`L.nSquare` sends neutral links to generic ones. Underlies bundle
passage for the corresponding bundles (`L.ofNeutral`). Conversely,
any generic link underlying bundle passage lifts to a neutral link.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter Topology

variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}

open Sheet.Map.UPLink

variable [∀ i, (W i).Core] [V.Core] [L.BundleLaws]

local notation "S" => (fun i => Coh.νη (W i))

variable (L) in
def nSquare :
    UP.Square (fun i => i) L.neutral L.g S V.νη where
  tendsto := tendsto_id
  bind l := {
    fits := l.fits.ob S
    dom := L.g.dom_all _
    iso := V.νη.arr l.iso
    iso_on := by simpa only [neutral_ob, UP.map_ob S l.fits] using V.νη.arr_on l.iso_on
    isIso := V.νη.iso_arrT l.isIso }
  natural {l m f g} h := by
    refine arr_of_square (h.host.mono fun i hi => (S i).arr_on hi)
      (V.νη.arr_on h.on).src ?_
    have := congrArg V.νη.arr h.square
    rwₒ [V.νη.arr_compT (l.iso_on.tgt.trans h.on.src.symm),
      V.νη.arr_compT ((L.neutral.arr_on h.up_on).tgt.trans m.iso_on.src.symm), neutral_arr, UP.map_arr S h.fits] at this
    exact this

variable (l m : L.neutral.UPLink)

theorem iso_nSquare : (L.nSquare.send l).iso = V.νη.arr l.iso := rfl

variable (L) in
@[simp] theorem nSquare_one : L.nSquare.send 1 = 1 :=
  Sheet.Map.UPLink.ext (funext fun i => (S i).ob_one) L.neutral_unit

@[simp] theorem nSquare_mul :
    L.nSquare.send (l * m) = L.nSquare.send l * L.nSquare.send m := by
  refine Sheet.Map.UPLink.ext (funext fun i => (S i).ob_mulT ..) ?_
  rw [iso_nSquare, ← iso_toLink, ← iso_toLink, toLink_mul, toLink_mul,
    Sheet.Map.Link.iso_mul, Sheet.Map.Link.iso_mul]
  rwₒ [V.νη.arr_compT, V.νη.arr_mulT, neutral_split]
  simp only [src_toLink, UP.map_ob S l.fits, UP.map_ob S m.fits]
  rfl

variable (L)

/-- Bundle link underlying a neutral link. -/
def ofNeutral (l : L.neutral.UPLink) : L.BLink where
  src i := (l.src i).widen
  tgt := l.tgt.widen
  g := L.nSquare.send l
  pass := by
    let d := L.mkBLink (L.passLaw.typed (L.pass_neutral l.fits)).1
      (L.nSquare.send l) (.of_forall fun _ => rfl)
    have i : V.Isom (L.neutral.ob (UP.ob U l.src)).widen l.tgt.widen d.g.iso :=
      V.isom (V.bundle_widen _) (V.NIncl.arr_on l.iso_on)
        (V.NIncl.iso_arrT l.isIso) rfl
    rw [← i.transport_eq, (L.isom_neutral l.fits d (.of_forall fun _ => rfl)).transport_eq]
    exact d.pass

variable {L}

@[simp] theorem src_ofNeutral : (L.ofNeutral l).src = fun i => (l.src i).widen := rfl
@[simp] theorem tgt_ofNeutral : (L.ofNeutral l).tgt = l.tgt.widen := rfl
@[simp] theorem g_ofNeutral : (L.ofNeutral l).g = L.nSquare.send l := rfl

variable (L) in
@[simp] theorem ofNeutral_one : L.ofNeutral 1 = 1 :=
  BLink.ext rfl rfl L.nSquare_one

@[simp] theorem ofNeutral_mul :
    L.ofNeutral (l * m) = L.ofNeutral l * L.ofNeutral m :=
  BLink.ext rfl rfl (nSquare_mul l m)

variable (L) in
@[simp] theorem ofNeutral_zero : L.ofNeutral 0 = 0 :=
  BLink.ext rfl rfl L.nSquare.send_zero

@[simp] theorem ofNeutral_plus :
    L.ofNeutral (l.plus m) = (L.ofNeutral l).plus (L.ofNeutral m) :=
  BLink.ext rfl rfl (L.nSquare.send_plus l m)

theorem ofNeutral_injective : Function.Injective L.ofNeutral := by
  intro l m h
  apply L.nSquare.injective_on _ _ (congrArg BLink.g h)
  · exact funext fun _ => Ob.widen_injective (congrFun (congrArg BLink.src h) _)
  · exact Ob.widen_injective (congrArg BLink.tgt h)

theorem ofNeutral_arr {f g} : l.Arr m f g ↔
    (L.ofNeutral l).Arr (L.ofNeutral m) (fun i => (f i).widen) g.widen := by
  refine ⟨fun h => ⟨h.host.mono (fun i hi => (W i).NIncl.arr_on hi),
    V.NIncl.arr_on h.on, L.nSquare.arr h⟩, fun k => ?_⟩
  exact L.nSquare.reflect_arr
    (k.host.mono fun _ hi => ⟨Ob.widen_injective hi.src,Ob.widen_injective hi.tgt⟩)
    ⟨Ob.widen_injective k.on.src,Ob.widen_injective k.on.tgt⟩ k.eta

variable {A : ∀ i, (W i).N.Ob} {B : V.N.Ob} {g : L.g.UPLink}

theorem exists_nBind (e : g.src = fun i => (W i).νη.ob (A i))
    (p : L.Pass (fun i => (A i).widen) g B.widen) :
    ∃ b : L.neutral.Bind A B, L.nSquare.send b.link = g := by
  have h : UP.Fits U A := (UP.fits_ob_iff S).mp (e ▸ g.fits)
  have iso := L.isom_neutral h ⟨_,_,_,p⟩ (.of_forall fun _ => rfl)
  obtain ⟨f,on,k⟩ := V.lift_νη (Y := B) iso.toIntegral
  have t : f.Iso := by
    rw [← V.νη.iso_arr_iffT, k]
    exact g.isIso
  exact ⟨⟨h,L.neutral.dom_all _,f,on,t⟩, Sheet.Map.UPLink.ext e.symm k⟩

theorem exists_nBind_iff :
    (∃ b : L.neutral.Bind A B, L.nSquare.send b.link = g) ↔
      g.src = (fun i => (W i).νη.ob (A i)) ∧ L.Pass (fun i => (A i).widen) g B.widen :=
  ⟨fun ⟨b,e⟩ => e ▸ ⟨rfl,(L.ofNeutral b.link).pass⟩,
    fun ⟨e,p⟩ => exists_nBind e p⟩

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
