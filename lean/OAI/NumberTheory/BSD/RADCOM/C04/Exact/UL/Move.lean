module

public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.TableLink
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.BArr

/-!
# Cover transport
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter Topology

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
  {W : ι → Coh} {V : Coh} {L : Ultra U W V}

theorem BBind.eq_of_id {X Y} {a b : L.BBind X Y}
    (h : a.link.Arr b.link (fun i => (X i).id) Y.id) : a = b :=
  ext (Sheet.Map.UPLink.eq_of_mono rfl h.eta (BLink.Arr.id b.link).eta
    (V.η.mono_arrT (Ob.mono_id _)))

variable [V.Strict] [L.BundleLaws]

theorem BBind.move {X Y} (a : L.BBind X Y) {X' : ∀ i, (W i).C.Ob} {Y' : V.C.Ob}
    (e : ∀ᶠ i in U, X i = X' i) {j : V.C.Arr} (h : j :ₒ Y ⟶ Y') (iso : j.Iso) :
    ∃ b : L.BBind X' Y', a.link.Arr b.link (fun i => (X i).id) j := by
  let m := a.link.g.post (V.η.arr_on h) (V.η.iso_arrT iso)
  obtain ⟨Z,k⟩ := L.passLaw.exists_pass a.link.adm m (.of_forall fun _ => rfl)
  let z : L.BLink := ⟨_,_,_,k⟩
  have c : a.link.g.cmp z.g = V.η.arr j := a.link.g.cmp_post (V.η.arr_on h) (V.η.iso_arrT iso)
  have k' : L.Pass X' m Y' := by
    have i := BLink.isom_cmp (a := a.link) (b := z) (.of_forall fun _ => rfl)
    rw [c] at i
    rw [← i.tgt_unique (V.isom_eta a.link.bundle_tgt h iso)]
    exact k.congr e
  have r := m.same_replaceSrc (X := fun i => (W i).η.ob (X' i)) (e.mono fun _ x => congrArg _ x)
  refine ⟨.mk' _ rfl (k'.same r), ⟨e.mono fun _ x => ⟨rfl,x⟩, h, ?_⟩⟩
  rw [link_mk']
  refine Sheet.Map.UPLink.Arr.same ?_ (.refl _) r
  apply (a.link.g.arr_post (V.η.arr_on h) (V.η.iso_arrT iso)).congr
  exact .of_forall fun i => ((W i).η.arr_idT _).symm

variable {N : Net}

theorem Cover.move {X : ∀ i, (W i).C.Table N} {Y} (a : L.Cover X Y)
    {X' : ∀ i, (W i).C.Table N} {Y' : V.C.Table N}
    (e : ∀ᶠ i in U, X i = X' i) (val : Y'.Valid)
    {j} (h : Y.IsHom Y' j) (iso : ∀ v, (j v).Iso) :
    ∃ b : L.Cover X' Y',
      ∀ v, (a.pt v).Arr (b.pt v) (fun i => ((X i).obj v).id) (j v) := by
  choose b hb using fun v =>
    (a.bind v).move (X' := fun i => (X' i).obj v) (e.mono fun _ x => x ▸ rfl) (h.on v) (iso v)
  refine ⟨⟨b, ?_⟩,hb⟩
  intro f
  have k := (b (N.src f)).link.arr_self (b (N.tgt f)).link (f := fun i => (X' i).arr f) (by
    filter_upwards [(a.edge f).host,e] with i t x
    change (X' i).arr f :ₒ (X' i).obj _ ⟶ (X' i).obj _
    rw [← x]; exact t)
  have u := (k.comp (hb _)).eq_of ((hb _).comp (a.edge f)) (by
    filter_upwards [(a.edge f).host,e] with i t x
    rw [← x]
    exact (Sheet.Arr.comp_id t.src).trans (Sheet.Arr.id_comp t.tgt).symm)
  rw [h.comm f] at u
  rwa [← (iso _).epi.cancel ((h.on _).tgt.trans k.src.symm)
    ((h.on _).tgt.trans (val f).src.symm) u]

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
