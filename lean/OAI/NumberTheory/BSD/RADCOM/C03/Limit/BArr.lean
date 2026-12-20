module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Basic
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkArr
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-!
# Arrows on bundle links
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter Topology

variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}

namespace BLink
variable {f g : ∀ i, (W i).C.Arr} {f' g' : V.C.Arr}

section
variable (a b : L.BLink)

theorem arr_on (f) : a.arr b f :ₒ a.tgt ⟶ b.tgt :=
  V.lift_on ..

@[simp] theorem src_arr (f) : (a.arr b f).src = a.tgt := (a.arr_on b f).src
@[simp] theorem tgt_arr (f) : (a.arr b f).tgt = b.tgt := (a.arr_on b f).tgt

theorem arr_congr (h : ∀ᶠ i in U, f i = g i) : a.arr b f = a.arr b g :=
  congrArg (V.lift a.tgt b.tgt) (a.g.arr_congr b.g (h.mono fun _ hi => congrArg _ hi))

theorem arr_self [L.BundleLaws] (h : ∀ᶠ i in U, f i :ₒ a.src i ⟶ b.src i) :
    a.Arr b f (a.arr b f) :=
  BundleLaws.arr a b h

end

variable {a b c d : L.BLink}
namespace Arr

theorem src (h : a.Arr b f f') : f'.src = a.tgt := h.on.src
theorem tgt (h : a.Arr b f f') : f'.tgt = b.tgt := h.on.tgt

theorem eq (h : a.Arr b f f') : a.arr b f = f' := by
  rw [arr,h.eta.eq]
  exact V.lift_eta a.bundle_tgt b.bundle_tgt h.on

theorem unique (h : a.Arr b f f') (k : a.Arr b f g') : f' = g' := h.eq.symm.trans k.eq

theorem eq_of (h : a.Arr b f f') (k : a.Arr b g g') (e : ∀ᶠ i in U, f i = g i) :
    f' = g' :=
  h.eq.symm.trans ((a.arr_congr b e).trans k.eq)

theorem congr (h : a.Arr b f f') (e : ∀ᶠ i in U, f i = g i) : a.Arr b g f' :=
  ⟨(h.host.and e).mono (fun _ ⟨hi,he⟩ => he ▸ hi), h.on,
   h.eta.congr (e.mono fun _ he => congrArg _ he)⟩

theorem short [L.BundleLaws] (h : a.Arr b f f') (k : b.Arr c g g')
    (s : ∀ᶠ i in U, ShortExact (f i) (g i)) : ShortExact f' g' :=
  BundleLaws.short h k s

end Arr

section
variable (a b) [L.BundleLaws]
variable {s : ∀ i, (W i).G.Arr} {t : V.G.Arr}

theorem integral (h : a.g.Arr b.g s t)
    (e : ∀ᶠ i in U, (W i).Integral (a.src i) (b.src i) (s i)) :
    V.Integral a.tgt b.tgt t := by
  let f := fun i => (W i).lift (a.src i) (b.src i) (s i)
  have k := a.arr_self b (f := f) (.of_forall fun _ => lift_on ..)
  exact ⟨a.bundle_tgt, b.bundle_tgt, by rw [a.eta_tgt,b.eta_tgt]; exact h.on,
    _, k.on, (k.eta.congr (e.mono fun _ hi => hi.eta_lift)).unique h⟩

theorem Arr.lift (h : a.g.Arr b.g s t)
    (e : ∀ᶠ i in U, (W i).Integral (a.src i) (b.src i) (s i)) :
    a.Arr b (fun i => (W i).lift (a.src i) (b.src i) (s i)) (V.lift a.tgt b.tgt t) where
  host := .of_forall fun _ => lift_on ..
  on := V.lift_on ..
  eta := by
    rw [(a.integral b h e).eta_lift]
    exact h.congr (e.mono fun _ hi => hi.eta_lift.symm)

end

section
variable (a b)

theorem id_eta (e : a.g = b.g) :
    a.g.Arr b.g (fun i => ((W i).η.ob (a.src i)).id) (V.η.ob a.tgt).id := by
  rw [← e, a.eta_tgt]
  exact (Sheet.Map.UPLink.Arr.id a.g).congr
    (a.eta_src.mono fun _ hi => congrArg _ hi.symm)

theorem below [L.BundleLaws] (e : a.g = b.g)
    (h : ∀ᶠ i in U, (W i).Below (a.src i) (b.src i)) :
    V.Below a.tgt b.tgt :=
  ⟨a.integral b (a.id_eta b e) (h.mono fun _ hi => hi.toIntegral)⟩

theorem Arr.incl [L.BundleLaws] (e : a.g = b.g)
    (h : ∀ᶠ i in U, (W i).Below (a.src i) (b.src i)) :
    a.Arr b (fun i => (W i).incl (a.src i) (b.src i)) (V.incl a.tgt b.tgt) :=
  Arr.lift a b (a.id_eta b e) (h.mono fun _ hi => hi.toIntegral)

end
namespace Arr

theorem id (a : L.BLink) : a.Arr a (fun i => (a.src i).id) a.tgt.id where
  host := .of_forall fun _ => ⟨rfl,rfl⟩
  on := ⟨rfl,rfl⟩
  eta := by simpa only [Sheet.Map.arr_idT] using a.id_eta a rfl

theorem comp (h : b.Arr c g g') (k : a.Arr b f f') :
    a.Arr c (fun i => g i ⊚ f i) (g' ⊚ f') where
  host := (h.host.and k.host).mono fun _ ⟨hi,ki⟩ => hi.comp ki
  on := h.on.comp k.on
  eta := by
    rw [V.η.arr_compT (k.tgt.trans h.src.symm)]
    exact (h.eta.comp k.eta).congr ((h.host.and k.host).mono fun i ⟨hi,ki⟩ =>
      ((W i).η.arr_compT (ki.tgt.trans hi.src.symm)).symm)

theorem add (h : a.Arr b f f') (k : a.Arr b g g') :
    a.Arr b (fun i => f i + g i) (f' + g') where
  host := h.host.mono fun _ hi => ⟨hi.src,hi.tgt⟩
  on := ⟨h.src,h.tgt⟩
  eta := by
    rw [V.η.arr_addT (h.on.par k.on)]
    exact (h.eta.add k.eta).congr ((h.host.and k.host).mono fun i ⟨hi,ki⟩ =>
      ((W i).η.arr_addT (hi.par ki)).symm)

theorem sub (h : a.Arr b f f') (k : a.Arr b g g') :
    a.Arr b (fun i => f i - g i) (f' - g') where
  host := h.host.mono fun _ hi => ⟨hi.src,hi.tgt⟩
  on := ⟨h.src,h.tgt⟩
  eta := by
    rw [V.η.arr_subT (h.on.par k.on)]
    exact (h.eta.sub k.eta).congr ((h.host.and k.host).mono fun i ⟨hi,ki⟩ =>
      ((W i).η.arr_subT (hi.par ki)).symm)

theorem neg (h : a.Arr b f f') : a.Arr b (fun i => -f i) (-f') where
  host := h.host.mono fun _ hi => hi.neg
  on := h.on.neg
  eta := by simpa only [Sheet.Map.arr_negT] using h.eta.neg

theorem zero (a b : L.BLink) :
    a.Arr b (fun i => (a.src i).zero (b.src i)) (a.tgt.zero b.tgt) where
  host := .of_forall fun _ => ⟨rfl,rfl⟩
  on := ⟨rfl,rfl⟩
  eta := by
    simp only [Sheet.Map.arr_zeroT, a.eta_tgt, b.eta_tgt]
    apply (Sheet.Map.UPLink.Arr.zero a.g b.g).congr
    filter_upwards [a.eta_src,b.eta_src] with i ha hb
    rw [ha,hb]

theorem mono (h : a.Arr b f f') (e : ∀ᶠ i in U, (f i).Mono) : f'.Mono :=
  a.bundle_tgt.mono h.src (h.eta.mono (e.mono fun i hi => (W i).η.mono_arrT hi))

theorem iso [L.BundleLaws] (h : a.Arr b f f') (e : ∀ᶠ i in U, (f i).Iso) : f'.Iso := by
  refine a.bundle_tgt.iso h.on (h.eta.iso (e.mono fun i hi => (W i).η.iso_arrT hi)) ?_
  exact le_of_tendsto_of_tendsto b.d a.d ((h.host.and e).mono fun i ⟨hi,ki⟩ =>
    ((W i).d_iso hi ki).ge)

theorem inv [L.BundleLaws] (h : a.Arr b f f') (e : ∀ᶠ i in U, (f i).Iso) :
    b.Arr a (fun i => (f i).inv) f'.inv where
  host := h.host.mono fun _ hi => by simp [hi.src, hi.tgt]
  on := by simp [h.src,h.tgt]
  eta := by
    rw [V.η.arr_invT (h.iso e)]
    exact (h.eta.inv (e.mono fun i hi => (W i).η.iso_arrT hi)).congr
      (e.mono fun i hi => ((W i).η.arr_invT hi).symm)

variable [∀ i, (W i).Strict] [V.Strict]

theorem fst (a b : L.BLink) :
    (a.plus b).Arr a (fun i => (a.src i).fst (b.src i)) (a.tgt.fst b.tgt) where
  host := .of_forall fun _ => ⟨rfl,rfl⟩
  on := ⟨rfl,rfl⟩
  eta := by
    simp only [Sheet.Map.arr_fstT, g_plus, a.eta_tgt, b.eta_tgt]
    apply (Sheet.Map.UPLink.Arr.fst a.g b.g).congr
    filter_upwards [a.eta_src,b.eta_src] with i ha hb
    rw [ha,hb]

theorem snd (a b : L.BLink) :
    (a.plus b).Arr b (fun i => (a.src i).snd (b.src i)) (a.tgt.snd b.tgt) where
  host := .of_forall fun _ => ⟨rfl,rfl⟩
  on := ⟨rfl,rfl⟩
  eta := by
    simp only [Sheet.Map.arr_sndT, g_plus, a.eta_tgt, b.eta_tgt]
    apply (Sheet.Map.UPLink.Arr.snd a.g b.g).congr
    filter_upwards [a.eta_src,b.eta_src] with i ha hb
    rw [ha,hb]

theorem inl (a b : L.BLink) :
    a.Arr (a.plus b) (fun i => (a.src i).inl (b.src i)) (a.tgt.inl b.tgt) where
  host := .of_forall fun _ => ⟨rfl,rfl⟩
  on := ⟨rfl,rfl⟩
  eta := by
    simp only [Sheet.Map.arr_inlT, g_plus, a.eta_tgt, b.eta_tgt]
    apply (Sheet.Map.UPLink.Arr.inl a.g b.g).congr
    filter_upwards [a.eta_src,b.eta_src] with i ha hb
    rw [ha,hb]

theorem inr (a b : L.BLink) :
    b.Arr (a.plus b) (fun i => (a.src i).inr (b.src i)) (a.tgt.inr b.tgt) where
  host := .of_forall fun _ => ⟨rfl,rfl⟩
  on := ⟨rfl,rfl⟩
  eta := by
    simp only [Sheet.Map.arr_inrT, g_plus, a.eta_tgt, b.eta_tgt]
    apply (Sheet.Map.UPLink.Arr.inr a.g b.g).congr
    filter_upwards [a.eta_src,b.eta_src] with i ha hb
    rw [ha,hb]

theorem swap (a b : L.BLink) :
    (a * b).Arr (b * a) (fun i => (a.src i).swap (b.src i)) (a.tgt.swap b.tgt) where
  host := .of_forall fun _ => Ob.swap_on ..
  on := Ob.swap_on ..
  eta := by
    simp only [Sheet.Map.arr_swapT, g_mul, a.eta_tgt, b.eta_tgt]
    apply (Sheet.Map.UPLink.Arr.swap a.g b.g).congr
    filter_upwards [a.eta_src,b.eta_src] with i ha hb
    rw [ha,hb]

theorem plus (h : a.Arr b f f') (k : c.Arr d g g') :
    (a.plus c).Arr (b.plus d) (fun i => f i ⊞ g i) (f' ⊞ g') where
  host := (h.host.and k.host).mono fun _ ⟨hi,ki⟩ => hi.plus ki
  on := h.on.plus k.on
  eta := by simpa only [Sheet.Map.arr_plusT, g_plus] using h.eta.plus k.eta

theorem mul (h : a.Arr b f f') (k : c.Arr d g g') :
    (a * c).Arr (b * d) (fun i => f i * g i) (f' * g') where
  host := (h.host.and k.host).mono fun _ ⟨hi,ki⟩ => hi.mul ki
  on := h.on.mul k.on
  eta := by simpa only [Sheet.Map.arr_mulT, g_mul] using h.eta.mul k.eta

theorem pair (h : a.Arr b f f') (k : a.Arr c g g') :
    a.Arr (b.plus c) (fun i => (f i).pair (g i)) (f'.pair g') where
  host := (h.host.and k.host).mono fun _ ⟨hi,ki⟩ => hi.pair ki
  on := h.on.pair k.on
  eta := by
    rw [V.η.arr_pairT (h.src.trans k.src.symm)]
    exact (h.eta.pair k.eta).congr ((h.host.and k.host).mono fun i ⟨hi,ki⟩ =>
      ((W i).η.arr_pairT (hi.src.trans ki.src.symm)).symm)

theorem copair (h : a.Arr b f f') (k : c.Arr b g g') :
    (a.plus c).Arr b (fun i => (f i).copair (g i)) (f'.copair g') where
  host := (h.host.and k.host).mono fun _ ⟨hi,ki⟩ => hi.copair ki
  on := h.on.copair k.on
  eta := by
    rw [V.η.arr_copairT (h.tgt.trans k.tgt.symm)]
    exact (h.eta.copair k.eta).congr ((h.host.and k.host).mono fun i ⟨hi,ki⟩ =>
      ((W i).η.arr_copairT (hi.tgt.trans ki.tgt.symm)).symm)

end Arr

theorem Arr.one : (1 : L.BLink).Arr 1 (fun _ => 1) 1 := by
  simpa only [src_one,Pi.one_apply,tgt_one,Ob.id_one] using Arr.id (1 : L.BLink)

/-- Comparison on changing links with the same bundle family. -/
def cmp (a b : L.BLink) : V.C.Arr :=
  a.arr b (fun i => (a.src i).id)

theorem cmp_on (a b : L.BLink) : a.cmp b :ₒ a.tgt ⟶ b.tgt := a.arr_on b _

@[simp] theorem src_cmp (a b : L.BLink) : (a.cmp b).src = a.tgt := (a.cmp_on b).src
@[simp] theorem tgt_cmp (a b : L.BLink) : (a.cmp b).tgt = b.tgt := (a.cmp_on b).tgt
@[simp] theorem cmp_self (a : L.BLink) : a.cmp a = a.tgt.id := (Arr.id a).eq

/-- Same bundle link up to ae changes. -/
structure Same (a b : L.BLink) : Prop where
  src : ∀ᶠ i in U, a.src i = b.src i
  tgt : a.tgt = b.tgt
  g : a.g.Same b.g

namespace Same

theorem refl (a : L.BLink) : a.Same a :=
  ⟨.of_forall fun _ => rfl, rfl, rfl⟩

theorem symm (h : a.Same b) : b.Same a :=
  ⟨h.src.mono fun _ hi => hi.symm, h.tgt.symm, h.g.symm⟩

theorem trans (h : a.Same b) (k : b.Same c) : a.Same c :=
  ⟨(h.src.and k.src).mono fun _ ⟨hi,ki⟩ => hi.trans ki, h.tgt.trans k.tgt, h.g.trans k.g⟩

theorem plus (h : a.Same c) (k : b.Same d) : (a.plus b).Same (c.plus d) :=
  ⟨(h.src.and k.src).mono fun _ ⟨hi,ki⟩ => congrArg₂ _ hi ki,
   congrArg₂ _ h.tgt k.tgt, h.g.plus k.g⟩

theorem mul (h : a.Same c) (k : b.Same d) : (a * b).Same (c * d) :=
  ⟨(h.src.and k.src).mono fun _ ⟨hi,ki⟩ => congrArg₂ _ hi ki,
   congrArg₂ _ h.tgt k.tgt, h.g.mul k.g⟩

theorem arr (h : a.Same c) (k : b.Same d) : a.arr b = c.arr d := by
  unfold BLink.arr
  rw [h.tgt,k.tgt,h.g.arr k.g]

theorem cmp (h : a.Same b) : a.cmp b = a.tgt.id := by
  rw [BLink.cmp, (refl a).arr h.symm]
  exact cmp_self a

end Same

theorem Arr.same (h : a.Arr b f f') (j : a.Same c) (k : b.Same d) :
    c.Arr d f f' where
  host := by
    filter_upwards [h.host,j.src,k.src] with i hi ji ki
    rwa [← ji, ← ki]
  on := by rw [← j.tgt, ← k.tgt]; exact h.on
  eta := h.eta.same j.g k.g

variable [L.BundleLaws]

theorem isom (a b : L.BLink) {s t} (h : a.g.Arr b.g s t)
    (e : ∀ᶠ i in U, (W i).Isom (a.src i) (b.src i) (s i)) :
    V.Isom a.tgt b.tgt t :=
  have he := e.mono (fun _ hi => hi.toIntegral)
  ⟨a.integral b h he, (Arr.lift a b h he).iso (e.mono fun _ hi => hi.iso_lift)⟩

section
variable (h : ∀ᶠ i in U, a.src i = b.src i)
include h

theorem arr_cmp : a.Arr b (fun i => (a.src i).id) (a.cmp b) :=
  a.arr_self b (h.mono fun _ hi => ⟨rfl,hi⟩)

theorem iso_cmp : (a.cmp b).Iso :=
  (arr_cmp h).iso (.of_forall fun _ => Ob.iso_id _)

theorem eta_cmp : V.η.arr (a.cmp b) = a.g.cmp b.g := by
  refine (arr_cmp h).eta.unique ((Sheet.Map.UPLink.arr_cmp ?_).congr ?_)
  · filter_upwards [a.eta_src, b.eta_src, h] with i ha hb hi
    rw [← ha, ← hb, hi]
  · filter_upwards [a.eta_src] with i hi
    rw [(W i).η.arr_idT,hi]

theorem isom_cmp : V.Isom a.tgt b.tgt (a.g.cmp b.g) :=
  V.isom a.bundle_tgt (a.cmp_on b) (iso_cmp h) (eta_cmp h)

theorem Same.of_g [V.Strict] (k : a.g.Same b.g) : a.Same b :=
  ⟨h, Coh.Isom.eq (by rw [a.eta_tgt, ← k.cmp]; exact isom_cmp h), k⟩

theorem transport_cmp [V.Strict] :
    V.transport a.tgt (a.g.cmp b.g) = b.tgt :=
  (isom_cmp h).transport_eq

theorem cmp_cmp (k : ∀ᶠ i in U, b.src i = c.src i) :
    b.cmp c ⊚ a.cmp b = a.cmp c := by
  refine ((arr_cmp k).comp (arr_cmp h)).eq_of
    (arr_cmp ((h.and k).mono fun _ ⟨hi,ki⟩ => hi.trans ki)) ?_
  filter_upwards [h] with i hi
  simp [hi]

theorem inv_cmp : (a.cmp b).inv = b.cmp a := by
  apply (iso_cmp h).epi.cancel (by simp) (by simp)
  rw [(iso_cmp h).inv_comp, cmp_cmp h (h.mono fun _ hi => hi.symm), cmp_self, src_cmp]

end

theorem Arr.cmp (h : a.Arr b f f') (k : c.Arr d f g') :
    g' ⊚ a.cmp c = b.cmp d ⊚ f' := by
  have e := h.host.and k.host
  have s := e.mono fun _ ⟨hi,ki⟩ => hi.src.symm.trans ki.src
  have t := e.mono fun _ ⟨hi,ki⟩ => hi.tgt.symm.trans ki.tgt
  exact (k.comp (arr_cmp s)).eq_of ((arr_cmp t).comp h)
    (h.host.mono fun _ hi => by rw [Sheet.Arr.comp_id hi.src, Sheet.Arr.id_comp hi.tgt])

end BLink

variable [L.BundleLaws] [V.Strict]

theorem Pass.same {A l m B} (h : L.Pass A l B) (e : l.Same m) : L.Pass A m B := by
  let a : L.BLink := ⟨_,_,_,h⟩
  obtain ⟨C,k⟩ := L.passLaw.exists_pass a.adm m
    ((a.eta_src.and e.src).mono fun _ ⟨hi,ei⟩ => hi.trans ei)
  let b : L.BLink := ⟨_,_,_,k⟩
  have p : a.Same b := .of_g (.of_forall fun _ => rfl) e
  rw [show B = C from p.tgt]
  exact k

/-- Normalize the source of the generic link. -/
def BLink.tighten (a : L.BLink) : L.BLink where
  src := a.src
  tgt := a.tgt
  g := a.g.replaceSrc (a.eta_src.mono fun _ hi => hi.symm)
  pass := a.pass.same (a.g.same_replaceSrc _)

theorem BLink.same_tighten (a : L.BLink) : a.Same a.tighten :=
  ⟨.of_forall fun _ => rfl, rfl, a.g.same_replaceSrc (a.eta_src.mono fun _ hi => hi.symm)⟩

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
