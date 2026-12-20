module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.BArr
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkSub
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Interval
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntervalIntegral
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Relax

/-!
# Sub and quotient bundles at recovering cuts

These intervals pass to the corresponding bundles of the limit,
including inclusion and projection arrows. Further cutting in them
is again described by recovering cuts in the original bundle.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Filter Topology

namespace Reg

variable {W : Coh} [W.Strict] {A B : W.C.Ob} {X : W.G.Cut}

theorem below_pre_of (h : W.Reg A X) (i : W.Integral B A ((W.η.ob A).incl X)) :
    W.Below B (W.pre A X) := by
  constructor
  rw [← h.integral_incl_comp i.on.src.symm, Arr.comp_id i.on.src]
  exact i

theorem post_below_of (h : W.Reg A X) (i : W.Integral A B ((W.η.ob A).proj X)) :
    W.Below (W.post A X) B := by
  constructor
  rw [← h.integral_comp_proj h.eta_post, Arr.id_comp h.eta_post.symm]
  exact i

end Reg

namespace Ultra.BLink

variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}
variable {a b : L.BLink} {xs ys : ∀ i, (W i).G.Cut} {x y : V.G.Cut}

namespace Recover
variable (h : a.Recover xs x)
include h

theorem incl :
    (a.g.sub xs).Arr a.g (fun i => ((W i).η.ob (a.src i)).incl (xs i))
      ((V.η.ob a.tgt).incl x) := by
  rw [← h.cut.eq, a.eta_tgt]
  exact (Sheet.Map.UPLink.Arr.incl a.g xs).congr
    (a.eta_src.mono fun _ hi => by rw [hi])

theorem projG :
    a.g.Arr (a.g.quot xs) (fun i => ((W i).η.ob (a.src i)).proj (xs i))
      ((V.η.ob a.tgt).proj x) := by
  rw [← h.cut.eq, a.eta_tgt]
  exact (Sheet.Map.UPLink.Arr.proj a.g xs).congr
    (a.eta_src.mono fun _ hi => by rw [hi])

variable [∀ i, (W i).Strict] [V.Strict] [L.BundleLaws]

theorem pass_pre :
    L.Pass (fun i => (W i).pre (a.src i) (xs i)) (a.g.sub xs) (V.pre a.tgt x) := by
  let b := L.mkBLink h.adm_pre (a.g.sub xs) (by
    filter_upwards [h.ev, a.eta_src] with i hi he
    rw [hi.eta_pre, he]; rfl)
  have below : V.Below b.tgt (V.pre a.tgt x) :=
    h.reg.below_pre_of (b.integral a h.incl (h.ev.mono fun _ hi => hi.integral_incl))
  have d : V.d b.tgt = V.deg a.tgt x :=
    tendsto_nhds_unique b.d (h.lim.congr' (h.ev.mono fun _ hi => hi.d_pre.symm))
  rw [← below.eq_of_d (by rw [h.reg.d_pre, d])]
  exact b.pass

theorem pass_post :
    L.Pass (fun i => (W i).post (a.src i) (xs i)) (a.g.quot xs) (V.post a.tgt x) := by
  let b := L.mkBLink h.adm_post (a.g.quot xs) (by
    filter_upwards [h.ev, a.eta_src] with i hi he
    rw [hi.eta_post, he]; rfl)
  have below : V.Below (V.post a.tgt x) b.tgt :=
    h.reg.post_below_of (a.integral b h.projG (h.ev.mono fun _ hi => hi.integral_proj))
  have d : V.d b.tgt = V.d a.tgt - V.deg a.tgt x :=
    tendsto_nhds_unique b.d ((a.d.sub h.lim).congr' (h.ev.mono fun _ hi => hi.d_post.symm))
  rw [below.eq_of_d (by rw [h.reg.d_post, d])]
  exact b.pass

/-- Bundle link for the saturated subbundle. -/
def pre : L.BLink := ⟨_,_,_,h.pass_pre⟩

/-- Bundle link for the quotient bundle. -/
def post : L.BLink := ⟨_,_,_,h.pass_post⟩

@[simp] theorem src_pre : h.pre.src = fun i => (W i).pre (a.src i) (xs i) := rfl
@[simp] theorem tgt_pre : h.pre.tgt = V.pre a.tgt x := rfl
@[simp] theorem g_pre : h.pre.g = a.g.sub xs := rfl

@[simp] theorem src_post : h.post.src = fun i => (W i).post (a.src i) (xs i) := rfl
@[simp] theorem tgt_post : h.post.tgt = V.post a.tgt x := rfl
@[simp] theorem g_post : h.post.g = a.g.quot xs := rfl

theorem inc :
    h.pre.Arr a (fun i => (W i).inc (a.src i) (xs i)) (V.inc a.tgt x) where
  host := .of_forall fun _ => inc_on ..
  on := inc_on ..
  eta := by
    rw [h.reg.eta_inc]
    exact h.incl.congr (h.ev.mono fun _ hi => hi.eta_inc.symm)

theorem proj :
    a.Arr h.post (fun i => (W i).proj (a.src i) (xs i)) (V.proj a.tgt x) where
  host := .of_forall fun _ => proj_on ..
  on := proj_on ..
  eta := by
    rw [h.reg.eta_proj]
    exact h.projG.congr (h.ev.mono fun _ hi => hi.eta_proj.symm)

theorem incl_map (k : h.pre.Recover ys y) :
    a.Recover
      (fun i => (((W i).η.ob (a.src i)).incl (xs i)).map (ys i))
      (((V.η.ob a.tgt).incl x).map y) where
  cut := h.incl.map k.cut
  reg := h.reg.reg_incl_map k.reg
  ev := (h.ev.and k.ev).mono fun _ hi => hi.1.reg_incl_map hi.2
  lim := by
    rw [h.reg.deg_incl_map k.reg]
    exact k.lim.congr' ((h.ev.and k.ev).mono fun _ hi => (hi.1.deg_incl_map hi.2).symm)

theorem proj_comap (k : h.post.Recover ys y) :
    a.Recover
      (fun i => (((W i).η.ob (a.src i)).proj (xs i)).comap (ys i))
      (((V.η.ob a.tgt).proj x).comap y) where
  cut := h.projG.comap k.cut
  reg := h.reg.reg_proj_comap k.reg
  ev := (h.ev.and k.ev).mono fun _ hi => hi.1.reg_proj_comap hi.2
  lim := by
    rw [h.reg.deg_proj_comap k.reg]
    exact (h.lim.add k.lim).congr'
      ((h.ev.and k.ev).mono fun _ hi => (hi.1.deg_proj_comap hi.2).symm)

theorem incl_comap (k : a.Recover ys y) (le : y ≤ x) :
    h.pre.Recover
      (fun i => (((W i).η.ob (a.src i)).incl (xs i)).comap (ys i))
      (((V.η.ob a.tgt).incl x).comap y) where
  cut := h.incl.comap k.cut
  reg := h.reg.reg_incl_comap k.reg
  ev := (h.ev.and k.ev).mono fun _ hi => hi.1.reg_incl_comap hi.2
  lim := by
    rw [tgt_pre, h.reg.deg_incl_comap k.reg le]
    have z : a.Recover (xs ⊓ ys) y := (inf_comm ys xs) ▸ (k.inf_sup h le).1
    exact z.lim.congr'
      ((h.ev.and k.ev).mono fun _ hi => (hi.1.deg_incl_comap_inf hi.2).symm)

theorem proj_map (k : a.Recover ys y) (le : x ≤ y) :
    h.post.Recover
      (fun i => (((W i).η.ob (a.src i)).proj (xs i)).map (ys i))
      (((V.η.ob a.tgt).proj x).map y) where
  cut := h.projG.map k.cut
  reg := h.reg.reg_proj_map k.reg
  ev := (h.ev.and k.ev).mono fun _ hi => hi.1.reg_proj_map hi.2
  lim := by
    rw [tgt_post, h.reg.deg_proj_map k.reg le]
    exact ((h.inf_sup k le).2.lim.sub h.lim).congr'
      ((h.ev.and k.ev).mono fun _ hi => (hi.1.deg_proj_map_sup hi.2).symm)

end Recover

namespace Arr

variable [∀ i, (W i).Strict] [V.Strict] [L.BundleLaws]
variable {f : ∀ i, (W i).C.Arr} {g : V.C.Arr}
variable (p : a.Arr b f g) (hx : a.Recover xs x) (hy : b.Recover ys y)
variable (le : ∀ᶠ i in U, ((W i).η.arr (f i)).map (xs i) ≤ ys i)
include p le

theorem preMap : hx.pre.Arr hy.pre
    (fun i => (W i).preMap (f i) (xs i) (ys i)) (V.preMap g x y) where
  host := p.host.mono fun i hi => (W i).preMap_on hi _ _
  on := V.preMap_on p.on _ _
  eta := by
    have le' := b.valCone.le (p.eta.map hx.cut) hy.cut le
    rw [V.eta_preMap p.on hx.reg hy.reg le']
    have h := p.eta.subMap le
    rw [hx.cut.eq, hy.cut.eq] at h
    apply h.congr
    filter_upwards [p.host, hx.ev, hy.ev, le] with i pi xi yi li using
      ((W i).eta_preMap pi xi yi li).symm

theorem postMap : hx.post.Arr hy.post
    (fun i => (W i).postMap (f i) (xs i) (ys i)) (V.postMap g x y) where
  host := p.host.mono fun i hi => (W i).postMap_on hi _ _
  on := V.postMap_on p.on _ _
  eta := by
    have le' := b.valCone.le (p.eta.map hx.cut) hy.cut le
    rw [V.eta_postMap p.on hx.reg hy.reg le']
    have h := p.eta.quotMap le
    rw [hx.cut.eq, hy.cut.eq] at h
    apply h.congr
    filter_upwards [p.host, hx.ev, hy.ev, le] with i pi xi yi li using
      ((W i).eta_postMap pi xi yi li).symm

end Arr
end Ultra.BLink
end OAI.NumberTheory.BSD.RADCOM.Coh
