module
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.Layer
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Tensor
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Flow
import OAI.NumberTheory.BSD.RADCOM.Cat.Endpt.Align
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

/-!
# Stable transfer and assembly

Push a stable cut to the induced slice. It passes as the old cut
under our generic slot comparison, by stability and endpoint
alignment. Its degree has an indexwise lower bound, sufficient
for transferring the old degree at width-shift zero.

We then assemble AbilityTheory, reducing to local matching
(`BuildMatchTheory`) and other services.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Coh Filter Topology

private theorem affine :
  ∀ {W : Coh} [W.Here] {S : GoodSet} {F : W.C.RF}, F.IsRF S →
    ∀ {B x}, (F.slot B).Stable S x → ∀ w t,
      W.deg (F.S B (w+t)) (x (w+t)) =
        W.deg (F.S B w) (x w) + t * (F.slot B).rate x := by
  intro W _ S F h B x hx w t
  have e := (h.flow B).hasRate_deg hx w (w+t)
  rw [add_sub_cancel_left, mul_comm] at e
  exact sub_eq_iff_eq_add'.mp e

variable {W D : Coh} [W.Here] [D.Here]

omit [W.Here] in
private theorem push_gap {s : W.C.Slice} (h : W.Sat s) {X} (x : W.Reg s.host X) :
    W.deg s.host (X ⊓ (W.η.slice s).hi) - W.deg s.host (X ⊓ (W.η.slice s).lo) ≤
      W.deg s.obj ((W.η.slice s).push X) := by
  rw [h.deg_push' x]
  have g := W.supermod (x.inf h.reg_hi) h.reg_lo
  rw [inf_assoc, inf_eq_right.mpr (W.η.slice s).lo_le_hi] at g
  linarith

namespace Line
variable [EvalTheory]
  {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι} {L : Limit U (fun _ => W) D}
  {S : GoodSet} {G : QGroup}
  {C : Clock L S G} {l : Line C} {X : Rack W G} {x : ℝ → W.G.Cut} {w : ℝ}

theorem spool_cut (h : X.Valid C.R) (hx : X.slot.Stable S x) :
    (C.spool X w).g.Cut (fun k => x (C.width w k)) (C.i.g.cut (x w)) := by
  have b := (hx.reg w).le
  have pass := (C.winds w h).arr.map (C.i.const_cut b)
  have b' : C.i.g.cut (x w) ≤ (C.i.g.ob (W.η.ob (X.obj w))).full := by wt
  rw [Ob.map_id, inf_eq_left.mpr b'] at pass
  apply pass.congr
  filter_upwards [C.rises w] with k hk
  exact hx.map_eq (C.good k) hk

theorem Pin.stable {y} (h : l.Pin X w y) (hx : X.slot.Stable S x) :
    y.Cut (fun k => (W.η.slice (l.actual X w k)).push
      (x (C.width w k) * (W.η.ob (l.s k).host).full))
      (C.i.g.cut (x w) * (D.η.ob l.j.tgt).full) := by
  apply h.align.symm.push _ (.refl ..)
  rw [l.j.eta_tgt]
  apply ((spool_cut h.valid hx).mul (.full l.j.g)).congr
  filter_upwards [l.j.eta_src, l.input.src, l.cylinder_eta w h.valid, l.input.host, l.input.plain]
    with k e src cyl host p
  have b := (hx.reg (C.width w k)).le
  rw [← e, src, cyl, host]
  rwₒ [(Ob.valid_whole _).push_mul_any p.sat.eta, Ob.push_whole, inf_eq_left.mpr b,
    ← W.η.host_slice, p.sat.eta.push_full]
  rfl

namespace Build
variable [W.Scaled] [W.TorComplete] [HatTheory]
  {F : PhaseRF W S G} {Y : D.C.RF} {a : L.Cover (l.raw F) Y} (h : Build a)
include h

theorem stable {B} (hx : F.Stable B x) (w : ℝ) :
    let Z := C.i.g.cut (x w) * (D.η.ob l.j.tgt).full
    D.Reg (Y.S B (w+l.t)) Z ∧
    W.deg (F.fam.S B (w+l.t)) (x (w+l.t)) ≤ D.deg (Y.S B (w+l.t)) Z := by
  intro Z
  have lim := (l.input.tendsto_r.mul_const
    (W.deg (F.fam.S B (w+l.t)) (x (w+l.t)))).add
    (l.input.tendsto_d.mul_const ((F.fam.slot B).rate x))
  rw [one_mul, zero_mul, add_zero] at lim
  apply (a.pt (.slot B (w+l.t))).relax.lower_bound
    ((h.box B w).stable hx.toStable) _ lim
  all_goals
    simp only [Ultra.Cover.src_pt, l.raw_obj]
    filter_upwards [l.input.code, l.hats w (h.box B w).valid] with k code hk
    have hat : Hatted (F.fam.S B (C.width w k)) (F.boxHat C.R B (C.width w k)) _ _ := hk.1
    have reg : W.Reg (l.actual (F.boxRack C.R B) w k).host
        (x (C.width w k) * (W.η.ob (l.s k).host).full) := by
      rw [hat.host]
      exact (hx.reg _).mul code.lo.reg.bundle.reg_full
  · apply le_trans _ (push_gap hat.sat reg)
    rw [hat.host, hat.hi, hat.lo, h.ready.hats.tight hx _ code.hi,
      h.ready.hats.tight hx _ code.lo, ← l.shift,
      affine h.ready.isRF hx.toStable (w+l.t), code.sat.r_obj, code.sat.d_obj]
    unfold b
    exact le_of_eq (by ring)
  · exact hat.sat.reg_push reg

theorem transfer (ht : l.t = 0) {B} (hx : F.Stable B x) (w : ℝ) :
    let Z := C.i.g.cut (x w) * (D.η.ob l.j.tgt).full
    D.Reg (Y.S B w) Z ∧ W.deg (F.fam.S B w) (x w) ≤ D.deg (Y.S B w) Z := by
  simpa only [ht, add_zero] using h.stable hx w

end Build
end Line

/-! ### Assembly -/

universe u

class BuildMatchTheory : Prop where
  matching {ι : Type u} [Small.{1} ι] [UPTheory] [EvalTheory] {U : Ultrafilter ι} [FreeUl U]
    {W D : Coh} [W.Here] [D.Here] [W.Scaled] [D.Scaled] [W.TorComplete] [D.TorComplete]
    {L : Limit U (fun _ => W) D} [L.Here]
    {S : GoodSet} {G : QGroup}
    {C : Clock L S G} [C.i.Here] {l : Line C}
    {F : PhaseRF W S G} {Y : D.C.RF} {a : L.Cover (l.raw F) Y} :
    Line.Build a → Match S l.t (l.refRF F) Y

variable [HatTheory] [C08.CoreTheory]
  [PhaseRF.KernelTheory] [PhaseRF.PrSlotTheory] [RawTheory.{u}] [RFUITheory.{u}]
  [BuildMatchTheory.{u}]

section
variable [EvalTheory] [GearTheory]
variable {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι} [FreeUl U]
  [W.Scaled] [D.Scaled] [W.TorComplete] [D.TorComplete]
  {L : Limit U (fun _ => W) D} [L.Here]
  {S : GoodSet} {G : QGroup} {C : Clock L S G} [C.i.Here]

private theorem Line.renew (l : Line C) (F : PhaseRF W S G) :
    ∃ F' : PhaseRF D S G, F.Ready C.R →
      F'.Ready (C.R.push C.i.toStrong) ∧ Protect C.i.toMap l.j.tgt l.t F F' ∧
      ∃ a : L.Cover (l.raw F) F'.fam, Line.Build a := by
  by_cases h : F.Ready C.R
  · obtain ⟨Y,a,b⟩ := l.build h
    have g : Gear C.i.toMap l.j.tgt l.t F Y :=
      ⟨BuildMatchTheory.matching b, b.rf, b.rho, fun ht {_ _} hx => b.transfer ht hx, b.upper⟩
    obtain ⟨F',rfl,p,r⟩ :=
      GearTheory.ready C.i.toStrong l.input.neutral l.input.rank h g
    exact ⟨F', fun _ => ⟨r,p,a,b⟩⟩
  · exact ⟨⟨0,fun _ _ _ => Ob.id _,F.intensity,fun _ _ _ => ⟨rfl,rfl⟩⟩,
      fun hh => False.elim (h hh)⟩

private theorem Line.result (l : Line C) :
    ∃ renew, Event C.i.toMap (·.Ready C.R) (·.Ready (C.R.push C.i.toStrong))
      l.j.tgt l.t renew ∧
    ∀ F B P w, F.Ready C.R → P ≤ B.profile → F.Test P →
      ∃ (x : L.BLink), Layer C.i.toMap l.j.tgt l.t F (renew F) B P w x.tgt ∧
        ∃ u, (C.spool (F.prRack C.R B P) w).Thread l.s l.n l.j.g u x := by
  choose renew r using Line.renew l
  refine ⟨renew, ⟨l.input.neutral, l.input.rank,
    fun h => (r _ h).1, fun h => (r _ h).2.1, ?_⟩, ?_⟩
  · intro F₁ F₂ h₁ h₂ f hf
    obtain ⟨_,p₁,_,b₁⟩ := r F₁ h₁
    obtain ⟨_,p₂,_,b₂⟩ := r F₂ h₂
    obtain ⟨g,hg,e⟩ := b₁.hom b₂ hf
    exact ⟨g,p₁.isHom p₂ hf hg e,e⟩
  · intro F B P w h le test
    obtain ⟨_,p,_,b⟩ := r F h
    exact b.layer p ⟨test,le⟩ w

end

theorem abilityTheory [EvalTheory] [GearTheory] : AbilityTheory.{u} where
  ability := by
    intro up ev ι _ U _ W D _ _ _ _ _ _ L _ i _ S G R c hc
    obtain ⟨n,hn⟩ := FreeUl.exists_tendsto (U := U)
    let f := Infinite.natEmbedding S
    have ht : Tendsto (fun k => (f (n k)).val) U cofinite :=
      (Subtype.val_injective.comp f.injective).tendsto_cofinite.comp
        (Nat.cofinite_eq_atTop.symm ▸ hn)
    let C : Clock L S G :=
      ⟨i,R,c,hc,_,fun k => (f (n k)).property,
       fun q => (ht.eventually (eventually_cofinite_ne q)).mono fun _ => Ne.symm⟩
    have : C.i.Here := inferInstanceAs i.Here
    refine ⟨fun F B P => C.spool (F.prRack R B P), ?_, ?_⟩
    · intro F B P w h le test
      exact (PhaseRF.Ready.valid_spool C h ⟨test,le⟩ w : _)
    · intro s m j t h
      exact (Line.result (C := C) ⟨s,m,j,t,h⟩ : _)

end OAI.NumberTheory.BSD.RADCOM.Renew
