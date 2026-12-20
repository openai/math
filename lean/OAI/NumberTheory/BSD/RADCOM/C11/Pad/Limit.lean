module
public import OAI.NumberTheory.BSD.RADCOM.C11.Pad.LimitService
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
import OAI.NumberTheory.BSD.RADCOM.C11.Pad.ShadowLimit
import OAI.NumberTheory.BSD.RADCOM.C11.Pad.Link
import OAI.NumberTheory.BSD.RADCOM.C11.Palette.Lift
import OAI.NumberTheory.BSD.RADCOM.C11.World.FlatAmp
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawUI

/-!
# Limit of pads

Flatten spectator and take limit V choices, admissible by matching
slope. This produces compatible realizations before and after
padding; in particular the post bundles on columns of words pass.
Thus shadowing passes.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Realize.Pad
open Sheet Coh Diag Filter
universe u v

section
variable [UPTheory]
  {ι : Type u} {κ : ι → Type v} {Ω : Type v}
  [Small.{1} ι] [∀ i, Small.{1} (κ i)] [Small.{1} Ω]
  {U : Ultrafilter ι} {S : ∀ i, Ultrafilter (κ i)}
  {z : ∀ i, κ i → Ω}
  {W T : Coh} [W.Here] [T.Here]
  {X : ι → Coh} {D : Coh}
  {F : W.Strong T}
  {K : ∀ i, Joint (S i) T (X i)}
  {L : Limit U X D} {l : L.g.UPLink}
  {N : Joint (fubiniOn U S z) T D}
  {ν : Limit.Flatten z (fun _ => T) K L N}
  {G : QGroup} {Φ : CoreAction W G}
  {M : ∀ i, Rig F (K i) Φ}
  {P : Type} {r : ∀ i, Realize G F (K i) P} {r' : Realize G F N P}
  {R : ∀ i, Distinguish (l.src i)}
  {p : ∀ i, Pad G F (K i) P}

variable [∀ i, (X i).Here]

theorem existsPadFlat [∀ i, FreeUl (S i)] [Pack.Theory.{v}] [FlatFamily F K L N]
    (hv : ∀ i, (r i).Valid (l.src i)) (hf : Flat ν r l r')
    (hp : ∀ i, (p i).Works (r i) (M i) (l.src i) (R i)) :
    ∃ (s : L.g.UPLink) (p' : Pad G F N P),
      s.Endpoints (fun i => (p i).base) p'.base ∧ p'.spectator.NL ∧
      Flat ν (fun i => (p i).post (r i)) (s*l) (p'.post r') := by
  let s := L.g.upLink (X := fun i => (p i).base)
    ⟨1,.of_forall fun i => (hp i).rank.le⟩
  obtain ⟨hs,hn⟩ := Pack.flatten_nl ν (m := s)
    (.of_forall fun i => (hp i).spectator) (.of_forall fun _ => rfl)
  have ha (m : WaveMode G Ω P) :
      Adm U X (fun i => ((p i).post (r i)).obj (m.comp (z i))) := by
    let a : L.toUltra.BLink := ⟨_,_,_,hf.obj m⟩
    exact ⟨.of_forall fun i => (((hp i).valid (hv i)).form _).bundle,
      a.adm.ui.congr (.of_forall fun i => ((hp i).slope _).symm)⟩
  obtain ⟨b,-,hb⟩ := exists_flat ν (fun i => (p i).post (r i)) (s*l)
    (.of_forall fun i => (hp i).valid (hv i)) ha
  exact ⟨s, ⟨_, b.V⟩, ⟨.of_forall fun _ => rfl, hs.base.symm⟩, hn, {
    obj
      | .blank => (hs.mul hf.blank).pass
      | .H x => (hs.mul (hf.H x)).pass
      | .V x t => hb.V x t
    pack
      | .blank | .V .. => hs.mul hf.blank
      | .H x => hs.mul (hf.H x) }⟩

variable [D.Here] {p' : Pad G F N P} {s : L.g.UPLink}

theorem shadowFlat (hf : Flat ν r l r')
    (hs : s.Endpoints (fun i => (p i).base) p'.base)
    (hq : Flat ν (fun i => (p i).post (r i)) (s*l) (p'.post r'))
    (hp : ∀ i, (p i).Works (r i) (M i) (l.src i) (R i))
    (hR : ∀ i, (R i).Meets)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (m : I → WaveMode G Ω P) (A : (l.tgt.word I).Col) (r₀ : D.G.Cut → Prop)
    (hr : ∀ {k} {a : ∀ i, ((l.src i).word I).Col} {y},
      (Finset.univ.ten (fun _ : I => l)).Col k a A → r₀ y →
      ∃ x, Deg.Recover U k.Cut
        (fun i => (X i).D ((X i).amp (a i) ((r i).wordObj (fun j => (m j).comp (z i)))))
        (D.D (D.amp A (r'.wordObj m))) x y ∧
        (∀ᶠ i in U, R i I (a i) (x i))) :
    D.Shadowing (p'.base.word I) (D.amp A (r'.wordObj m)) (p'.column r' m A) r₀ := by
  let t := Finset.univ.ten (fun _ : I => s)
  have ht : t.Endpoints (fun i => (p i).base.word I) (p'.base.word I) :=
    Map.UPLink.Endpoints.ten_all (fun _ : I => hs) Finset.univ
  have e : (Finset.univ.ten (fun _ : I => l)).Endpoints
      (fun i => (l.src i).word I) (l.tgt.word I) :=
    Map.UPLink.Endpoints.ten_all (fun _ : I => l.endpoints) Finset.univ
  let a (i) := ((l.src i).word I).colsCol A.I
  obtain ⟨k,hk⟩ := e.exists_col A
  let b : L.toUltra.BLink := ⟨_,_,_,(hf.wordObj m).amp hk⟩
  let μ (i) (j) := (m j).comp (z i)
  have hc : L.Pass (fun i => (p i).column (r i) (μ i) (a i)) (t*k) (p'.column r' m A) :=
    ((hq.wordObj m).transport
      (Map.UPLink.Endpoints.unzipTen_all (fun _ : I => hs)
        (fun _ => l.endpoints) Finset.univ)
      (.of_forall fun _ => Ob.iso_unzipTen ..)).amp (hk.tensorLeft ht)
  let c : L.toUltra.BLink := ⟨_,_,_,hc⟩
  rw [← ht.tgt]
  refine Shadowing.limit (a := b) (b := c) (R := fun i => R i I (a i)) rfl ?_ ?_ ?_
  · filter_upwards [ht.src] with i hi
    rw [hi]
    exact (hp i).shadow (μ i) (a i)
  · filter_upwards [b.eta_src, hk.ends.src] with i hi hj
    rw [hi.trans hj]
    exact hR i I (a i)
  · intro y hy
    obtain ⟨x,hx,h⟩ := hr hk hy
    exact ⟨x,b.recover_iff.mpr hx,h⟩

end

public theorem padLimitService [Pack.Theory.{v}] [FlatTheory.{u,v,v}] :
    PadLimitService.{u,v} where
  padded _ {_ _ _} _ _ _ {U S} _ _ {z _ _} _ _ {_ _} _ _ {_ _ L _ _ ν _ _ _ _} hm
      {_ _ _} hv hv' hf {_ _} hp hR hr := by
    have : FreeUl (fubiniOn U S z) := fubiniOn.free ν.inj
    choose p hp using hp
    obtain ⟨s,p',hs,hn,hq⟩ := existsPadFlat hv hf hp
    refine ⟨p',hn,?_,?_,?_,?_⟩
    · rw [← hs.tgt]
      refine tendsto_nhds_unique_of_eventuallyEq s.rk tendsto_const_nhds ?_
      filter_upwards [hs.src] with i hi
      rw [hi]
      exact (hp i).rank
    · exact (hq.ready hm (hn.mul hv'.blank)
        (.of_forall fun i => ⟨(hp i).ready⟩)).ready
    · intro m
      let a : L.toUltra.BLink := ⟨_,_,_,hf.obj m⟩
      let b : L.toUltra.BLink := ⟨_,_,_,hq.obj m⟩
      exact tendsto_nhds_unique_of_eventuallyEq b.slope a.slope
        (.of_forall fun i => (hp i).slope _)
    · intro I _ _ _ m A
      exact shadowFlat hf hs hq hp hR m A _ (hr I m)

end OAI.NumberTheory.BSD.RADCOM.Realize.Pad
