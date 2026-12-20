module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Flat
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.FlatProof.Laws
import OAI.NumberTheory.BSD.RADCOM.C03.Iteration.Align
import OAI.NumberTheory.BSD.RADCOM.DepChoice

/-!
# Vertical flattening of witness presentations

Flatten all slide data literally; alignment follows by iteration along
the **same** outer generic link. The only replacement by the weaker
horizontal notion of flattening happens on the pack in the asset itself,
not on the shadow in the presentation.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Diag
open Sheet Coh Filter Topology
universe u v w
section

variable [UPTheory]
variable {ι : Type u} {κ : ι → Type v} {Ω : Type w}
  [Small.{1} ι] [∀ i, Small.{1} (κ i)] [Small.{1} Ω]
  {U : Ultrafilter ι} {S : ∀ i, Ultrafilter (κ i)} {z : ∀ i, κ i → Ω}
  {W V : Coh} [W.Here] [V.Here] {X : ι → Coh} {D : Coh}
  {F : W.Strong V}
  {K : ∀ i, Joint (S i) V (X i)}
  {L : Limit U X D}
  {N : Joint (fubiniOn U S z) V D}
  {ν : Limit.Flatten z (fun _ => V) K L N}
  {P P' : ∀ i, Pack F (K i)} {m m' : L.g.UPLink} {Q Q' : Pack F N}
variable {G : QGroup} {Φ : CoreAction W G}
  {c : ∀ i, κ i → ℝ} {d : Ω → ℝ}
  {B : ∀ i, ZSeq G (κ i) → (X i).C.Ob} {C : ZSeq G Ω → D.C.Ob}
  {s : ∀ i, Slide F (K i) G} {v : Slide F N G}

namespace Slide

structure TightFlat (ν : Limit.Flatten z (fun _ => V) K L N)
    (s : ∀ i, Slide F (K i) G) (m : L.g.UPLink) (v : Slide F N G) : Prop where
  taut : Pack.Taut ν (fun i => (s i).shadow) m v.shadow
  host (i j) : v.host (z i j) = (s i).host j
  clear (i j) : v.clear (z i j) = (s i).clear j
  slice (t i j) : v.slice t (z i j) = (s i).slice (t.comp (z i)) j
  glue (t : ZSeq G Ω) : ν.Glue (fun i => ((s i).link (t.comp (z i))).g) m (v.link t).g
  src (t) : ∀ᶠ i in U, ∀ᶠ j in S i,
    (v.link t).src (z i j) = ((s i).link (t.comp (z i))).src j


lemma TightFlat.pale (h : TightFlat ν s m v) (i j) :
    v.pale (z i j) = (s i).pale j :=
  congrArg _ (h.clear i j)

lemma TightFlat.int (h : TightFlat ν s m v) (t i j) :
    v.interval t (z i j) = (s i).interval (t.comp (z i)) j :=
  congrArg _ (h.slice t i j)

theorem TightFlat.shows
    (h : TightFlat ν s m v) (same : v.shadow.Same Q) (nl : v.shadow.NL)
    (placed : Placed Q C)
    (hs : ∀ᶠ i in U, (s i).Shows Φ (c i) (P i) (B i))
    (hd : ∀ᶠ i in U, ∀ᶠ j in S i, d (z i j) = c i j)
    (tgt : ∀ t, (v.link t).tgt = C t) :
    v.Shows Φ d Q C where
  toPlaced := placed
  shadow_nl := nl
  shadow_same := same
  clear_host := by
    simpa only [fubiniOn.eventually,h.clear,h.host] using hs.mono (fun _ hi => hi.clear_host)
  clear_sat := by
    simpa only [fubiniOn.eventually,h.clear] using hs.mono (fun _ hi => hi.clear_sat)
  clear_obj := by
    rw [fubiniOn.eventually]
    filter_upwards [hs,h.taut.n] with i hi hn
    filter_upwards [hi.clear_obj,hn] with j hj e
    rw [h.clear,e]
    exact hj
  clear_lo := by
    simpa only [fubiniOn.eventually,h.pale,h.host] using hs.mono (fun _ hi => hi.clear_lo)
  clear_hi := by
    simpa only [fubiniOn.eventually,h.pale,h.host] using hs.mono (fun _ hi => hi.clear_hi)
  host t := by
    simp only [fubiniOn.eventually,h.slice,h.host]
    exact hs.mono (fun _ hi => hi.host _)
  sat t := by
    simp only [fubiniOn.eventually,h.slice]
    exact hs.mono (fun _ hi => hi.sat _)
  lo := {
    code t := by
      simp only [fubiniOn.eventually,h.host,Slide.lo,h.int]
      exact hs.mono (fun _ hi => hi.lo.code _)
    tr t := by
      simp only [fubiniOn.eventually,h.host,Slide.lo,h.int]
      exact hs.mono (fun i hi => hi.lo.tr (t.comp (z i))) }
  hi := {
    code t := by
      simp only [fubiniOn.eventually,h.host,Slide.hi,h.int]
      exact hs.mono (fun _ hi => hi.hi.code _)
    tr t := by
      simp only [fubiniOn.eventually,h.host,Slide.hi,h.int]
      exact hs.mono (fun i hi => hi.hi.tr (t.comp (z i))) }
  src t := by
    rw [fubiniOn.eventually]
    filter_upwards [hs,h.src t,hd] with i hi src hd
    filter_upwards [hi.src (t.comp (z i)),src,hd] with j hj src hd
    dsimp only [Slide.terms, rotated]
    rw [src, hd, h.slice]
    exact hj
  tgt := tgt
  align t := by
    apply (h.glue t).align h.taut.glue
    simp only [h.int,h.pale]
    exact hs.mono (fun _ hi => hi.align _)

end Slide

variable [D.Here] [∀ i, (X i).Here]
  [∀ i, Pack.Family F (K i)] [Pack.Family F N]
  [Pack.Flat.Laws F ν]

theorem bare_flat
    (h : Pack.Flat ν P m Q) (nl : Q.NL)
    (hb : ∀ᶠ i in U, Bare Φ (c i) (P i) (B i))
    (hd : ∀ᶠ i in U, ∀ᶠ j in S i, d (z i j) = c i j)
    (pass : ∀ t : ZSeq G Ω, L.Pass (fun i => B i (t.comp (z i))) m (C t)) :
    Bare Φ d Q C := by
  let : Nonempty W.C.Slice := ⟨(0 : W.C.Ob).whole⟩
  obtain ⟨s,hs⟩ := (hb.mono fun _ hi => hi.exists_slide).depChoice'
    (fun _ => ⟨0,Classical.ofNonempty,Classical.ofNonempty,0,0⟩)
  obtain ⟨J,taut,same⟩ := (h.congr (hs.mono fun _ hi => hi.shadow_same.symm)
    (Pack.Same.refl Q)).exact
  obtain ⟨host,hh⟩ := ν.inj.extend (X := fun _ => W.C.Ob) (fun i => (s i).host)
  obtain ⟨clear,hc⟩ := ν.inj.extend (X := fun _ => W.C.Slice) (fun i => (s i).clear)
  choose slice es using fun t : ZSeq G Ω =>
    ν.inj.extend (X := fun _ => W.C.Slice) (fun i => (s i).slice (t.comp (z i)))
  choose link g using fun t : ZSeq G Ω =>
    ν.exists_bflat (fun i => (s i).link (t.comp (z i))) ⟨_,_,_,pass t⟩
      (hs.mono fun _ hi => hi.tgt _)
  let v : Slide F N G := ⟨host,clear,slice,J,link⟩
  have hv : Slide.TightFlat ν s m v :=
    ⟨taut,hh,hc,es,fun t => (g t).glue,fun t => (g t).src⟩
  have placed : Placed Q C :=
    ⟨nl, fun t => (L.passLaw.typed (pass t)).2.2.1,
      fun t => (L.passLaw.typed (pass t)).2.2.2.trans h.base.symm⟩
  exact (hv.shows same (taut.nl (hs.mono fun _ hi => hi.shadow_nl))
    placed hs hd (fun t => (g t).tgt)).bare

variable (ν)

theorem rig_flat (R : ∀ i, Rig F (K i) Φ) : Rig.Flat ν R (Rig.flatten ν R) := by
  apply Classical.epsilon_spec
  let sys : System F N G := fun d Q C => Q.NL ∧
    ∃ P m, ∃ c : ∀ i, κ i → ℝ, ∃ B : ∀ i, ZSeq G (κ i) → (X i).C.Ob,
    Pack.Flat ν P m Q ∧
    (∀ᶠ i in U, (R i).Ready (c i) (P i) (B i)) ∧
    (∀ᶠ i in U, ∀ᶠ j in S i, d (z i j) = c i j) ∧
    ∀ t : ZSeq G Ω, L.Pass (fun i => B i (t.comp (z i))) m (C t)
  have adm : Admissible Φ sys := by
    constructor
    · rintro d Q C ⟨nl,P,m,c,B,h,hr,hd,hp⟩
      exact bare_flat h nl (hr.mono fun _ hi => hi.bare) hd hp
    · rintro d d' Q Q' C C' ⟨nl,P,m,c,B,h,hr,hd,hp⟩ ⟨nl',P',m',c',B',h',hr',hd',hp'⟩
      refine ⟨nl.mul nl', P * P', m * m', c + c', B * B', h.mul h', ?_, ?_,
        fun t => L.passLaw.pass_mul (hp t) (hp' t)⟩
      · filter_upwards [hr,hr'] with i hi hi' using hi.mul hi'
      · filter_upwards [hd,hd'] with i hi hi'
        filter_upwards [hi,hi'] with j e e' using congrArg₂ (· + ·) e e'
  obtain ⟨M,hM⟩ := adm.exists_rig
  exact ⟨M,⟨fun h nl hr hd hp => hM ⟨nl,_,_,_,_,h,hr,hd,hp⟩⟩⟩

end

public theorem flatTheory [Pack.Theory.{v}] [Pack.Theory.{w}] :
    FlatTheory.{u,v,w} where
  family := by
    intro _ ι κ Ω _ _ _ U S _ _ z W V _ _ X D _ _ F K L N
    have fam (ν : Limit.Flatten _ _ K L N) : Pack.Family F N := by
      have : FreeUl (fubiniOn U S z) := fubiniOn.free ν.inj
      infer_instance
    constructor
    · exact Pack.intro_pf fam
    · intro ν
      have := fam ν
      exact Pack.Flat.laws_pf
    · intro G Φ ν R
      have := fam ν
      have : Pack.Flat.Laws F ν := Pack.Flat.laws_pf
      exact rig_flat ν R

end OAI.NumberTheory.BSD.RADCOM.Diag
