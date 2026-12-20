module
public import OAI.NumberTheory.BSD.RADCOM.C03.Iteration.Flatten
import OAI.NumberTheory.BSD.RADCOM.C03.Iteration.Rows
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.GlueTensor
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Admissible
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Functorial
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Basic
import OAI.NumberTheory.BSD.RADCOM.DepChoice

/-!
# Iteration of limits

Construct the flattened Ultra on the exact same system as the
outer limit. Propose a flat bundle target if some inner row
profiles lead to that outer limit. This satisfies all the pass
axioms, so the completeness theorem gives uniqueness. Thus the
targets are as proposed for *all* choices of compatible rows.
-/


noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Limit.FlattenProof
open Sheet Filter Topology
universe u v w

section

variable [UPTheory]
variable {ι : Type u} {κ : ι → Type v} {Ω : Type w}
  [Small.{1} ι] [∀ i, Small.{1} (κ i)] [Small.{1} Ω]
  {U : Ultrafilter ι} {V : ∀ i, Ultrafilter (κ i)} {z : ∀ i, κ i → Ω}
  {W : Ω → Coh} {X : ι → Coh} {Y : Coh}
  {K : ∀ i, Limit (V i) (fun j => W (z i j)) (X i)}
  {L : Limit U X Y}
  {A : ∀ ω, (W ω).C.Ob} {B : ∀ i, (X i).C.Ob} {C : Y.C.Ob}
  {l : ∀ i, (K i).g.UPLink} {m : L.g.UPLink}

local notation "F" => fubiniOn U V z

set_option quotPrecheck false in
local notation "Joined" => UP.join z (fun ω => (W ω).G) L.g (fun i => (K i).g)
set_option quotPrecheck false in
local notation "Glue" => UP.Glue z (fun ω => (W ω).G)
variable {n : (UP.join z (fun ω => (W ω).G) L.g (fun i => (K i).g)).UPLink}

structure Pass (A : ∀ ω, (W ω).C.Ob) (n : (Joined).UPLink) (C : Y.C.Ob) : Prop where
  adm : Adm F W A
  via : ∃ l m B, Glue l m n ∧ Rows U A B l ∧ L.Pass B m C


theorem Pass.eta_src (p : Pass (K := K) (L := L) A n C) : ∀ᶠ ω in F, (W ω).η.ob (A ω) = n.src ω := by
  obtain ⟨_,_,_,g,r,-⟩ := p.via
  rw [fubiniOn.eventually]
  filter_upwards [g.src,r.eta_src] with i e f
  filter_upwards [e,f] with j e f using f.trans e.symm

theorem glue_of_flat (n : (Joined).UPLink) : ∃ l m, Glue l m n := by
  have : ∀ᶠ i in U, ∃ l : (K i).g.UPLink, ∀ᶠ j in V i, n.src (z i j) = l.src j := by
    filter_upwards [n.fits.inner] with i h
    exact ⟨(K i).g.upLink h, .of_forall fun _ => rfl⟩
  obtain ⟨l,hl⟩ := this.depChoice' (fun _ => 1)
  obtain ⟨m,g,-⟩ := UP.Glue.exists_outer (n := n) hl
    (Z := fun i => (l i).tgt) (.of_forall fun _ => rfl)
  exact ⟨l,m,g⟩

variable [∀ ω, (W ω).Core] [∀ i, FreeUl (V i)]

theorem outer_exists (g : Glue l m n)
    (adm : Adm F W A) (eq : ∀ᶠ ω in F, (W ω).η.ob (A ω) = n.src ω) :
    ∃ B C, Rows U A B l ∧ L.Pass B m C := by
  have eta : ∀ᶠ i in U, ∀ᶠ j in V i, (W (z i j)).η.ob (A (z i j)) = (l i).src j := by
    filter_upwards [fubiniOn.eventually.mp eq,g.src] with i e hs
    filter_upwards [e,hs] with j ej sj using ej.trans sj
  obtain ⟨B,r⟩ := Rows.exists_of adm eta
  obtain ⟨C,p⟩ := L.passLaw.exists_pass (r.adm adm) m
    ((r.eta.and g.mid).mono fun _ h => h.1.trans h.2)
  exact ⟨B,C,r,p⟩

theorem Pass.of_pass (g : Glue l m n)
    (rows : ∀ᶠ i in U, (K i).Pass (fun j => A (z i j)) (l i) (B i))
    (hp : L.Pass B m C) : Pass A n C :=
  ⟨Rows.adm_of_pass rows (L.passLaw.typed hp).1, _, _, _, g, Rows.of_pass rows, hp⟩

theorem exists_src (hz : fubiniOn.Inj z) (hc : Y.Bundle C) :
    ∃ A, ∃ (n : (Joined).UPLink), Pass A n C := by
  obtain ⟨B,m,p⟩ := L.passLaw.exists_src hc
  obtain ⟨adm,mid,-⟩ := L.passLaw.typed p
  obtain ⟨b,hb⟩ := (adm.bundle.mono fun i => (K i).passLaw.exists_src).depChoice
  obtain ⟨l,hl⟩ := hb.depChoice' (fun _ => 1)
  obtain ⟨A,e⟩ := hz.extend (X := fun ω => (W ω).C.Ob) b
  have mid' : ∀ᶠ i in U, (l i).tgt = m.src i := by
    filter_upwards [hl,mid] with i h hm
    exact ((K i).passLaw.typed h).2.2.2.symm.trans hm
  obtain ⟨n,g⟩ := UP.Glue.exists_flat_any (C := fun ω => (W ω).G) hz mid'
  exact ⟨A,n,.of_pass g (by simpa only [e] using hl) p⟩


theorem Pass.relax (hz : fubiniOn.Inj z) (p : Pass A n C) :
    Deg.Relax F n.Cut (fun ω => (W ω).D (A ω)) (Y.D C) := by
  obtain ⟨l,m,B,g,r,hp⟩ := p.via
  constructor
  · exact Deg.relaxBdd_of_ui (p.adm.bundle.mono fun _ hi => hi.fullOn) p.adm.ui
  · intro d x t cut ev lim
    let e i := (l i).cut (fun j => d (z i j))
    have ic : ∀ᶠ i in U, (l i).Cut (fun j => d (z i j)) (e i) := by
      filter_upwards [g.src,fubiniOn.eventually.mp cut.host] with i hs hb
      apply (l i).cut_self
      filter_upwards [hs,hb] with j e h using e ▸ h
    obtain ⟨ev',_,hc,le⟩ := r.lower p.adm ic ev lim
    exact (L.passLaw.relax hp).lower_bound ((g.cut_iff ic).mpr cut) ev' hc le
  · intro x rx
    obtain ⟨e,he⟩ := (L.passLaw.relax hp).upper rx
    obtain ⟨d,ic,ev,lim⟩ := r.upper p.adm hz he.ev he.lim
    exact ⟨d,(g.cut_iff ic).mp he.rep,rx,ev,lim⟩

theorem passLaw (hz : fubiniOn.Inj z) :
    Ultra.PassLaw F W Y Joined Pass where
  typed p :=
    let ⟨_,_,_,g,_,hp⟩ := p.via
    let k := L.passLaw.typed hp
    ⟨p.adm,p.eta_src,k.2.2.1,k.2.2.2.trans g.tgt.symm⟩
  exists_pass adm n eq :=
    let ⟨_,_,g⟩ := glue_of_flat n
    let ⟨_,_,r,p⟩ := outer_exists g adm eq
    ⟨_, adm, _, _, _, g, r, p⟩
  exists_src := exists_src hz
  relax := Pass.relax hz
  pass_zero := Pass.of_pass UP.Glue.zero
    (.of_forall fun i => (K i).passLaw.pass_zero) L.passLaw.pass_zero
  pass_one := Pass.of_pass UP.Glue.one
    (.of_forall fun i => (K i).passLaw.pass_one) L.passLaw.pass_one
  pass_mul p q := by
    obtain ⟨_,_,_,g,r,hp⟩ := p.via
    obtain ⟨_,_,_,g',r',hq⟩ := q.via
    exact ⟨p.adm.mul q.adm, _, _, _, g.mul g',
      (Eventually.and r r').mono fun _ h => h.1.mul h.2, L.passLaw.pass_mul hp hq⟩
  pass_plus p q := by
    obtain ⟨_,_,_,g,r,hp⟩ := p.via
    obtain ⟨_,_,_,g',r',hq⟩ := q.via
    have both := p.adm.bundle.and q.adm.bundle
    refine ⟨⟨both.mono (fun _ h => h.1.plus h.2),?_⟩, _, _, _, g.plus g',
      (Eventually.and r r').mono fun _ h => h.1.plus h.2, L.passLaw.pass_plus hp hq⟩
    exact (p.adm.ui.add q.adm.ui).congr (both.mono fun _ h => (slope_plus _ h.1 h.2).symm)

variable [FreeUl (fubiniOn U V z)] [Y.Core] [Theory.{w}]
variable (z W K L) in
def flatten (hz : fubiniOn.Inj z) : Limit F W Y :=
  ofUltra {
    g := Joined
    isEquiv := UP.join_isEquiv _ _ hz
    Pass := Pass
    passLaw := passLaw hz }

variable (hz : fubiniOn.Inj z)
local notation "M" => flatten z W K L hz

theorem pass_outer (g : Glue l m n)
    (p : (M).Pass A n C) (r : Rows U A B l) :
    L.Pass B m C := by
  have a := ((M).passLaw.typed p).1
  obtain ⟨_,hp⟩ := L.passLaw.exists_pass (r.adm a) m
    ((r.eta.and g.mid).mono fun _ h => h.1.trans h.2)
  rw [p.unique ⟨a,_,_,_,g,r,hp⟩]
  exact hp

structure Composed (l : ∀ i, (K i).g.UPLink) (b : L.BLink) (c : (M).BLink) : Prop where
  glue : Glue l b.g c.g
  rows : Rows U c.src b.src l

def certificate : Flatten z W K L M where
  inj := hz
  «Glue» := Glue
  glue_mid := UP.Glue.mid
  glue_src := UP.Glue.src
  glue_tgt := UP.Glue.tgt
  glue_congr := UP.Glue.congr
  glue_cut h _ _ _ e := (h.cut_iff e).symm
  glue_arr h k _ _ _ e := (h.arr_iff k e).symm
  exists_flat_of _ _ mid _ e := UP.Glue.exists_flat e mid
  exists_outer_of _ _ s := UP.Glue.exists_outer s
  glue_zero := (UP.Glue.zero (C := fun ω => (W ω).G) (z := z) («F» := fun i => (K i).g)
    (G := L.g) : _)
  glue_one := (UP.Glue.one (C := fun ω => (W ω).G) (z := z) («F» := fun i => (K i).g)
    (G := L.g) : _)
  glue_mul h k := (h.mul k : _)
  glue_plus := UP.Glue.plus
  glue_pass g _ _ _ e := ⟨fun p => pass_outer hz g p (Rows.of_pass e), Pass.of_pass g e⟩
  BMGlue := Composed hz
  bm_glue := Composed.glue
  bm_tgt := fun {_ b c} h => (pass_outer hz h.glue c.pass h.rows).unique b.pass
  bm_of_ui g e := ⟨g,Rows.of_pass e⟩
  bm_congr h g el eb ec := by
    refine ⟨g,?_⟩
    unfold Rows
    filter_upwards [h.rows,el,eb,fubiniOn.eventually.mp ec] with i hi l b e
    rw [← l, ← b]
    exact hi.congr e
  bm_mul h k := ⟨h.glue.mul k.glue,
    (Eventually.and h.rows k.rows).mono fun _ e => e.1.mul e.2⟩
  bm_plus h k := ⟨h.glue.plus k.glue,
    (Eventually.and h.rows k.rows).mono fun _ e => e.1.plus e.2⟩
  exists_bm_of c g := by
    obtain ⟨_,_,r,p⟩ := outer_exists g c.adm c.eta_src
    exact ⟨⟨_,_,_,p⟩,⟨g,r⟩,rfl⟩
  bm_price := by
    intro l b c h d e t cut ev lim
    obtain ⟨ev',_,hc,le⟩ := h.rows.lower c.adm cut ev lim
    obtain ⟨_,ge,lim'⟩ := b.relax.finite_limit ev' hc le
    exact ⟨ev',_,lim',ge⟩

end

public theorem flattenTheory [Theory.{w}] : FlattenTheory.{u,v,w} where
  exists_flatten := by
    intro ι κ Ω _ _ _ _ U V _ _ z hz W _ X _ Y _ K L
    have : FreeUl (fubiniOn U V z) := fubiniOn.free hz
    exact ⟨_,⟨certificate hz⟩⟩

end OAI.NumberTheory.BSD.RADCOM.Coh.Limit.FlattenProof
