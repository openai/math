module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Shot
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareTheory
import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Unspool
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.RoomAPI
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Zone
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionBundle

/-!
# Unary shots

Initial shots on any desk. The vertical flash varies over all
translations. Here we first move the zone to the clear table; as a
code cut it and all its shifts give seed data.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Exposure
open Sheet Diag Filter Topology

variable [UPTheory] {W V D : Coh} [W.Here] [V.Here] [D.Here]
    {U : Ultrafilter ℕ} {J : Joint U W V} {L : Joint NW.ul V D}
    {K : Joint (NW.total U) W D}
    {ν : Coh.Limit.Flatten Prod.mk (fun _ => W) (fun _ => J) L K}
    {δ : J.Const} {o : Outer δ.toStrong L}
open scoped Quaternion
variable {G : QGroup} {a : ℕ} {r : Room W G a} {d : Desk} {q : d.I → Cfg G NW}
variable {e : o.g.Link} {x : NW → W.N.Ob} {P : Pack δ.toStrong L}
    {g : NW × ℕ → W.G.Arr} {A : NW × ℕ → W.C.Ob} {B : D.C.Ob}
    {f : r.limit.N.Arr} {j : NW → W.N.Arr} {X : r.limit.N.Ob}


def fee (r : Room W G a) (s x : ℍ) (i : NW) : ℝ :=
  r.toll i (.make x 0) + a * (Quaternion.normSq x * s.re)

variable [r.Good] [r.Φ.Optimal]

omit [r.Φ.Optimal] in
theorem fee_zero (s : ℍ) : fee r s 0 = 0 := by
  ext i; simp [fee, r.toll_zero]

namespace Mount
variable (m : Mount r d e.src f x j)
include m

omit [r.Good] [r.Φ.Optimal] in
private theorem integral (i) :
    W.Integral (x i).widen (d.board (r.kit i)).widen (W.νη.arr (j i)) :=
  W.integral (W.bundle_widen _) (W.bundle_widen _) (W.NIncl.arr_on (m.table i).on) rfl

omit [r.Good] [r.Φ.Optimal] in
private theorem im (i) :
    (W.νη.arr (j i)).im = W.νη.cut (d.core (r.kit i)) := by
  rw [← W.νη.cut_imT, (m.table i).im]

private theorem code (i p) :
    r.Φ.Code (x i).widen ((W.νη.arr (j i)).comap (r.zone d i p)) :=
  (r.zone_code ..).comap (m.integral i) (W.neutral_widen _)

private theorem light {c : NW × ℕ → ℝ} {z : NW × ℕ → W.G.Cut}
    (hc : ∀ ij, r.zShift d q ij = c ij)
    (hz : ∀ ij, (W.νη.arr (j ij.1)).comap (r.zCut d q ij) = z ij) :
    Lit r d q x j (fun ij => (W.νη.ob (x ij.1)).incl (z ij))
      (fun ij => tint (c ij) (W.pre (x ij.1).widen (z ij))) := by
  have hr (ij) : W.Reg (x ij.1).widen (z ij) := by
    rw [← hz]; exact (m.code ..).reg
  constructor
  · intro ij; rw [hc]; exact Exposed.pre _ (hr ij)
  · intro ij
    rw [Arr.im_comp, Ob.im_incl, ← hz,
      Arr.map_comap, m.im, inf_eq_right.mpr (show r.zCut d q ij ≤ _ from r.zone_le ..)]
    exact (hr ij).le

variable (ν)
variable (h : Along o e x P) (hn : P.NL)
include h hn

omit [r.Φ.Optimal] in
private theorem blank (hq : ∀ k i t, (q k).pulse i t = 0) :
    Shot ν o r d q e f P.tgt P := by
  have b := h.dive ν hn
  refine ⟨_,_,_,_,m,?_,b.run, fun _ => ⟨rfl,b⟩⟩
  have z (i t) : (fun k => (q k).pulse i t) = 0 := funext fun k => hq ..
  constructor
  · intro ij; rw [Room.zShift,z,r.shift_zero]; exact .id _
  · intro ij
    rw [Room.zCut,z,r.zone_zero, Arr.comp_id, m.im]
    rw [Map.src_arr, (m.table _).on.src]

variable [FreeUl U] [r.Seq]

private theorem horizontal (hq : ∀ i, (q i).IsH) :
    ∃ Q, Shot ν o r d q e f Q.tgt Q := by
  have l := m.light (q := q) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨Q,b⟩ := h.horizontal ν hn (l.adm m U) (l.rk_H m U hq)
    (fun ij => (l.exposed ij).on) (fun ij => (l.exposed ij).mono)
  exact ⟨_, _,_,_,_, m,l,b.run, fun _ => ⟨rfl,b⟩⟩

private theorem vertical (lit : P.n = fun i => (x i).widen)
    (q : ZSeq G NW → d.I → Cfg G NW) (fee : NW → ℝ)
    (p : d.I → Pulse)
    (hf : ∀ i, r.shift d i p = fee i)
    (hq : ∀ z k i t, (q z k).pulse i t = (p k).rt (z i))
    (neg : ∀ z, ¬ ∀ k, (q z k).IsH) :
    ∃ B S, Seed.Shows S r.Φ fee P B ∧ ∀ z, Shot ν o r d (q z) e f (B z) P := by
  let ps (z : ZSeq G NW) i k := (p k).rt (z i)
  let cut z i := (W.νη.arr (j i)).comap (r.zone d i (ps z i))
  let inc z i := (W.νη.ob (x i)).incl (cut z i)
  let aa (z : ZSeq G NW) i := tint ((z i).R * fee i) (W.pre (x i).widen (cut z i))
  have pq z i t : (fun k => (q z k).pulse i t) = ps z i := funext fun _ => hq ..
  have l z : Lit r d (q z) x j (fun ij => inc z ij.1) (fun ij => aa z ij.1) :=
    m.light (z := fun ij => cut z ij.1) (c := fun ij => (z ij.1).R * fee ij.1)
      (fun ij => by rw [Room.zShift, pq]; unfold ps; rw [r.shift_tr, hf])
      (fun ij => by rw [Room.zCut, pq])
  choose b rn bs ba using fun z => h.vertical ν hn (A := aa z) (g := inc z)
    ((l z).adm m U) (fun i => ((l z).exposed (i,0)).bundle) ((l z).rk m U)
    (fun i => ((l z).exposed (i,0)).on) (fun i => ((l z).exposed (i,0)).mono)
  have eb : e.tgt = P.base := by rw [← h.link, o.tgt_link]
  refine ⟨fun z => (b z).tgt, ⟨cut,b⟩, ?_, fun z => ⟨_,_,_,_,m,l z,rn z,
    fun hh => (neg z hh).elim⟩⟩
  exact {
    nl := hn
    bundle z := (rn z).bundle.1
    eta z := (rn z).bundle.2.trans eb
    dancing := by
      rw [lit]
      refine ⟨fun z => .of_forall fun i => m.code .., fun z => .of_forall fun i => ?_⟩
      have ne := W.neutral_widen (x i)
      have ep : ps 1 i = p := funext fun _ => by simp [ps]
      change r.Φ.tr _ (cut 1 i) _ = _
      unfold cut
      rw [ep,(r.zone_code ..).core.tr_comap (m.integral i) ne,r.zone_tr]
    src z := .of_forall fun i => by
      change (b z).src i = _
      rw [bs, Seed.terms, rotated, Seed.sub, lit]
    tgt _ := rfl
    arr z := by
      simp only [Seed.incl, lit]
      exact ba z }

end Mount

variable (ν o)

omit [r.Φ.Optimal] in
private theorem exists_mount (pos : d.P.base.PosDef) :
    ∃ (e : o.g.Link), ∃ f x j P, Mount r d e.src f x j ∧ Along o e x P ∧ P.NL ∧
      P.n = fun i => (x i).widen := by
  let x i := (d.board (r.kit i)).sub (d.core (r.kit i))
  let j i := (d.board (r.kit i)).incl (d.core (r.kit i))
  have t (i) : d.Table (r.kit i) (x i) (j i) :=
    ⟨Ob.incl_on .., Ob.mono_incl .., Ob.im_incl (d.core_le _)⟩
  have fx : UP.Fits NW.ul x := (r.rep_desk d).fits.sub
  have fj : UP.FitsArr NW.ul j :=
    .of_on fx (r.rep_desk d).fits (.of_forall fun i => (t i).on)
  let e := o.g.link (UP.ob NW.ul x)
  have rep : UP.ob NW.ul x = e.src := by simp [e]
  obtain ⟨P,H,n,literal,-⟩ := o.surj e fx rep
  exact ⟨e,_,x,j,P, ⟨pos,t,⟨fx,rep⟩,fj.rep⟩, ⟨H, .of_forall (congrFun literal)⟩, n,literal⟩

theorem unary [BareTheory.{0}] [r.Seq] [δ.toStrong.Here] [Shifted L] [FreeUl U]
    (M : Rig δ.toStrong L r.Φ)
    (d : Desk) (hd : d.P.base.PosDef) (v h : d.I) :
    ∃ (e : o.g.Link) (f : r.limit.N.Arr) (R : Realize G δ.toStrong L ℍ),
      R.blank.Same (o.realize e) ∧
      (R.H 0).Same R.blank ∧ (∀ z, R.V 0 z = R.blank.tgt) ∧
      (∀ x, M.Ready (fee r (d.P.floor.mat v v) x) R.blank (R.V x)) ∧
      (∀ c, Shot ν o r d (Cfg.flash v h c) e f (R.obj c) (R.pack c)) := by
  classical
  obtain ⟨e,f,x,j,P,m,n,hn,literal⟩ := exists_mount (r := r) o hd
  have vb (c : ℍ) : ∃ B,
      M.Ready (fee r (d.P.floor.mat v v) c) P B ∧
      (∀ z, Shot ν o r d (Cfg.flash v h (.V c z)) e f (B z) P) ∧
      (c = 0 → ∀ z, B z = P.tgt) := by
    by_cases hc : c = 0
    · subst c
      rw [fee_zero]
      refine ⟨_, M.blank hn, fun z => m.blank ν n hn ?_, by intros; rfl⟩
      intro k i t; by_cases hk : k = v <;> simp [Cfg.flash,hk]
    let p (k : d.I) : Pulse := if k = v then .make c 0 else 0
    obtain ⟨B,S,s,b⟩ := m.vertical ν n hn literal (fun z => Cfg.flash v h (.V c z))
      (fee r (d.P.floor.mat v v) c) p
      (fun i => by
        rw [r.shift_single _ _ _ v (fun _ hk => ite_eq_right hk)]
        simp [fee,HMat.diagonal])
      (fun z k i t => by by_cases hk : k = v <;> simp [Cfg.flash,hk,p])
      (fun z hh => by simpa [Cfg.flash] using hh v)
    exact ⟨B, M.ready s, b, fun hc' => (hc hc').elim⟩
  have hb (c : ℍ) : ∃ Q, Shot ν o r d (Cfg.flash v h (.H c)) e f Q.tgt Q ∧
      (c = 0 → Q.Same P) := by
    by_cases hc : c = 0
    · subst c; exact ⟨P, m.blank ν n hn (fun k i t => by
        by_cases hk : k = h <;> simp [Cfg.flash,hk]), fun _ => .refl _⟩
    obtain ⟨Q,b⟩ := m.horizontal ν n hn (q := Cfg.flash v h (.H c))
      (fun k => by by_cases hk : k = h <;> simp [Cfg.flash,hk])
    exact ⟨Q,b, fun hc' => (hc hc').elim⟩
  choose B ready b z using vb
  choose Q q y using hb
  refine ⟨e, f, ⟨P,Q,B⟩, o.same hn (o.nl_realize _) (by rw [n.link,o.link_realize]),
    y 0 rfl, z 0 rfl, ready, ?_⟩
  intro c
  cases c with
  | V c v => exact b c v
  | H c => exact q c
  | blank => exact m.blank ν n hn (fun _ _ _ => by simp [Cfg.flash])

end OAI.NumberTheory.BSD.RADCOM.C10.Exposure
