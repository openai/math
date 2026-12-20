module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BakeTheory
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BakeProof.Lens
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BakeProof.Propagate
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundProduct
import OAI.NumberTheory.BSD.RADCOM.Pencil.BoxDom
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Ren
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Basic

/-!
# Bake operations and oven laws
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Diag
open Sheet Coh Arr
set_option linter.unusedSectionVars false

variable [UPTheory] {ι : Type 1} {U : Ultrafilter ι} {W V D : Coh}
variable [W.Here] [V.Here] [D.Here] {F : W.Strong V} {L : Joint U V D} [Pack.Family F L]
variable {Z : Type 1} [One Z] {S : Flavor F L Z}

variable [S.Laws] {T : Tower} [T.Laws] [D.C.Linear KB] [Pen.Laws]
variable {H : Z → Pen T D.C} {c : ι → ℝ} {I : Set (HMat ℕ)} {b : HMat ℕ → Lens F L Z}
variable {u v d : HMat ℕ} {s t : T.A}

variable [D.C.Compatible KB] {J : Z → Pen T D.C}

namespace Bake

theorem mem (h : Bake S H) (hu : u ∈ (H 1).dom) (z) : u ∈ (H z).dom := by rwa [h.dom]

theorem slice (h : Bake S H) (s b) : Bake S (fun z => (H z).slice s b) := by
  obtain ⟨c,l,a⟩ := h.lenses
  refine ⟨fun _ => rfl, fun z => ?_, c,(fun u => l (u+b)), fun hu => a.fits hu.2, ?_⟩
  · dsimp [Pen.slice]; rw [h.dom]
  · intro u v g hu hv hg
    exact a.witness hu.2 hv.2 (by rwa [add_sub_add_right_eq_sub])

theorem pull (h : Bake S H) (s P b) (hp : QMat.Allowed P) :
    Bake S (fun z => (H z).pull s P b) := by
  obtain ⟨c,l,a⟩ := h.lenses
  refine ⟨fun _ => rfl, fun z => ?_, c,(fun u => l (u.pull P + b)),
    fun hu => a.fits hu.2, ?_⟩
  · dsimp [Pen.pull]; rw [h.dom]
  · intro u v g hu hv hg
    refine a.witness hu.2 hv.2 ?_
    rw [add_sub_add_right_eq_sub, ← HMat.sub_pull]
    exact T.pull_mem hp hg

theorem ren (h : Bake S H) (s f) (hf : ∀ i ∈ s, color (f i) = color i) :
    Bake S (fun z => (H z).ren s f) := by
  obtain ⟨c,l,a⟩ := h.lenses
  refine ⟨fun _ => rfl, fun z => ?_, c,(fun u => l (u.ren f)),
    fun hu => a.fits hu.2, ?_⟩
  · dsimp [Pen.ren]; rw [h.dom]
  · intro u v g hu hv hg
    refine a.witness hu.2 hv.2 ?_
    rw [← HMat.ren_sub]
    exact T.ren_mem_on hg ((hv.1.sub hu.1).on) hf

theorem iso (h : Bake S H) (s : ∀ z, (J z).supp = (H z).supp)
    (d : ∀ z, (J z).dom = (H z).dom) (e : ∀ z, ∃ f, (H z).Iso (J z) f) :
    Bake S J := by
  obtain ⟨c,l,a⟩ := h.lenses
  choose f hf using e
  let k u := (l u).post (fun z => f z u)
  refine ⟨fun z => by rw [s z, s 1, h.supp], fun z => by rw [d z, d 1, h.dom],
    c,k,?_⟩
  rw [d]
  have mem {u} (hu : u ∈ (H 1).dom) (z) : u ∈ (H z).dom ∩ (J z).dom := by
    rwa [d, Set.inter_self, h.dom]
  have on {u} hu z := (hf z).on (mem (u := u) hu z)
  have i {u} hu z := (hf z).isIso (mem (u := u) hu z)
  have post {u} (hu : u ∈ (H 1).dom) := (a.fits hu).has_post (on hu) (i hu)
  refine ⟨fun hu => (a.fits hu).post (on hu) (i hu), ?_⟩
  intro u v g hu hv hg
  exact ((a.has hu hv hg).transfer (post hu) (post hv) (i hu 1).epi
    (fun z => (J z).map_on ..)
    (fun z => ((hf z).natural (mem hu z) (mem hv z) hg).symm)).witness

theorem coker (h : Bake S H) (hf : ∀ z, (H z).Sound D.Bundle)
    (jf : ∀ z, (J z).Family) (seq : ∀ z, (J z).CokerOf (H z) d s) :
    Bake S J := by
  obtain ⟨c,l,a⟩ := h.lenses
  choose p nat ses using fun z => (seq z).sequence
  have shift {u} := (seq 1).shift (u := u)
  have epi {u} (hu : u ∈ (H 1).dom) z := (ses z u (h.mem hu z)).epi
  have lens (u) (hu : u ∈ (H 1).dom) :
      ∃ x : Lens F L Z, ∃ fit : x.Fits S c (fun z => (J z).obj u),
      (a.fits (shift hu)).Has fit (fun z => p z u) := by
    have g : s ∈ T.H (u+d-u) := by rw [add_sub_cancel_left]; exact (seq 1).mem
    have on z := (nat z).on (h.mem hu z)
    have ex z := (ses z u (h.mem hu z)).toExact
    refine (a.has hu (shift hu) g).cokernel (fun z => .exact (ex z) ?_) on (epi hu) ex
    rw [(on z).tgt]
    exact (jf z).sound.all ((seq z).dom (h.mem hu z))
  have : Nonempty (Lens F L Z) := ⟨l 0⟩
  choose! k fit pi using lens
  have supp (z) : (J z).supp = (J 1).supp := by rw [(seq z).supp, (seq 1).supp, h.supp]
  refine Nursery.bake (I := (H 1).dom) (c := c) (b := k)
    ⟨supp, fun z => by rw [(jf z).dom, (jf 1).dom, supp], fun z => (jf z).sound,
      (seq 1).dom, ?_, ⟨fun hu => fit _ hu,?_⟩⟩
  · rw [(seq 1).supp]
    exact (hf 1).cofinal (hf 1).nonempty
  · intro u v g hu hv hg
    have hg' : g ∈ T.H (v+d-(u+d)) := by rwa [add_sub_add_right_eq_sub]
    exact ((a.has (shift hu) (shift hv) hg').transfer (pi u hu) (pi v hv) (epi hu 1)
      (fun z => (J z).map_on ..)
      (fun z => ((nat z).natural (h.mem hu z) (h.mem hv z) hg).symm)).witness

theorem prod (h : Bake S H) (j : Bake S J) (hf : ∀ z, (H z).Sound D.Bundle)
    (jf : ∀ z, (J z).Sound D.Bundle) (dj : Disjoint (H 1).supp (J 1).supp) :
    Bake S (fun z => (H z).prod (J z)) := by
  let K z := (H z).prod (J z)
  let I := Pen.boxDom (H 1).dom (J 1).dom
  have dj' (z) : Disjoint (H z).supp (J z).supp := by rwa [h.supp, j.supp]
  have sound (z) : (K z).Sound D.Bundle := (hf z).prod_bundle (jf z) (dj' z)
  have prod (z) : (K z).Product (H z) (J z) := (hf z).product_bundle (jf z) (dj' z)
  obtain ⟨c,a,ha⟩ := h.lenses
  obtain ⟨d,b,hb⟩ := j.lenses
  let l := Pen.uncurryBox (H 1).dom (J 1).dom (fun u v => (a u).mul (b v))
  refine Nursery.bake (H := K) (c := c+d) (I := I) (b := l)
    ⟨fun z => by rw [(prod z).supp, (prod 1).supp, h.supp z, j.supp z],
      fun z => by rw [(prod z).dom, (prod 1).dom, h.supp z, j.supp z, h.dom z, j.dom z],
      sound,?_,?_,?_⟩
  · rintro _ ⟨u,hu,v,hv,rfl⟩
    exact (prod 1).mem hu hv
  · rw [(prod 1).supp]
    exact ((hf 1).cofinal (hf 1).nonempty).boxDom ((jf 1).cofinal (jf 1).nonempty) dj
  have eq {u v} (hu : u ∈ (H 1).dom) (hv : v ∈ (J 1).dom) : l (u+v) = (a u).mul (b v) :=
    Pen.uncurryBox_add (hf 1).domain.toWidths (jf 1).domain.toWidths dj _ hu hv
  refine ⟨?_,?_⟩
  · rintro _ ⟨u,hu,v,hv,rfl⟩
    have he z := (prod z).obj (h.mem hu z) (j.mem hv z)
    rw [eq hu hv, funext he]
    exact (ha.fits hu).mul (hb.fits hv)
  rintro _ _ g ⟨u,hu,v,hv,rfl⟩ ⟨u',hu',v',hv',rfl⟩ hg
  rw [eq hu hv, eq hu' hv']
  have wa := ((hf 1).width hu').sub ((hf 1).width hu)
  have wb := ((jf 1).width hv').sub ((jf 1).width hv)
  rw [add_sub_add_comm] at hg
  suffices k : ((ha.fits hu).mul (hb.fits hv)).Has ((ha.fits hu').mul (hb.fits hv'))
      (fun z => (K z).map (u+v) (u'+v') g) from k.witness
  refine T.kunneth_induction wa wb dj hg ?_ ?_
  · intro s t hs ht
    exact ((ha.has hu hu' hs).mul (hb.has hv hv' ht)).congr fun z =>
      ((prod z).map (h.mem hu z) (h.mem hu' z) (j.mem hv z) (j.mem hv' z) hs ht).symm
  · intro s t hs ht ih ik
    refine (ih.add ik).congr fun z => ?_
    exact ((sound z).map_add ((prod z).mem (h.mem hu z) (j.mem hv z))
      ((prod z).mem (h.mem hu' z) (j.mem hv' z))
      (by rwa [add_sub_add_comm]) (by rwa [add_sub_add_comm])).symm

end Bake

public theorem Flavor.oven_laws (T : Tower) [T.Laws]
    {L : Joint U W D} [Pack.Family (Strong.id W) L]
    (S : Flavor (Strong.id W) L Z) [S.Laws] :
    (S.oven T).Laws where
  supp h := Bake.supp h
  dom h := Bake.dom h
  iso h := Bake.iso h
  pull h := Bake.pull h _ _ _
  ren h := Bake.ren h _ _
  slice h := Bake.slice h _ _
  prod h := Bake.prod h
  coker h := Bake.coker h

end OAI.NumberTheory.BSD.RADCOM.Diag
